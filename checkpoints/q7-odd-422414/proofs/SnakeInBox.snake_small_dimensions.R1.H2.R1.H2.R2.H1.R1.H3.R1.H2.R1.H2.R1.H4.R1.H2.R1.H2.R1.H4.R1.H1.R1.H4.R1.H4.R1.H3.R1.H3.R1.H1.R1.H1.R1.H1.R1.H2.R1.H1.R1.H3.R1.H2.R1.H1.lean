import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816351084699) (lf 8121147479) (lf 141838208024582)) (node (lf 10134659219) (lf 14832738507) (lf 3244381) (lf 10134659219)) (node (lf 213014) (lf 14430134423) (lf 113262583201856) (lf 213014)) (node (lf 35737416622097) (lf 127558852821190) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13355901063) (lf 12685107357) (lf 136904835801273) (lf 13355901063)) (node (lf 47832447000599) (lf 936862535504150670) (lf 131951059927056) (lf 47832447000599)) (node (lf 1008911880453062800) (lf 119311441666201) (lf 123159664394326) (lf 1008911880453062800)) (node (lf 11289920815357093109778) (lf 129758144512202) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 10537279629) (lf 1679561) (lf 1007735) (lf 10537279629)) (node (lf 119307280490633) (lf 132506252353741) (lf 128653330300956) (lf 119307280490633)) (node (lf 12550791339) (lf 15101305037) (lf 128658296356966) (lf 12550791339)) (node (lf 101717107957927) (lf 7584210991) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 927820697673220230) (lf 15638012103) (lf 3178789) (lf 927820697673220230)) (node (lf 102814874558603) (lf 14564368595) (lf 1490998) (lf 102814874558603)) (node (lf 1941693) (lf 1013430876934635680) (lf 1941693) (lf 1941693)) (node (lf 106115288719513) (lf 4501537042520553046066) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 9799024774) (lf 846779546229620890) (lf 7986896951) (lf 9799024774)) (node (lf 12013723795) (lf 15906611405) (lf 3187075) (lf 12013723795)) (node (lf 88521223381137) (lf 53332287348809) (lf 128655746220096) (lf 88521223381137)) (node (lf 62126769446929) (lf 1908841) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 110510650499207) (lf 1548445) (lf 136904768684216) (lf 110510650499207)) (node (lf 5838921751) (lf 53331750412305) (lf 102264782405656) (lf 5838921751)) (node (lf 56628540203047) (lf 136903762026649) (lf 136353804124246) (lf 56628540203047)) (node (lf 133603213598867) (lf 16175177963) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5301739535) (lf 1630279) (lf 8658034801) (lf 5301739535)) (node (lf 7969714099905612644488) (lf 123709085524113) (lf 105564793733166) (lf 7969714099905612644488)) (node (lf 102816082649227) (lf 1008927826794610844) (lf 131957099724906) (lf 102816082649227)) (node (lf 101167352135830) (lf 7449927759) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1187857) (lf 15638143177) (lf 3326245) (lf 1187857)) (node (lf 102264984453258) (lf 14832836821) (lf 131953610063926) (lf 102264984453258)) (node (lf 61026184060943) (lf 15705358563) (lf 61026184060943) (lf 61026184060943)) (node (lf 105565532897432) (lf 134156727894226) (lf 105565532897432) (lf 105565532897432)))) (node (node (node (lf 9597689991) (lf 35738222026781) (lf 2039929) (lf 9597689991)) (node (lf 7748434236364146507923) (lf 495439944778072078) (lf 100065222246416) (lf 7748434236364146507923)) (node (lf 123705863938193) (lf 66526963769429) (lf 117661569302606) (lf 123705863938193)) (node (lf 132504104607919) (lf 136904835915977) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 2885902347) (lf 70373106712624) (lf 16443613405) (lf 2885902347)) (node (lf 118209782145171) (lf 62128917192721) (lf 1245208) (lf 118209782145171)) (node (lf 127005338427527) (lf 136903761928345) (lf 1966192) (lf 127005338427527)) (node (lf 4094107701) (lf 15906726093) (lf 4094107701) (lf 4094107701))) (node (node (lf 5301985295) (lf 127008023060679) (lf 8657969217) (lf 5301985295)) (node (lf 7969822190145161560200) (lf 8855446076609772716176) (lf 126455514972206) (lf 7969822190145161560200)) (node (lf 1450155) (lf 15034138830) (lf 136355548954736) (lf 1450155)) (node (lf 35737953558581) (lf 132507057856721) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 7674566190327676371080) (lf 113813212455051) (lf 3277117) (lf 7674566190327676371080)) (node (lf 86322065875085) (lf 16443416725) (lf 113262180548666) (lf 86322065875085)) (node (lf 495422350444249102) (lf 61029808136231) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 1531963) (lf 2007157) (lf 1531963) (lf 1531963)))) (node (node (node (lf 10134610055) (lf 106115557187741) (lf 4722911483302723125304) (lf 10134610055)) (node (lf 116558702747794) (lf 14027448519) (lf 117657408552976) (lf 116558702747794)) (node (lf 123708011454617) (lf 119311441764505) (lf 128656685744206) (lf 123708011454617)) (node (lf 16174686353) (lf 136355549880520) (lf 16174686353) (lf 16174686353))) (node (node (lf 13624270987) (lf 106115490054304) (lf 16376365244) (lf 13624270987)) (node (lf 963870385950048390) (lf 132505178595529) (lf 136349643374616) (lf 963870385950048390)) (node (lf 126456052375686) (lf 53332555767837) (lf 128657893703776) (lf 126456052375686)) (node (lf 531455546046693414) (lf 1941709) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 113809185431687) (lf 1035945575462789254) (lf 3285391) (lf 113809185431687)) (node (lf 3959660571) (lf 133605092909203) (lf 102266795671606) (lf 3959660571)) (node (lf 1548465) (lf 70375254458448) (lf 1548465) (lf 1548465)) (node (lf 66524279136281) (lf 132506722107568) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 7674638256168252833928) (lf 1679437) (lf 3227973) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 531473140380385302) (lf 128655343566906) (lf 6936696433977169445004)) (node (lf 96768768655502) (lf 128108608643271) (lf 96768768655502) (lf 96768768655502)) (node (lf 549472143847866394) (lf 16712114389) (lf 549472143847866394) (lf 549472143847866394))))) (node (node (node (node (lf 1138823) (lf 103366643826858) (lf 8121147447) (lf 1138823)) (node (lf 10403094675) (lf 15906480331) (lf 3318163) (lf 10403094675)) (node (lf 213006) (lf 972895731106496662) (lf 1572928) (lf 213006)) (node (lf 62126769446959) (lf 127558852821158) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 13356032135) (lf 12953559197) (lf 136905574121688) (lf 13356032135)) (node (lf 3691175955) (lf 1712209) (lf 136349106503696) (lf 3691175955)) (node (lf 1008911880453030032) (lf 136903762043033) (lf 126458199326806) (lf 1008911880453030032)) (node (lf 102816619585683) (lf 129758144512170) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13758603405) (lf 1745097) (lf 1007727) (lf 13758603405)) (node (lf 101715631349897) (lf 123709085556881) (lf 131951865233436) (lf 101715631349897)) (node (lf 15772016811) (lf 15101304989) (lf 131956831289446) (lf 15772016811)) (node (lf 101717107957911) (lf 7449960551) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 927837190414786698) (lf 14564335817) (lf 3195173) (lf 927837190414786698)) (node (lf 85772310036618) (lf 14832804051) (lf 123157516910646) (lf 85772310036618)) (node (lf 1941645) (lf 1859683) (lf 1941645) (lf 1941645)) (node (lf 136902151184567) (lf 134706483716307) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 2617368583) (lf 102816283967642) (lf 7986798679) (lf 2617368583)) (node (lf 12013756563) (lf 14832738445) (lf 3219847) (lf 12013756563)) (node (lf 106113677893785) (lf 66526963769431) (lf 131954281152576) (lf 106113677893785)) (node (lf 12953460911) (lf 66528037642343) (lf 12953460911) (lf 12953460911))) (node (node (lf 110511187435657) (lf 1581121) (lf 8255332459) (lf 110511187435657)) (node (lf 100615582834835) (lf 62127843434513) (lf 105563317338136) (lf 100615582834835)) (node (lf 10847144907794660253702) (lf 136904298930377) (lf 1835104) (lf 10847144907794660253702)) (node (lf 102266796662930) (lf 16175177963) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 43433863553039) (lf 56630687948871) (lf 8658034785) (lf 43433863553039)) (node (lf 7969822190145161576596) (lf 132505178546321) (lf 113261375242286) (lf 7969822190145161576596)) (node (lf 129205167055019) (lf 1843415) (lf 133056611369066) (lf 129205167055019)) (node (lf 101167352037526) (lf 7449927727) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 360314359609671692) (lf 15638012041) (lf 3211559) (lf 360314359609671692)) (node (lf 1286173) (lf 16443449557) (lf 133053121708086) (lf 1286173)) (node (lf 216198623455920142) (lf 16242229475) (lf 216198623455920142) (lf 216198623455920142)) (node (lf 136352328261814) (lf 134156727894194) (lf 136352328261814) (lf 136352328261814)))) (node (node (node (lf 10134560903) (lf 35738221977629) (lf 4722911483303528562776) (lf 10134560903)) (node (lf 86321931657363) (lf 495439944778039310) (lf 102264245534736) (lf 86321931657363)) (node (lf 123708011454621) (lf 66526963769417) (lf 1687630) (lf 123708011454621)) (node (lf 132503030849681) (lf 136905372803273) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 10403029131) (lf 106115557171377) (lf 16443482301) (lf 10403029131)) (node (lf 118209782145159) (lf 101553901283135817486237712) (lf 123155503644696) (lf 118209782145159)) (node (lf 127005875298439) (lf 8265118743802991411352) (lf 1982578) (lf 127005875298439)) (node (lf 1499191) (lf 16175177933) (lf 1499191) (lf 1499191))) (node (node (lf 96216999387275) (lf 127007486173319) (lf 8657838145) (lf 96216999387275)) (node (lf 1269787) (lf 63227757764691) (lf 128654538260526) (lf 1269787)) (node (lf 1548459) (lf 1843297) (lf 136355683172466) (lf 1548459)) (node (lf 35737953558569) (lf 132506990739664) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 7674638247921714299016) (lf 129206509461643) (lf 3350935) (lf 7674638247921714299016)) (node (lf 121506572230805) (lf 9003002018649834406036) (lf 1523770) (lf 121506572230805)) (node (lf 495421800352890894) (lf 4353927054535982596166) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 33539064422427) (lf 16712114419) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 11208351879) (lf 12953559227) (lf 136905641238745) (lf 11208351879)) (node (lf 1237015) (lf 14027448463) (lf 1179664) (lf 1237015)) (node (lf 123708011454609) (lf 123709622509769) (lf 131955220676686) (lf 123708011454609)) (node (lf 132504104607889) (lf 67627146371115) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 11476885643) (lf 106115489988768) (lf 15839494332) (lf 11476885643)) (node (lf 101715631349911) (lf 114912858284177) (lf 1277980) (lf 101715631349911)) (node (lf 3825541159) (lf 53332555702301) (lf 131956428636256) (lf 3825541159)) (node (lf 531455546046693398) (lf 7584211051) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 113811198697611) (lf 5436416071) (lf 3293443) (lf 113811198697611)) (node (lf 3959644179) (lf 117661972979858) (lf 105565330604086) (lf 3959644179)) (node (lf 1450125) (lf 15101305049) (lf 1450125) (lf 1450125)) (node (lf 66524816023605) (lf 1085497268139327664) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 1812127763) (lf 6241787981) (lf 3293509) (lf 1812127763)) (node (lf 8117414157133615939724) (lf 14564384979) (lf 131953878499386) (lf 8117414157133615939724)) (node (lf 96218677297294) (lf 128108608643239) (lf 96218677297294) (lf 96218677297294)) (node (lf 549472143847800858) (lf 136355885498580) (lf 549472143847800858) (lf 549472143847800858))))) (node (node (node (node (lf 1204359) (lf 103366643826842) (lf 7986896999) (lf 1204359)) (node (lf 12013707411) (lf 14832771277) (lf 3285391) (lf 12013707411)) (node (lf 180238) (lf 1777753) (lf 123158187999296) (lf 180238)) (node (lf 62125695688721) (lf 127558852591782) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 7305658333200028598407) (lf 1581245) (lf 136905574121656) (lf 7305658333200028598407)) (node (lf 5838659603) (lf 53331750412361) (lf 95667712540696) (lf 5838659603)) (node (lf 19596214312) (lf 136904298930389) (lf 131955757547606) (lf 19596214312)) (node (lf 133603213631667) (lf 129758144315562) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1171471) (lf 1745101) (lf 974959) (lf 1171471)) (node (lf 119309428072601) (lf 132505178579089) (lf 136349911810076) (lf 119309428072601)) (node (lf 12550758539) (lf 14832803997) (lf 133056342933606) (lf 12550758539)) (node (lf 100617327796375) (lf 7449960527) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 927837190414786694) (lf 15638077641) (lf 3260709) (lf 927837190414786694)) (node (lf 102265051635858) (lf 16443416787) (lf 126456051843126) (lf 102265051635858)) (node (lf 1433647) (lf 63229100089443) (lf 1433647) (lf 1433647)) (node (lf 136901614297241) (lf 134706483716275) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 4764852231) (lf 1548349) (lf 7986798647) (lf 4764852231)) (node (lf 14161240211) (lf 8707854109071898132620) (lf 83572547584016) (lf 14161240211)) (node (lf 123705863938201) (lf 53332287348761) (lf 133053792796736) (lf 123705863938201)) (node (lf 11879702673) (lf 136905372803303) (lf 11879702673) (lf 11879702673))) (node (node (lf 109961364447366) (lf 70373106745400) (lf 8255332411) (lf 109961364447366)) (node (lf 100615582834823) (lf 62128917192781) (lf 113259898847256) (lf 100615582834823)) (node (lf 100617059360903) (lf 123709622395033) (lf 1884262) (lf 100617059360903)) (node (lf 133053122240658) (lf 15906726093) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 3154239499) (lf 127007486189767) (lf 8658034753) (lf 3154239499)) (node (lf 7969822186296669536392) (lf 132506252353681) (lf 1425454) (lf 7969822186296669536392)) (node (lf 129204361715851) (lf 1843407) (lf 136355146301546) (lf 129204361715851)) (node (lf 100617260679318) (lf 7449731119) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 88520417992841) (lf 8560262142083443769480) (lf 3277107) (lf 88520417992841)) (node (lf 51131384569883) (lf 16443482325) (lf 136351656640566) (lf 51131384569883)) (node (lf 495422350444281894) (lf 16242262243) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 136351858475160) (lf 134156727763122) (lf 136351858475160) (lf 136351858475160)))) (node (node (node (lf 11208302727) (lf 1423171021246464028) (lf 4722911483303528562744) (lf 11208302727)) (node (lf 117108525703317) (lf 14027448523) (lf 105562780467216) (lf 117108525703317)) (node (lf 106113677861009) (lf 66526963769369) (lf 123159127523406) (lf 106113677861009)) (node (lf 12953460881) (lf 131957033582792) (lf 12953460881) (lf 12953460881))) (node (node (lf 10403045515) (lf 106115288670369) (lf 16376496348) (lf 10403045515)) (node (lf 819738705199775878) (lf 132505178595533) (lf 126454038577176) (lf 819738705199775878)) (node (lf 100067236438150) (lf 9150593986187708924056) (lf 2031736) (lf 100067236438150)) (node (lf 31339772698647) (lf 1974509) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 113809185431691) (lf 127008023044231) (lf 3162371) (lf 113809185431691)) (node (lf 1946378259) (lf 63227757748243) (lf 131953073193006) (lf 1946378259)) (node (lf 1400973) (lf 70375254491224) (lf 1400973) (lf 1400973)) (node (lf 35737953558553) (lf 132506990739632) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7674638256168252850316) (lf 113263389532298) (lf 3178821) (lf 7674638256168252850316)) (node (lf 121506572230797) (lf 1761367) (lf 123157785346106) (lf 121506572230797)) (node (lf 96768768688294) (lf 4353927054535982596134) (lf 96768768688294) (lf 96768768688294)) (node (lf 67624059232283) (lf 136905641320661) (lf 67624059232283) (lf 67624059232283)))) (node (node (node (lf 13355835527) (lf 12685107357) (lf 136905641238713) (lf 13355835527)) (node (lf 3691192343) (lf 13893197967) (lf 123154966773776) (lf 3691192343)) (node (lf 1008894837687255184) (lf 136904298930391) (lf 136353267253326) (lf 1008894837687255184)) (node (lf 1466419) (lf 130307900334283) (lf 1466419) (lf 1466419))) (node (node (lf 13624369291) (lf 106115221553312) (lf 1056891) (lf 13624369291)) (node (lf 101715631349909) (lf 132506252353743) (lf 123155772080156) (lf 101715631349909)) (node (lf 1400875) (lf 1567303803253391388) (lf 133055940280416) (lf 1400875)) (node (lf 531455546046595094) (lf 7584211047) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 113811198697607) (lf 7047094345) (lf 3326211) (lf 113811198697607)) (node (lf 3959644171) (lf 133055135768722) (lf 113261912113206) (lf 3959644171)) (node (lf 1941681) (lf 15101305041) (lf 1941681) (lf 1941681)) (node (lf 66524816023593) (lf 1990771) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 3422773267) (lf 6241755149) (lf 3342661) (lf 3422773267)) (node (lf 8117414155484147122316) (lf 14564384967) (lf 133053390143546) (lf 8117414155484147122316)) (node (lf 1450033) (lf 128108608413863) (lf 1450033) (lf 1450033)) (node (lf 103916399648923) (lf 8121147507) (lf 103916399648923) (lf 103916399648923))))) (node (node (node (node (lf 1204363) (lf 103366643761306) (lf 7986896983) (lf 1204363)) (node (lf 10403111059) (lf 15906513101) (lf 3252619) (lf 10403111059)) (node (lf 1745010702) (lf 53332287348821) (lf 126456722931776) (lf 1745010702)) (node (lf 35737416572945) (lf 127008761233574) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 84122371432583) (lf 12953559197) (lf 136905573990584) (lf 84122371432583)) (node (lf 3691175943) (lf 62128917192783) (lf 100065759117336) (lf 3691175943)) (node (lf 1368103) (lf 123709622493337) (lf 133055269191766) (lf 1368103)) (node (lf 133602945163411) (lf 129207784521898) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 3154255887) (lf 14228750536) (lf 70376932425838) (lf 3154255887)) (node (lf 6789122479188201341064) (lf 132506252353737) (lf 100067235512366) (lf 6789122479188201341064)) (node (lf 15772115115) (lf 14832738461) (lf 136354877866086) (lf 15772115115)) (node (lf 101167352135846) (lf 7449960495) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 927837190347636870) (lf 14027399305) (lf 3309861) (lf 927837190347636870)) (node (lf 102265051635850) (lf 14295916693) (lf 128655075131446) (lf 102265051635850)) (node (lf 26941189316623) (lf 133606435250403) (lf 26941189316623) (lf 26941189316623)) (node (lf 136902151184537) (lf 134706483585203) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 2617434119) (lf 35738222026805) (lf 7986667575) (lf 2617434119)) (node (lf 14161436819) (lf 1695823) (lf 95667175669776) (lf 14161436819)) (node (lf 106113677893777) (lf 66526426882073) (lf 136352327729216) (lf 106113677893777)) (node (lf 16174686383) (lf 132506789404873) (lf 16174686383) (lf 16174686383))) (node (node (lf 1812062219) (lf 70373106745392) (lf 8255266875) (lf 1812062219)) (node (lf 118209782161559) (lf 62128917192777) (lf 117657945423896) (lf 118209782161559)) (node (lf 127005875364007) (lf 136904298930329) (lf 1917034) (lf 127005875364007)) (node (lf 133053390676114) (lf 1941739) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 3154239495) (lf 113812943986823) (lf 8657969249) (lf 3154239495)) (node (lf 7969822190145161576584) (lf 8265082710607389065360) (lf 123156980039726) (lf 7969822190145161576584)) (node (lf 129205167022219) (lf 1761487) (lf 133057014022256) (lf 129205167022219)) (node (lf 1515577) (lf 62129856716849) (lf 1515577) (lf 1515577))) (node (node (lf 6493974569610265067656) (lf 129206509478091) (lf 3309875) (lf 6493974569610265067656)) (node (lf 121506840682651) (lf 14832803989) (lf 105565599039546) (lf 121506840682651)) (node (lf 495422350444281870) (lf 1892455) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 136352328261784) (lf 133605831098546) (lf 136352328261784) (lf 136352328261784)))) (node (node (node (lf 13355786375) (lf 12953559227) (lf 4722911483303528431672) (lf 13355786375)) (node (lf 116558434312338) (lf 114912858300559) (lf 113259361976336) (lf 116558434312338)) (node (lf 123705863905425) (lf 136903762043093) (lf 126457662455886) (lf 123705863905425)) (node (lf 16174817457) (lf 136355080093896) (lf 16174817457) (lf 16174817457))) (node (node (lf 11476787339) (lf 106115490054320) (lf 16376496316) (lf 11476787339)) (node (lf 963853893275631750) (lf 114912858316945) (lf 131951596797976) (lf 963853893275631750)) (node (lf 126455515504774) (lf 1810525) (lf 126458870415456) (lf 126455515504774)) (node (lf 252231819058266134) (lf 16175177933) (lf 252231819058266134) (lf 252231819058266134))) (node (node (lf 96216999387271) (lf 1035941177416278150) (lf 3187075) (lf 96216999387271)) (node (lf 1946378251) (lf 133605092925651) (lf 136351119769646) (lf 1946378251)) (node (lf 1941675) (lf 70375254491216) (lf 1941675) (lf 1941675)) (node (lf 66524816023607) (lf 132506990543024) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 7674638256168252850312) (lf 128656552321162) (lf 3195205) (lf 7674638256168252850312)) (node (lf 121508719763613) (lf 531473140380483606) (lf 126456320278586) (lf 121508719763613)) (node (lf 96768768688270) (lf 4353927054535982366758) (lf 96768768688270) (lf 96768768688270)) (node (lf 67623924883483) (lf 16443662549) (lf 67623924883483) (lf 67623924883483)))) (node (node (node (lf 11208417415) (lf 1548475) (lf 136905641107641) (lf 11208417415)) (node (lf 5838675991) (lf 13893165199) (lf 126453501706256) (lf 5838675991)) (node (lf 1008911880453062808) (lf 136903762043081) (lf 1753174) (lf 1008911880453062808)) (node (lf 63225878470707) (lf 129207851638955) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13624500363) (lf 178126521466952) (lf 1056879) (lf 13624500363)) (node (lf 101715094446217) (lf 132505178595473) (lf 126454307012636) (lf 101715094446217)) (node (lf 58827831894059) (lf 15101305045) (lf 136354475212896) (lf 58827831894059)) (node (lf 531454995955236886) (lf 7584211023) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 783705509597364358) (lf 14027399367) (lf 3350935) (lf 783705509597364358)) (node (lf 102814874558611) (lf 6241820755) (lf 117659958689846) (lf 102814874558611)) (node (lf 1548429) (lf 15101304993) (lf 1548429) (lf 1548429)) (node (lf 66524816023577) (lf 64329148424243) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 5570256915) (lf 14027432139) (lf 3211601) (lf 5570256915)) (node (lf 8117414157133615890572) (lf 14430134471) (lf 136351925076026) (lf 8117414157133615890572)) (node (lf 35737416622121) (lf 127008828350631) (lf 35737416622121) (lf 35737416622121)) (node (lf 103916399583387) (lf 8121147495) (lf 103916399583387) (lf 103916399583387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15560c281890991 0x155424781830929 0xef41df8516891f 0x155e13182468aab) (w 0x15662a183c109a1 0x15641de83cb09a9 0x156e023816e8ab3 0x12da2aec1810461)) (q (w 0x157e2a8853b062a 0x91a2b0c0d30409 0xac424f43218642 0xef422345638a86) (w 0x49c1ba456587fe 0x91a2b4c1cd0acf 0x922b5c2b70576 0x5ea2b6c29704ce))) (q (q (w 0x4a40b6456f8296 0x15ce09e82068ae3 0x15d6056812d0395 0x7222bbc1830461) (w 0xac41ac45798136 0x15f621784f28af7 0x15fe1ff84010a45 0x16061dd83c30a85)) (q (w 0x15fc2a3840b0a51 0x100420784ec8b07 0x14a420184de8b0b 0x100c27245878b0a) (w 0x10342a3458987fe 0x5ba2c4c58909da 0x6a4004458b827e 0x8c12881368b1b)))) (q (q (q (w 0x164601c83a48b1f 0x55c21b459382ee 0xea41e9459582a6 0x166609783828b2f) (w 0xfb22cdc3230851 0xea41d0459d87e6 0x89c11084ee8b3f 0x14ac22985028b43)) (q (w 0x169607080088b47 0x117c23e45a781be 0x91a22fc469047e 0x8ea234c341067e) (w 0x16a6112843b02ba 0x5d2190c3190641 0x1c07245ab825e 0x100c26e40e581ce))) (q (q (w 0x21c05c40e78a3a 0x16be0c5823a8b5b 0x14fa2d8c12f0399 0x16ce271850503ae) (w 0x11940d0845908d9 0x11b6112823a88b3 0x109a2dac03502f5 0x54410145b787e6)) (q (w 0x8122dcc217046e 0xec10145bb8436 0xfcc1f545bd840a 0x17061b383a28b7f) (w 0x14fa2e1c3f30845 0x143a2e2c449089e 0x14fa2e3c5050896 0x171e2e38453089a))))) (q (q (q (q (w 0x172611281970475 0x8e411ec1590479 0x15f62be852e8b97 0x12fa2e6c12f02f5) (w 0x14022e7c4f70422 0x5d2264c4c9079a 0x174e1eb85d182ae 0x16d60a485b5040d)) (q (w 0x20c17780f30131 0xbbe1b2853881e7 0x3f61a3822901f9 0xf5c1ea8265072d) (w 0xf0c1de854886cb 0x102c20285268bab 0x176606c84be8baf 0x171429d844b0aa1))) (q (q (w 0x2ac0d181c88aa3 0x98c13483d88b8b 0x15241e384d48bb7 0xf041dd84d28bbb) (w 0x5841d244d38bba 0x4fc0fd45dd82a6 0x177e0cf81f883f7 0x1184244c48908a9)) (q (w 0x22f0c1250002 0x6f222ac45708aa 0x834116445783b2 0x179609381bc8bc7) (w 0x12e22f3c17d0461 0x15ca2f4c1d503ae 0xae41234573841a 0xf5c13282ce8bd7)))) (q (q (q (w 0xe41d345ed87aa 0x4a40b845ef806e 0x17ce0eb82308be3 0x6e22fac3a90745) (w 0x84411645f78252 0x17ee17683488bf3 0x6ea2fec3a90869 0x5640bb45ff813a)) (q (w 0xfc421b460182a6 0x18161c783d28c07 0x10ea303c20d045d 0x86c21c460985da) (w 0x13540c084a08c17 0x183e0b281830c1b 0x143a306c48f0c19 0xe2c20a461183b2))) (q (q (w 0x185617482468c27 0x91a1cbc39707a5 0xb8c123432b8656 0x186609483748c2f) (w 0x73230dc3950845 0xfc420b461d826e 0x424484748c3f 0x7b411c4475847e)) (q (w 0x188616382468913 0x82a311c1a50399 0x85c1034625834a 0x117e22f81248c4f) (w 0xfa2175c2eb0869 0x844117462985da 0x10f418683548c57 0x131c02384908c5b)))))) (q (q (q (q (q (w 0x116622c8124898f 0x18be142828b00e5 0x402318c0d30201 0x6941f74633813e) (w 0x99412f83848c6b 0x18e61b383e88c6f 0xfea31dc1610869 0x1134116463d87ce)) (q (w 0x190622884468c7f 0xa461df82a70521 0x8e2321c38d07b1 0xc9c12346458216) (w 0xc941954327865a 0xcae1608620864b 0x40a196c3b7048d 0x36408046218092))) (q (q (w 0xe2c18a84188c8f 0x1d4008802c8c93 0xffc223464b80f2 0x193e0d283ea8c9b) (w 0xbe2328c3af0745 0x12408246538142 0x195e05481008cab 0xd6232cc35306a1)) (q (w 0xc541aa42a5854a 0xdce1c483728cb7 0x80a32ec33706a9 0x11f411f465f8bba) (w 0x1986113864488fb 0x108a331c2a306ad 0x964150466587a2 0x7c09b4259869e)))) (q (q (q (w 0x10e2333c1c70392 0x11e411f463b8c76 0x19a6129838688f3 0x108a335c3990701) (w 0xfcc21a466d871a 0x19c62ac84468cdf 0xd5223dc47b047d 0x2a40dd4673860a)) (q (w 0xbce04a82f28ceb 0xe8c1d0803f04e9 0x19de19f8434807f 0xf5233cc33706ad) (w 0x54c21d467b8712 0x19fe1c683d28cfb 0xa4a340c1df0c7d 0x7c0e346838492))) (q (q (w 0x78c21346858392 0x1a2604280988d0f 0xd62306c22b0c19 0x10c07e468b88a6) (w 0x3f6127856c8087 0xd522b6c44f0af5 0xc34329457b88a6 0x116e22d80008ca7)) (q (w 0x492000c45d0001 0x118c092445d88c2 0x118e232812488c3 0x8fa092c4670249) (w 0x122c230423f88ee 0x8fe245823e88c3 0x118a232c48708f1 0x120c22d4463890a))))) (q (q (q (q (w 0x119e241847a88b7 0x18f2000c4730001 0x103c329447385ca 0x11e60e181aa88ef) (w 0xe5a23dc28907ad 0xec07144838766 0x812243c205090b 0x11ba245c20b02a6)) (q (w 0xb8c314446f88b6 0xfac17283ee8c53 0x194e0ef822c8c7b 0x8ea346c1610871) (w 0x23c16d468f8446 0x1a4e09981ca8d23 0x10ea34ac5e707ad 0x7bc0e446978772))) (q (q (w 0x1a6e02281028d33 0x41234ec21b0875 0x26c080469f8152 0x1a8e00d80088d43) (w 0x111a2bcc19d0af1 0x73c11846a58856 0x1aa610b823a8d4f 0x109a355c09f0209)) (q (w 0x101422346ad8d4e 0x1ac61fc863a8d5f 0xf52359c0d30cad 0x78432246b58756) (w 0x1ae615383588d6f 0x10ea35dc2810741 0x5641eb46bd8452 0xebc0a383a28d7f)))) (q (q (q (w 0xd141a382468d83 0xd5a362c43b0d87 0x56421d46c7854e 0xfdc16b82f28d93) (w 0x1b2e0cc83d685e7 0xe02175c2e905d5 0xf82366c251071e 0x9941ea46cf86c6)) (q (w 0xd9c1d046d187ae 0xfdc16b83e88da7 0x1194240833c8dab 0xe1c1308382867b) (w 0x1b4c140803e84c3 0xf9421b446586ce 0x98c13485968903 0xebc10f843a8daf))) (q (q (w 0x1b6e07082068db3 0x51c10346dd829e 0x1952370c2170dbf 0x6940e346e3813e) (w 0x34404080988dcb 0x73c1164081819e 0x1b9e0f1823681a3 0xe0c1c080230269)) (q (w 0x1bae18283588dd3 0x91a376c0d30205 0xc5c12346ef8726 0xe441c046f1863e) (w 0xcc419482468de7 0xba414285568deb 0xebc2ee843a8aaf 0x81c04581ac8def))))))) (q (q (q (q (q (q (w 0x73237dc2030df3 0xdf418146fd8346 0x10a421381cb05ca 0x1af2172c1e5015e) (w 0x6641ed46bd875e 0x1a4e05686928dff 0xd22380c1a50409 0xfcc33784370442)) (q (w 0x1c161da84368e07 0xfaa346c68d0cdd 0x8da348c3e90d22 0x155c21a4707842e) (w 0x90c1fc861a8e13 0x1c361fc82468e17 0x1b2a387c3af086d 0x1ac412347118756))) (q (q (w 0x1c4e12183488d63 0x185238ac1e30471 0x65411d46158502 0x17ae15a85ea8e2f) (w 0xea436b82eb048d 0x185e140861685d7 0xe12334c1330cd1 0x19aa38cc13304a6)) (q (w 0x10ea38dc38104d2 0x1c7e114871d876a 0x1c861ec815d07a5 0x111a126c24d0de5) (w 0x163410246f38b06 0x1c9621884228e47 0x10ec21c83b30e19 0xf5a393c393044a)))) (q (q (q (w 0x91a394c3b5032e 0x894142843705da 0x1c9e13283d10e4e 0x1c9c1da819707a9) (w 0x10d420d83d28e4f 0x57421b472b8766 0x1c9e39387288e5b 0xe62394c17d046d)) (q (w 0xac41ab472f84d2 0x1cce09e816e8e63 0xd6239ac1df09d9 0x196c2534737861a) (w 0x1ce602881028cb7 0x117239dc183045d 0x63c0bb445d82fe 0x1cfe1da83d68e7b))) (q (q (w 0xb6a3a0c14b040d 0x5440bd42e185c2 0x64c0bc474382f2 0xe8c14182748e8b) (w 0x6a41024747874e 0x3ec04180fe8e93 0x1e4135864a8107 0x5640ae843a8c97)) (q (w 0x81c04582028e97 0x1d3e14483968e9b 0xdd23a8c12702e1 0x17941c347538712) (w 0x1d5e0c783648eab 0x223acc27f059d 0x6ac1f7475b8112 0x1d7e09781ca8ebb))))) (q (q (q (q (w 0xe1a3b0c127037d 0xafc24d4763826a 0x1d960c181810a62 0x10dc3b3c2890691) (w 0x4a41bb47698872 0x1dae093817286ef 0x4da22bc0a108ad 0x84431f476d86fa)) (q (w 0x1dbe1f9864e8c7f 0xe9a3b8c39307a5 0x124a3b9c3a30506 0x125a249c4f10c42) (w 0x1ae2278c051008e 0x14408246b9889e 0x38a3bbc09d0eeb 0x103c28f477981fe))) (q (q (w 0xd4351477b89c2 0x1d34351c17702ea 0x1dfe0a0877d840e 0x1e0621b82ed07f5) (w 0x7040f547838876 0x1e1e15483568f0b 0xe1a012c2530049 0xd9c1c1478986ce)) (q (w 0xebc3c086d88f17 0x87c37d4781843e 0x1e3e17182da8f1b 0x1d5a304c60907f5) (w 0x50c3284791876a 0x50430082068f27 0xaa4158851a8f2b 0x14d418a84b08563)))) (q (q (q (w 0x1e6619583d88f2f 0x10da3cdc12d0399 0x2341f6479d87e6 0xb2412347498e92) (w 0x7c0bc42c38586 0x71c164c75b0032 0x11a41a4479f8396 0x1e8617686c3050a)) (q (w 0x54c0ab843b0b2a 0x69410f82028f47 0x1e9e0a185f48f4b 0x109c3d4c2690729) (w 0x5740ba47ab884a 0xac06447ad82ae 0x1ebe22982308193 0x1e8621b87a10875))) (q (q (w 0x111a3d8c38d07a9 0xea421b47b388a6 0x1ede16582468f6b 0x111a397c4210e5d) (w 0x119421d47b98782 0xe9c0ab86d28f77 0xf407447bd86ce 0x1f060f181c68f7f)) (q (w 0x12ca3e1c2650731 0x14fa187c30b061e 0xc3e18784b9061a 0x12e62908315095d) (w 0x1f161f3808f035d 0xc3e18784b90a51 0x62c25cc225046d 0xde01b81748f8f)))))) (q (q (q (q (q (w 0x6ba3e4c1e30f8d 0x1f2e0e581c70112 0x5e22c9c14d0b25 0x86411c4037806e) (w 0x36408147cd83ce 0xa1e14383a48f9f 0x162a3e8c7510709 0x42c3e6458b878e)) (q (w 0x1e6e059879a8f9b 0x1b1a179c31905e5 0xc5c1724319889e 0xc5e225865285cb) (w 0x1a52329c44b06b1 0x100c3aa4695889a 0x18c00180648eab 0x1961a282f280c7))) (q (q (w 0x15da179c1a90e91 0x101c352474988a2 0x1f560f687068fa7 0x8da3ebc03d04ed) (w 0x9fc13a47d983da 0x6bc00281368fb7 0x1f7e00c81ca8fbb 0x1b9a3f0c08d07dd)) (q (w 0x9841cc47e3844a 0x18a434843838706 0x1f960a885c08d23 0x38a3f3c38d0849) (w 0x3bc08e47e9810e 0x1fb604382048fd7 0x1c123f7c0af0391 0x80a3f8c3b50c12)))) (q (q (q (w 0x1407147f382ae 0x1fde09783828feb 0x11c23fcc18b0e0d 0xf4071446388c6) (w 0x1df2238c74d040e 0x35400047fb8296 0x15c0bd400181ae 0x35e0d2820280af)) (q (w 0x7223fec0210395 0x1b960d286e5003e 0x38a3ffc34301c5 0x65408e480181de) (w 0x1f7e00d87de9007 0x98e13282630851 0x5ea127c24f0541 0x56401b4805825a))) (q (q (w 0x20260ae8782900f 0x7221b9c24b06e5 0x4bc0e3480b8162 0x203e1858354901b) (w 0x109a374c38d0dd1 0x5043a6481183d2 0x20561a785129027 0x205e1e583c70a81)) (q (w 0x40c40cc0d90975 0x8940cb82369037 0x207e0238170903b 0x177a410c3f30849) (w 0x107421b45df885a 0x209610d82029047 0x13e2413c21b086d 0x1512414c42d0856))))) (q (q (q (q (w 0x274257482b881a 0x10240dd44af8152 0x112c1ab482d833e 0x129c04f84de905f) (w 0x11c2f844af895e 0x13b4094854689bf 0xf1c09f855a8be3 0x20c605481bc8ab7)) (q (w 0x5d2419c14701ad 0x11c082483582b2 0x183c247850a906f 0xf341e38518891f) (w 0x80c0e081748c1f 0x20ee0d283ec9073 0x20f612583c90525 0x1eb241fc4af0201))) (q (q (w 0x57403a4841825e 0xc4c152484382c6 0xc4e1ee87ca854b 0x1d22422c0df0011) (w 0x50c2e04847839e 0x212e02e87429093 0xe9206ec0dd08a9 0x18f416d445584de)) (q (w 0x1140bc484d87de 0x62c085868e909f 0x21462c384468d1f 0xed421d86d10d85) (w 0x21261d7884890a7 0xa7e0bc829f070d 0x4e242ac22910a5 0x55c21d401b8036)))) (q (q (q (w 0x1a361f9868c8273 0xd823ccc3930f31 0x215e19783f90586 0x1b4242cc3f30871) (w 0x1c961c985db0e4a 0x111a42dc3af0f39 0x1036206885d8796 0xf5c2ed8289048d)) (q (w 0x6d60da81048bb7 0x5ca06dc0db01b9 0xa541eb40dd80a2 0xea41b387e50742) (w 0x18de31b86048743 0x116e027804d08b5 0x1e0a047c08f0355 0xfdc21c47e58752))) (q (q (w 0x21861d483d690bf 0x4922edc2e90bb5 0x50c1d2486388b6 0x219e0ae83a490cb) (w 0xedc377486982a2 0x1eda1dbc3d707b2 0x1ede1db86ef858a 0xb22435c453045d)) (q (w 0x4bc3af81c7006e 0xf5c14d81788593 0x21b609783b5031e 0x1e8201bc0370f3d) (w 0x21be1eb879f8da2 0x149a438c6a10391 0x1ea4410452787fa 0x9a436147a98b6e)))))))) (q (q (q (q (q (q (q (w 0x21ce2db882110b2 0x149243ac6c30691 0xb2c30248778aee 0x1b440a987a090f3) (w 0xb2c1ec487b90c2 0xfcc38243d9871e 0x21fe33c843a90fb 0x1b12440c3b50f61)) (q (w 0xcc421446c590f2 0x1f2a43cc1e50722 0x72a441c171024e 0x12c0b748858136) (w 0x56406080fe910f 0x89438b40c180e2 0x16042ea85409113 0x17560eb822c8b03))) (q (q (w 0x222e20084070aa5 0x3320d0c46f0341 0x6042f9446f802a 0x8bc2b9816e911b) (w 0x223e023869e8ae7 0x72c09e812702d5 0x834069809b040e 0x5ae1178103020a)) (q (w 0x4b401b48918302 0x5260a486da806f 0x179a36dc65709d9 0x55c1034893839e) (w 0x694438489582c2 0x225e02e817890e3 0x49c0b381790999 0x6820bcc17d008a)))) (q (q (q (w 0x11c24d407d80fa 0x134c37488168343 0x74c0c382309133 0x8562318214830f) (w 0x15a1d8c3b10749 0x103c33a40578296 0x19d63c3849088c7 0x226e0b081590f61)) (q (w 0x14c244ec05d02f5 0x68434f489f8776 0x228e40785349143 0xeee1e283bb0a35) (w 0x2296272838d09d1 0xac424b82a70941 0x1c1c0a886268563 0xf341e58516914f))) (q (q (w 0x205c1f287e69153 0x22641b6889909a6 0x5e60bc869e9133 0x22ae05481d70375) (w 0x812456c30b0a69 0xcca07bc0f701de 0x109c21282e904d2 0x5040c68176884b)) (q (w 0x22c61e08530915f 0x1cd62f48735094d 0x12ae2f486110955 0x190a2f4c1470be9) (w 0x22c429682bf0332 0x21640d646118796 0x22ce11080df01de 0x1334450c8a109c1))))) (q (q (q (q (w 0x198e3318072916b 0xcc19b80c302ba 0x21642db879d00aa 0x22cc0d6812101c6) (w 0x22d2061c1fd0116 0x13c00048b78212 0x9e4080810508fa 0x55c1fc843b0692)) (q (w 0x2a425d84cd0b2a 0x9e6103800189c2 0x11f626d888f0929 0x22dc10f80c304f1) (w 0x30e18283070612 0x34c13cc65709c1 0x55c32e843a916f 0x21643b3879c9173))) (q (q (w 0x22ee39d85308ecf 0x115245ec8b9040d 0x87c45e4455875a 0x1272061c0c3116e) (w 0x30c29548b7911e 0x22f609c82028187 0x80a45fc22101ee 0x87c18383090002)) (q (w 0x195c27140018a56 0x34c10188b91183 0x22fc000821f040a 0x68444840018186) (w 0x42426685030936 0x51410340c383ca 0x30e06180009123 0x51c1d784710749)))) (q (q (q (w 0xafc0cc873e9173 0x22e4352852e8e7f 0x69429984cd0c22 0x40618121043e) (w 0x22fe20385328c23 0x184600081a50c22 0x122a461c21f0b79 0x30c30888c301c6)) (q (w 0x600081e50b8a 0x138a061c45308f9 0x30e08480c3116e 0x1b0c12383b30875) (w 0x10a41fc839308fb 0x17ac3954611884e 0xcc419486f50d86 0x113c285872b8c22))) (q (q (w 0x14ea45bc1e508a6 0x22dc28284510e56 0x30e11080c303ca 0x114c227873f0a15) (w 0x114439f853a8e57 0x30c090872b0a0a 0x1572000c4cd0002 0x428f40c3839e)) (q (w 0xd3c28f4001869e 0x1a1446180088e57 0x22ac281473f8b8a 0x22ae2c2853509c2) (w 0x492447c88f0945 0x22de2bb81dd03b6 0x22ae0ce80011155 0xf1c45883a90a5d)))))) (q (q (q (q (q (w 0x604061816a918b 0x231e215852e8187 0x133424d81a10185 0x30e02380c29193) (w 0x232e08488c90a05 0x8fc45b847f0565 0xfc4209825d08ce 0xcdc19c833b0872)) (q (w 0x222c147835506b2 0x87c29a830b034a 0xe92034c4cd00d2 0x1a425d423f84e6) (w 0x22ac46581210a06 0x1a52034c0010b8e 0x5e4118425d857e 0x138428181d71062))) (q (q (w 0x15da0bcc5850a6a 0x171c0bc42b383ae 0x42446443398002 0x104e10f87f28677) (w 0x22e211fc14f047d 0x15dc2984467843e 0x1cfc0e7825d08ff 0x140c19d81210826)) (q (w 0x42e384cd0a6a 0x20ca000c33900d2 0x187c21b4069843e 0x147c000852a8673) (w 0x55c37c4001869e 0x187e10f86de8677 0xd4237cc21f0675 0xea428d473f8002)))) (q (q (q (w 0x1fce1e6860f0782 0x1252455c2b106ad 0x181c43f48b78f0e 0x144c24d82a90302) (w 0x19ce19b86728c0f 0xeda443c181110d 0x1c140a883f90f3e 0x1e7e10f8895040e)) (q (w 0x125a45cc21f0e39 0x146a464c51d111a 0x1242465c3cd0782 0x8b40c084a303ae) (w 0x22543c148cd845e 0x87c467c205034a 0x153c352854891a3 0xf941d3454f9116))) (q (q (w 0x80c3a68471035a 0x1a0e341830291a7 0x125a344c2f10d11 0xb3a46ac5010aba) (w 0x235e36883d7050a 0x5c246cc03501c5 0x6d60c0855d036a 0x95c18148db879a)) (q (w 0x1374464850091bb 0x10ec077861e9193 0x6d4110860f0fe6 0x13c426e8501092e) (w 0x190c24f48df899a 0x5bc0b9817d0252 0x40c0698207027a 0xf3446d83570546))))) (q (q (q (q (w 0x13c433a84cd1156 0x81a0b9c8b7099a 0x104a24fc2210272 0xcdc21d849f1166) (w 0x48411088df02e6 0x236c24d41738002 0x7740ed8214893f 0x13b40c0855d045e)) (q (w 0x2324281849f0922 0x7c409084f101d6 0x168c0008173099a 0x145402588da82e7) (w 0x3bc3cf404b893a 0x114429d83b50876 0x141426680010096 0x5cc090822109c6))) (q (q (w 0x171c446853e8097 0x1414271849d0096 0x40a025c4cd02e6 0x14411786c701da) (w 0x6643d840ed8306 0xf2c3f988cb0a2e 0x76e19d841282e7 0xebc0a388d3086d)) (q (w 0x76e0ed843a8677 0x73c2db8319066e 0xd22248c3230aee 0xfe424fc3d7058a) (w 0x22e438283b50332 0x14c424885028ceb 0x205410f84918cea 0x19d2363c10906a2)))) (q (q (q (w 0x113c2858675843e 0x14ac08486c708a6 0x75c07684c48d8f 0x127a076c4e10aee) (w 0x1c141da88b905da 0x3b4298849f8332 0x3b62e38503099a 0x140c29a85d509c1)) (q (w 0x14ac2e380ed041a 0x4243638351102a 0x12e00084cd0096 0xb9404a846f026d) (w 0x79405781cb0646 0xdf4308839481db 0x88416e83030b1e 0x4840d281cb01da))) (q (q (w 0x1fbc19180af0b36 0x7942e2800106a2 0xb7418140ed8096 0x4dc17282dd86fa) (w 0x72c34480cd004e 0x2bc2cd81a5084e 0x42439f87ef0646 0x12c0f285c501da)) (q (w 0xb963a881ca81db 0x5ae11881cf02d5 0x4f43b5437d80a2 0x1e0a1cac0d70c46) (w 0x1fcc28b843b08ca 0xe52237c60f0796 0x60424d4395815e 0x1334278816b0b1f))))))) (q (q (q (q (q (q (w 0x407685c70096 0x104c239868282d7 0xcdc182843b0872 0xaa42d0835706b2) (w 0x141428084c9092a 0x7c409084f102d6 0x3b42e384cd0002 0x6025873f015e)) (q (w 0xe520b5c21f08dd 0x87c24f446f843e 0xdf61be81830a62 0x3b42e38815099a) (w 0x4084804b0e7e 0x22d428f40018a06 0xafc1d4867e8097 0x12ec054864681db))) (q (q (w 0x11ce28f84f309c2 0x1326000804b0212 0x126a1bbc24b06ed 0x26c17245a1906e) (w 0x427945d5820a 0x22c41c6852c8c23 0xa5443446838796 0x14bc34183d30f62)) (q (w 0xf1c1e588c50a5a 0x1332341c4cd1162 0x7942ea46c78342 0x133434186c70b1e) (w 0x6740fc46838992 0x190c43086670afa 0x5f40c187650a62 0x84406c822f099a)))) (q (q (q (w 0x1a0c08486438976 0x184426481e50002 0x1a0e27885d48993 0x16da264c4c906a1) (w 0x11c2ea46c78dd6 0xe8411487828dd7 0x22c4462852d0a5e 0x4841d0c3c70796)) (q (w 0x1b2a39fc4cd0992 0x22c446286cb857e 0x1cfe39f876b899a 0xea43cfc57d088d) (w 0x83445183370876 0x14c411785350802 0x14d424d830b0ada 0x18ac25d458f8b1e))) (q (q (w 0x15f40fd852e911b 0x84406c83d70752 0x5f425d87650a62 0x163c084888d0306) (w 0x147c26686110e7e 0x7ee29584c90002 0x36e08180db08b9 0x7ce08181f302dd)) (q (w 0x140c2d181fb06a1 0x2184368875883f7 0x236a22ec3a9074a 0xf3440a44c988a6) (w 0x13740da84968b1f 0x6d6229834f09e2 0x6d424d84c909c1 0x6d61a784f10b1e))))) (q (q (q (q (w 0x1f1418180230ed9 0x1fbc2cd84270396 0xc8c0da80af03ca 0xc4419e41b5899a) (w 0x49c0e781ca8623 0x1a2c13e8310867b 0x114c03582a506ae 0x1ae0c085350552)) (q (w 0x9f60b8833d0461 0x6d440a806b0935 0x4266834f09e2 0x14ac0fd812101d6) (w 0xd3c1e68172854b 0x206c028881482e7 0x426684f30623 0x140c152810903f6))) (q (q (w 0x7ee1c684288003 0xa9628f80a909c1 0x1682061c4530185 0x1334061833d854a) (w 0xb8441d40c38936 0x2262170c3f30b6e 0x1acc1028207028e 0xf2c1e08429114a)) (q (w 0xc143538221099a 0x13340b4845306aa 0x76e42c81da82d3 0x139a264c3370442) (w 0x1a7c27484e501da 0x5a41e383cb0782 0x15da076c4cd0992 0xab422f416988a6)))) (q (q (q (w 0x5a40e881d306ae 0x114c1aa83070612 0x14ca156c4cd09c2 0x14bc3d9842b10fa) (w 0xab429882bf0e22 0x1324076877b0442 0x35443140ed8a3e 0x5a40e881d30cae)) (q (w 0x16dc194876681ab 0x133406a84ba82d3 0x35433a853081ab 0x74e069861e81ab) (w 0x3b434f80d509c1 0x35628f84e10186 0x972076c45302f1 0x3b428f41798752))) (q (q (w 0x2206ac35101aa 0xadc03840ed8fbe 0x2b406780410dea 0x97602c81e5004e) (w 0xab60f285c50b49 0xab410381450011 0x7942e2822104ba 0x19d423384d284bb)) (q (w 0x406180d504ba 0xc1e45f87b2855b 0xc26297842b0a65 0x2242183c30708ce) (w 0xc1c28f445f843e 0x171412e82ad05c2 0x354061800103ca 0x4cc419881684bb)))))) (q (q (q (q (q (w 0x2405681cd043a 0xab60d280e101be 0x2b402c81330049 0x1e042694025804e) (w 0x233c11082ad0fe2 0x87441942ad8442 0x24012836905c3 0x37c07081a5109a)) (q (w 0xd641518070804b 0x33c063830501e2 0x9c0568059018f 0x15dc2a740df8b4e) (w 0x37c0e787f10f02 0x21da06fc22108a6 0x16406387f1039e 0x37c2d38027015a))) (q (q (w 0x9622980250442 0x233a063c04101f5 0x133415680250442 0x37e00187f4804b) (w 0x19ac09b88850201 0x1e0c42182990576 0x119c10f836d093e 0x21c402a80df01a6)) (q (w 0x38606985c501c6 0x73c10f849f08fd 0x9422984cd01c2 0x406180d504ba) (w 0xd4406a825d11a2 0x81c0aa80f8804b 0x1407440c3843a 0x197406040d58006)))) (q (q (q (w 0xc1437a82b700ea 0xa32060c04108a6 0x91c3df82b71086 0xac04a809301e6) (w 0x10406080cf0196 0x34c34d80d50b5a 0x3862f380748183 0x382078c1990d69)) (q (w 0x15622980e900aa 0xd1c36186f50191 0x10411480930106 0xadc36186b08193) (w 0x32402080550576 0x16b402580c1039e 0x6405c405581aa 0x1bd401580cf00e2))) (q (q (w 0x1e205cc3470d86 0xaec01580b91126 0x3e407d80930d86 0x24e22982290082) (w 0x24a05cc3f9084d 0x31a025c04b00aa 0x12c1a840558452 0x962025c0250002)) (q (w 0x7140674093806a 0x91c43c826b0cce 0x1bd4214842707f2 0xd1c34b40c183ca) (w 0x3043e540c78452 0x79411480c710e6 0x12e02580250002 0x206a060c02508e6))))) (q (q (q (q (w 0x190c27940c9808e 0x3041a881e508a6 0x1332025c0250096 0x32424d40c18742) (w 0x133427980c10ed6 0x1eca060c0250096 0x7d408040c98802 0x29422d810281ab)) (q (w 0x1ebc0ee812501aa 0x324117820f03ea 0x1e7a052c4cd08a6 0x60c3b2853110c2) (w 0x133422980a502fa 0x30427985350802 0xd44012804b0a3e 0x73c07888d4804b))) (q (q (w 0x232c307838d0b36 0x13341e683cb0a2e 0x13341e6816b069e 0x12e012834f08a6) (w 0x15ca052c8150049 0x144229810301a6 0xc12b40c1899a 0x1b0a064c2750606)) (q (w 0x87c24881db0e4a 0x5f422985310936 0x29406081810306 0x29626680250096) (w 0x69417882dd026d 0x109c06780cb002a 0x72c0e485c50b36 0xc8c05280af03ca)))) (q (q (q (w 0x91a052c0250002 0x29429a40c180ca 0x3560eb87ae814b 0x8b41068853093d) (w 0xcb436240e188a6 0x38424d40e987b2 0x5f40c185310302 0x133427081d701aa)) (q (w 0x1f9418440d5814a 0x40c06988ce81c3 0x1334106841100a2 0xff4237853281e7) (w 0x205406a80510f66 0x9402580a5099a 0x13341ca80e081f3 0xdf41d4860681c3))) (q (q (w 0x38423782210612 0x10441a7853101f2 0x354079873b00a2 0x9402580a5102a) (w 0x6d2025c4cd08a6 0x13341e6851d02e6 0x29c06d40a5869e 0x83c028877503e6)) (q (w 0x35640a84f3099a 0x14b41c680d10b35 0x35439d840d0a62 0x206a068c453099a) (w 0x14cc1d7879d0452 0x1384068857d085a 0x133440a805109e6 0x543b6830281a3))))))))) (q (q (q (q (q (q (q (q (w 0x109c0e580cf0f8a 0x2bc0f2859b0fde 0x29429a832301a2 0xebc114879c814b) (w 0x9400080a481a3 0xf343d940018096 0x1441e681f2814b 0x60c074853081ab)) (q (w 0x14cc03280d502fa 0x2941ff83fd0a5a 0x84403584bb0936 0x20540288411041a) (w 0x1cec42a853080cb 0x21ac188817d08a6 0x426684f300ca 0x14c2000c0250096))) (q (q (w 0x12ec0be818310a6 0x110c106821103e6 0x5bc0fb810280cb 0xb14060406b8886) (w 0x2184368849b0622 0xea4035817d0302 0x144032873b0a62 0x13cc21688150a66)) (q (w 0x9402580010afa 0x3c2000c4cd08a6 0x42954025871a 0x12e22682b28003) (w 0x7e2032c6b30409 0x145a035c1010af2 0xf341e587f30f76 0x222c2938528814b)))) (q (q (q (w 0x35630784468183 0x111a06dc30b0831 0x101c2a240e19196 0xe8a074c5d70a46) (w 0x23c1f540f182a6 0xbb443a408f87d2 0x3ce21b843b0da2 0xe7407cc4810405)) (q (w 0x42814125873e 0x5ae0a888608003 0x11d20b9c2bf0f85 0x101427241b585a6) (w 0x20ac27541db8812 0x35426641db83b6 0x5bc09e86fa83bb 0x8e40be811509e2))) (q (q (w 0x152a0f9c21b0e0e 0x7e641484fd085e 0x111a107c4f102e1 0x8943f8425783f2) (w 0x202212ec55104b3 0x7e40ee42ad83ce 0x5bc112872883bb 0x13740f3813f00a2)) (q (w 0xff420484ed09b2 0x1334297860f03ba 0xab411c41dd8002 0x7ca0fcc21b0476) (w 0x1be43c141f383ce 0x7cc376821b040a 0x40fc811509e2 0x14cc0ee84cd0c1e))))) (q (q (q (q (w 0x7ce352853883bb 0x14d40fcc7270a61 0x40ee844f0896 0x1443e741dd8a56) (w 0xab627c85190982 0x111a159c0511035 0xacc28942b78b12 0x13fa15dc4f30567)) (q (w 0xb1627b84fb0c26 0x3ca169c2250001 0xed421d83d7050a 0xb7600082d3032e) (w 0xbc629a840309c1 0x79c36340d581aa 0xc1e08a82b101aa 0x354188c1e70b95))) (q (q (w 0x133400082dd060e 0x154206ac57d03ba 0x1312183c5c90622 0x133427884ff0f9e) (w 0xc1c085811503f2 0x406a844f0896 0x7e6310849a81ab 0x54431380d30a26)) (q (w 0xc1e10d823b032a 0x65c1da88d71171 0xa441cd852e8623 0x183c298851302de) (w 0x13c430784470523 0x1ea42c4817d099a 0xc1c08a83110e0e 0xcb600081dd01aa)))) (q (q (q (w 0xe0a1bec6790d39 0x209c1f280df026a 0x5a42dc88a702ba 0x42c10d8707065a) (w 0x35418381150622 0x126a196c00103ba 0x111c1488531030a 0x6162c484f10c1e)) (q (w 0xe0c1f286790871 0x104c44a80df026a 0x79c0c2821b06fa 0x45418882b1065a) (w 0x77426683070216 0x8ea0c2c00101aa 0x86c0cb8311022a 0x79c3e681688523))) (q (q (w 0x86c0c282910aa2 0x3560ee800101aa 0x5a618082fb0195 0x14aa0c2c0d90c41) (w 0x7842e540d581aa 0x3540f084b883bb 0xa4600081970002 0xb4c11b815d10fd)) (q (w 0x77408a82910562 0xc1e06a800103c2 0xc1c227858b09f5 0xab4169823702fa) (w 0x77408a84f10522 0x3540f084cd0cc2 0x2bc1a841dd8002 0x5f408a84f105ca)))))) (q (q (q (q (q (w 0x183c10d87070472 0x406a81e1099a 0x61425e40d583ba 0x14aa0c2c49d0216) (w 0x172c00040d581aa 0x42c15d84cc83bb 0x13d20eec00103ba 0x11720c2c515030a)) (q (w 0x172408a823510f6 0x40ee80d50752 0x408a846c8523 0x6142a888aa855b) (w 0x8ec1d7843b066e 0x79c14880d5044a 0x616156800103ba 0xab621b82810bf5))) (q (q (w 0x126c0b781f70c41 0x162407082c50a26 0x10dc1f8860906ce 0x5f42a888cb039e) (w 0x5441d184f10466 0x79c0c2819502ba 0x406a84cd03ba 0x42c11d40e18522)) (q (w 0x1ccc10141858432 0x1bec092874683bb 0x1b740c2814710d2 0x406a80e10436) (w 0x406a821b0676 0xab421d40e181c2 0x191406a815d10d2 0x3840f082d3046e)))) (q (q (q (w 0xad41eb40d58002 0x3860cb83b501e6 0x2282079c551088d 0xd3c28f823b032a) (w 0x10dc13785fa824b 0x8dc0ae88690876 0x4541a7833c830b 0x35416984cd024a)) (q (w 0x112c29a41258002 0x8142de80e283ef 0x5f40d085d48433 0x89411c8115046e) (w 0x61426984cd03c2 0x354330822505ba 0x6000812503c2 0x356298856d0935))) (q (q (w 0x14ca092c4250871 0x207a0c2c4f3085a 0x72c24c81a1824e 0xd3c2d0809b013e) (w 0x1bac246423382fa 0x8e40be810f0466 0x59400081e30dce 0x1c5a119c22706a6)) (q (w 0xab61138291821e 0x15b419b871d0a49 0xab6156849906aa 0xad6148809f0b41) (w 0x89c15a82270559 0xd4c0b28001061e 0x59400082330962 0x8e2119c34f06a6))))) (q (q (q (q (w 0x78c11286e71006 0x14d4200851e855b 0x12ec32384f2856b 0xb4c04f84b085a7) (w 0x18c446742dd8a3e 0x12c404f851e85cb 0xab416e821b05ca 0x8cc1a781650002)) (q (w 0x66c08e423386a6 0xce216ec239046e 0xc3c2228535118a 0xd3c1a981650002) (w 0x89445882dd039e 0xd4c0b280010466 0x78c40e88b085cb 0x382172c23305ca))) (q (q (w 0x8cc4588353044e 0x2052070c50305ca 0xc5428e42338e72 0x34c11942e5895a) (w 0x89415d8659119e 0xd4c0b28001055a 0x89405287f08467 0x29646587270c1e)) (q (w 0xcdc2d4810f0561 0x17b2156c35506b2 0x31c14883b5032e 0xa461a982ad044e) (w 0xa42156c31509fd 0x59400081e30f2e 0x1232148c23306a6 0xb9415484a3062a)))) (q (q (q (w 0x1a0a15dc35506ae 0x8e411b810f02fa 0x29411982270522 0x12a2052c0e10a06) (w 0x205428840e1855a 0xa4613b824e8467 0x157a156c3190a61 0xd541ab82e5054e)) (q (w 0x102c296430786a6 0xc3425a43118a3e 0xcb611580a48633 0x20ca19cc7750a25) (w 0xffc27f433b842e 0xffc2a2433d89ee 0x10142a9437d87fa 0x1c3a1cac37d0a8e))) (q (q (w 0xebc304839b844a 0x1f743e543a1844a 0xc34292440d8cce 0x102c2924411896e) (w 0x99c016442d8a86 0x1f5a037c06f00ea 0x59424742678502 0x966393825882cb)) (q (w 0x20c2217c0890fd9 0x100c22b445b881e 0x1176121879888af 0xdda236c3cd110d) (w 0x112c20b43778792 0xdde205837688df 0x1eda23fc44d0be5 0x92c29644818332))))))) (q (q (q (q (q (q (w 0xaae155883c8497 0x35c247c1510475 0x68c00444918436 0x150c1e4851a8933) (w 0x88c2d7449f8aaa 0x13e41e184f68447 0x14b41e1852e8953 0x12e61e28516896f)) (q (w 0x86c11d84911011 0x13260d1880a8983 0x202a26ec3630acd 0x77c3a444e5834e) (w 0x13ae09b86fc89cf 0xfb227dc1a51099 0xf3c11842d785ae 0x10ac28643cf86b2))) (q (q (w 0xf3c223442b8a12 0x13f60158070879f 0x1d5a241c483048d 0x54c2fa45098756) (w 0x12e625c85408a23 0x12e41e183c90a31 0x12e604587e08787 0x6d228bc29704e9)) (q (w 0x4b442541b585aa 0x146e0a0817a85ab 0xb5a291c60d0d4d 0xb641f742d787ee) (w 0x7bc0e54525834e 0x14a61d4803e8a4f 0x1522255c4ab09b5 0x8b226dc3bb077e)))) (q (q (q (w 0xffc29645398e6a 0x140c3cb857a87ff 0x27432a45418a56 0x138424d84b10a87) (w 0x14642ad84968a8b 0x126c09f846c8a93 0xf14289446d8a06 0xa1423d454b8a5e)) (q (w 0x6442a484cc88f7 0x1d3a2a4c17d0336 0x21a423d454f850a 0x22446e45538502) (w 0x136c28c4555800a 0xb640d543bb8776 0x11e6044847889b7 0xa2e142828b0c95))) (q (q (w 0x1466211837907d1 0x1a1c1f484db07d5 0x156e40c862089b7 0x1e8a2afc2ad0a55) (w 0x64c2e9817507b2 0x20d421b4567825e 0xf942b6c8410b2a 0x2bc09787f7039a)) (q (w 0x159c2b9c34b0002 0xbc41ff834b0002 0xc5c24d84b10f66 0x12ec40c82110c42) (w 0x14ac29a81f10afa 0xf1629783c50696 0x126c000819310a9 0xa9c15487970a62))))) (q (q (q (q (w 0x14ac29a882f06aa 0x140c1e283ff8696 0xcdc1a585c70a26 0x159e1d486d0878b) (w 0xd9c14486d50691 0xd2c295446588ca 0x15e612087128aef 0xab41d4819306c9)) (q (w 0x1884258849b0002 0x12ec1088819062e 0xcdc28985350a06 0x159a156c35308ca) (w 0xa9c24d85310326 0x15041ab80010552 0x91c28983530b8e 0x15dc1568347068a))) (q (q (w 0x142a0c9c3c5066e 0x1672153c44f08a6 0x2154c30108f2 0x7a40ac859502ea) (w 0xde418182e30ed2 0xab61a5808f06f6 0x22aa1bdc5190605 0xd243b481590516)) (q (w 0x79408f837b05c6 0xe3429582a7055a 0xaa41f98423066e 0xa2e1a581f10b6e) (w 0xd243b4815908f5 0xa2c1b4861b0daa 0xa2e1a583f30af2 0x294156c7490a61)))) (q (q (q (w 0x5d4266852b054e 0x70411485950e5a 0xe441b483eb011e 0x7c414586c30726) (w 0xfcc21185b7039e 0x322145c34b0326 0x1e742ee82810c2e 0x15e4232861b0752)) (q (w 0xa2c068834b07e6 0x7c40c985b70552 0x64e0fb852a8193 0x7de29a84490a61) (w 0xa2e28a844b0a39 0xde41bf85d107a9 0xb5c0d580890606 0x64423d83490c52))) (q (q (w 0xacc26642a78696 0xfba153c1f1054e 0xa9c1b4875d0aaa 0xa9e1a5857903e2) (w 0x15240c880010a89 0xb8c1a4847b0336 0x66e1a580c9054e 0xb8c16b85550355)) (q (w 0x66c232854f0692 0x66e1a5857903e2 0xcdc153c55f0a25 0xffa0cdc19b0696) (w 0x144c29a852b0896 0x66e0cd834b066e 0x8943d687a10ba5 0xd243148369025e)))))) (q (q (q (q (q (w 0xd2c2bc819108f6 0x14ac0c9832c8567 0xacc1ffc4cd078b 0x8943d042b38696) (w 0xacc23283a9072e 0x1f1a159c34b0af2 0xc1c295439783c2 0xcdc15982a688cb)) (q (w 0xace0cd834b0192 0x3241ff819110a9 0x646159819b0696 0x6441ffc55108c9) (w 0x66c15982270d6e 0x64606483370696 0x91c17182a90605 0xda4144839106f2))) (q (q (w 0x136c112839b0f3a 0x6441f985b70846 0x11a2064c1f10192 0x75c34a41918636) (w 0x89e2bd85008337 0x14d4295844b0ce5 0xd520c8c0c90322 0x14ac19b83050b46)) (q (w 0x8940648191063a 0x32418e82e90ed2 0xc7c361819107e6 0x1c8a064c0c90322) (w 0xb9411341918292 0x163424542278a2a 0x4cc05986228553 0x1c0401d88448567)))) (q (q (q (w 0x157424e431b81ae 0x12cc2a1849c863f 0x4c41c3437989c6 0x21140c8439b84aa) (w 0x42c0f641498292 0x108e077823a8323 0x119617182ed1075 0x204223cc3550a29)) (q (w 0x324279449d85da 0xa14144869489b7 0x834382450b83ae 0x142c1a482ed045a) (w 0x171c29a850303ae 0xd2c19b82a70696 0x12c29d42a789c2 0x1eb407c404b8a7e))) (q (q (w 0x524098839b0282 0xf6424d40f98442 0x1cd4118817d0302 0x4c4183804a8263) (w 0x13b432d84e28097 0x3e426680010096 0x1e442af404b8b8e 0xd0c361804b0a26)) (q (w 0x12e19b84db054e 0x89c27087770961 0xcdc02584cd0002 0x12e28182a70686) (w 0x3e610d84871049 0x11e2098c2d907ce 0x52628a828b05ca 0xd2c10d81ed05b9))))) (q (q (q (q (w 0x136c025833707fe 0x62c3bf42278696 0x12c10d82270002 0x1f52113c34b09b6) (w 0xa2e26d804b032e 0x43c0a482bb06f1 0xcdc14585510912 0x12c10d82270696)) (q (w 0x88c000410f89b6 0x12c113810f0216 0x62c3be404b8696 0x43e10d814b0217) (w 0x1da20a4c2e90939 0xd2c1f98149043e 0x1e740ae877c8293 0x524000821f0282))) (q (q (w 0x52602584db0696 0xb8c1bd80df0169 0xd2c2bc87690c36 0x79c0ab86270e9a) (w 0x209c14486f10b6e 0x136c0a487270436 0x20a4c04b07e6 0x1cb40ab88110efa)) (q (w 0xd0c1f982210de2 0x108c3134223868e 0x1c0c11181570e5a 0xd1c1a283430442) (w 0x136c02583f30292 0x52619e82c48097 0x10cc380848501ad 0x35a111c5250c9e)))) (q (q (q (w 0x2201dc7010076 0x446181ef09ca 0x11ec24182b3031e 0xa141a58465034a) (w 0xa2e0d288c2844f 0x38a153c1a50d31 0xa2c15482a70162 0x88a153c2b30ae6)) (q (w 0xd2411382a706d2 0x136c232834b0af2 0x40f742238096 0xc6c3cd86e5044f) (w 0x69411183430442 0x12a111c04b09b6 0x88e11184db00d2 0x13341cb80e106a9))) (q (q (w 0xd2c27a844b014a 0x88c27f822b066e 0xc0a064c0c90096 0x7841b4837f066a) (w 0x132405885250dfa 0x1da42bc80f90262 0x38610d8465034a 0xd2c07080f70921)) (q (w 0x12c06481a50446 0x12c11180c90676 0xacc14580088193 0x3861f9883b05b2) (w 0x1dbc070806906d1 0x12e02580c909b6 0x2012058c0b10011 0x201c2da40c98032)))))))) (q (q (q (q (q (q (q (w 0x11740ae877081c3 0x88e0bb84cc8263 0x412011c0230ff9 0x44136422b8136) (w 0x4c42344011803a 0x13ca00ec33f0656 0x6c0bb41319036 0xed433f401b82ea)) (q (w 0x5f416484cc84db 0x114082428b839e 0x1cec145822c854f 0x8f438a428b845e) (w 0x1cc020811e847b 0x2c605980b08083 0x11d2064c1510191 0x178203fc2df00fe))) (q (q (w 0x1ec018800f0276 0x414081817102de 0x3e118822f0362 0x1da018c3b50d7d) (w 0xfe433640418082 0x4ee1d587b080f7 0xd820b7c309088d 0x3a0b8c117064e)) (q (w 0x9fc28b41b18306 0xace1e086408553 0x15ba15dc87906d5 0x17428d42c5825a) (w 0x227402d800885bb 0x68c043820a85bf 0x72409684988417 0x4bc1c342e58396)))) (q (q (q (w 0xc6e0528504860f 0x148219dc36b0d81 0x57c03c433d8d56 0x113429a407982b2) (w 0xb1c386843486f3 0xde4018835d0582 0xb060b085a30a06 0x10ec1ae877108d1)) (q (w 0x168c1bc82c1076a 0x140c22885310a06 0xde614082748583 0x177a1bdc7350955) (w 0x10743e543978422 0xffe0ea882c87b3 0x81a13ac00704e9 0x157426544238dda))) (q (q (w 0x12043d88497031e 0x1ec1608501076a 0x9b2226c1fb039e 0x1ee03d844d0bd6) (w 0x14cc20285cf045d 0x1b0c049820702de 0xfe41238271051a 0x1ab440b879d0582)) (q (w 0x13340ad817d0582 0x1e741b585f5031e 0xc400483d702a2 0x24e3908393076a) (w 0x141c286842b0d5d 0xb0426688170126 0x1e741b585f5031e 0xed41eb81510062))))) (q (q (q (q (w 0x1e741ec84368127 0x95a09bc1370e9a 0x133440b81db0582 0x63c3908093026e) (w 0xc43ce836b0bea 0x1e341da83d702a2 0x5443908093026e 0xc43ce83d7031e)) (q (w 0x1bec12b4093876a 0x63c16084cd102e 0xf5c0a8836b0bea 0xc43ce834f01d2) (w 0x208c3424137876a 0x1b0c06f416f8062 0x5bc0d782070876 0x1e740498005026e))) (q (q (w 0xed41eb803102a2 0x111a049c7210726 0xb042234137902e 0x76e09b84cc82df) (w 0x140a03dc07b0125 0x73c3d082c10bc6 0x17ac1fc84270cca 0xd5c28240938572)) (q (w 0x17e425e422f8582 0x95e160850509ea 0x140a049c09300f5 0xa361608271845a) (w 0x1dfa15cc3a90f41 0x24c28943d9831e 0x113608d86a88857 0x1b6430f803d06f1)))) (q (q (q (w 0xd34289403d90d2 0x119610f869688bb 0x1e7415a81f7088d 0xeec1a5821f0826) (w 0x5b20fbc1a5069a 0x78c03a84cd02ca 0x4f40a8815500ce 0x204c3c1835d06be)) (q (w 0x87c209843b0e9a 0x1c002834d0776 0x21c0e681270392 0x1ffc21d40758916) (w 0x1d410f88c30826 0x12c203ac48b03ee 0x1884319849b09fa 0x10ec1ae835f08d2))) (q (q (w 0x140a0b6c34b0a3e 0x7e20e6c2c10362 0x133402881cd089a 0xcc0b6815d0efa) (w 0x34c10080e3006a 0x14c410f81a308ba 0x1b9c02881cc8067 0x81c0a08151099a)) (q (w 0x87c22e803311a2 0xb043e940338a62 0x8ea0b6c34b0a3e 0x10ec0ae816d0226) (w 0x14cc29780330686 0x1d40fb834d0776 0x44c2d44033843e 0xafc1eb40758686)))))) (q (q (q (q (q (w 0x73610e80fe82db 0x1bec0fbc15d0f39 0x85c08541f982a2 0x4199410b8282) (w 0x11d604682da889b 0x1e3a23cc6f50b6d 0xbce30583ed05e6 0x15c223ac2e308e9)) (q (w 0x7540dc447b8796 0x41e15281068907 0x13ba242c2a505f1 0xb02243c4ff03ae) (w 0xed41b2425d84ba 0x50410b88388923 0x14ca24bc7f90316 0x5341d3449d880a))) (q (q (w 0xcb40d643a784e6 0x10f419b87308957 0x1fec0c785310db2 0xe8a264c1850612) (w 0x10c40d683fb0576 0x1c3c0a5874d0406 0x14ac36c833f08d2 0xaee0c283090992)) (q (w 0x1fec15d818d0935 0x61410f81850612 0xaee10f8184831b 0xd4004805d0079) (w 0xaec3a687410ff6 0xf60c283090296 0xe8e097836b0f25 0x49c1d1848309c1)))) (q (q (q (w 0x80c0ce803d0ade 0xc240a584410576 0xf60c684b1030a 0x61401e810f0a05) (w 0x22c46c403d8612 0x61418486e1021f 0x6143708308831b 0x1bec0f183a08747)) (q (w 0xe860c2821b0612 0x8e408984ab0a55 0xe8c04582010742 0xf4266843d031a) (w 0x812089c1850436 0x1140c2821b0dda 0xaec36f41138226 0x13320c6c309030a))) (q (q (w 0x44c281803d0e92 0x6b4045818c8403 0x2400886c28117 0x107420f8379052e) (w 0x10dc1d28035021e 0x51c1d782070876 0x44c18482bb03de 0x4604581850346)) (q (w 0x22c00881e50f01 0x3b2008c309030a 0xea445d4035806a 0x1f7c0048039074a) (w 0x10f401a8207041a 0x140c01e84cd0612 0x440c281a30226 0x68c0a780ec806b))))) (q (q (q (q (w 0x6141848011006a 0x22e0ea85fe806b 0x32a076c0350359 0x802036c0cd00da) (w 0x1bd4298853503ae 0x19c22a806d05d6 0x1c044808500be 0x22c25880ed000a)) (q (w 0x140c01e83090882 0x1384008819d0226 0xc240c28147006a 0xd622181dc8023) (w 0x17e221843d0361 0x140c022803d099a 0xe415440678226 0x1bbc2f580628117))) (q (q (w 0x21840be803480c7 0x10ec3da82ed00c6 0xf426681850576 0x14c41d48011008a) (w 0xc22008c30900ce 0x108c01ac185028e 0x133402381850436 0xe82031c49b007a)) (q (w 0x6540314035806a 0xd60c280350e0e 0x1e32031c34d0001 0x19e1848185028e) (w 0xcbc19183310899 0x2065c03d0652 0x14402f40ed807a 0x13341a6851300bf)))) (q (q (q (w 0xd428180ed007a 0x14c41c6833a81db 0x794065842901da 0x1e040338309030a) (w 0x140a065c1850612 0xf4266803500be 0x9cc1d783a4806b 0x17e1848185029e)) (q (w 0x4cc07e802900e1 0x241d286c301de 0xebc36c846701ea 0x4415d82070e9a) (w 0xc240c2806700be 0xc2401a85130676 0x27c0a385a1030a 0x61418488150a3e))) (q (q (w 0xf426680cb0962 0x6d417b4011806a 0x18b41ac827b055e 0xc3404d8441087a) (w 0x13c026834d0a56 0x205404d851f020a 0x14cc01a85130022 0x32c258803d099a)) (q (w 0x126c36585128023 0xf4266804700a2 0xc2400885310752 0x6140e981028023) (w 0x176a008c0110612 0x3a422340298aae 0xf6022822a806b 0x70c24c80c9006d))))))) (q (q (q (q (q (q (w 0x1362d084cc806f 0x10ec03880ef023d 0x5440ae815b040e 0x1c1a027c21f0082) (w 0x10ea027c04f032a 0x172c0ae811d01de 0x17e10f88a70e0e 0x19e133824f06a1)) (q (w 0x19e03380c30af1 0x10ec0b187791129 0x13c02f812300ce 0x13e1b586c1043e) (w 0x7140d28269070a 0x8400980b30fbe 0x90c04b81c304c6 0x19e0d18499015a))) (q (q (w 0x19c2148391009d 0x4c05987df034a 0x90c04b81c304c6 0x4e0d18499015a) (w 0x4c22e87750999 0xca009c0370136 0xce00886d91172 0x13e00981a508d2)) (q (w 0xdc266809b0ee9 0x10ec10688ba80cf 0xa0c122833300f6 0xcdc15182a104ee) (w 0xd541ac832d014a 0x4c01087df0a56 0x13c1a881c3015a 0x1c624c80b300ce)))) (q (q (q (w 0x29421586410821 0x4440b80e9065a 0xbbc29b407b860a 0xfc41f0807b014b) (w 0x6740388305084e 0x3a40e180ad009e 0x19c00884990166 0x654026404f834a)) (q (w 0x70c04d82c10e0e 0x13c299404d806e 0x69419d81a5009a 0x38a01bc037099a) (w 0xdb436c861f0d86 0x6940098037070e 0x126401081c50346 0x860aa80728027))) (q (q (w 0xa1a01bc34108c9 0x914358404d84fe 0x13e20d844d084a 0xcb2033c1fd08bd) (w 0x34c3504071889e 0x19c0098145040e 0x192426840678026 0x135c26784a509aa)) (q (w 0x14f2039c3950002 0xe54039832d03e6 0x9741b684d30706 0x73c0e081e30f02) (w 0x1ce0d28259092e 0x1cc383819500bd 0x16e202fc4970002 0x16e2039c05f03c6))))) (q (q (q (q (w 0xc0c19e407b80be 0x13ac317837f008a 0xb404684b90c46 0x1fa408e80df066a) (w 0x3dc2bc834901f2 0x10dc3c1843b07ee 0x12cc0a881570b7a 0x80c2dd848f03c2)) (q (w 0x1ec02f8497042e 0x2ce196807b80e6 0x1ee059844b00f5 0x14fc196886f0aa1) (w 0x80c0a8815700f6 0x1334039805f042e 0xd3c025405f892e 0xc3c225835480e7))) (q (q (w 0x18243e381e100e6 0x89421b843b066e 0xac43cb865280f7 0x55c0bb83b500b6) (w 0x15f437940b38316 0x112c0598061069e 0x5dc1da83af0b02 0xdf2059c18b02ae)) (q (w 0x15f4223857f0a4a 0x242c083690896 0x4b40bb80b300a6 0x21041d7815703c2) (w 0x1f1c0c587ad076a 0x1f2429a805f00f6 0x78c40e40538a56 0x12840d087ca80f7)))) (q (q (q (w 0x5f40ae81950f3a 0x1c403d82250dce 0x1334295832d087e 0xf140f1805f00a6) (w 0x1d6a029c053099a 0xf94213405f80b6 0x794197842880e3 0x2ce0f1823c80f7)) (q (w 0x72a061c45d00a5 0x78c3e0806780ce 0x82c0a9842e8197 0x3d60a9862481db) (w 0x1c0207bc42f0011 0x19c0e340f581ea 0x3e6069863280cf 0x3da07ec7390185))) (q (q (w 0x72410f803b8076 0x9c207bc3090dca 0x44e106821b087a 0x3dc0e7830901ae) (w 0x123c400869c828b 0xc07b815703de 0x5140ff80ad000a 0x53c0ab879c829f)) (q (w 0x122c0a2830903fe 0x53c0a9803a829f 0x37201dc309028a 0xc2c23740dd8886) (w 0x18e03181ee828b 0x55c06e879d0a26 0x7fc09e8127099a 0x3d407b86230f4a)))))) (q (q (q (q (q (w 0x1e940a083090076 0x50426680fd0612 0xc2407a80d30f4a 0x123c412403b8afa) (w 0x14c16040dd8436 0x3f61f983e881ef 0x1a4209ec7270855 0x3dc18d414f80e6)) (q (w 0x63600284ea830b 0xbe20d0c44f06b1 0x5640fc41a3880e 0x6c6228828a835b) (w 0xf3a0dac2f50909 0x164439e41c188a6 0x15920e1c1430756 0x45c42b41d38892))) (q (q (w 0x6d620381b4822f 0xbca06ec0dd0af9 0x51429541d58436 0x73c220835f0a6a) (w 0xfcc1f880dd0e0e 0x37618482f503aa 0x3740eac1570d39 0x1b6a06ec82502a2)) (q (w 0x3742be41dd828a 0x11d40ab820881bb 0xfcc10f84390f3a 0x14d42be82f50612) (w 0x10e4144879c83c3 0xfcc1c8821f048e 0x7842ce853483e7 0x87c21c41e18612)))) (q (q (q (w 0xbc005807c83f3 0x195c22d84630426 0x192005c22d0d3e 0x75c00540658442) (w 0x7c418483dd087a 0x140c01d84e10afa 0x12ea005c1e101ba 0x13842be800b00ca)) (q (w 0xb6410c400b8076 0xdbc1b483ef0afa 0x11ac0dc81670256 0xf74220846108b2) (w 0x196184800b0a3e 0x5fc266877f0af9 0x40c05180a700ca 0x834109817d0202))) (q (q (w 0x3ac21e822d0462 0x19601d863f09c2 0x138203ec17d109d 0x196032803b03ae) (w 0x15f425d82210271 0x15f4110820300ca 0x147c03980650976 0x752032c3090016)) (q (w 0x2c28f834f0096 0x140c2be88250612 0x44c2be406580ca 0xd1c3b440a3839e) (w 0x1bc418e80a310b2 0xda40f985c31042 0x15f429a85bf07e6 0x2c28f82d700ca))))) (q (q (q (q (w 0x87c2be85610612 0x1b8c24d400b8afa 0x464061851f0962 0x196029834b0236) (w 0x28e149824b0a3d 0xee01d81a50af9 0x13340c586010475 0x194061828f09e2)) (q (w 0x29e0328889008a 0x13ca032c0650981 0x29c09840dd9032 0x196029807500ca) (w 0x1940f1875100cd 0x5f43ce8883087e 0x1f1c11b84cd02ba 0x1940f1843f044a))) (q (q (w 0x7dc11b40a7814e 0x32c0f182250f96 0x46c10740cb80ca 0x13341e6817d051e) (w 0x19409380b30186 0x1940f187c70196 0x14e02980650fc6 0x14f424e80a506e9)) (q (w 0xa433740658a6e 0x87c20680298b6e 0x2960b0889b02b2 0xa2059c6ef00c1) (w 0x2e2014c15902c2 0x12040328359060a 0x226c1608061059a 0xf5c15183d50712)))) (q (q (q (w 0x24a05cc16102b2 0xaf40328359060a 0x226c16080b9051e 0x5d409681270e7a) (w 0xa8c1ea838902a6 0x5840ac80a507ae 0x72410f81af000e 0x24a014c0530052)) (q (w 0xa6c1e14065851e 0x54c39e889b0052 0x5840ac80a507ae 0x2e604583a48053) (w 0x11405c822b0051 0x54c0b083d70e7a 0x14aa014c0a502b2 0x11b428940a586b2))) (q (q (w 0x34408f40b98a5e 0x90c33b82cf00de 0xf5420e83d7048a 0xf5c3ed80030116) (w 0xdac288406f874a 0xa40f2815f00de 0x54c0b0815900a6 0x108402980651136)) (w 0x5840ac802907aa 0xcb 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(5,15704932475),(7,4722861914566005481486),(8,1982587),(9,9187320822455002652810),(13,1035927981665935530),(14,136905372737757),(16,7674638262215566803080),(17,109413756493959),(18,1121528814138876049),(20,1121528811051483319),(24,16174940349),(25,1089994819647266999),(26,8929260077246053302382),(27,15101173947),(29,133606367748219),(30,1237135),(31,1062978719843991756),(32,554660008826812765283393061000),(33,112710479200404),(37,133605495595214),(38,129206643695786),(39,5050896939075425671998476060573848),(41,1581239),(42,990879889489084561),(43,8670811983992216232071),(47,7637758287066455728262),(49,1117006519927775406),(50,9187564045424464994487),(51,1121499123901980838),(52,133606434889911),(53,6789226044931160104986),(54,65288783350142316842197135),(56,9187573048225874510003),(57,16309264599),(58,15101075613),(60,936852637080494216),(61,1121523865665069209),(62,96218407903247),(63,28110587807869520008265734),(64,65289816507427531120648328),(65,8117414157133615882380),(69,14027415695),(71,1099011914909302966),(73,9187564034978701901902),(81,8486466104705159913486),(82,123153892966480),(83,12953510017),(88,118209782145162),(89,72845602992634242041725062),(92,8634004073582088904751),(96,136355683942519),(99,1679517),(100,824256050333147271),(104,136905507037341),(106,131951059804248),(107,1094478076094898346),(109,38690090871215908446724152),(110,12483526683),(111,10470252679),(112,102816082608267),(114,12483526811),(115,1117005969500332110),(116,133056343752823),(118,102816619356307),(120,129758144512189),(121,9150666047623997079662),(122,133603213631642),(123,15033884801),(124,10402586649),(126,136905506963666),(131,117659958198286),(133,12953542831),(135,98416760938639),(139,9187582054325885804689),(146,75264635291042613279785112),(152,12483526670),(155,8634112124787297796143),(157,1121528814138876080),(158,136905372663886),(162,4464643554371925893176),(164,614090803521065507914061922360),(167,134156727894237),(178,1080969473349263407),(180,7933050312382290796692),(181,132506923434155),(182,1085497266461343889),(183,105561304514670),(184,8302025739450220486801),(185,1117020814719967377),(188,72846451533820896844718136),(194,1008911881928704047),(195,576496490122649617),(198,8486344547653704138899),(200,9150454357005060808861),(201,16644833409),(205,8892393607397393309751),(208,62128917250128),(209,517962341498273814),(214,136901748506801),(216,1040432126820360252),(218,819718360006320198),(224,36876591438807675395645496),(225,132506923163787),(230,8117409653533988520076),(233,67078330392679),(237,8634112150076467921014),(238,614073269964295154261796782106),(252,16376365243),(253,1121528813870317752),(261,842273747041968275),(266,274751466596794396),(273,96768432914478),(275,1117015865776611502),(279,1008911875821928512),(281,13825130574),(287,1062978718568767627),(294,1121523315976560841),(299,8265006138415385411640),(300,16242319553),(304,127008761258150),(310,136905372786896),(314,113263389532307),(316,12214525978),(318,453131393819546643773136429070),(326,12885393464),(328,579418810166048820720061988999),(335,8523413689380864647334),(338,14362787863),(339,1171478),(341,4169428079254035374094),(342,131945757868079),(345,549504033309073455),(346,16644751479),(347,9150620988538381877358),(348,1085496716839944380),(352,1572993),(353,123709286916241),(354,8670811988390866698375),(356,1040432681274704047),(361,12483526678),(362,113811735830663),(366,932347938948300935),(367,7637740269920173834383),(368,1094503914618151069),(370,6899911046515867697290),(376,16644489335),(387,1040455772025577647),(388,16242262139),(391,1117015867252736089),(392,15436791927),(393,837770698042949747),(395,544988885588344857),(396,8486186877131357364311),(399,67705159137225995358502959),(400,119311441690777),(402,136904298930380),(403,123709622419609),(405,132506252378321),(412,13824811030),(413,133056679428283),(434,1117025214578606256),(441,70424282919606135317782607),(443,3837386685927263756335),(444,121509860958346),(445,1116998272919207993),(449,1117024664487215270),(459,4243043903368260198426),(461,1040455773166362759),(467,1058470171138973835),(472,129206375235754),(475,1121528812595183792),(477,131957100494959),(481,128658297176175),(492,132503769145519),(511,4243043903368260165654),(518,8929260061856649109678),(521,15906332850),(530,75264635291046463315312792),(534,1080990368768385136),(550,8265118743802991411374),(555,544983387358937113),(557,47832514355238),(558,1843278),(561,47832514355250),(564,15101305032),(568,914334090999971996),(569,117660227911836),(570,121510397894811),(571,436896997308817433),(572,1121529911569744025),(573,463901001410535466),(574,1085484071852146845),(575,66524816007216),(576,136905372631185),(579,9150449853946866901047),(580,9150454358654328242328),(581,12550815898),(583,106115489947808),(584,136355616964784),(585,927843787483856922),(591,131956832059503),(596,1053968769125048378),(599,117659959230487),(603,15705358447),(604,133605830647955),(611,819750799357165583),(617,131957100232815),(622,8375573975480476172391),(623,4058747597217511890961),(627,544997681681260569),(632,113259361722383),(637,8966135550998922846354),(644,1117025214511497391),(653,102816082608270),(657,8855270416978824659009),(658,1094498968694874259),(659,9150449852304847995030),(660,1085496717980844236),(668,9150404799263593209916),(677,15705161839),(680,136355549806721),(681,132506923540685),(683,14832836817),(684,131956831797359),(685,85767209050129),(686,576496490189807633),(689,8855473062466563088465),(691,132506923376816),(692,453139857111976738960368787554),(693,116562259992721),(694,1099005314953765030),(698,828762948495417479),(700,123160135016604),(702,15704998011),(704,131957100691567),(705,136354878636151),(706,136351656632407),(707,136353804632183),(708,136354878374007),(713,1062978716488294539),(714,1999019),(715,132506923630800),(716,1044962122311065775),(719,132506923581642),(720,9664061462),(724,14765531296),(725,1040432131049119914),(728,1040432131183337622),(729,9150593972441799458873),(731,136905506881720),(733,106115422896282),(734,103366643826827),(735,136905506963634),(736,1094504467595583658),(737,136905507012824),(740,16174817440),(742,1040432130981970062),(748,1035913683047768091),(750,15772238013),(751,517946946456313882),(754,752166012715458582),(756,132506923581627),(757,132505379938511),(759,129207784038539),(760,9150620988537844391975),(762,132506923581610),(763,4353895502947090317359),(764,576496490391207965),(766,134156593750236),(767,531455546046693401),(768,12685009038),(769,15839232117),(770,1085497268072218825),(773,134155184119995),(778,121510599155912),(780,35667370430758769427669039),(782,8486326530506415587462),(784,5301813265),(785,1094477526070509718),(787,106115422830746),(789,576496490391142429),(792,1269782),(793,5838684185),(794,1094498968359362743),(795,1085497268072161446),(796,1099011915513651410),(797,1999068),(798,133605831123122),(806,576527830633791591),(808,15772434602),(810,5301780497),(811,5838921754),(815,1058456975657287850),(817,435798722628920782728800772188),(820,1040455772629557383),(821,9150666051479267770566),(823,136905507045596),(824,8855473078960982540406),(829,132506990280809),(830,15839494315),(831,1121528814205984976),(832,66524816048153),(834,101167352135815),(836,134702188167317),(838,16712098012),(839,106114617417881),(841,1040432681274515591),(842,8892393607397393309752),(846,129757137608891),(847,5838921742),(849,792729753094414482),(856,136903963279560),(860,62128917250127),(861,1062978719844114637),(862,15772385437),(864,15772434619),(865,14832697501),(868,15839494321),(870,1085494518957662409),(871,8375371313497647243314),(872,132506990485680),(873,1094504467595583690),(874,133605831139541),(875,132506923507913),(882,1094477526137757831),(884,9187564043226314096814),(887,132505379938449),(890,136903761952921),(891,15772385482),(893,1089974476467519658),(895,1085497268139327633),(898,16376537276),(899,106115422945456),(900,134156258058449),(901,1121528264047395029),(904,132506923434129),(908,1044962121035997319),(909,9150666051479267909830),(911,16175038621),(915,16712081601),(917,1695830),(919,131957033476281),(922,1116992773347090489),(923,576514084456497177),(926,132502896590990),(929,11745411214),(930,1085463728604979342),(932,62126769504303),(933,1802417),(937,8596714223584733315110),(938,69823804902845401987997718),(939,1117025214578606255),(942,8966135548799832473746),(943,1040432681274695830),(944,752166012648308758),(945,8523413684433464967302),(953,129207784546474),(954,5301985302),(955,43434400669721),(957,14362787959),(959,103366643810479),(961,136355684122812),(962,1116998273120755879),(963,576514084792033297),(964,1094503917571063974),(965,1094503917638443174),(966,133053457809578),(968,136355616964783),(969,15772434607),(970,102816082509966),(973,968374537145409671),(974,136905507045564),(976,129756399468732),(979,132506923581615),(981,1121530463741853880),(982,15906234534),(984,1121528814205984944),(986,134156593750204),(988,576527830432489519),(990,133606435250378),(994,134704335896755),(1000,70126220825183748526301198),(1004,9150454358654328373400),(1005,114912791191690),(1011,1121530463808970936),(1012,85772310077578),(1013,8265136729060617158800),(1016,136355684163772),(1019,9150666051479267631279),(1030,1040432681274720431),(1031,576527279267217495),(1034,1761358),(1035,128658296397871),(1036,10469466139),(1037,10469466126),(1038,16174817464),(1040,136905507012792),(1046,517946396499173398),(1051,3154296849),(1053,1099011913835569335),(1055,117659959230490),(1056,130307631538351),(1059,101712409403439),(1060,133606435250351),(1061,113811198886023),(1062,1094498968627724434),(1064,9150548930944343949422),(1068,136905506914492),(1069,136905507037372),(1070,576527830432407599),(1071,133605428469948),(1072,132506923434160),(1074,129758144315567),(1075,129206173704362),(1076,15772238001),(1078,1085494517682331823),(1079,132506990379184),(1084,1121523314298642585),(1086,136905507086524),(1088,136905372786864),(1092,12953321617),(1095,9150233644882815541295),(1098,15906332826),(1099,932341891634348167),(1101,136905372786877),(1103,16107036779),(1108,126457662529583),(1110,136345952133207),(1111,102816082436238),(1112,16107036719),(1116,16175038651),(1118,120958897053874),(1119,16241320023),(1120,1008906378532282394),(1123,15704481907),(1126,74960116079538558556667951),(1128,136351992701082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x17bc2e0815d02ed 0xb641cd8009029a 0x127a037c63906ce 0xd3c039806f0bfa) (w 0x127a037c3cd099a 0xf34266834f0a12 0x30e1e684cd1092 0x63c1eb87db0749)) (q (w 0x32e1d581430386 0x152c06183f300dd 0x1be1a78513069e 0x30e258809d09c1) (w 0x44e26680510261 0x14c428983150d71 0xc0a08fc4b10a6a 0x91c1f382510e36))) (q (q (w 0x47a095c0730c76 0x47e03988b9069e 0x4e61f4841b0605 0x4e417d83e7084d) (w 0x1d8c08581e90273 0x6a40d280b50702 0x2d417f80fc816b 0x5743bf40b5823e)) (q (w 0x1cc07ec21f0876 0x14ac05a834b0002 0x73c09c40b58696 0xd3c0df81b701ce) (w 0x69404e8777033a 0x13841c381270702 0xe1c00f84b1034a 0xe6c00084cd04aa)))) (q (q (q (w 0x22f204ec34b016a 0x1cc04e80b5843e 0x16c411381c8813b 0xe3c07940e780a6) (w 0x5a41bd828c81e7 0x89437781eb0242 0x26421d820d0062 0x91c33580c70772)) (q (w 0xd2c17f838101e6 0xc04073800b05e2 0x3c421d40998696 0xb642df8099075e) (w 0x1b54037807307de 0x13cc278881a8133 0x147418b84ac81e3 0x1f1431d40f38a2a))) (q (q (w 0x47e04c809d00e6 0xee41c181c50255 0x3cc0c24121876a 0xd3c00084cd0226) (w 0x5642d580530696 0x10ec106822902a6 0x1b5403983f30242 0x47c1f48099013a)) (q (w 0x5d407884cc81e7 0xc40a981590dde 0x10c1dc83830876 0xd3c130824707e6) (w 0x21425c86d500e6 0x26404e80f30eba 0x1e12021c11f07d2 0x2cc30040f1844a))))) (q (q (q (q (w 0xecc21d81350062 0x14e2059c6cd048e 0x1804030850300da 0xbf410680f1044a) (w 0x9041dc866b0876 0x2cc2a881350256 0xd2c1a783f30086 0x141f486d500e6)) (q (w 0x1d740448085000e 0x26404e811f01e6 0x10e0a1801a800f 0x4c2036c0450261) (w 0x133409184f101fe 0x63c0ad81590332 0x14c039834b069e 0xd2c0c78001012e))) (q (q (w 0x189c10b848e810b 0x12441da86c8812f 0x1c039808f07e6 0x21433783648133) (w 0x1c36a8073076a 0x14d2042c0990a4a 0x1bc07b852d0c9a 0x1c346857d0696)) (q (w 0xce4266409980e6 0x1c2a882b6813b 0x23c1f9806f0afa 0x21604c80850696) (w 0x40204cc48709b1 0x15440a440b38186 0x30c40c80b28187 0xebc01f40b38696)))) (q (q (q (w 0xeb433e403f869e 0x214039803f0ee6 0x216039868c807f 0x30e25a85f7094d) (w 0xdec06185ff09c1 0x7b426687070b12 0x1d2c05a819d034a 0x57400d40c38002)) (q (w 0x87c0a081a50876 0xfc04280c3016a 0x1e039834b000e 0x1c03983e503f1) (w 0x10a01fc073016a 0x2ec181404386ce 0x91c0f680c504a2 0xf8c1fb8369046e))) (q (q (w 0x21641d783b902ba 0x8942d4843b0872 0x216003807300a6 0x1b6114806d0c01) (w 0x5dc1bf803d0605 0x55c3d683e30642 0x1b421d84390772 0xda401f834b0002)) (q (w 0x1cc3a58073000e 0xf43a58042807b 0x1c039834b0002 0xfc424880b2807b) (w 0xebc21d843502b2 0x1cc34683690d7a 0x15f4178816e8087 0x1a341bd804306ce)))))) (q (q (q (q (q (w 0xfc042803d000e 0x27201ec07300de 0xebc0ae83690592 0x10ec11482d28087) (w 0x72404d834f0086 0x1a340f7863b07ca 0xf9421a404380e6 0x403988410b62)) (q (w 0x1e2036c0af0696 0x18404880bf017a 0x18042c9808b0012 0x10ec0e4879b02b2) (w 0xebc1f283e301ca 0xda431d86f70d7a 0x10c00080af00da 0xd3c01f8085007a))) (q (q (w 0x1e00380730696 0x4201ec0d301e9 0xb7c0bd403f800e 0xebc2ee879c8087) (w 0x1b6008857d00c3 0x6c266812908b5 0x73c0f2815909c2 0xa04003851f08f2)) (q (w 0x1e741b384f7073e 0xfcc0a7857d073a 0x124a037c01100da 0x170c13580dd00f2) (w 0xd7c1ad834308d2 0xe743ce834d06ba 0x441f9814f0afa 0x194385407380da)))) (q (q (q (w 0x8a4112834903d2 0x1961f9842506ce 0x19417480d10691 0xe743ce806f00e6) (w 0x53c03682810afa 0x196008800707e6 0x1b600880d10af9 0x1b41a4828100c1)) (q (w 0x1b6008857d05d2 0x140c11485f90975 0x73c032843d044a 0x216c008806d0b6e) (w 0x170a032c0110afa 0xd341ad851306e6 0x15f41b3852d00ca 0x1c28f84410886))) (q (q (w 0x441f9814f06c6 0x14d4032c0110d1a 0x1be1a6849e80db 0xf0c266801d0a11) (w 0x76037834d1152 0xd0419f8391048d 0x137c266406f8e96 0x6540c584e10936)) (q (w 0x111c0be82c1014e 0x5743ce88bf0022 0x1bc296801d02b2 0x1e74299401d8e96) (w 0x741a5851e80df 0x12c407c8206803b 0x1ec0ac815109e6 0x45c31d401d803a))))) (q (q (q (q (w 0x31c2ad84f280e7 0x1cc24d86b1006e 0xeda01bc34d0a26 0x18ec1fc832b0e96) (w 0xa9443c852c80e7 0x12428f81050556 0xd34289803700f3 0x45c24d80730a62)) (q (w 0xa9201bc34b0c76 0x440828103007a 0x13cc03c82b5088e 0x1241df81890c56) (w 0x1fc400e83b6807b 0xa9406980f5043e 0x4c440d81050206 0x147c1ae833f0686))) (q (q (w 0x12401e85310696 0xd3428982c10696 0x11a41a185030976 0x8c40e78080803b) (w 0x234201ec5030582 0xa9406980cf03ca 0x4c408281030136 0xd0c1ad835f0696)) (q (w 0x11a400e849b0056 0x1dc0be803c8093 0x126c0158049008a 0xcfc1a18469003a) (w 0x761ad835f06ba 0xae103810f0405 0x117201cc03906f1 0x222424d403d8c42)))) (q (q (q (w 0xf61af801d007a 0xf4069809701b9 0x7600e835f0686 0x1e5410f81410055) (w 0x133408080d301ba 0x147c258809f0eea 0x741a5834d0a26 0x73c035401d8686)) (q (w 0x11402882228057 0x5640a98131007b 0xb0c0b8404988ba 0x55c0ae803c80d7) (w 0x1174024843b0262 0x5743ec403d803a 0x126c08880548093 0xd3406985130caa))) (q (q (w 0x5ba02ac03d003a 0x154319407380a6 0x12c41a5851f013e 0x1d603a803c80ab) (w 0xfec04a816301fd 0x9943e880a280ef 0x97c27881650546 0x91c03584cd06c2)) (q (w 0x3ec04186a3064e 0x58c0ab845d0776 0x1c7c06386bd02ba 0x154086834b069a) (w 0xfdc21d8075007a 0x10e403b801d0872 0x154086801d0876 0xdc01e8229007a))))))) (q (q (q (q (q (q (w 0x41a01bc055003a 0x694019403d80a2 0xce00e8037016a 0x15600e80fd006d) (w 0x11741a5803d0999 0x87c21d889501a6 0xcc02a8037003a 0x57c0aa80d6803b)) (q (w 0xde24782068067 0x11ea01ec34510bd 0x1aec2944055827e 0xc94212406b8752) (w 0x1d61f984790b6e 0x61203bc2b90b2d 0x2203cc053069a 0x1e4266407b85aa))) (q (q (w 0x174162407980f6 0x1ee09682dc80bb 0x76a010c1510041 0x9941484081831e) (w 0x19c2041c0030482 0x126a042c0530582 0x20444b84cd0aba 0x441b6866901d2)) (q (w 0xb040e58623039e 0xc002807900a6 0xb04023827c8117 0x13340c0881700a6) (w 0xee01d80108123 0x3a2048c0910935 0x4cc048409589f6 0x1403c808b025a)))) (q (q (q (w 0x18f4074408b8006 0x1ec42f5813706d2 0x80c0a8815707ae 0x122c26687e9043a) (w 0x6400f80130a36 0xc02982c10116 0xec03940138076 0xda404a801f8b02)) (q (w 0x7343f44073800a 0x122c16d847505ce 0x20ec0d280330c46 0x19a4033841d06da) (w 0x48c03981330e32 0x14c009807b0002 0x4e1a68003000a 0x19a41b681ef0dc9))) (q (q (w 0xce1a6800100a6 0x11c41b809b04f9 0xcc40b849b0302 0x1e402982c1099a) (w 0x1ec0098003000a 0xb42023c1470027 0x99402683a507a2 0x81a026c34d052a)) (q (w 0x3541eb81590c62 0x149a039c001061e 0xe74039407b80a6 0x64023804d0542) (w 0x4295807b0136 0x94c38c834d00ba 0x6633480130266 0x64033838d0a45))))) (q (q (q (q (w 0x14c16081330e32 0x174001800500f2 0xb8407140198026 0xcec002800301ea) (w 0x1b92009c0130032 0x14b200cc05300c6 0x14c160801110ba 0x6600c84cd0b06)) (q (w 0x4c00c81730e31 0xacc3888530808f 0xcc3c480110182 0x640998253008e) (w 0xc0028079099a 0x20c1cc40198026 0x1c642c1801e8067 0x4b402b87450066))) (q (q (w 0x6600980590032 0x3340848689084d 0xca4226401f819e 0x9c00f832f0662) (w 0x72400182e50026 0x7e00c81e5015a 0x8413b80c708e1 0x15ac15086c1043e)) (q (w 0x541b580590006 0x9e1fc87aa8043 0x664019c34d0081 0x1640108027057e) (w 0x1b940338023002a 0x7c00c801300a6 0x8615684cc802b 0x9dc01980170541)))) (q (q (q (w 0x12042f48199048a 0x6941b58021057e 0xc002807900a6 0x73c009801f00b2) (w 0x5b200ac019002a 0xd200bc1990826 0x51c01d8369109a 0x122c071821d0406)) (q (w 0xc00280530582 0x4c00a80170ab2 0xe340e782ac802b 0x54099871900ce) (w 0x64001800500f2 0x4c02c88af099a 0x5616a80008027 0x4c03282d50109))) (q (q (w 0x7e1c68718802f 0xf94122844d084d 0xa8c150868504ee 0x19a41c887890342) (w 0xc09982530e32 0x22fc188835305aa 0x14c2011c51f061a 0x212c0274027803e)) (q (w 0xe44397834d0d26 0x4cc00f834f0e32 0x4cc03881c68067 0x1e442380330cd2) (w 0xb542668003000a 0x1ee42984027804e 0x147c45f82d5099a 0xd3c0098065004e)))))) (q (q (q (q (q (w 0x7e02982c1003e 0x140d7802910f9 0xf4a013c6850026 0xa3c04983b50842) (w 0x9e1a7802700a6 0xd64186855d0919 0xa8c02982c1063e 0x1403c8027057e)) (q (w 0xb54266851f0006 0xa61a6834f002a 0x147c186885d0969 0xcc42e85368067) (w 0xc1421383f501d2 0xce03280530582 0x19429b840b10b9 0xa40e7803306b2))) (q (q (w 0xb5400a84cd0bd6 0xa8c1a780130a3e 0x7c02982c1004e 0x5418c4027869a) (w 0xd3400f834f0a3e 0x158c02982c106b2 0x1caa014c01f004e 0x5a014c0290816)) (q (w 0x7c0138029069e 0x5c3a4842c8053 0xd3c0e7801f004e 0x102c01184b48067) (w 0x5400b842d0a3e 0x9c1a6801f069e 0x56014803300b2 0xd3c290840b002d)))) (q (q (q (w 0x13341a680150a6e 0x1e400f802705aa 0x200ac0050006 0x73c0ef84b10aea) (w 0x544248401780da 0x541d483a50da6 0x1a5403c401f8022 0x7c14a8003000a)) (q (w 0x1e403680170752 0x441a680070026 0x1601d80050006 0xe241c587190a59) (w 0x1603680050a62 0x5c29580db0a3d 0x140c002834d000e 0x14c160801100da))) (q (q (w 0xd3c00c40058882 0x3d2002c015000a 0x69431a884d011a 0x35c300818c8027) (w 0xa74004839f0416 0x4c1b3800504e6 0x5e0d2800b000e 0x21c0c6814b0cbd)) (q (w 0x1c0098367034a 0x5c0d2800b01ea 0x16f40b0823e802f 0x69400580170012) (w 0x2a00bc011000a 0x39a00cc1a70286 0x194002861d069a 0x440d38019002e))))) (q (q (q (q (w 0x15a200cc0050012 0xe2c29684410886 0x1b41d283a90a62 0x2c1b3852d06c6) (w 0x1400c8009034e 0x1804301401f802e 0x1c14e851f028a 0x18741a681cf0a56)) (q (w 0x1b400284410392 0x2c1ce8367002e 0x14004801f034e 0x240d3800b0ca2) (w 0x6600880050032 0x139c29881790b41 0x4258809f03be 0x1c28f834d099a))) (q (q (w 0x5da00fc06d0022 0x7c02d814d10ce 0x6401d850304e6 0x5ea00cc01700a6) (w 0x16c0a683a709ba 0x8e1c584410886 0x1a0427981f50c65 0x9e00480ab0962)) (q (w 0x1b400c80050046 0x7c00880070a3e 0x14c00b803b0a06 0x14c01385028047) (w 0x14c2013c06d0a3e 0x14b400f80230f22 0x5c01d850300ca 0x9cc013401f80a6)))) (q (q (q (w 0x1c00c80050da6 0x5c008803b003e 0x147a002c03b075e 0x1024299840f000e) (w 0x660038532802f 0x7e43085670571 0xb22011c0530a05 0xb8c1f64027831e)) (q (w 0x113c271402985da 0x111c0dd803389d2 0xc24269851f117e 0x12bc08585bb033a) (w 0x79c0a3825900a6 0x8dc0e781570f06 0x14c10d878d02a2 0xce32b8032806b))) (q (q (w 0xd40698053107d 0x8dc0ab878303ce 0x86c029878d02a2 0x133425785a0806b) (w 0x8dc0f380350236 0x55c24781510f06 0x42c10d80530f1a 0x5441f987d8806b)) (q (w 0xee10d80530b2a 0x14c11d81ad0911 0x216402440418436 0x11e10d80530d3a) (w 0x138a024c1dd1181 0xfc4024404d88c6 0x5740698587086e 0x8ec01b81cf03ce)))))))) (q (q (q (q (q (q (q (w 0x7410d851f0472 0x131c081403780a6 0x74024851e809f 0x14c0f38587039e) (w 0x6740a2804c8093 0x147c02480d30b76 0x79c2c381cf003a 0x203c460404980a6)) (q (w 0xcdc2a8862701a6 0xfc430587050b2a 0x7410d851f0092 0x13b2024c1e700a6) (w 0x147c0f38049111e 0x4540858053099a 0x195c0274049806e 0x54431380d300a6))) (q (q (w 0xdc08a80490e0e 0x11a01bc10b0a3e 0x7438381950fd6 0xdc01d86270082) (w 0xb43314047806a 0x8d42bc80df021e 0x4743ce8163066e 0x1c9c42c803301de)) (q (w 0x7431380d303da 0xec1018041008e 0x147c10d8035006e 0x189c06988c100a6) (w 0xd400e80370076 0x14aa016c0530a3e 0xf5a019c531089e 0x6442e440358f42)))) (q (q (q (w 0xde3938053103a 0x7416087270325 0x1312019c01d0066 0xcc428403b81b2) (w 0x11e01984468083 0x1dfc03a800103d1 0x7e421b815d0772 0x74003802d043e)) (q (w 0x1262e08532800f 0x14ca026c3eb0a65 0xf741b6404f86ce 0x166019823080af) (w 0x14ca02ec03306a9 0xfdc299406387e6 0x1b6019841680cb 0x1052038c0330831))) (q (q (w 0xcc1ab40738066 0x1ee0d2853280f3 0x14ca041c3f50a65 0xcc1164085834e) (w 0x22e1ee836a810f 0x14ca046c3dd0fe1 0xf743c1409181ae 0x25641085328127)) (q (w 0x157204bc5b70a65 0xcc0c3409d8066 0x29e1ee80c08147 0x3a2056c3dd0df5) (w 0x23c29940af87ba 0x2ce3de8532811f 0x14ca05ac3dd0819 0xcc3c340bb8c72))))) (q (q (q (q (w 0x12e0258532817b 0x14ca05fc0d10a65 0xcc007406980d2 0x3062e18532801f) (w 0x14ca061c0331199 0xcc39b40c58f16 0x33e0a78532819b 0x14ca008c3dd0021)) (q (w 0x18429940d18d1a 0x206019808080c3 0x14ca01ec03d0a65 0x4c299407580ea) (w 0xce01980a48027 0x14ca014c0290a65 0xf0c0234007800e 0x35605e8500814b))) (q (q (w 0x11a06bc2a300f1 0x22b429540d98022 0x37e1e384cc81b7 0x1e2071c89f0a5d) (w 0x66c29a40e5866e 0x17ac0cb80e98a06 0x18c219806510de 0x3c603c853e81df)) (q (w 0xed42cb808107b5 0xb2c37f40818726 0xa3c20d813c81e7 0x1ca07ac3c307aa) (w 0x87c04940f787e2 0x1ec40c786e88127 0x1b0c136808081f3 0xed40378011002e)))) (q (q (q (w 0x292040c71f0452 0x1bc008808b00d6 0x4f41478229076a 0x4d400187da80d7) (w 0x63c02b863710d2 0x1ac3d880f90d86 0x6cc09e828f0102 0x8a41da806f002e)) (q (w 0x17429540038e3e 0xcdc001830500d7 0x232001c01d0e3e 0x512040c0030452) (w 0x14ac281851f03ae 0xd0c00b8047007e 0x8a421b83f10876 0x1e442668817076a))) (q (q (w 0xddc28f40a58006 0x3cc28e804b0712 0x852025c19902da 0x60405181d100aa) (w 0x12c06184a3013a 0x143c2a6854708fa 0x6cc3c884cd014a 0x10ec01e800301d6)) (q (w 0x12e11483b50102 0x11f430282a301e1 0x10ec1a18337007a 0x8ba02ac229076a) (w 0x1b44151817d08fe 0x12c02a847d0c0a 0xd0c19b803d0006 0xed411480810876)))))) (q (q (q (q (q (w 0x141406a84948097 0x1864283405588fe 0x66c283409d88fe 0xf4c1c4809d0796) (w 0xd8c02480550bd6 0x17ac3a983d280ab 0x17c41e580bd0a3a 0x1542a3853f0946)) (q (w 0x13342fa804906c6 0x5f40cc818f02a2 0x5c0d9804b003e 0xd0c19b803d0006) (w 0xed411480810876 0x15e401a4003806e 0x10ec40e81ed0232 0x17240cb8727076a))) (q (q (w 0x7e00181b3044a 0xd60c780df008d 0x11a00dc1410035 0x13ba01bc011002e) (w 0xf64266403d810e 0x13dc360821f102e 0x1e9c00d84a88093 0x1241e584cd031e)) (q (w 0x6e04581b3006e 0x3d41eb87090279 0x13340c787570f4e 0x1261da83c90796) (w 0x176425f83970a0d 0x22c00f80030092 0x3e200dc0370036 0x10dc04683f10d9e)))) (q (q (q (w 0x11a412b4037876a 0x12423485b28093 0x1260d9833700f2 0x12e03981d70a05) (w 0xec024863b07e2 0xf5436882a30712 0x226c0ac80310bbe 0x7c40cf8037041a)) (q (w 0x6c00183b50366 0x4600f8011002e 0x1dc21d82c70af1 0xe3433f889b00ae) (w 0xf201bc3b501f2 0x23410680110132 0x6c00180370126 0x460d983b5003e))) (q (q (w 0xf5a00dc1d700e5 0xed4068833701ae 0x5c0258534806f 0xed41ea8389003e) (w 0xed4018806e8077 0x18413a81aa8063 0xd2414783690052 0x155c142813d011e)) (q (w 0x1ec406880630062 0xc1da81b30076 0x1332014c1f10022 0x63c0cc80ef0172) (w 0xd240088553003e 0x56421d843705da 0xa600183b50052 0x13fc0ac867b0035))))) (q (q (q (q (w 0x5c1da88b90876 0x6c01a867a8063 0x6e27f84f90afa 0xbb41a4828501d1) (w 0xed400d821f086e 0xc400f8003002e 0x56424840178052 0x19417187b50176)) (q (w 0xc400b85530692 0x140c01480110006 0xdc27a4017803e 0x5c037821f02b2) (w 0x5e00883b50052 0x87c1eb82a30091 0x10d4001857902b2 0x5c1f88705076a))) (q (q (w 0xdc2954003803e 0xfc438281590006 0xe00e8011002e 0x14b2008c3910181) (w 0xda40474017877a 0x7e1c480f68037 0x2192014c083048d 0x5ac2fa40318756)) (q (w 0x1f40824035809e 0x641a8403780b2 0xea43d880928033 0xf603f82f68077) (w 0x132024c01d0001 0x2c02780c5003e 0x6ec0de819d024e 0x18541d8400b8806)))) (q (q (q (w 0x165403a836904d2 0x3440678095012e 0xa7439e401f80c6 0xc60a180cb0062) (w 0x1e52015c02b010d 0x1a7c32b804501a6 0x1b41ef81ba8097 0x2bc023404d83ae)) (q (w 0x1861e584cc80ab 0x19628983bf0a61 0x1b626683cd0465 0x1b42a580cb00c9) (w 0x11a032c2f5069e 0x15b201fc065007e 0xe4364406d825e 0xe62e685ab074a))) (q (q (w 0x72c18980e10161 0x1be1a5834f0032 0x3e0288183001d 0x3c26681430071) (w 0x10740374039875e 0x146097859900da 0x15c028800f0999 0xff429a80650072)) (q (w 0x1384202852d0046 0xd3c00c803f0812 0x10ea007c8150696 0xa8c44d83b501ca) (w 0x14d4007853104da 0xfc202852d07fa 0x3e1a5834f0032 0xe609780670625))))))) (q (q (q (q (q (q (w 0x3e1a5800f0a55 0x55c048403f805a 0x1e10f8437000e 0xc34028c00f0a3d) (w 0x3c1a840658962 0x1e031800680cf 0x362032c0650a55 0x192036c00f014e)) (q (w 0xc1c06f4065803a 0xbe402b852f0492 0x33415186950752 0x8c0ef81c10a62) (w 0xa8c34a406f8886 0x12dc039c0cd0752 0x140c0ef81c10a62 0x194029844300de))) (q (q (w 0x3c0538535013e 0xe92037c06d00a2 0xea434a829502a2 0x4bc01b403b8076) (w 0x22c14a859e80eb 0xee1d4803b0d2a 0x6d2037c06f0a55 0x12dc3aa80798492)) (q (w 0x20b4279803b00ae 0x3c28f84e10a62 0x19439a84430382 0xee00784af014e) (w 0x13ca03ec1d909c1 0x140a03fc4e1105a 0xec03e807f005a 0x1bc0368351095e)))) (q (q (q (w 0xb62958535001e 0x11c02884010a69 0xb401dc019000a 0x14c0f78026808f) (w 0xa8c01a852f01be 0x3c28f8531019a 0x77c03284450382 0x77c03940278886)) (q (w 0x147c0138531096e 0x19422281c1001e 0x14d4011844303be 0x9e295802d008e) (w 0x2a01ac00f0082 0x14c2005c1d90142 0x14b403880030716 0x2e0ec80650016))) (q (q (w 0x1382020c04f0ea9 0xb429a80350016 0x3c013851f0b0a 0x14b41b884568017) (w 0x138423b82490082 0x3c28f84af00fa 0x2c013802d0a6a 0x138400180e2805b)) (q (w 0x14ac016800b004e 0xbda001c4b1003a 0x101c028400b809a 0xbc13d803c804f) (w 0x41402e825b001a 0xcc29581a30202 0x9e01380d8801b 0x11438281770041))))) (q (q (q (q (w 0x164082820d02fa 0x10940e78595010e 0xc007806301a2 0x1f9c04185ea8043) (w 0x32405b402d84da 0x1d7c164880d0112 0xcdc035402f801e 0xc019c06501a2)) (q (w 0x49201ac027003a 0xc0078063043e 0x14bc36b8076807b 0x22c41c6889b03f6) (w 0xc01784cd01be 0x1163c984b68083 0xd4020808b016a 0x8c0e780748083))) (q (q (w 0x14bc012849a808f 0x133406f88371162 0x147c04f8003008e 0x1140304025801e) (w 0x104012808b0a5a 0x840114025806a 0x74007851f013e 0xffc2794021804a)) (q (w 0x8e04f850309c2 0xa2012c5e5006d 0x2cc047824d04de 0x7a401680e3009e) (w 0x7c00783510006 0x147c010802303d2 0x740018035001e 0x8e07680b68043)))) (q (q (q (w 0x4ea014c047005d 0xa541c0805710d2 0x14c4136838d0532 0x27c01484cd0782) (w 0xc007835100a2 0xbe04580448053 0x13342ac85e9102d 0xd4014808b005e)) (q (w 0x1802014c01d0042 0x12bc0a080ad054e 0x544056402f801e 0xc458889b1102) (w 0x22c2f44037806a 0x133401b8559102e 0xa40108035005e 0x5401185b08053))) (q (q (w 0x8e001800f00f6 0x8c017c1e90079 0x3c1a880290042 0x4c027852e8047) (w 0x14c201bc0df001e 0xf0401b81e9005a 0x8401a8023099a 0x3c1a880030052)) (q (w 0x4c03483688047 0xa4010802f001e 0x32009c01d0046 0x12bc28f8065080e) (w 0xc0198053001e 0xe258801d0026 0x2a4281800b0a69 0x15c0c7829e8017)))))) (q (q (q (q (q (w 0x2192006c12f0062 0x4bc3a1829d1082 0x4c02b87f68027 0x360018001001a) (w 0x147a009c0db0a3d 0x111400984e10016 0x9c033800d001e 0xc0f280388017)) (q (w 0x5ec14e8868801b 0x1382009c14302ea 0x3428f84f30096 0xc000800b001e) (w 0x8e00684e08043 0x2a40cf87610025 0x3c28f84450046 0x9c033800b0042))) (q (q (w 0x1e2009c0030002 0xe3409e8381060a 0xa3c009805701c6 0x19c005800d0a3e) (w 0x3c0018001004e 0xc3c980008017 0x152006c00b0116 0x34463800f0016)) (q (w 0x74005800d096e 0x11ca006c03f0017 0x2c009c053001e 0x2c001800d0d1e) (w 0x10a005c0030092 0x2034164808502a2 0x4bc15a800d83ca 0x4005800f0ef6)))) (q (q (q (w 0x26c16940218006 0xc2c0e081cf0ebe 0x3c28f84c3098a 0x8e00180010a06) (w 0x8c013c2110055 0x14ec10881b08047 0x840114029897a 0x64279886d0052)) (q (w 0x4005850301ba 0x4097800d0006 0x11cc00580190006 0x74c262400d801e) (w 0x37401384bf0986 0xc00084f30f22 0x2c007801e8043 0x11cc010800303ca))) (q (q (w 0x360078503001a 0x374006800504f1 0x2c00c800f0a3e 0x21405580e6800b) (w 0xb543a1805b0012 0xc000812f0016 0x1d7c02f87428013 0x240f28015101a)) (q (w 0x260018001025e 0x14c2006c00b0075 0x43c8800d002e 0x2c00c80090006) (w 0xc0f2801e801b 0x64004800d001e 0x75c01240098016 0x140c27082a50a6a))))) (q (q (w 0x147c00180010b0a 0x42006c009001e 0x34406386c30dea 0x14006800b0006) (w 0x18c05f801a801f 0x24006800f0016 0x1a3c0098005800a 0x600280030002)) (w 0x4006800b000d 0xe8001007e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h31 h45 h79 h84 h86 h95 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1490,(R u63 Z3024 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z434 65),(R u98 Z1936 98),Z3745,(R u65 Z434 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u111 Z2209 111),Z4067,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1190,(R (R Z2641 u119 119) u123 123),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z129 65),(R u126 Z1536 126),Z3117,(R u65 Z129 65)⟩,⟨Z522,(R Z2007 u119 119),Z3914,Z522⟩,⟨(R Z827 u79 79),Z2258,Z4115,(R Z827 u79 79)⟩,⟨(R Z1260 u17 17),(R (R Z2747 u119 119) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u86 Z287 86),(R u98 Z1735 98),(R u63 Z3237 63),(R u86 Z287 86)⟩,⟨Z606,Z2051,Z3956,Z606⟩,⟨(R u86 Z1051 86),(R u126 Z2369 126),Z4153,(R u86 Z1051 86)⟩,⟨Z1369,(R u63 Z2815 63),Z1369,Z1369⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1828 98),Z3488,(R Z348 u79 79)⟩,⟨Z652,(R u98 Z2145 98),(R (R Z4040 u45 45) u109 109),Z652⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2487 u128 128),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1426,(R Z2934 u185 185),Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1498 u125 125),(R u63 Z3031 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),(R u98 Z1948 98),Z3866,(R u65 Z446 65)⟩,⟨Z814,Z2228,Z4074,Z814⟩,⟨Z1202,Z2647,Z1202,Z1202⟩⟩,⟨⟨Z174,(R u126 (R u86 Z1546 86) 126),(R (R Z3122 u123 123) u128 128),Z174⟩,⟨(R u15 Z531 15),Z2020,Z3924,(R u15 Z531 15)⟩,⟨Z935,Z2265,Z4122,Z935⟩,⟨Z1280,(R u126 Z2781 126),Z1280,Z1280⟩⟩,⟨⟨(R u15 Z309 15),Z1746,(R u63 Z3269 63),(R u15 Z309 15)⟩,⟨Z613,Z2055,Z4019,Z613⟩,⟨Z1063,(R Z2377 u109 109),Z4158,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z2823 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1839 98),Z3496,Z353⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2154 98),Z4046,(R (R Z670 u79 79) u109 109)⟩,⟨Z1139,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1139,Z1139⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z2959 u123 123) u125 125),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1503,Z3071,(R u65 Z115 65)⟩,⟨Z455,(R (R Z1982 u47 47) u167 167),Z3901,Z455⟩,⟨Z818,Z2235,Z4103,Z818⟩,⟨Z1217,Z2681,Z1217,Z1217⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1631 u16 16) u31 31) u160 160),(R u126 Z3220 126),(R u1 Z211 1)⟩,⟨Z554,Z2031,(R (R Z3930 u45 45) u109 109),Z554⟩,⟨Z962,Z2269,(R (R Z4129 u45 45) u109 109),Z962⟩,⟨(R u18 Z1299 18),(R u86 Z2789 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u15 Z320 15),Z1780,(R u63 Z3273 63),(R u15 Z320 15)⟩,⟨Z617,Z2063,Z4028,Z617⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4163,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1395,Z2897,Z1395,Z1395⟩⟩,⟨⟨Z401,Z1882,Z3602,Z401⟩,⟨Z702,(R u98 Z2163 98),Z4053,Z702⟩,⟨(R (R Z1154 u31 31) u151 151),Z2613,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1447,Z2965,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1529,(R Z3096 u188 188),(R u65 Z125 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u111 Z1989 111),Z3907,(R (R Z510 u66 66) u90 90)⟩,⟨Z822,Z2253,Z4109,Z822⟩,⟨(R u86 Z1224 86),(R (R Z2699 u84 84) u114 114),(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1655 u95 95) u128 128),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u65 Z233 65)⟩,⟨(R Z564 u79 79),Z2043,Z3938,(R Z564 u79 79)⟩,⟨(R (R Z967 u81 81) u84 84),Z2342,Z4136,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1363 u31 31) u155 155),(R u126 (R u86 Z2799 86) 126),(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨Z333,(R Z1796 u97 97),Z3324,Z333⟩,⟨(R u15 Z621 15),Z2106,Z4034,(R u15 Z621 15)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R (R Z2460 u16 16) u47 47) u176 176),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1404,(R (R Z2910 u119 119) u128 128),Z1404,Z1404⟩⟩,⟨⟨Z405,Z1905,Z3635,Z405⟩,⟨Z718,(R (R Z2195 u47 47) u171 171),Z4060,Z718⟩,⟨(R (R Z1180 u95 95) u119 119),Z2623,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u157 157),(R u126 Z3003 126),(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1495 u95 95) u125 125),(R u63 Z3025 63),(R u65 Z24 65)⟩,⟨(R u65 Z437 65),(R u98 Z1937 98),Z3756,(R u65 Z437 65)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R Z2220 u123 123),(R (R Z4069 u45 45) u109 109),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1191,(R (R Z2642 u119 119) u123 123),Z1191,Z1191⟩⟩,⟨⟨(R u65 Z130 65),(R u86 Z1540 86),(R (R Z3118 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R u15 Z524 15),Z2011,Z3916,(R u15 Z524 15)⟩,⟨(R Z828 u79 79),Z2259,Z4118,(R Z828 u79 79)⟩,⟨Z1273,(R (R Z2748 u119 119) u125 125),Z1273,Z1273⟩⟩,⟨⟨(R u86 Z293 86),(R u98 Z1736 98),(R u63 Z3238 63),(R u86 Z293 86)⟩,⟨Z608,Z2052,Z3957,Z608⟩,⟨(R u86 Z1053 86),(R u126 Z2371 126),Z4154,(R u86 Z1053 86)⟩,⟨Z1370,(R u63 Z2817 63),Z1370,Z1370⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1836 98),Z3489,(R Z350 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z2148 98),Z4041,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2488,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1427,Z2946,Z1427,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1499 u95 95) u125 125),(R u63 Z3035 63),(R u1 Z100 1)⟩,⟨(R u65 Z449 65),(R u98 Z1949 98),Z3868,(R u65 Z449 65)⟩,⟨Z815,Z2229,Z4075,Z815⟩,⟨(R u86 Z1210 86),Z2652,(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨Z185,Z1606,(R u63 Z3135 63),Z185⟩,⟨Z541,Z2021,Z3925,Z541⟩,⟨(R Z940 u17 17),Z2266,(R (R Z4124 u45 45) u109 109),(R Z940 u17 17)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u86 Z2783 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z310,Z1763,(R u63 Z3270 63),Z310⟩,⟨Z614,Z2056,Z4022,Z614⟩,⟨Z1064,(R u127 (R u111 Z2414 111) 127),Z4159,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z2824 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u98 Z1841 98),Z3500,(R (R Z377 u16 16) u136 136)⟩,⟨Z671,(R u98 Z2157 98),Z4047,Z671⟩,⟨(R (R Z1150 u31 31) u151 151),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z2960 u123 123) u125 125),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1512,(R Z3092 u188 188),(R u65 Z116 65)⟩,⟨Z486,(R (R Z1983 u47 47) u167 167),Z3902,Z486⟩,⟨Z819,Z2240,(R (R Z4104 u45 45) u109 109),Z819⟩,⟨Z1218,Z2690,Z1218,Z1218⟩⟩,⟨⟨(R u65 Z225 65),Z1643,(R u126 Z3222 126),(R u65 Z225 65)⟩,⟨Z558,Z2034,Z3931,Z558⟩,⟨Z963,Z2271,(R (R Z4130 u45 45) u109 109),Z963⟩,⟨Z1341,(R u126 Z2793 126),Z1341,Z1341⟩⟩,⟨⟨Z329,Z1791,(R u63 Z3274 63),Z329⟩,⟨Z618,Z2067,Z4029,Z618⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2435,Z4165,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1399,(R (R Z2906 u119 119) u128 128),Z1399,Z1399⟩⟩,⟨⟨Z402,Z1894,Z3613,Z402⟩,⟨Z704,Z2166,(R (R Z4055 u45 45) u109 109),Z704⟩,⟨(R (R Z1155 u31 31) u151 151),(R Z2615 u179 179),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1455,(R u126 Z2992 126),Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 Z1530 126),Z3111,(R u65 Z126 65)⟩,⟨Z512,(R u111 Z1993 111),(R (R Z3908 u45 45) u109 109),Z512⟩,⟨Z823,Z2254,Z4110,Z823⟩,⟨Z1228,Z2720,Z1228,Z1228⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1656 u95 95) u128 128),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u65 Z237 65)⟩,⟨Z597,Z2044,(R (R Z3951 u45 45) u109 109),Z597⟩,⟨(R u18 Z972 18),Z2344,Z4137,(R u18 Z972 18)⟩,⟨(R (R Z1364 u31 31) u155 155),(R u63 Z2808 63),(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨Z342,(R u34 Z1800 34),Z3325,Z342⟩,⟨(R u15 Z630 15),(R (R Z2112 u97 97) u109 109),Z4035,(R u15 Z630 15)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u111 Z2462 111),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1407,(R Z2911 u128 128),Z1407,Z1407⟩⟩,⟨⟨(R u1 Z417 1),(R u34 Z1916 34),Z3639,(R u1 Z417 1)⟩,⟨Z721,(R u111 Z2197 111),Z4061,Z721⟩,⟨(R (R Z1181 u95 95) u119 119),Z2624,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u157 157),(R (R Z3015 u90 90) u114 114),(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1496 u95 95) u125 125),(R u63 Z3029 63),(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u98 Z1942 98),Z3823,(R u65 Z440 65)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2223,Z4070,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1192,(R (R Z2645 u119 119) u123 123),Z1192,Z1192⟩⟩,⟨⟨Z139,(R u126 (R u86 Z1541 86) 126),(R (R Z3119 u123 123) u128 128),Z139⟩,⟨(R u15 Z525 15),Z2016,Z3922,(R u15 Z525 15)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2261,Z4120,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1274,(R (R Z2750 u119 119) u125 125),Z1274,Z1274⟩⟩,⟨⟨Z300,(R u98 Z1739 98),(R u63 Z3241 63),Z300⟩,⟨Z610,Z2053,Z3959,Z610⟩,⟨(R u86 Z1057 86),(R u126 Z2374 126),Z4155,(R u86 Z1057 86)⟩,⟨Z1381,(R u63 Z2820 63),Z1381,Z1381⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1837 98),Z3493,(R Z351 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z2151 98),Z4044,(R (R Z667 u79 79) u109 109)⟩,⟨Z1129,Z2499,Z1129,Z1129⟩,⟨Z1430,Z2947,Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1500,(R u63 Z3036 63),(R u1 Z101 1)⟩,⟨(R u65 Z450 65),Z1955,Z3895,(R u65 Z450 65)⟩,⟨Z816,Z2230,Z4076,Z816⟩,⟨(R u86 Z1211 86),Z2678,(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z1629 u16 16) u31 31) u160 160),(R u63 Z3137 63),(R (R Z191 u66 66) u84 84)⟩,⟨Z546,Z2025,Z3928,Z546⟩,⟨Z960,Z2267,(R (R Z4127 u45 45) u109 109),Z960⟩,⟨(R (R Z1285 u81 81) u90 90),(R u126 Z2787 126),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u15 Z314 15),Z1778,(R u63 Z3271 63),(R u15 Z314 15)⟩,⟨Z615,Z2057,(R (R Z4024 u45 45) u109 109),Z615⟩,⟨Z1065,(R u127 (R u111 Z2416 111) 127),Z4160,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z2826 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z384,Z1850,Z3559,Z384⟩,⟨Z681,(R u98 Z2160 98),Z4048,Z681⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z2961 u123 123) u125 125),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1525 u22 22) u62 62),(R Z3093 u188 188),(R u65 Z117 65)⟩,⟨Z498,(R u111 Z1986 111),Z3903,Z498⟩,⟨Z820,Z2242,Z4105,Z820⟩,⟨(R u86 Z1222 86),(R (R Z2696 u84 84) u114 114),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1649,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z231 65)⟩,⟨(R Z559 u79 79),Z2040,Z3934,(R Z559 u79 79)⟩,⟨(R (R Z964 u81 81) u84 84),Z2275,(R (R Z4131 u45 45) u109 109),(R (R Z964 u81 81) u84 84)⟩,⟨Z1349,(R u126 (R u86 Z2794 86) 126),Z1349,Z1349⟩⟩,⟨⟨Z330,Z1792,Z3317,Z330⟩,⟨(R u15 Z619 15),Z2080,Z4030,(R u15 Z619 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z2458 u16 16) u47 47) u176 176),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1400,(R (R Z2907 u119 119) u128 128),Z1400,Z1400⟩⟩,⟨⟨Z403,(R (R Z1900 u97 97) u109 109),Z3632,Z403⟩,⟨Z706,Z2170,Z4056,Z706⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2616 u179 179),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1457,Z2994,Z1457,Z1457⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u86 Z1534 86),Z3112,(R u65 Z127 65)⟩,⟨(R u15 Z518 15),(R u111 Z1999 111),Z3909,(R u15 Z518 15)⟩,⟨(R Z825 u79 79),Z2255,Z4112,(R Z825 u79 79)⟩,⟨Z1235,Z2732,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1657 u95 95) u128 128),(R u63 Z3232 63),(R u65 Z238 65)⟩,⟨Z603,Z2045,Z3952,Z603⟩,⟨Z1023,(R (R Z2354 u45 45) u62 62),Z4138,Z1023⟩,⟨(R (R Z1366 u31 31) u155 155),(R u63 Z2811 63),(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨Z345,(R u34 Z1811 34),Z3327,Z345⟩,⟨(R u15 Z632 15),(R (R Z2115 u97 97) u109 109),Z4038,(R u15 Z632 15)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u111 Z2463 111),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1412,Z2912,Z1412,Z1412⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1923 34),Z3641,(R u1 Z423 1)⟩,⟨Z722,(R u111 Z2201 111),Z4062,Z722⟩,⟨Z1182,Z2630,Z1182,Z1182⟩,⟨Z1479,(R u63 Z3019 63),Z1479,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1497 u95 95) u125 125),(R u63 Z3030 63),(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R u98 Z1943 98),Z3854,(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2224,Z4073,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1199,(R (R Z2646 u119 119) u123 123),Z1199,Z1199⟩⟩,⟨⟨Z172,(R u126 Z1542 126),(R (R Z3120 u123 123) u128 128),Z172⟩,⟨(R u15 Z529 15),Z2019,Z3923,(R u15 Z529 15)⟩,⟨Z917,Z2262,Z4121,Z917⟩,⟨Z1277,(R (R Z2752 u119 119) u125 125),Z1277,Z1277⟩⟩,⟨⟨(R u15 Z308 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R u15 Z308 15)⟩,⟨Z612,Z2054,Z4017,Z612⟩,⟨(R u86 Z1058 86),(R u126 Z2375 126),Z4156,(R u86 Z1058 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2821 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1838 98),Z3495,(R Z352 u79 79)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2152 98),Z4045,(R (R Z668 u79 79) u109 109)⟩,⟨Z1135,Z2525,Z1135,Z1135⟩,⟨Z1439,Z2948,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1501,(R u63 Z3037 63),(R u1 Z102 1)⟩,⟨(R u65 Z452 65),Z1958,Z3900,(R u65 Z452 65)⟩,⟨Z817,Z2233,Z4077,Z817⟩,⟨(R u86 Z1212 86),Z2679,(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1630 u16 16) u31 31) u160 160),(R u63 Z3139 63),(R u1 Z205 1)⟩,⟨Z548,Z2028,Z3929,Z548⟩,⟨Z961,Z2268,(R (R Z4128 u45 45) u109 109),Z961⟩,⟨(R (R Z1286 u81 81) u90 90),(R u126 (R u86 Z2788 86) 126),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u15 Z317 15),Z1779,(R u63 Z3272 63),(R u15 Z317 15)⟩,⟨Z616,Z2059,Z4025,Z616⟩,⟨Z1069,(R u127 (R u111 Z2425 111) 127),Z4162,Z1069⟩,⟨Z1394,Z2869,Z1394,Z1394⟩⟩,⟨⟨Z400,Z1881,Z3560,Z400⟩,⟨Z701,(R u98 Z2161 98),Z4050,Z701⟩,⟨(R (R Z1153 u31 31) u151 151),Z2594,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z2964 u123 123) u125 125),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u86 Z1528 86),(R Z3094 u188 188),(R u65 Z118 65)⟩,⟨(R (R Z509 u66 66) u90 90),Z1988,Z3906,(R (R Z509 u66 66) u90 90)⟩,⟨Z821,Z2252,Z4108,Z821⟩,⟨(R u86 Z1223 86),(R (R Z2697 u84 84) u114 114),(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1654 u95 95) u128 128),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u65 Z232 65)⟩,⟨(R Z560 u79 79),Z2041,Z3936,(R Z560 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),Z2329,Z4135,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1362 u31 31) u155 155),(R u86 Z2795 86),(R (R Z1362 u31 31) u155 155),(R (R Z1362 u31 31) u155 155)⟩⟩,⟨⟨Z332,(R Z1795 u97 97),Z3318,Z332⟩,⟨(R u15 Z620 15),Z2093,Z4032,(R u15 Z620 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z2459 u16 16) u47 47) u176 176),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1401,(R (R Z2909 u119 119) u128 128),Z1401,Z1401⟩⟩,⟨⟨Z404,(R (R Z1903 u97 97) u109 109),Z3633,Z404⟩,⟨Z713,(R (R Z2193 u47 47) u171 171),Z4059,Z713⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2619 u179 179),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1467,(R u126 Z2997 126),Z1467,Z1467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 (R u86 Z1535 86) 126),Z3113,(R u65 Z128 65)⟩,⟨(R u15 Z519 15),(R u111 Z2002 111),Z3912,(R u15 Z519 15)⟩,⟨(R Z826 u79 79),Z2257,(R (R Z4114 u45 45) u109 109),(R Z826 u79 79)⟩,⟨Z1248,Z2745,Z1248,Z1248⟩⟩,⟨⟨(R u65 Z239 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3234 63),(R u65 Z239 65)⟩,⟨Z605,Z2047,Z3955,Z605⟩,⟨Z1038,(R u126 Z2367 126),Z4139,Z1038⟩,⟨(R (R Z1367 u31 31) u155 155),(R u63 Z2814 63),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1826 98),Z3328,(R Z347 u79 79)⟩,⟨Z650,(R u34 Z2122 34),Z4039,Z650⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u111 Z2465 111),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1413,Z2922,Z1413,Z1413⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1932 98),Z3690,(R u1 Z424 1)⟩,⟨Z723,(R u111 Z2207 111),Z4063,Z723⟩,⟨Z1187,Z2636,Z1187,Z1187⟩,⟨Z1481,(R u63 Z3023 63),Z1481,Z1481⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
