import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (lf 155659) (lf 66524816023577) (lf 15101305041) (lf 102264782405656)) (node (lf 5570224147) (lf 1859779) (lf 1990771) (lf 123157785346106)) (node (lf 8117414155484147122316) (lf 132506252353741) (lf 3350935) (lf 8117414155484147122316)) (node (lf 166029477404710) (lf 119311441764505) (lf 3490127) (lf 166029477404710))) (node (node (lf 11208351879) (lf 3959840811) (lf 131407277777123) (lf 10469531676)) (node (lf 5838675991) (lf 127008023044231) (lf 13724936101522781798484) (lf 138551351017536)) (node (lf 15101075601) (lf 133605092909203) (lf 3473695) (lf 15101075601)) (node (lf 132504104607919) (lf 9150593986187708924056) (lf 3539297) (lf 132504104607919))) (node (node (lf 5033517067) (lf 68723839311931) (lf 136355080093896) (lf 1966115)) (node (lf 963870386017198226) (lf 15638143177) (lf 136905641238745) (lf 14362124374)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 3506479) (lf 88858040197222780681601030)) (node (lf 133602945163411) (lf 68725987057749) (lf 3342709) (lf 133602945163411))) (node (node (lf 1187857) (lf 1581121) (lf 16980517101) (lf 102266795671606)) (node (lf 102814874558611) (lf 13758980237) (lf 139104664395965) (lf 16912449637)) (node (lf 10994520700901422022666) (lf 1777753) (lf 3473729) (lf 10994520700901422022666)) (node (lf 1396146124410372118) (lf 139103322218701) (lf 95667175669776) (lf 1396146124410372118)))) (node (node (node (lf 1204359) (lf 16711622839) (lf 16309346531) (lf 117657945423896)) (node (lf 10403111059) (lf 1745091) (lf 7718330419) (lf 133053390143546)) (node (lf 2342938) (lf 132506252353681) (lf 3547567) (lf 2342938)) (node (lf 1071953480082866342) (lf 136903762043081) (lf 3359063) (lf 1071953480082866342))) (node (node (lf 13356032135) (lf 103916399648939) (lf 1071984270166999206) (lf 10469810204)) (node (lf 3691175943) (lf 1035945575395639430) (lf 139104664576213) (lf 15033983072)) (node (lf 319523) (lf 5973385299) (lf 3195173) (lf 319523)) (node (lf 131953275027600) (lf 14832787659) (lf 3424615) (lf 131953275027600))) (node (node (lf 11476787339) (lf 68723839311901) (lf 15906660555) (lf 100067235512366)) (node (lf 10330573028832560988168) (lf 1679563) (lf 136904768684216) (lf 136353804124246)) (node (lf 127005338427527) (lf 1540279456911474710) (lf 3326259) (lf 127005338427527)) (node (lf 1466517) (lf 68725987057693) (lf 3449251) (lf 1466517))) (node (node (lf 9731956877) (lf 175926223011888) (lf 138554573168844) (lf 117659958689846)) (node (lf 12550643867) (lf 15906480269) (lf 139104597278908) (lf 138553901154406)) (node (lf 12550758539) (lf 66526963769431) (lf 3178821) (lf 12550758539)) (node (lf 101167352135846) (lf 9298167940976408625308) (lf 13087408144) (lf 101167352135846)))) (node (node (node (lf 1597587) (lf 12953526425) (lf 893029) (lf 133051108442136)) (node (lf 14161240211) (lf 116561924391106) (lf 133605898215603) (lf 13087801408)) (node (lf 12953297049) (lf 1080987069898621072) (lf 3457297) (lf 12953297049)) (node (lf 1450033) (lf 123709622493337) (lf 3539287) (lf 1450033))) (node (node (lf 84122371432583) (lf 846779546229620890) (lf 13282128667113555558440) (lf 136349911810076)) (node (lf 118207768879251) (lf 5973352521) (lf 16712114389) (lf 1966275)) (node (lf 368681) (lf 7852433429) (lf 3326245) (lf 368681)) (node (lf 12550856883) (lf 14967005339) (lf 3211625) (lf 12550856883))) (node (node (lf 13624500363) (lf 139101174472891) (lf 16040878251) (lf 13087653934)) (node (lf 7969822186296669536392) (lf 6241755211) (lf 207816020082746) (lf 16107962464)) (node (lf 126455515504774) (lf 119311441748167) (lf 3506487) (lf 126455515504774)) (node (lf 1548437) (lf 16980386013) (lf 3277179) (lf 1548437))) (node (node (lf 114910844559501) (lf 106115490054320) (lf 1958119) (lf 16107618358)) (node (lf 1286173) (lf 22415016010) (lf 1949918) (lf 136355683172466)) (node (lf 3020251149) (lf 66526963769429) (lf 3293509) (lf 3020251149)) (node (lf 1515577) (lf 1843297) (lf 126453501706256) (lf 1515577)))) (node (node (node (lf 2617434119) (lf 1531963) (lf 1612345848116297798) (lf 95667980976156)) (node (lf 1237015) (lf 5839052807) (lf 133605831098546) (lf 126456722931776)) (node (lf 15101075613) (lf 133605092925651) (lf 3391773) (lf 15101075613)) (node (lf 35737416622097) (lf 136904298930329) (lf 3375457) (lf 35737416622097))) (node (node (lf 1138699) (lf 846779546229620890) (lf 136904835915977) (lf 12482723875)) (node (lf 118209782145171) (lf 14564270279) (lf 1693419988130267224) (lf 16644595832)) (node (lf 56628540153895) (lf 14832836821) (lf 3309867) (lf 56628540153895)) (node (lf 16308986035) (lf 122060556288154) (lf 3285391) (lf 16308986035))) (node (node (lf 96216999387275) (lf 12953559197) (lf 130857723052202) (lf 16107552814)) (node (lf 3959660571) (lf 6241755149) (lf 8389369917) (lf 15435874405)) (node (lf 3825606697) (lf 999917878962176198) (lf 3277117) (lf 3825606697)) (node (lf 31339772698647) (lf 16980353229) (lf 3416479) (lf 31339772698647))) (node (node (lf 1812111379) (lf 811075) (lf 1085498367919587536) (lf 105565599039546)) (node (lf 10478164998020038606860) (lf 6510223437) (lf 3227907) (lf 10478164998020038606860)) (node (lf 1433647) (lf 66526963769369) (lf 3342667) (lf 1433647)) (node (lf 31339772715033) (lf 193520556769360) (lf 138548129792016) (lf 31339772715033))))) (node (node (node (node (lf 286739) (lf 11511308765289750265880) (lf 1013431976714764496) (lf 105563317338136)) (node (lf 5570453523) (lf 11953940565911115726914) (lf 7852679251) (lf 12483076154)) (node (lf 19193348118) (lf 132505178579089) (lf 3449251) (lf 19193348118)) (node (lf 166029410254886) (lf 123709622509769) (lf 3539279) (lf 166029410254886))) (node (node (lf 13355835527) (lf 3959840795) (lf 128108608643239) (lf 13087506460)) (node (lf 47832447000599) (lf 1035945575462789314) (lf 139104933028083) (lf 14362001475)) (node (lf 123155772539024) (lf 16309182611) (lf 3490079) (lf 123155772539024)) (node (lf 132503030849681) (lf 14967087315) (lf 3162467) (lf 132503030849681))) (node (node (lf 11476770955) (lf 68723570860061) (lf 136355549880520) (lf 16241279011)) (node (lf 963870386017198214) (lf 8560262142083443769480) (lf 136905574121688) (lf 126458199326806)) (node (lf 88859811084653856798556166) (lf 48934106587159) (lf 3522863) (lf 88859811084653856798556166)) (node (lf 133603213598867) (lf 53332555767837) (lf 3252619) (lf 133603213598867))) (node (node (lf 1225005488064790536) (lf 35738222010417) (lf 16175177933) (lf 105565330604086)) (node (lf 10537361555) (lf 14832771277) (lf 139104127525053) (lf 16108011622)) (node (lf 102816082649227) (lf 53332287348821) (lf 3506497) (lf 102816082649227)) (node (lf 101717107957911) (lf 139103322218653) (lf 100065222246416) (lf 101717107957911)))) (node (node (node (lf 1597575) (lf 106115288719513) (lf 133056343859394) (lf 123155503644696)) (node (lf 12013723795) (lf 1679561) (lf 7718199347) (lf 136351925076026)) (node (lf 2342934) (lf 1080987069898653896) (lf 3383707) (lf 2342934)) (node (lf 1071953480082866318) (lf 119311441666201) (lf 3424599) (lf 1071953480082866318))) (node (node (lf 7305658333200028598407) (lf 103916399648923) (lf 1071984270166769830) (lf 126454307012636)) (node (lf 5838659591) (lf 1646665) (lf 16980549875) (lf 15435874371)) (node (lf 352291) (lf 6241820755) (lf 3227941) (lf 352291)) (node (lf 131954281685136) (lf 14832787611) (lf 3457383) (lf 131954281685136))) (node (node (lf 13624270987) (lf 11658900734477227884572) (lf 15906660523) (lf 102266258800686)) (node (lf 10268893333) (lf 13758980235) (lf 1024115) (lf 138552827412566)) (node (lf 127005875298439) (lf 1540279456911376406) (lf 3359031) (lf 127005875298439)) (node (lf 2007219) (lf 12839492372788570325020) (lf 3539321) (lf 2007219))) (node (node (lf 11879456911) (lf 175926222979120) (lf 1974511) (lf 123157516910646)) (node (lf 12550627475) (lf 8707854109071898132620) (lf 139104060407996) (lf 16242311282)) (node (lf 102266259726474) (lf 53332287348761) (lf 3195205) (lf 102266259726474)) (node (lf 101167352135830) (lf 1843423) (lf 117657408552976) (lf 101167352135830)))) (node (node (node (lf 106662426919046) (lf 16711688377) (lf 958565) (lf 136349643374616)) (node (lf 14161436819) (lf 1630279) (lf 134156727894226) (lf 117660629778496)) (node (lf 15100780697) (lf 1728595) (lf 3424537) (lf 15100780697)) (node (lf 35737416622125) (lf 136903762026649) (lf 3211609) (lf 35737416622125))) (node (node (lf 110510650499207) (lf 103366643826858) (lf 13282196222757233557544) (lf 138548935098396)) (node (lf 100615582834823) (lf 5436416009) (lf 16980549845) (lf 16241279043)) (node (lf 1315106069726691362) (lf 14564368595) (lf 3309863) (lf 1315106069726691362)) (node (lf 12282388627) (lf 14966939803) (lf 3309929) (lf 12282388627))) (node (node (lf 7453250302387237781643) (lf 12685107357) (lf 15235375275) (lf 117659421818926)) (node (lf 1269787) (lf 6241787981) (lf 2072701) (lf 133055940280416)) (node (lf 126456052375686) (lf 119311441748119) (lf 3522871) (lf 126456052375686)) (node (lf 2007229) (lf 15101304989) (lf 3309947) (lf 2007229))) (node (node (lf 11879456905) (lf 581699) (lf 1958063) (lf 133053121708086)) (node (lf 51131384569883) (lf 22415016006) (lf 3162371) (lf 138554706460786)) (node (lf 3288702989) (lf 53332287332377) (lf 3342661) (lf 3288702989)) (node (lf 35737953558569) (lf 1585320401323098192) (lf 16107307024) (lf 35737953558569)))) (node (node (node (lf 4764917767) (lf 4094124083) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 1677910035) (lf 127008023060679) (lf 2007157) (lf 16107700288)) (node (lf 12953264273) (lf 16309199059) (lf 3359007) (lf 12953264273)) (node (lf 35737416605713) (lf 136903761928345) (lf 3440993) (lf 35737416605713))) (node (node (lf 1812045835) (lf 102816283967642) (lf 136905372803273) (lf 12885426211)) (node (lf 118209782145159) (lf 15638012103) (lf 1693419988130267192) (lf 16912449603)) (node (lf 30239724199943) (lf 16443449557) (lf 3359023) (lf 30239724199943)) (node (lf 16308920467) (lf 120960373571738) (lf 3482023) (lf 16308920467))) (node (node (lf 96216999387271) (lf 16980123837) (lf 129757540335786) (lf 133052584837166)) (node (lf 3959644179) (lf 14027432139) (lf 68727329235005) (lf 1966181)) (node (lf 3825541129) (lf 999917878962176150) (lf 3350935) (lf 3825541129)) (node (lf 1396146674501828646) (lf 14832738461) (lf 3383707) (lf 1396146674501828646))) (node (node (lf 3422724115) (lf 1630403) (lf 1085498367919587504) (lf 12482797626)) (node (lf 14832345243) (lf 6510223433) (lf 3285391) (lf 14832345243)) (node (lf 1360113478899417126) (lf 103972048106303450790821912) (lf 3359055) (lf 1360113478899417126)) (node (lf 66524279136297) (lf 15101321437) (lf 85772107743256) (lf 66524279136297))))) (node (node (node (node (lf 9518817198302440800262) (lf 12953526455) (lf 1859683) (lf 10201096216)) (node (lf 10134659219) (lf 1646787) (lf 7852679219) (lf 126456320278586)) (node (lf 19193348118) (lf 132506252353737) (lf 3482023) (lf 19193348118)) (node (lf 97318524510375) (lf 136904298930391) (lf 3162451) (lf 97318524510375))) (node (node (lf 11208417415) (lf 3959775259) (lf 131407143526567) (lf 117658213859356)) (node (lf 3691175955) (lf 963880284776317062) (lf 136905641320661) (lf 14362894422)) (node (lf 123158188490904) (lf 8929188018558074372242) (lf 3522847) (lf 123158188490904)) (node (lf 132504104607889) (lf 14967087307) (lf 3260771) (lf 132504104607889))) (node (node (lf 13624254603) (lf 35738221912093) (lf 16040960227) (lf 16643981347)) (node (lf 1253401) (lf 1663051) (lf 136905574121656) (lf 16107880534)) (node (lf 100617059360903) (lf 48934106488855) (lf 3162419) (lf 100617059360903)) (node (lf 1515699) (lf 68725987057741) (lf 3375481) (lf 1515699))) (node (node (lf 1225023082331250700) (lf 1441187618913452080) (lf 16980484301) (lf 12214362166)) (node (lf 102814874558603) (lf 15906513101) (lf 139104597410012) (lf 133056342933606)) (node (lf 12550791339) (lf 66526426882133) (lf 3522881) (lf 12550791339)) (node (lf 101717107859607) (lf 139103053717661) (lf 102264245534736) (lf 101717107859607)))) (node (node (node (lf 1204363) (lf 136902151184567) (lf 827491) (lf 126454038577176)) (node (lf 14161207443) (lf 1745097) (lf 63228563054643) (lf 138550948364346)) (node (lf 19193348118) (lf 1008921229187940496) (lf 3211529) (lf 19193348118)) (node (lf 1071953480082833550) (lf 136903762043033) (lf 3473751) (lf 1071953480082833550))) (node (node (lf 9740205152083120300038) (lf 103916399583387) (lf 1071983720075411622) (lf 16107405340)) (node (lf 5838921751) (lf 5436416071) (lf 16443662549) (lf 15436636262)) (node (lf 417827) (lf 5973385237) (lf 3260709) (lf 417827)) (node (lf 1466419) (lf 14832722075) (lf 3506535) (lf 1466419))) (node (node (lf 11476885643) (lf 12953559227) (lf 15906463915) (lf 105564793733166)) (node (lf 14563877015) (lf 1663115) (lf 1024059) (lf 15033213024)) (node (lf 100067236438150) (lf 1540278906820018198) (lf 3424567) (lf 100067236438150)) (node (lf 1548473) (lf 15101305045) (lf 3187075) (lf 1548473))) (node (node (lf 14026940559) (lf 12953559217) (lf 16175194343) (lf 12214640694)) (node (lf 12550627467) (lf 5436432455) (lf 1139544861982818492) (lf 16644964472)) (node (lf 3288703019) (lf 66526426882121) (lf 3227973) (lf 3288703019)) (node (lf 101167352037526) (lf 15101321431) (lf 123154966773776) (lf 101167352037526)))) (node (node (node (lf 1105927) (lf 16711622809) (lf 1892455) (lf 138548666662936)) (node (lf 10537345173) (lf 5839069255) (lf 134156727894194) (lf 123158187999296)) (node (lf 12953297041) (lf 12470512450370236071954) (lf 3522841) (lf 12953297041)) (node (lf 26941189365777) (lf 136904298930377) (lf 3244381) (lf 26941189365777))) (node (node (lf 110511187370119) (lf 103366643826842) (lf 136905372803303) (lf 11677319203)) (node (lf 118207768879239) (lf 5973286921) (lf 2039929) (lf 16241942642)) (node (lf 1368103) (lf 14832804051) (lf 3162411) (lf 1368103)) (node (lf 16308953267) (lf 122060556353738) (lf 3342697) (lf 16308953267))) (node (node (lf 112159850864778) (lf 16980091067) (lf 130857723248842) (lf 123156980039726)) (node (lf 1946378259) (lf 7315529805) (lf 8389566557) (lf 136354475212896)) (node (lf 3825541159) (lf 122610110881943) (lf 3211577) (lf 3825541159)) (node (lf 1098981675520901268) (lf 16980353237) (lf 3342715) (lf 1098981675520901268))) (node (node (lf 7674638247921714299016) (lf 614467) (lf 16040911023) (lf 136351656640566)) (node (lf 51131384569877) (lf 22414966854) (lf 3187075) (lf 138555109113976)) (node (lf 7315267629) (lf 66526963769417) (lf 3162443) (lf 7315267629)) (node (lf 35737953558553) (lf 193520556802136) (lf 133050571571216) (lf 35737953558553)))) (node (node (node (lf 9597689991) (lf 4094124075) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 1677910023) (lf 118210990497927) (lf 68727597867123) (lf 133053792796736)) (node (lf 15100747921) (lf 16309215443) (lf 3408159) (lf 15100747921)) (node (lf 35737416572945) (lf 8265118743802991411352) (lf 3490145) (lf 35737416572945))) (node (node (lf 2885902347) (lf 1548349) (lf 136355549880550) (lf 14362001443)) (node (lf 819738705199775878) (lf 14564335817) (lf 1693419988130136120) (lf 16913031292)) (node (lf 56628540203047) (lf 16443482325) (lf 3440943) (lf 56628540203047)) (node (lf 102816619585683) (lf 122059885199514) (lf 3277173) (lf 102816619585683))) (node (node (lf 79174434898054) (lf 139101174472861) (lf 130857051963562) (lf 136351119769646)) (node (lf 3959644171) (lf 14832738507) (lf 14020088509751603462204) (lf 16241279077)) (node (lf 7046897705) (lf 999917878962077846) (lf 3375425) (lf 7046897705)) (node (lf 1396146674501828630) (lf 16980353181) (lf 83572547584016) (lf 1396146674501828630))) (node (node (lf 1812127763) (lf 1663171) (lf 1085498367919390896) (lf 13087752250)) (node (lf 14832345237) (lf 6510223377) (lf 3293443) (lf 14832345237)) (node (lf 1360113478899417126) (lf 123709622509781) (lf 3440975) (lf 1360113478899417126)) (node (lf 66524279136281) (lf 15101321425) (lf 95667712540696) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 12416639129) (lf 13060808269526108487714) (lf 13087473688)) (node (lf 10403094675) (lf 1679555) (lf 64329148424243) (lf 16107651130)) (node (lf 19193348118) (lf 132505178546321) (lf 3514795) (lf 19193348118)) (node (lf 97318524477583) (lf 123709622509721) (lf 3342675) (lf 97318524477583))) (node (node (lf 13355901063) (lf 11584825526706189451290) (lf 1071984270166999238) (lf 123155772080156)) (node (lf 5838659603) (lf 1035937878814244998) (lf 16712114419) (lf 15033172035)) (node (lf 123158188490896) (lf 1744981) (lf 3178789) (lf 123158188490896)) (node (lf 105564995960976) (lf 14967087259) (lf 3359079) (lf 105564995960976))) (node (node (lf 10403045515) (lf 68723839311917) (lf 16040960203) (lf 16912449571)) (node (lf 10330573028832560988180) (lf 1486229663507824650) (lf 136905573990584) (lf 133055269191766)) (node (lf 127005875364007) (lf 1540279456911474758) (lf 3277107) (lf 127005875364007)) (node (lf 1548467) (lf 53332555702301) (lf 3424633) (lf 1548467))) (node (node (lf 1225023082331250696) (lf 175926223011896) (lf 139104396091597) (lf 13087719478)) (node (lf 10537361547) (lf 15906611405) (lf 139104597409980) (lf 136354877866086)) (node (lf 11745452171) (lf 53332287348809) (lf 3547567) (lf 11745452171)) (node (lf 100617327796375) (lf 139103053652125) (lf 105562780467216) (lf 100617327796375)))) (node (node (node (lf 1597579) (lf 136901614297241) (lf 860261) (lf 16107372568)) (node (lf 12013756563) (lf 1745101) (lf 134706483716307) (lf 12885450816)) (node (lf 10537345169) (lf 1080987069898653840) (lf 3326217) (lf 10537345169)) (node (lf 1071952929991475342) (lf 136904298930389) (lf 3490135) (lf 1071952929991475342))) (node (node (lf 9740205152083657170950) (lf 102816351084699) (lf 1908841) (lf 133051376877596)) (node (lf 100615582834835) (lf 5973286983) (lf 16980582645) (lf 1966147)) (node (lf 811043) (lf 6241820693) (lf 3309861) (lf 811043)) (node (lf 11289920815357025861650) (lf 14967005387) (lf 3539303) (lf 11289920815357025861650))) (node (node (lf 13624369291) (lf 106115557187741) (lf 16040878283) (lf 11677491246)) (node (lf 14563877001) (lf 5436448843) (lf 942139) (lf 126458870415456)) (node (lf 126456052433063) (lf 122610110882003) (lf 3473719) (lf 126456052433063)) (node (lf 2007225) (lf 15101305037) (lf 3219847) (lf 2007225))) (node (node (lf 97316510998665) (lf 12953526449) (lf 16175194287) (lf 126456051843126)) (node (lf 837755303000948874) (lf 183623811153990) (lf 1958111) (lf 16913399932)) (node (lf 4094009387) (lf 66526426882073) (lf 3260741) (lf 4094009387)) (node (lf 100617260679318) (lf 1827031) (lf 9664503824) (lf 100617260679318)))) (node (node (node (lf 2617319431) (lf 136902151184537) (lf 57731273252903) (lf 10469269532)) (node (lf 954848893111279762) (lf 6912925767) (lf 134156727763122) (lf 12885729344)) (node (lf 15100780689) (lf 14430150867) (lf 3244315) (lf 15100780689)) (node (lf 35737416622121) (lf 123709622395033) (lf 3318163) (lf 35737416622121))) (node (node (lf 110511187435657) (lf 103366643761306) (lf 132506789404873) (lf 12214255651)) (node (lf 118209782161559) (lf 14027399367) (lf 66528306077753) (lf 16643981379)) (node (lf 30239724216359) (lf 16443416787) (lf 3244331) (lf 30239724216359)) (node (lf 12550824083) (lf 122060556353690) (lf 3309933) (lf 12550824083))) (node (node (lf 112160656171146) (lf 139100906021021) (lf 130857723248810) (lf 126455514972206)) (node (lf 1946378251) (lf 5436448781) (lf 8389566525) (lf 138553498501216)) (node (lf 7046766631) (lf 122609976533143) (lf 3391803) (lf 7046766631)) (node (lf 1499191) (lf 14832803997) (lf 3391869) (lf 1499191))) (node (node (lf 1204243) (lf 680003) (lf 132507057856689) (lf 138550679928886)) (node (lf 10478164998020038606868) (lf 1712209) (lf 3195139) (lf 10478164998020038606868)) (node (lf 4094009357) (lf 53332287234073) (lf 3244363) (lf 4094009357)) (node (lf 66524816023607) (lf 193520556802128) (lf 136349106503696) (lf 66524816023607)))) (node (node (node (lf 10134610055) (lf 4094124059) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 3691192343) (lf 127007083520135) (lf 13724918087124272316500) (lf 136352327729216)) (node (lf 15101075609) (lf 14430134419) (lf 3440927) (lf 15101075609)) (node (lf 106114751783057) (lf 9150562459341049888920) (lf 3514795) (lf 106114751783057))) (node (node (lf 5033385995) (lf 35738222026781) (lf 131957033582792) (lf 15033172003)) (node (lf 963853893275631750) (lf 15638077641) (lf 1693419987324829752) (lf 123159664394326)) (node (lf 56628540137479) (lf 14832803989) (lf 3457327) (lf 56628540137479)) (node (lf 133603213631667) (lf 1810525) (lf 3309941) (lf 133603213631667))) (node (node (lf 95667109314694) (lf 16980091037) (lf 1639370194458083372) (lf 138550143057966)) (node (lf 10404224881745549475850) (lf 15906480331) (lf 139104664527069) (lf 16643981413)) (node (lf 1400875) (lf 999917328870719638) (lf 3440961) (lf 1400875)) (node (lf 1396146674501730326) (lf 139103322218709) (lf 85771570872336) (lf 1396146674501730326))) (node (node (lf 3422740499) (lf 1728707) (lf 1085498367650955440) (lf 117660227125306)) (node (lf 14832607389) (lf 53331750395921) (lf 3326211) (lf 14832607389)) (node (lf 166029477404714) (lf 136903762043093) (lf 3457359) (lf 166029477404714)) (node (lf 66524816023593) (lf 15101305049) (lf 100065759117336) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4237bc31d06b1 0x176c2d346f9857a 0x1bee2ed851a8b4f 0x1bfe08386fd8aba) (w 0x16a4380c5c90a79 0x1c162ed855c8e07 0x1bb436883790c1d 0x1c2604482348e0f)) (q (w 0x147a2b2c5090ac9 0x158a385c5a90b92 0x1c36291826b0a0e 0x171a387c0d30469) (w 0x1c4e2af87118b92 0x1c5e13587158976 0x149425e85090b95 0x1c6e20484268e33))) (q (q (w 0x14ea38ec38b0521 0x17242cd471f8bb6 0xfe42e3c5c70e43 0x1bec2cc4723897a) (w 0xfe4393c10b0e4b 0x1cae2ed85c48e53 0xfe2396c5db0b31 0x165c297472f8e4a)) (q (w 0x1cc614181330ae2 0x41a399c5050b55 0x1c1429d47358e5e 0x1cae395854a8e0b) (w 0x1cde13e828108a9 0xfe239cc31d0769 0x1424292473b8b32 0x1cf60b2818e8a4b)))) (q (q (q (w 0x8da39fc13d02f9 0x5fc069874182be 0x142c28d853b0212 0x1d0e0df81ea8a37) (w 0x1d16059814503d9 0x14823a3c1bf0465 0x18b23a4c53f0b76 0x2d41ae474b847e)) (q (w 0x1d3e0e180128e9b 0x76a2a2c5cd0a89 0x1d24084475183ee 0x1c3a3aac1830ea7) (w 0x99c084870f847a 0x142c282855d0a42 0x42a29dc53b0a7e 0xf443504757813e))) (q (q (w 0x118423c47598d2a 0x141429f81808eb7 0x1d7e08585210ebb 0x11523b0c4a3092d) (w 0x1bf4085476388c2 0x130a3b3c2690ecb 0x1a9400947698876 0x1db62cf859c8ed7)) (q (w 0x9a41fb876f8ac6 0x1dce2dd857e8ee3 0x15042c0c59f0b01 0x140e281854c8eeb) (w 0x155a3bbc72507ed 0x1af400945578bb2 0x1dee34880128ef3 0x4a3bec6a90025))))) (q (q (q (q (w 0xf7c148477f8cfa 0xe0438e43e187c2 0x1c760a381888703 0x14fa3c0c76f04d1) (w 0x1d742b047838a0a 0x1e160f881de8ebb 0x1e1e007801101dd 0x1e2613e827f0769)) (q (w 0x12f23c5c5db0a95 0x1e2c2ae478d8e26 0x1e4628385508f1f 0x162a3c9c52303be) (w 0x1e5e28f87958b92 0x176c2c447998696 0x147a3cec5c50f37 0x1e440f0479f8a06))) (q (q (w 0x199c00947a18a46 0x142628485428f47 0x1b222a1c7950af9 0x1e96349866903ee) (w 0xa423d3c14703dd 0xda433a47a987b2 0x16623d5c66b0cd2 0x1ebe1a587ad8f36)) (q (w 0x148a2ebc5d90bad 0x7dc36a45238a0e 0x14a23d8c66b0d2a 0x14a609985550b9e) (w 0x141e283859d07ed 0x14b40d784fb0a8d 0x15562b4828289f7 0x140609985010a61)))) (q (q (q (w 0x131a298c57b05e5 0x129c263459d8946 0x1ed612882348f67 0x8d43dbc04d0465) (w 0x9ec13f835e8f73 0x142e28585308f77 0x1662298c16508b1 0x684138450b8a16)) (q (w 0x1efe0d682348f7b 0x9a23e0c40908ad 0x176c2bd475d8eba 0x40a3e1c5990af7) (w 0x10d437741038f3e 0x11d427847c58dd2 0x1f2625184c28f8f 0x1b0a3e5c7730a41))) (q (q (w 0x16323e6c6c5086a 0x1c042a647cf8e66 0x1414290810a8a9b 0x1e6408545058a7e) (w 0x51c23a842a8a7f 0x1f460a3818e8e03 0x1f4e120823f0c65 0x1f56317823f0d11)) (q (w 0x1f5e13d82810859 0x80a3ecc70d0215 0x14a636f82038a52 0x62a3edc6510025) (w 0xafc22047dd82c6 0x18aa3efc47d08f6 0x7aa3f0c68501b2 0x11fa3f1c0af037a)))))) (q (q (q (q (q (w 0x19723f2c2bd0582 0x9aa3f3c65306d2 0xc4c1de47e98332 0x57c0d682328fd7) (w 0x7140e682348fdb 0x1fc611a867e8fdf 0x60a3f9c55d04cd 0x1734279454d8a9a)) (q (w 0x4cc00285270feb 0x1fe621784ba8fef 0x9a23fdc3790979 0x12382c17f0e0a) (w 0x12fa279c4f509e6 0xfa227ac1df0e56 0x7dc30947fd81fe 0x7dc32647ff83ea))) (q (q (w 0x8f43a048018c92 0x200e0fe84bc8e83 0x107a3fdc1fd0ff5 0xafc1864805827a) (w 0x1172403c47b08fa 0x9aa404c0490096 0x118422b480b83ee 0x126c11e84e8901b)) (q (w 0x204623084e4901f 0x204e34881f70d71 0xed43d4c3d50f51 0x99c3c781dc902b) (w 0x40e08181dc8f1f 0x139240bc1cb09d1 0xc9240cc4eb03a6 0x10dc23c481b866e)))) (q (q (q (w 0x207e0c8847e903b 0x208613e827f0779 0x15d22c2c5cd0b09 0x94427445758b9a) (w 0x20960cc85f29047 0x7f434f48278cb2 0x20ae18e83bc9053 0xa422d4c5c90b51)) (q (w 0xf3c1da482d879e 0x90e121861e905f 0x20c6012802906bd 0xeda419c3390521) (w 0x110423c483585ba 0xdf41c182908883 0xa4419c83b6906f 0xe561ca82909073))) (q (q (w 0x20ee26181cf0991 0x12f241ec3cd1059 0xb341de483f86de 0x210e3c1817e9083) (w 0x4a422c15103dd 0x140c0ee48478c0e 0x143fa85689093 0xc1414845698506)) (q (w 0x212e0df81ee8feb 0x8ea426c42f0989 0xcec272484f837e 0x214e19983b490a3) (w 0xd6a3c0c78107e9 0xb241dc4855863a 0xe043a6485787b2 0x21661b583f48e9b))))) (q (q (q (q (w 0x216e1af82b906b5 0x121427dc4fb0265 0x133c18e86ea90bb 0x1f0623887c090bf) (w 0x218608387970691 0xef2431c72507e9 0x2840834835906a 0x219e0df849890cb)) (q (w 0x10aa434c1b303d5 0x124a435c2bf056e 0x1e7c085486d8812 0x734263486f83ba) (w 0x21ce124826690e3 0x8ea3c6c78d04cd 0x10d423f487588a6 0xfe243cc4ef10ef))) (q (q (w 0xa4243dc34b0f5a 0x11fa1c8c3970722 0x9ac25f8191085e 0xe3c1ca43978402) (w 0xc0618087f4872b 0x1fd60e581d30465 0xbf443ec72f0211 0x220606c810690ff)) (q (w 0x2194050836b0f31 0x221623284549107 0x1172443c1bf0929 0x12b42494889859a) (w 0xbba446c4091117 0x163a447c3f90f86 0x7723c8c1dd0f22 0x1e7c0ee4891835a)))) (q (q (q (w 0x22560e284c69127 0x10bc26281f103b9 0x167c2a885ad0832 0x192444bc34b0b1e) (w 0x28c2fe4899835a 0x194c14b88990726 0x101444a836106fe 0x19242528493092e)) (q (w 0x1c841fa48998cae 0x2b41a587218b16 0xefc14b87e71137 0xfac1dd86530caa) (w 0x223432b889907de 0x1e5c08548998c92 0x125a44fc349113b 0x12941bf88a1912a))) (q (q (w 0x17f405188969147 0x6b444a83610726 0x192432b84a5092e 0x22963cc8106912f) (w 0x1f9c06988a7815a 0xfac32a48a98ca6 0xa5c44b88a91157 0x101432483ef0ca6)) (q (w 0x13bc44c804d08ba 0x213a44bc88d0cae 0xbec1fc489982d2 0xf54266865e9153) (w 0x22be32588ad8776 0x17f2458c8971132 0xe541c986551106 0x19442528497112a))))))) (q (q (q (q (q (q (w 0x195c14b80d3051e 0x55c0a048b3911a 0x167c2d6841f0832 0x161c18a83470b1e) (w 0x13fc2cb855b0a66 0x2ac053800509fa 0xe445286350c9e 0x1f9c329829701a6)) (q (w 0x75c19384811156 0x13bc026845d080a 0x22c4459888d0cae 0xb3444b83ef0ca6) (w 0x1264225823a8283 0x18d632888af0e9e 0x3ac44bc4cd0c95 0x23c24b84a90cbe))) (q (q (w 0x19440a080130c6a 0x12643a788968c6b 0x112424984a90cbe 0x5060a086350ca2) (w 0x19541dd80d31105 0xce42fe8653052e 0x125c44a83950726 0xa3c32884a51146)) (q (w 0x12b424b46358cae 0x15cc14148a3837e 0x1782457c2f90ae7 0x220c43f85fd021e) (w 0x1c45680d301de 0x1924451864b0012 0x41a451c653052e 0xefc1fa48ad81a6)))) (q (q (q (w 0x22c445683ba9163 0x176c2e485990a3e 0x2b41a585890b16 0x194c14b87e71146) (w 0x50431a83ef1156 0x112444541418cae 0xa421441418282 0x50644681408b13)) (q (w 0x152a2c5c40508b9 0x152e0ee83f50e5a 0x163a2edc0ad0215 0x1594439458f8b3e) (w 0x159c2a9459f8b42 0xd64013835a8aa7 0x167e2cf83f48c6b 0xcf4249844509e1))) (q (q (w 0x13c2396c141076a 0x5060a0872d088e 0x111e1a585bb0b19 0x1cb631a82a706b1) (w 0xfd2445c7250211 0x940a8488d86c2 0x16aa451c1e903d6 0x118c32c4447888e)) (q (w 0x19440a085ab8522 0x22ae0e584988283 0x22d620488b38926 0x16aa45bc0ad020d) (w 0x50632881410636 0xd222d5c31b0521 0x125245cc59b0f2a 0x13a245dc4a7036a))))) (q (q (q (q (w 0x15b414148bd90e2 0x22fe2cc83f48adb 0x109c21480290549 0x230e22184269183) (w 0x1392462c4350985 0xb2441748c78946 0x23263d488c6905f 0x232e25381b5092d)) (q (w 0xa0a466c0a10bf9 0xb241da45718ae2 0x23461008266919f 0x12e2469c2c91029) (w 0xc0c23e48d58b8e 0x107c0ab843291af 0x71c27341578832 0x236625184970867))) (q (q (w 0x1f0e17887c307ed 0x6e444b48db85fa 0x42244bc4a7092e 0x15fe2bf85bb0a42) (w 0x225c32f48dd85e6 0x11ac278489791b2 0xfe246fc65911b3 0xda4470c2970a16)) (q (w 0x1104329865505ee 0x197446f83ef07d6 0x50432c846b112e 0xce41da48978cae) (w 0x239607683bc91c7 0x21ea473c3bf07ed 0x2b40ee48e98142 0x1106235844091d7)))) (q (q (q (w 0x1962447c2f7111d 0x113c1da48ed88d6 0x23c61ea84e491df 0xf7e25483df09c9) (w 0x11ea127c24f0469 0x1392479c191085e 0xb2414848f587c2 0x23e6045801291ef)) (q (w 0x225a47dc2f707f1 0x34c11d4897916a 0x23fe100878c91fb 0x24060f5802503d1) (w 0x102a481c20d098d 0x9ec154440b8502 0xa8e13d82a28553 0xc92152c27b0549))) (q (q (w 0x9ec153432584fe 0x20ae1f7882a854f 0x10c240dc27f1035 0x104c2504431881e) (w 0xb1e13a82c68943 0x127a0b0c12b02c1 0x4b40d7449f8826 0x117e208845e835f)) (q (w 0x50a18ac2770629 0x4bc20341438252 0x101e3228528825f 0x12294c41310b9) (w 0x13fc00244fd89fa 0x13de27b800489ff 0x4ca002c4f90009 0x14ac09944f98a4e)))))) (q (q (q (q (q (w 0x14ae29681328a4f 0xa0a099c52f0265 0x15bc141452d8ad6 0x14be2e884d08507) (w 0x13422b5c5d309a1 0x176428c44d18baa 0x144e2e485128a33 0x1452288c5bb0a21)) (q (w 0x17342d145158ace 0x14d62e685348acf 0x14b227bc5cf09ed 0x170c002452d8b9e) (w 0x149e2e18526800b 0x16922b6c5c30ad9 0x16e4295456f8b72 0xa0e2dc82828a57))) (q (q (w 0x15c227ec59709f9 0x156c28745718b2e 0x15262ad85488a1f 0x4ba27fc55b09fd) (w 0x4a097c40d04f2 0x1ab4009440d8502 0x165e35a80128ab7 0x4a2d1c6b10025)) (q (w 0x1ae400945a58c46 0x14a609685288b73 0x16aa2ddc7cf0831 0x13c22e1c8970ca2) (w 0x173647685c987d6 0x225c32882c90b55 0x99a2e7c40908aa 0xb9c23e45d1847e)))) (q (q (q (w 0x2404688448ba7 0x12f43ce83488bab 0x147c38884be8bb3 0x1e762a981dc8c47) (w 0xbd22a1c54305e9 0x11b427847cf8afe 0x2ac05384fe90bb 0x91c28049058216)) (q (w 0x242625288c4920f 0x10bc1358713097d 0x1c4e23e84790322 0x13aa2bfc57f05e1) (w 0x8f43c6490b84a2 0xe3c484490d8936 0x176605185d8921f 0x13a2488c6fd04cd))) (q (q (w 0x2641ae4913866e 0x245e0108012922b 0x227a2ecc1fd0bb1 0x12f248cc36f0142) (w 0x171448dc267101e 0x24762c8879b0aca 0x117e22f85710b6d 0x12f22dbc47109e1)) (q (w 0xe5a48fc1dd090e 0x147c37d87110aba 0x248e0e684e89243 0xee2492c1f110e5) (w 0xed2493c2c501a6 0x24ae1898929858a 0x1752496c0d3116d 0x8c1af45d58126))))) (q (q (q (q (w 0x24c62178478925f 0xa420aec15d0861 0x21421f3c3e507ce 0x10dc21344318672) (w 0x24ce0e5823490a3 0x24d615d82b708f1 0xafe23e82bf08f5 0x11fa38dc4710e35)) (q (w 0x102422a4937834a 0x124a49dc4711273 0x12e249ec4a90632 0x12ac24a493f8942) (w 0xb4c16882ee9283 0xd2c04083149287 0x10dc38d4081868e 0x118440c49458282))) (q (q (w 0xa7e14f87da928f 0x25261df89470cbd 0x57625c815d0979 0x11e24a5c4490775) (w 0x16541e548fb91f6 0xb2422a43cb8ada 0x11ac3ad456d88c6 0x1e0412d864c8b2b)) (q (w 0x173a3adc191047a 0x173e38d8945086e 0xa4c1898721068d 0x99c3b783f48e43) (w 0x2536073882a8edf 0x253e0ee848b0691 0xee2420c0ed1081 0x25224a8c0ed059a)))) (q (q (q (w 0x139a4a4c65b0996 0xe9c15f875b1266 0x11844a488190f52 0x132c32f87e70ca2) (w 0x13bc32d84cf0c96 0x954274475b91be 0x254e12a84e69293 0x19624aac5250215)) (q (w 0xb14178475b8eb6 0x2566241834892af 0xa7a4adc3ad0469 0x24e422e814102d2) (w 0x170a4aec4710812 0x257416482cd053e 0x22d426683230c96 0x11c42e789470cbe))) (q (q (w 0x5041458468853f 0x19624aec4711272 0x257214fc75b053e 0xea43908939128a) (w 0x11c43f38653116a 0xaec2144945877e 0xe94278495d885a 0x11c424984df1272)) (q (w 0x173c32c495f8812 0xefc4a2895f0e42 0x1f9c3298471053e 0x94411b429f8eb6) (w 0x125c27082348b9f 0x1c8645c83f489c3 0x22e632c84ab1021 0x197a4a2c0d30211)))))))) (q (q (q (q (q (q (q (w 0x257e32584cd1172 0x219c24b84530fe9 0x229c3244453837e 0xedc1da80d308a6) (w 0xa7c4af8657052e 0x114e32987e70eb6 0x125c4b0c1cf1145 0x1d6c14f895f037e)) (q (w 0x1124498841892bf 0x13aa498c8b3080a 0x2596128896388c2 0xbbc32c82f71261) (w 0x1ccc45683bb058a 0x16442c685250ee6 0x257c32480ad0696 0x1d6c3f3845309de))) (q (q (w 0x194c14f8657052e 0x114e11f878085df 0x74c498c0e90469 0xa2c146849707d2) (w 0x13343258897037e 0x96c273495f8cbe 0x114c32684ab12cf 0x11ac23082bf0322)) (q (w 0x257c44d864892d3 0xefc3f3865307e2 0x1924056834a9137 0x13842cc81bf0f36) (w 0x18644b4864b07ea 0xe9c44d87a907ba 0xbbc1df865911be 0xa5c3ad87e70ca2)))) (q (q (q (w 0xbbe329829f0cae 0xfd2270c1d30929 0x3a430c889b8792 0xee416282f48c33) (w 0x192c30c858d0ee6 0x1e542cd865f099a 0xa5c1778313068e 0x1f9c329829f0cae)) (q (w 0x106421788fa91bf 0x1254202844b0cb2 0x195c0df89610476 0x10bc49b48fb89de) (w 0x12f425c85e11002 0xfe426a82f705fa 0x17143ca859b07ea 0x1964277865d0f36))) (q (q (w 0x192c30c88df11f6 0x1ccc3ad865f099a 0xd1c3ca859b0b1a 0xa5c3f382ef0626) (w 0x22e4329829f0cae 0x1e542cd88b10eb6 0xa5c1778313068e 0x1f9c329829f0cae)) (q (w 0x197c4a38658853f 0x8da177c65b0996 0xd6230cc23b038e 0x1ddc083465d926a) (w 0xaf416085948eb7 0x1f9e1f784f08eef 0xa7e14f880188d6 0x1962448c5531121))))) (q (q (q (q (w 0x1ddc32e429f853e 0x125232ec46b08c2 0x8da458c4ab0372 0xc9245cc16901ca) (w 0x20bc46fc3b90122 0xfac14783cf0592 0x23ee14b8346879f 0x11ac14f85c90ca9)) (q (w 0x17262348454853f 0x206214fc29f0cb1 0x119c40c495f88ca 0x25a60df81e892c3) (w 0x99a4b5c4370b29 0xf241fb480f901e 0xf6c1eb829092db 0x1154173846887af))) (q (q (w 0x25c62ba855492df 0x16524b9c29705e5 0x25d617b86590876 0x10a421380290299) (w 0x25e61b083f892ef 0x13124bdc4e3046d 0xa424bec26b03e2 0x23024bfc38906fe)) (q (w 0xa424c0c4270572 0x1be24c1c39b0726 0xed237cc33905c6 0x85c26448df91be) (w 0x261e1208266930b 0x13124c4c25d09d5 0x22124c5c4af0412 0x12bc4a448858592)))) (q (q (q (w 0x1ea421c883a931b 0x20ee14f8651131a 0x1194275822d08b5 0xa7a4c7c2c910ae) (w 0x133c3258991931a 0x265625784c29327 0x15ec41d89730cad 0x1ea44ba83f70b32)) (q (w 0x20ee1df829f0ca2 0xd744cbc0990215 0x194c1f789950576 0xfdc2d085251076) (w 0xbbc1df87a912ea 0x133c32586550ca2 0xa7c32d84cb0cbe 0x2214277898e85df))) (q (q (w 0x263e238840a9077 0x4d40f0898b0c91 0x122c32b84710856 0x154c3cd8349052e) (w 0x16842cc80a111d2 0xe241f985fd0ca6 0x25d415c839b0582 0xd844c883bf0f52)) (q (w 0x133c32f864b05de 0xa7c32886550996 0xf444c942ef8cb6 0xbbc32d84cb0cbe) (w 0xfce0de81ee85df 0x131a325c2f710f1 0x6c411a465f8412 0x16524c8c25312eb)))))) (q (q (q (q (q (w 0xd4444b4993885e 0x102423882b91302 0xd621a8c6510e36 0x197a328c8970576) (w 0xfbc328465f894e 0xc8c24c4651863a 0x266604f8106932b 0x266e17382df0769)) (q (w 0x25fa4cec3d9118d 0x266e18e83ef1336 0x8d24cfc2e30521 0xe2444b49a1837e) (w 0x268e177829f063a 0x106420288ed08a9 0xa5c1a3858d0e66 0xc4c164893b0cae))) (q (q (w 0x50644b81410b86 0xbbc1b0842f0582 0x2332476c9a30ca6 0xd2c18988970736) (w 0x125a466c361068e 0x25f24d2c4a70372 0x64449b864d094e 0xbdc17e847f0bc2)) (q (w 0x1e542b2859b12f2 0x196423588cd0b22 0xa7c1a88657052e 0x268c32982ef0caa) (w 0x266c4ce435191da 0x85426345e192fe 0xdac24785fd0caf 0x170c0a088970ada)))) (q (q (q (w 0x194c217843b08d6 0x130a0a0c6590ca2 0xd440a085c3894e 0x50614f82ef0caa) (w 0x231a14fc1cd09cd 0xc6c3d4829108ce 0xd460df88a285df 0x5022fec43b0b85)) (q (w 0x118c14841418b9a 0x194621a81508b9b 0x1e1232cc72707ed 0x35c4824785815a) (w 0x257c14848978212 0x171e2e383f4919b 0x124a243c48703b9 0xb7441948ed863a))) (q (q (w 0x24161ee84e885bb 0xd6a49bc0ed1131 0x124a4bcc3210172 0x10c4148497d8636) (w 0x8ea4cdc4610eee 0x22e43a7499d8386 0x16fe2b885be9173 0xfe24d1c36907f1)) (q (w 0x2b443048d591aa 0x26a624e878c934f 0x131a466c3e11199 0x12ac27449ab895e) (w 0x26be25584e6935b 0x11fa049c0930649 0x4bc20c43fd87fa 0x26ce20484949363))))) (q (q (q (q (w 0x1524dac4050835 0x23400942e185c2 0x58c11b49b7804a 0xb5c19687309373) (w 0x3e407b815902e6 0xcb60af817e81ef 0x1e022cfc3c90b3d 0x19d24ddc2490792)) (q (w 0x59411d49bd8402 0x2706204845c937f 0x9a24e1c4cd0cc1 0x8043b749c58492) (w 0x37427f476f86f2 0x65c27c49c781b6 0x65c09949c98326 0x3a411b49cb8326))) (q (q (w 0xcec1998492939b 0x27460b28236939f 0x273a4e9c40b08b9 0xce441649d58812) (w 0xee404883b4905b 0x276612f84e893af 0x8ca29fc0a10a7d 0x16fc49f49db8372)) (q (w 0x24fe0e182348b7f 0xa4249cc4691271 0x27544c089dd8582 0x12524efc40908e2) (w 0x8ca4f0c1b9094e 0x1b4a4f1c237011e 0x13342658681037e 0x279e3d483b693cb)))) (q (q (q (w 0x14244f4c1350301 0x10bc09a84f493d7 0xc3227ac427085a 0x20d441c49ed85b6) (w 0xee419a899e9073 0xae4153499f877a 0x27be1af835b054f 0xc7424c49f1863e)) (q (w 0x27d618e88b293e7 0x7b23fbc16f0fed 0x9043f849f7828e 0x53421647f1847a) (w 0x27ee0b5845c93f3 0xa424fec3dd0c49 0x1e2c0ed49ff8536 0x113c4714a018aba))) (q (q (w 0x27ee23589fa91c7 0xd7c1ad8023054d 0xee4173845a854f 0x8c2164a038592) (w 0xa6c41c4a058042 0x20e63dd835f06b6 0x1b3a14dc29b06b9 0xc6c4f34a07827a)) (q (w 0x244c4f34a098522 0x244e410828d07aa 0x1732505c2470e61 0x277426247e58fca) (w 0x119421949dd838a 0x28360e284c48867 0x124c219827f13b9 0x22544e784a3092a))))))) (q (q (q (q (q (q (w 0x1172219c4a3092a 0x1bba16fc45705be 0x28463438a0f899a 0x17e2509c4cd0d41) (w 0x14140c14a15899a 0x285e160843e8a0b 0x14fa503ca070cd5 0x2b41a44a19852e)) (q (w 0x125450b8a0c9437 0x1a1c06c862c941b 0x287e26686d6943b 0x269c3e64a218d02) (w 0x7240808671143a 0x260417481c70372 0xec41d1893b1272 0x16dc238834f075e))) (q (q (w 0xc4c13f8433082a 0x28341b084950926 0x11ac2b689dc869f 0x124c13f89cf069e) (w 0x2b4437434f892a 0x260614b82f49273 0xd3c44a49a78dc6 0x11a422b434f892a)) (q (w 0x13f429c489585be 0x17d40cf869c8a73 0x624023891693bb 0x8dc4f189178316) (w 0x288e0e78494941b 0xfda512c46f0311 0x171c25e4a2785fa 0x28a6204842c8b8f)))) (q (q (q (w 0x28ae34c82970d25 0x8ca516c4090851 0xa4c2164a2f839a 0x28be0e28a2e9463) (w 0x11fa519c47309e1 0x118423d4a358602 0x28e619089ee946f 0x1cf251dc4710855)) (q (w 0x59422e473d88e6 0x28fe24b869c947b 0x29061ad86350179 0x281650281490319) (w 0x632132ca0104c9 0x13bc500c01f004a 0x290e0f681e911f2 0xee2522c7a909d5))) (q (q (w 0xc42523c2cd01ce 0xc32187c30f0516 0x13411a4311851e 0x29260e581d30fea) (w 0x9c24e6c2571399 0x11b440e4a4b84a2 0x10d4236847a903b 0x293e23582be949b)) (q (w 0x254a528c04f01dd 0xc042014953895e 0x295623084e694a7 0xeda52bc3070521) (w 0xae438d4a5981d2 0xfbc41c4a5b8582 0x1dd63ba81809073 0xa422ecc36f0bb1))))) (q (q (q (q (w 0x180252ec463086e 0x17fa52fc68b06de 0x1322530c67506de 0xdbc3054a63841a) (w 0xdac36a4a6586d2 0x1822533ca650c26 0x1b24534c6bf06f2 0xaec3964a6794ce)) (q (w 0xdac3694a6b86b2 0x1240c44a6d8c22 0x29c61b4869e94df 0x1520c6ca6f0319) (w 0xcec3f24a6f85d2 0x23e23f2c4c9098a 0x29ce11a823702c6 0x1fd253ac3bf076d))) (q (q (w 0x8fc3b84a7782ca 0x20b61c1882c8ee3 0xb824dbc27f136d 0xfbc37b4045808a) (w 0x15b6235856c85c3 0x29a2298c4730a61 0x9f416e46f794ca 0x23c625488f085bb)) (q (w 0x1d3251bc46b146d 0xdac474474d8016 0xbbe13f82ee91d3 0x30a4cfc821133d) (w 0x20ba060c0c10012 0xf6441d40c387d6 0xa5c17e82f2905f 0x24be00f892e9077)))) (q (q (q (w 0x3be003800901dd 0xa923e8c4750fa1 0xa9638d84090b12 0x17e22c4c25b04e1) (w 0xbf42ef4a6585fa 0x29a610282708bbf 0x1ba220ec2970839 0x13448b4a79852e)) (q (w 0x10a44ae844294f7 0x29f6028816a8853 0x24ea53fc45708aa 0x131253ec7c114fa) (w 0x22405e4a8183a6 0x2a1605b81ea9507 0x288a543c3ed09e1 0x57c1194a89837e))) (q (q (w 0x14ae29585589517 0x15660b284731419 0x13fa546c31d0c69 0x13fa547c0d701aa) (w 0x3a41dc409d813a 0x11bc0d1818a9523 0x2a560d8823a9527 0x116a54bc05b031d)) (q (w 0x8ea22dc459131e 0x2a660f5898f8112 0x6fc4b4802503d5 0x2a760d881ea9537) (w 0xd7c3dd82b91065 0x6f454c483386b6 0x2a7e05c81ea9533 0x29d2550c14703d1)))))) (q (q (q (q (q (w 0x3ac48b4a758626 0x223644684c89547 0x20aa552c2550469 0x2812028c04d00a2) (w 0x56c3984a0589de 0x9ac1fb82d902ee 0x1664032806704d2 0xd9c1b185110aba)) (q (w 0x42443f85210df6 0xd8c3984aa785fa 0xb640bb815b056a 0x9a413583f907ee) (w 0x15742cc806500ce 0x19e29086fb0a22 0xc320adc1cd03d5 0x5de23d847f08ce))) (q (q (w 0xad627384770989 0x48a233c7030301 0x9c2381c1ed0166 0xad612d84af056a) (w 0xa42554c4a30989 0x133c3bf4aab8606 0x25de2368976955b 0x2032557c2510465)) (q (w 0x9442734ab188d6 0x2ad610982b49567 0x2ade056809f0c11 0x2ae630080a10cfd) (w 0x2adc2ff80a10cd1 0x2af609e875e9577 0x2afe33a813d0dcd 0xc7441a8833076d)))) (q (q (q (w 0xb041704ac187de 0xaf417042bb8576 0x2b40ef42bd856e 0x2b1606c89989587) (w 0x22da563c1650465 0x7d413346fd8dfa 0xba617484689593 0x133c36b84ab0da5)) (q (w 0x4a565c681099a 0x940e98a490e12 0x72c0e781e903d6 0x2b3e3548acb159b) (w 0x2b2a568c4cf0da5 0x1e0c0bf815f0466 0x1afc056810b0a42 0x19ac32a81cb07de))) (q (q (w 0x73c1388191159e 0x132c369465583a6 0x1f62567c6d71597 0x2b435f4ad38332) (w 0x15242e04ad587de 0x2096412869a8a93 0x2b5e140827f1165 0x11f256cc1bf092d)) (q (w 0x2b6e2358461034a 0x1b1a56ec4cd0cfd 0x5945064adf8996 0x2b8e1e0857095c3) (w 0x15ca572cadf0d95 0x26da573c3c50782 0x219c3a189691492 0x22a23a1ca89110e))))) (q (q (q (q (w 0xf14571488786ea 0x52c05981ec9153 0x2b8e076876a9513 0x62a574cadd0d95) (w 0x133c3634aeb82ce 0x1f7602c87dc95db 0x1cc2577c3c90c49 0xfdc1fa82f906e2)) (q (w 0x2bc62b1876d110e 0x13ca579c323092d 0x10d42624af581ba 0x2be61cc84c695ef) (w 0x116257dc0d90c49 0x78257ec4630592 0x84c2634aff826a 0x2a42794b01894e))) (q (q (w 0x260c484829089e7 0x21e643c8303060e 0x2c0e0e381c50f79 0x1fe2582c25f0d95) (w 0x2b7458247f98936 0x2b744b186ca960b 0x2c1456e86cb07ba 0x26cc3614b058d8a)) (q (w 0x2c1e1b885729367 0x422584c3d1128d 0x2c362ae8b0b8df6 0x2c3e11f826901b2) (w 0x19fc58286250d26 0x20443654b058322 0xafc3d44b1195ba 0x12ac58884e31627)))) (q (q (q (w 0x11bc56e86cb0d4a 0x2c5644583f69623 0x1b12586cb0d04d1 0x2c4a588cb051622) (w 0x1a94237896308c2 0x2c661d18496962f 0x1b2c5888b170d89 0x41a582cb0515ba)) (q (w 0x2122588c6fb0446 0x2126083851f0436 0x15745644b17843e 0x26b2564c9990df6) (w 0x118452649ad84be 0x2c764c184c89637 0x2c1633f8b0515d9 0x205a58fc0d90211))) (q (q (w 0xfac1db4b21838e 0x2c961ec89829647 0x13c2593c49b1021 0x128c2744b2988de) (w 0x13a42558aec9657 0x11bc5894b2d84b6 0x2b144fe4b138d4a 0x299c1fa85a10a4a)) (q (w 0x1afc1df86690c12 0x2b1615f8a4493fb 0x2b743658b2d1609 0x6843624b2d8cfe) (w 0x138c58986c4965f 0x2c4c10882709627 0x2c145968b2f13fa 0xfec33f8add0d96))))))))) (q (q (q (q (q (q (q (q (w 0x1b121fdca33165a 0x1b2c58283fb156a 0x11b43f243fb95ba 0x1a9436287cd149a) (w 0x4bc20f49fd8d86 0x29f423b897695bb 0x7640854a7d8812 0x2c1609e818283b3)) (q (w 0x13ca57ac0db15e9 0x88458244f3814a 0x157438f878b0ea2 0x1b243d2813d04ce) (w 0x194a582c6690d26 0x28da3aac3fb0eaa 0x64436282ef0876 0x10bc0f88aa89627))) (q (q (w 0x16a42ae841b04ce 0x2c4c0be853d0e3e 0x4f40d68221092e 0x10cc20284a30cd2) (w 0x1a4c58284cf0d8e 0x19fc1fd865315d2 0x28dc21d88c89627 0x1a940c886c508c2)) (q (w 0x260c23288c8965b 0x16743048b2f8736 0x2cb413281f103ea 0x2c1426786c71626) (w 0x19a433f86a5027a 0x1a4c57483fb0ca6 0x88c110875484cb 0x1e2c33487510cfe)))) (q (q (q (w 0x1e9436482670aba 0x12a44be43fb8d26 0xfec09a895d0522 0x1b1c2388409110a) (w 0x2ba433f86a5099e 0x10ca1fdc2650d86 0x133c36387518812 0x19fc13286c307f6)) (q (w 0x1184362426595d2 0x8f457483dd09d6 0x19fc132823f0c4a 0x21ac40e42658d26) (w 0x23c455543fb88da 0x26ba3aac47d057e 0x1b1c362825b08c2 0x19fc5748265099e))) (q (q (w 0x2576235847c84cb 0x1d240bf497d88c2 0x2c1651181ea9557 0xdea589c10f0c11) (w 0x295a1bdc52d0b26 0x27a40f645938606 0x1d9c2ae80990e3e 0x6d445149e984d2)) (q (w 0x63450088f894af 0x28060a389f703d2 0x118414fc1cf053d 0x6d42558b18965b) (w 0x23644a38aed1633 0x290a598c2650cfe 0x2cc43624a43831a 0x2bc3b54b3195d2))))) (q (q (q (q (w 0x167450b8aa89667 0x2cac16083e6942f 0x25021f3c59d1552 0x2cd62048941836a) (w 0x5fa59bc3071039 0xc1c23f4b39843a 0xe6c2644307886e 0x7a259dc20f0872)) (q (w 0x265259ec1c7039a 0x2640f649958382 0x2d060858b3f826a 0x228a3f2c7e508f5) (w 0x2d0e10684350342 0x2d16350819902fd 0x19dc5a3c1f704cd 0x7dc30d4b498d42))) (q (q (w 0x2d3626a878c9697 0x62a39dc2fd0e75 0x176c3314b4f82ca 0x594129823696a3) (w 0x188e217862296a7 0x176c39dc6fb0e75 0x2d4e0748b5296ab 0x4ca537ca6f0201)) (q (w 0x99c13481f30336 0x14040ce80668337 0x2b9c454819b048e 0x1bec2cc855d07ee) (w 0x2d4c093419b8bb6 0x202e0cc880a833b 0x1424134874102fd 0xbf41fc85a10aca)))) (q (q (q (w 0x2d5407486630332 0xbfc0f98a0a8e83 0x2b40cd87d90ece 0x191434f86f50332) (w 0xd8c3d586b70dbe 0x5043a0836906ce 0x6760938341033a 0x42c17fc0991539)) (q (w 0x57c09a817a8e83 0x34c04c823703da 0x9a4084810b047a 0x282e2b285090a4a) (w 0x290a39dc73b0e81 0x2a52521c00b028a 0xfe25abc16301ca 0x132c34e4b5994ca))) (q (q (w 0x2d5e5ab85b896b7 0x13643b34b5d9486 0xbf41fb82f3068a 0x66450585830b42) (w 0xd161b48b5d0282 0x69c3f1874516ad 0xda434f86f5068a 0x49c0ce87e30e76)) (q (w 0x99c26d83f4868b 0x1c442ae8599097a 0x176c26dc51f0df6 0x178c5abc1f70e77) (w 0x2d761b485e70bf2 0x26425afc2530469 0x2d74093899181d2 0x2b0a1a2c3450bee)))))) (q (q (q (q (q (w 0x2d742fb479f8f3e 0x3a454a419d833a 0xd14103819c952b 0xfd40798266833b) (w 0x148c3b6855d116e 0x19ca1a2c5510f16 0x6e44df4b5d8996 0x132c339894516c3)) (q (w 0xf241fa85a10a4a 0x2d8e1b481f70c36 0x9245b089a90ce5 0xda426d85db0c36) (w 0x136c2cf861b125a 0x1bba496c36916c6 0x9ac217819108fe 0xbdc388855d097e))) (q (q (w 0x41c39a851f0df6 0x157437d85da9353 0x8d411e8b4916c3 0x7740d689a901a6) (w 0x18cc0fb80ad068a 0x24b61b4892d0cee 0x16845b1c5250bb5 0x19d45b3c3f516cb)) (q (w 0x26fa5b4c6f50792 0x16c02c85b9036e 0x68c3764b4f969e 0x43c4968b4e96d7) (w 0xb5c3984b4f833a 0x2d3c06980f902e6 0x15742cc826907ee 0x176c28e86fb0a32)))) (q (q (q (w 0x1b7c35b81f316d6 0x9241e486750c8a 0x2da41b183670dea 0x674087892d0c62) (w 0x5ce5b0887281f3 0x1bd4318867501f2 0x3e60ce810f125a 0x28ac26588b50d39)) (q (w 0x1e6c50d834b0626 0xf2405683f50b32 0x1a7c30f866306d2 0x13f216bc3410d42) (w 0x42405580a701ae 0x4cc398c5250216 0xfd40cb81930b42 0x186c1e489bb169f))) (q (q (w 0xda433686370cca 0x1428b80de96d3 0x145e26d810a81bf 0x2d5e1b48b5716d1) (w 0x4ec27e89cb0fb1 0x26a456180d701aa 0x18cc0fb80ad068a 0x1aec37086770c8e)) (q (w 0x2d9a09dc36916ae 0x132c24f43458792 0x15c42e082d509ba 0x64c0f989cb0a02) (w 0x9a41fb8873093f 0x1bec2eb855d0b32 0xd9c1b185db0a3a 0x19d41e48249068a))))) (q (q (q (q (w 0x1b7c32286f50c62 0x3e40a0813b0d6e 0x3e60ce810f05ae 0x58c0d880ed0475) (w 0x26fa5b4c5a50b83 0x168429289450362 0x1f8c5b483c907ea 0x17043bc4b698e8a)) (q (w 0x1d143f1836916d2 0x22b604c88ac96d3 0x15740f5823b0df6 0x62c0c882690362) (w 0x16e4124816300b2 0x1d145b486f50c62 0x132c3174b698fc6 0x60a5b6c1bf16d7))) (q (q (w 0x57c28247498e92 0x8ec09a809916df 0x2db45b8c1e903d6 0x2a6c5b54b6d8282) (w 0x1f8c5b680ed0b4a 0x14943a04b6b96d2 0x2dac1e483f50b42 0xbec285474186d2)) (q (w 0x2dc2285c295110e 0x2da65b481410362 0x7b4117814b13a5 0x1de454d80b303d6) (w 0x1d045b480ed0766 0x2264009414b8fc6 0x1bc23a0c6b91536 0x1f8c3a089d38996)))) (q (q (q (w 0x1d06087814b0dea 0x1ae454d80ed0025 0x52c37a874113a6 0x28fa0a5c7e3021e) (w 0x74c1a484cb0626 0x1a840f582350132 0x28fe0df8b5a8e83 0x28fc0f588ad0e81)) (q (w 0x16643cd85a10a4a 0x187c1e4836907ea 0x52e0a5869f0d42 0x3e60ce810f01f2) (w 0x167c26d85db0c35 0x136e10381f106d2 0x136e26d820705ad 0x2b44d480d30fdd))) (q (q (w 0x1d06350836903e2 0x136c3a082070ced 0x1d062ed867489b7 0x21cc2ae86fb040e) (w 0x136c34f86f50c62 0x67408780f903e2 0x6765b0826681f3 0x24e40d68235047a)) (q (w 0x1a5433587b101d2 0x3a44f28b5e89b7 0x49c07c86d709b6 0x19ac3d8817289b7) (w 0x5ce36b86950c4e 0x7ac05981690025 0x22b63f186a90476 0x26a610386d713ca))))))) (q (q (q (q (q (q (w 0x7ac05980ed0ef9 0x81c36b89e50fc6 0x136c08781731352 0xbf42f140f981f2) (w 0x9cc13b834c82e7 0x4b409481e089b7 0x2d6e0b281409353 0x5045afc1990e09)) (q (w 0x2d860af85e302ca 0x6640a04b698bb6 0x2d6a2f7c5ef02ca 0x161418a80031396) (w 0xf0415688a90aaa 0x286c1a583f9078a 0x17bc05684db07ea 0xb5422f400384d2))) (q (q (w 0x5d626e83f702ea 0x140216ac19316b5 0x5d457382d51352 0xd9c1b184c70936) (w 0x5642f7800306c2 0x166426d826904ce 0x175c28187950aba 0x2da428e851f0df6)) (q (w 0x8f42658b61015a 0xeea001c23b046a 0x131c0228393064a 0x6e40e581b70202) (w 0xc1a08253012a 0x1bec1b088be8007 0x3e40878002808b 0x224c45b400381d2)))) (q (q (q (w 0x85400142d5815a 0x14ac125400381f2 0xd843e284c88497 0x1dcc2cc897307f2) (w 0x29942ed85210df6 0xc33b810f01f2 0xe4c880f9042a 0x132c22d84630dd5)) (q (w 0x165c005898288bf 0x117e26384cb08be 0x5d626e841102e9 0x117a208c2971009) (w 0xd8c24f445f8fea 0x15741a2887304d2 0x1bec0a082fb0bae 0x22dc0b2875b0a3a))) (q (q (w 0x1b741e48249015a 0x18bc33986b30c86 0x3ac4d2845f0996 0x12d407683b30762) (w 0xd1600180d301f2 0xd841a582970f89 0x1f9222fc4c7098a 0x4f40c886ef0f8a)) (q (w 0x5940a0818302fe 0x2c22f87f502be 0x1e0c07680eb0ef2 0x22dc28f85210f2a) (w 0x3e41a28677015a 0xd1607c821501a6 0x131c18983610e41 0x210a22fc4a7134a))))) (q (q (q (q (w 0x21bc24fc52104c6 0x57c0b281410216 0x5d226ec23d046e 0xd9c1b184c70936) (w 0x136c13483f506c2 0x175c3ca855d0b32 0x5d628e851f0df6 0x1862295c0ad08bd)) (q (w 0x5d42ed45d782ca 0x14ac265862f0492 0x59454b452b815a 0xac03482ea8bdf) (w 0x10fc2d280698606 0x33c4c1814f0546 0x112c0b480cd0736 0x9fc1d7840902ca))) (q (q (w 0x8ec57984c7098a 0x6e425389a513c2 0x14ac1e484cb0c5e 0xc09383450682) (w 0x5d408542eb81f2 0xa8c034843e8a57 0xe6c0678983029e 0x59422581690026)) (q (w 0x9fc1d784090132 0x8ec57984c7098a 0x129c4d289e108be 0xf2426586730372) (w 0x3e41a082eb0c36 0x8540018127068a 0x127c2ed406981f2 0x1372067c0ad10de)))) (q (q (q (w 0x176a151c23d0f7e 0x72c022c4c7008a 0x8d40e9804485d7 0xbec43d404585d6) (w 0x1d9a14ac29506ce 0xbae0b281411396 0x4cc0d681f305a9 0x8f412280f3046a)) (q (w 0x9f4164898281e7 0x131c1c983250776 0x4ce0dc81cb036e 0x3cc09982eb0475) (w 0xf0c1e382950ae2 0x1b8435d8341008a 0x85405686330c8e 0xc1a280690cee))) (q (q (w 0x33432f406981f2 0x3ce10781bf03d6 0x7ac0e980cd098d 0x1692099c20f046a) (w 0x5d20f9c62f1536 0x7ac04c81070792 0x3b40f982490362 0x132c10787e301a6)) (q (w 0xbae0d8813283e7 0x3b43bc41f383e6 0x83c3f181eb0166 0x2a24205432583e6) (w 0x3b41d9845d0ef2 0x1f8c19281bf045e 0x1a417581f3041e 0xfda001c0f90006)))))) (q (q (q (q (q (w 0x2782034c2fd16ca 0x1dcc4b986990812 0x1a7417e85db0a42 0x1a8408785e70996) (w 0xec44d241f38cc6 0x1a7410a845e85d7 0x187c1e480ad0996 0x1a8407c866303e6)) (q (w 0x29243bd41f38006 0x7ac06680b3098e 0x3e451f820f0fc6 0xe00181f30d42) (w 0x1d9a0f9c50315fd 0x6b457f43258332 0x140c0b2823b0312 0xc9428f81910282))) (q (q (w 0x3a415185db0ece 0x1a542f68ad5024e 0x2a4a151c0030cd6 0xd160b2847f00da) (w 0x4f414b856715b9 0x1b4443c86cf1392 0x1d9c28f81910b52 0x1aa431f86cd0bb6)) (q (w 0xe4e36980ad0492 0x1b5c26581b90da5 0x117c175823a88bf 0x1b4c1c9814102ca) (w 0xa8c08786270996 0x1b5c34a80f90cd6 0x2a6c3be42a38006 0x279445686d301da)))) (q (q (q (w 0x1f8c00186d70996 0xe15180f9041e 0x17da07cc1f30a3d 0x7ce51383f506d2) (w 0xa8e31885df1345 0xf2437a8a651345 0x19c20f9c1f30546 0x17ca151c66f086a)) (q (w 0xbf42f842eb85fa 0xd844c282eb086a 0x28c21c9c3f707ea 0x18ac179849f8812) (w 0xe4c1e485df0c5e 0x16640f08135027a 0x148437d85030ee6 0x137605685db0a3e))) (q (q (w 0x13742d2c1b90ce5 0x2c0c17544dd835a 0xb144e0472187ee 0x25cc0b282f10cde) (w 0x15ec2ed81730ce6 0x1d6e2d085990a4a 0x1c841e481b90c5d 0x132c26e81410eb6)) (q (w 0xa4c3e2842a89bb 0x25cc17981350dd2 0x1484281877303c2 0x299405685db0a3e) (w 0x13760d684dd0cee 0x4f44c2842f0839 0x16641fa839306c2 0x176c28f86fb0b52))))) (q (q (q (q (w 0x107612682348727 0x1494084872181a6 0xe4c0b983f70b42 0xbac12687bc82e7) (w 0x23f21c9c21707ee 0x14943adc10902ca 0x5cc0a083930b42 0x19dc03485f882e7)) (q (w 0xfe41b087b28727 0x18bc2ed86fb0b32 0x132c1e4861b0bbe 0xd843e289848f7f) (w 0x1dcc2cc897307f2 0x29942ed85210df6 0x13740b987bf0cee 0x5ce10b811b0222))) (q (q (w 0x169226ec36910c5 0x19da3dfc4cb0bb6 0x1c8443f47e58bb6 0x1efc2ed87ab0bc6) (w 0x7cc2d085250fca 0x46c08881730682 0xc390c1b102e7 0x1de426585968f7f)) (q (w 0x2cc48187b31492 0x1f8c3df81eb019a 0x1efe00181730416 0x2643f2c72703e5) (w 0x1efc0d8887983d6 0x5cc105811b0222 0x8a451247bf8006 0x22d2114c1a10f7a)))) (q (q (q (w 0x10b4149834d0626 0x8a4368442d8812 0x8a609a813d0282 0x8a4367842d1595) (w 0x140c3ca81e1026a 0x2b436b85db0a3e 0x8a610881ad0cd6 0x107c162815f0b15)) (q (w 0x4f414b89810306 0x68455183ba885b 0x1b44162831302ca 0x10b417a834d0282) (w 0x162e05686a9052e 0x102424c83b10839 0x1e0c3b9858b0d9e 0x147c29087950b52))) (q (q (w 0x19ac36b8acb0bb6 0x8a600187bf0452 0x1ee220ec9e50dad 0x7ac059877d049a) (w 0x8a420e820b0fc6 0x19ca001c0030f7e 0xefc26581b900d2 0x132c0dc85f48453)) (q (w 0xc1df83930452 0xda40fb854a8453 0x1a8433b86f5015a 0x18bc124852a8727) (w 0x2b426583bf0372 0x10740dc869c883b 0x43c26585a50996 0x19da20ec0030452)))))))) (q (q (q (q (q (q (q (w 0xefc20e8045808a 0x50220ec003074e 0x152e16b8b57125a 0x152c26581b90de1) (w 0x8a4087841d0726 0x8a60d68003077e 0x3fe07f80fb0469 0x1145ae83bf16cd)) (q (w 0xefc4d284c706c2 0xe9c11a81d30746 0x274a022c0030452 0x4ec0a043938a96) (w 0xb5c1c986f5125a 0x8d40e98497008a 0x8a407f83a3074e 0xe9c3f740458006))) (q (q (w 0x11600180450277 0x274c37a42298362 0xe9c099814a8727 0x8a407f813b024e) (w 0x1c84022c0450006 0x21e40e984c681ff 0x3fc0f58235019a 0x46c0b9820b074e)) (q (w 0x11600180450222 0x125c56540ff88be 0xe8c1d3823503a6 0xc02286d701fe) (w 0x7d4051878e8007 0x3fe160839c808b 0x4ce26384c50672 0x52e2f181f50bb9)))) (q (q (q (w 0x5ce3ff89bd0bfd 0x8a63ff88290c05 0x184220ec4cb0c29 0x284085445f8996) (w 0x162e22f86148a97 0x1fa22d2c4af0cad 0x6642b28a0b03e2 0x1c8623086ec8caf)) (q (w 0x1efe12a8acd09cd 0x171a3ffc20703d5 0x8ca414c49b077e 0x442d1432d865a) (w 0x16944c1800b001e 0x13bc001846108ca 0x224e140898290f3 0x21e44a948a98926))) (q (q (w 0x8d243cc4ef0006 0x1692456c4eb074e 0x2c942d248fd9306 0x24cc274492d931a) (w 0x24ce1ee825701d2 0x19c445b81f70e31 0x1bf4133471986d2 0x13a411e867103ee)) (q (w 0x34c1d387190936 0x19c40fb89388dfb 0x67238cc235035a 0x1c6411e867103ee) (w 0x11840cec6ed0dfa 0x78459b8abe8dfb 0x22b427581ad0f52 0x140c12a86750d72))))) (q (q (q (q (w 0x19d43a080ad0a3e 0x5fc47984b88e33 0x166c0af85090e22 0x126c1fa82370b42) (w 0x13ac27383bf074e 0x1c641b4825509de 0x6760a086fd033a 0x16c40ae84830941)) (q (w 0xbe4141852d0b7a 0xfe41fa832b052e 0x1e542cc8a1b0696 0xda428f86fb0e22) (w 0x198c05685db0a16 0x67434b868f0d3e 0x1184456419d89a6 0x1b442ae8267047a))) (q (q (w 0x21bc2ed81ad0df6 0x1a5433587b1015a 0x21e44998127033a 0x11620cec4ef0006) (w 0x14b62778283859a 0x2a7405984610b45 0x1f8c1d380ed09d6 0x95400145b192ea)) (q (w 0x13bc00185b109de 0x16f60d889008b63 0x67410385b10339 0x16c61248766833b) (w 0x1bba37ec3ef0d7d 0x60238cc62d0492 0x142429287e903b2 0xdea0ecc1990aca)))) (q (q (q (w 0xfe416883c1055e 0x168417882f307ee 0x17ac17e81d90b06 0x1b0434986690d96) (w 0x67406283ef0d46 0x67437e8141096a 0x131c2538ade855f 0x42401e816086f7)) (q (w 0x1424292813d0306 0x27242d089fd0a6a 0x26ec1fa81910326 0x18f4360837b06c2) (w 0x189410a86cb0792 0x8641f786930cd2 0x674157810f0dfa 0x15c44e542af8282))) (q (q (w 0x2d7c02084fe86f7 0x221c1fb84d915ce 0x168405280a905e2 0x76417e8ad30b06) (w 0x1b2c2f586c90f4a 0x18f435f86930cd2 0x1061f786a30d82 0x35c05482f90ad1)) (q (w 0x42408583f701aa 0xdc41ba86fb0eda 0xf242cf855d0ac6 0x1b243d2862510e6) (w 0x18f434986690d96 0x1bf41f786a30d82 0x6741578041021e 0x5bc12540418282)))))) (q (q (q (q (q (w 0x1fa4134817f03fe 0x49a052c5650a12 0x766020816f9266 0x24b2125c51b0ab9) (w 0x14240c042af8d4a 0xdd61f782ae86e3 0x2c1a125c24b04d5 0xfd4547851b85f2)) (q (w 0x1db4084888707ee 0x1bf62ae85630df6 0x1d0623084ef1589 0x1a94362824b0322) (w 0xf0c2b948798282 0x146c1fa48f3878e 0x2a3c479851b87ee 0x42c08488870152))) (q (q (w 0x15742b186fb0eda 0x189443c823d04ce 0x1a4c33486c90f4a 0x1a8c360863d0d7e) (w 0x764087837507de 0x2b8a020c19d0082 0x3cc56f40a99536 0x1040ce82af0d96)) (q (w 0x241c5af40f387de 0x92c11b81ff02be 0xfdc57382530332 0x3a432b85a1110e) (w 0xbf431e86c10d46 0x17ac34981270d7e 0x16844f581ec83b3 0x7640b786ca855f)))) (q (q (q (w 0x50407986c90082 0x10240a8416f833a 0x1bf44258b05002a 0x9242d882690132) (w 0x2dc20ecc1bf0792 0x21cc0f887e30152 0x7640c9819715e2 0xf2426586c7037e)) (q (w 0x18f436086a30d96 0x146a054c1410d92 0x282c28085a1110e 0x91412581f103fe) (w 0x640c041d9847a 0x1d9c2ae86fd0e3e 0x1d020ecc1d904d2 0x95436281910d4a))) (q (q (w 0x18f436086a303b2 0x7660a0810f0c4a 0xefc362825512c5 0x43c31280a903b2) (w 0x1afc34986c902de 0x106079819d0082 0x1ffa052c1990149 0xfbc02040a98362)) (q (w 0x90405683248083 0x1b5c33585ed0d02 0x148410e884281e7 0x676266868082df) (w 0x2b417e82950335 0x19ec34185e50d1a 0xc920cdc6610c72 0x1e0c2fc8b45043a))))) (q (q (q (q (w 0x2b42ed8521099a 0x906266867683b3 0x2cc4079819b03b2 0xbf40cc806681e7) (w 0x19ec34185e50bb6 0x19e33086810c72 0x66e0cc8b390649 0x17d421687510be1)) (q (w 0x16a43c187730336 0x176c28f8521099e 0x19c20ecc4ef015a 0x133c33984a31022) (w 0x49c03383dd03b2 0x1040a080f31662 0x4f43ba897281e7 0x5d42ae892483b3))) (q (q (w 0xf24124810b0df6 0x1984346861d015a 0x1ba418382a482eb 0x1dcc377842d0f8a) (w 0x64437985a90f06 0x1334267851f0a42 0x13bc05685db0ece 0x5d412087d30497)) (q (w 0x23cc21a888c82eb 0x4f40f885010d0a 0x18e43af87d9026e 0x1a12192c6830cf6) (w 0x23cc09e83f70c96 0x65c13185011586 0x91434383250322 0xa54341867b0c72)))) (q (q (q (w 0x166428f8503015a 0x22ba192c5db0df6 0x23cc1fa83f706c6 0x1d9c0c981970a02) (w 0xa5437d8599064a 0x1a0c30e80ad0bb6 0xc9633086390cf6 0x33e10e821b019d)) (q (w 0x147c2d484ef0859 0x176c29087730f06 0x167418188928437 0x1b8c372897d0866) (w 0x1d4458d86ea86eb 0x7c410d837586ea 0x33c3b382670322 0x176c26786fb0aba))) (q (q (w 0xbdc4b9421b815a 0x19c4267837512fa 0x9a4133819103e2 0x148437d87730aba) (w 0x186c11f80d90212 0x5040ba83250436 0x8fc1254175821e 0x19ac34086270436)) (q (w 0x3cc087814102ea 0x2d1a079c0411662 0x15740cd85f7019e 0x176c29086fb0f06) (w 0x87c5af4175815a 0x178c3d5887f044a 0x2cc403381750cd6 0x19e07980410282))))))) (q (q (q (q (q (q (w 0x286c0bac0830a51 0x65c3888795097a 0x1f6449c851f0326 0x1a2c1b481f70bb6) (w 0x15745a4419b815a 0x176c26686fb0dea 0x1bc210dc19b0fa6 0x204c37687210eaa)) (q (w 0x15740c8826703ee 0x133c06786fb0ece 0x13bc0cd821b0bb6 0x2c443f940cf815a) (w 0x1ec43408939162e 0x23ca067c0ad019e 0x7fc0c9819b8a02 0x1664133826907ea))) (q (q (w 0x142c08486fb0aba 0x1eac30d823f01b2 0x199433586610cea 0x2cc4067866d0c6e) (w 0x5040798067021e 0x10b434c40678082 0x1e0c3b980cf8ea2 0x1484350869d0b52)) (q (w 0x176c26684cf0a3e 0x2d52079c66309de 0x504079869f06d2 0x2cc42f386790cc6) (w 0x3ce02080670d2a 0x133c35080cf0d39 0x147c2d484ef099a 0x22dc29087730f06)))) (q (q (q (w 0x1a6a067c66301b2 0x16cc14b815d164e 0xab41df83c30ae2 0x229c39a83f505a6) (w 0x33c34f82d706d2 0x1c44056868f0d2e 0x22dc37d85990a3e 0x43c331861f01b2)) (q (w 0x19c34a867901e6 0x19e0208b310282 0x33e265865f0d11 0xd8406682af07f1) (w 0x33c2d2868c81e7 0xbf40cc820f01e6 0x1040a085e500ce 0xf429c816081e7))) (q (q (w 0x142429281830212 0x29c0c985a1026a 0x26ec1fa81ed0156 0x33c1b080cd0a56) (w 0x18e410783c90492 0x1692067c1410cf6 0xbec479415d86c2 0x1db444b83f907ea)) (q (w 0x554101421b8a46 0x9a41358181048a 0x1a12101c5410ac6 0x2bdc2178493136a) (w 0x92e2518aa905de 0x28dc40684350815 0x4d40c1815f0496 0x1694066839b03da))))) (q (q (q (q (w 0x16b410181910d0e 0x1a340ae821b0a82 0x75c06284ef019e 0x19ec31c820f096a) (w 0x504087861d0d06 0x19c0208b3101e6 0x3ce10f8aa6819f 0xa920aec41514ad)) (q (w 0x57437487c51676 0x13bc26684cf0de6 0x1b74079415d841e 0x2cac2fa86430d66) (w 0x3ce4f484cf047a 0xe6c0bb84c113b1 0x3cc0c888270b4a 0x83c277812707ba))) (q (q (w 0x19c067815d0282 0x22a2079c0411662 0x167425183a307b2 0x133c11e87d51656) (w 0x7aa0bbc20f13d2 0x16740668203836a 0xab610786eb0497 0x1b92125c20f0495)) (q (w 0x25f452682f712e6 0x14843b9824b08c2 0xe6c00588c88497 0x167455484610ca2) (w 0x36404c862f03da 0xab412581090216 0x43c0bb8191099e 0x2cc40a0815d01e6)))) (q (q (q (w 0x33c033820f0082 0x8f41f386d2819f 0x49c0cc89e9099e 0x260a079c6a90bda) (w 0x1b4c2ce897d0606 0x27a40c886d1099e 0x3cc0878627047e 0x83c0a084cd0dae)) (q (w 0x33c34086a900ce 0x89458540cf8082 0x3ce13487050aba 0x60408581f1167d) (w 0x159428485250fd2 0x179417e83f90b42 0x5764dd861d021e 0x43c30e83c9169d))) (q (q (w 0x18e40ae81990bca 0x5761b486830cf6 0x3c41fc80a50b41 0x18e42f2812705fa) (w 0x1c9c1fa40a58d06 0x7b4479809901e3 0x7c40ff81350a02 0x9a41358181048a)) (q (w 0xfd439885a082ef 0x65c4e5850111e6 0x158c2a081770326 0x294087861d0436) (w 0x1a0c1b4850b02ba 0x2cc434586390cf6 0x5bc10f8108814b 0xbdc46a40f381e6)))))) (q (q (q (q (q (w 0x28dc4be849b085e 0x13342fc83dd1022 0x66441385f706d2 0x2cc409380f30322) (w 0x50403380cf014a 0x188c51b41278082 0x18b41b4821f0212 0x1f4c11f82630c62)) (q (w 0x11843aa415d8322 0x1574203826682df 0x18c406c81090df6 0x16640cd83f482ef) (w 0x142c06c81090df6 0x1aec37086470c66 0x25f4316419b86d2 0x15c4139808083ff))) (q (q (w 0x86e4e489cb0b0a 0x916209840f0971 0x4ac09680d9044d 0x7fc1e182450436) (w 0xfe417b82d30a16 0x1c443ca859907ea 0x147428f86fb0aae 0x2722096c3690322)) (q (w 0x1884314861715ea 0x42c08480ab01b2 0x1334267819b025a 0x64c0cb815d02ee) (w 0x294093810f01e6 0x1045988141018a 0x296067806703ae 0x1b4a067c75302fd)))) (q (q (q (w 0x133426786d702de 0x6440cc86d10bda 0x294354868101e6 0x296020814109de) (w 0x240406686510991 0x49e10781eb03d2 0x1a8434e8b2f0b39 0x19c10784cd099e)) (q (w 0x10405286790d22 0x4d424f869880cf 0x15ec0c1883b05e6 0x16842cc869d0a12) (w 0x21fc1fc8225099e 0x4b61b484ef05fa 0xbdc2df89930d35 0xfd41fc83c70786))) (q (q (w 0x1bec35087110b32 0x42426684cf0a3e 0x179c087861f01b2 0x1a7c1b4850b025a) (w 0x1a5c598814100ce 0x29433c86950d1e 0x109a020c3ef0082 0x2d32033c28104f6)) (q (w 0x6c445140a589b2 0x57638c8266825b 0x8d20b7c1b11549 0x133434341779172) (w 0x7fe1df89468337 0x1eca10dc54d03c1 0x118c46b4227842a 0xda425f424b89de))))) (q (q (w 0x159c4e4426383ee 0xabe5a58630855b 0x27ea16bc4ef14fd 0xbbe140800f04fa) (w 0x1312181c1ad03c1 0xc0c1194325894e 0xdd626786788607 0x13821f3c4cd0cf1)) (q (w 0x2c642744407838e 0x2dc362440f8956 0x76453e86e88827 0x133426786770de6) (w 0x6440a08a1505fa 0x3b3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108294829648381157463),(2,14647012050793696149510),(32,1008928924963815577),(34,3210026235790281293849),(40,133605092581515),(51,130857454854339),(52,436899747228737553),(64,103375628089503363965288518),(73,1089988771796639923),(78,123615100178949695544115210),(82,4612231005115496538168),(84,102816619372694),(96,117659959230615),(97,15101214925),(103,26391433527322),(111,163425615864559321056148537350),(119,102265051635847),(120,53332488683542),(121,35738087718959),(123,25942769225122153660684405521167855167062856146970),(124,1292624905967648790),(127,8597191663976556691608),(129,252231819058167830),(147,9187564016834813739161),(150,1035930730981941422),(151,23757471843),(153,75264635291046463315312792),(157,122610379088057),(160,1425454),(161,10847144907794660253702),(165,6715299469142836846608),(171,891425031574011810672575840326),(173,103916131205270),(174,11807051246232075247672),(176,1342104577746755594),(183,139100771770522),(185,1116992773347090489),(186,4316911943906366947368),(187,73449401725068866489630854),(198,1071953480082833547),(205,16107651197),(206,123157785583712),(215,1378164162030886930),(236,41875570388508037318927129176005337147),(249,106394770402078996147478615),(255,16980516957),(257,133603012305046),(269,2029367053930761338902),(275,136905506881689),(276,1116998270905163831),(288,138550679396406),(289,7084252354570109820987),(290,206716307021912),(293,1085490119501545617),(295,869297544366366874),(305,113643491624268673533354039),(306,117660227911766),(321,130857722790027),(330,53332153016342),(333,8523395679932774949014),(335,16980476089),(337,1121524412534538294),(338,8966189604093008986312),(339,8486502191235264069775),(340,126458200121478),(342,13097638688033935319074),(343,9150404801458388541468),(346,1139547611097211064),(349,133606300901577),(350,133605092892873),(351,1085498367919333552),(355,181424519471114),(362,391843957598208026),(363,1062973771840176302),(366,121510599155912),(367,130857051988138),(368,133605160050886),(372,138554573168781),(373,131951059804241),(375,132504238899374),(383,102816686727191),(384,1085491219483205826),(385,93698687838172068329078806),(387,8892402627246401388689),(391,131956429430928),(392,1008923428546740368),(394,1522279351851835410),(402,136905507012792),(406,11142680200066797797423),(418,72846562326898423222362257),(423,1121530463943147702),(424,8966153550553824026798),(440,238047489024038),(442,105565599457344),(445,2028448957264014187378789499396130),(448,977399330331181209),(456,1013429226861772953),(457,138555110080632),(458,1121520016837673154),(459,7626978365444732941555844298317849),(485,307039356319737415769300418588),(487,133056008208589),(491,121509458231453),(495,1139544312227045589),(496,1139534415615557826),(499,105565599539264),(505,842273746773524627),(509,1085497268072161446),(510,8892402627797768200368),(515,16309305533),(517,16242229475),(518,124804368777350),(519,1139544311354327223),(520,13208332681419566800943),(521,1080964526151753814),(526,138548666589208),(532,9150666055327894225062),(536,139104060383445),(537,139104933011682),(544,9150670557827942711496),(547,1616840650576674838),(553,29319845722916825340444701),(557,133056746307754),(559,133051108532248),(563,197365558796326),(579,93696068076206599713513494),(592,1675407238955417684),(616,224308694499386),(621,188022327369750),(622,1292599620019126359),(633,14351864157160289263626),(634,4827785482278861670450123736801302),(635,14499438098204019736582),(636,1747451633954258978),(637,282280554242609088729612304402),(638,14942159955973048975366),(639,15089733908562725388294),(640,1842027226129039394),(641,3449143),(642,25841342136342),(643,235851754471504),(644,3547439),(647,3350793),(648,3481873),(649,3449113),(650,3547417),(651,37783396411920546150154262),(652,3416349),(657,3514655),(658,3547423),(659,1787984030600593442),(662,129757338747019),(663,219910647988282),(664,129755929600175),(666,3186987),(669,1364693503376367672),(671,48384350666777),(673,23018946630),(674,3186995),(676,3055923),(677,19193847833),(681,3547447),(682,14315123807345938333762),(684,873801694353686703),(685,1035908187906162790),(690,3547457),(691,3187043),(692,2028448957264014187361744988487686),(693,222109671243834),(694,16175087821),(695,3285347),(696,14942313105852063088706),(697,15052993570294320398402),(698,3187019),(701,3383631),(703,5369315354),(704,3514703),(706,3187027),(708,139101174431920),(709,138554706690072),(711,3514711),(713,1085484072456175761),(714,139104396050640),(715,1089951383434608754),(718,1139547611231617208),(719,4612122915974116999197),(721,131951194357894),(722,139104932790425),(723,3383655),(724,3449191),(725,1094490721619607746),(731,1892574),(732,1116972981198831736),(733,1544791853705740358),(734,102816686727303),(736,102816619552907),(737,136905507012824),(739,4464634536726975152184),(740,9298240007917234913482),(742,1085497816552898754),(743,1139516821147566234),(744,1441187618846343197),(745,8892402621749313249456),(746,1035943925054292115),(747,12550791322),(748,4464634531228745654297),(749,19193847863),(751,702640713217220636),(752,9335174031209475530946),(759,8781492448434473541767),(766,1121529914053034185),(780,12550750362),(794,999917878962176135),(810,9039913525042711216224),(812,53332488618006),(814,9335137990867450216649),(815,136905506881719),(891,1008923974476701785),(892,121510599205058),(893,3383583),(895,21542158358),(896,1044962120432017583),(897,67706635124488360642609287),(898,292766964349526058),(899,1117024664016846937),(900,846779546229465235),(901,2941215),(902,157784281120816),(903,102816283074587),(904,3449209),(905,596759038729620380977033912376),(906,1445722008624889912),(907,4464634540573453647920),(909,133606233923782),(910,8781690611216795689130),(911,3383599),(912,139104865853560),(913,4464634536726706651192),(914,2892063),(915,2891798),(916,53332220182550),(917,3088695),(918,69521425955105635693035714),(919,157786428866640),(921,3481959),(922,436897547735482390),(923,15973843139),(924,1094496770007425226),(925,309521583406453126157295878199),(926,102816082608270),(927,11142297321521979711530),(929,133605830910135),(930,828762948495417479),(931,1094478076094898346),(932,157783073046566),(933,1080949676838461499),(934,8191322754810400415879),(935,8965991420966902775942),(936,139104933011687),(939,19193585689),(940,995401079087431744),(941,157242713587887),(942,292766964349526054),(943,26391433494550),(944,1139547611231568050),(945,1139543212849643722),(946,2629654),(947,35738154827798),(948,1121530463808848073),(949,963850593868234838),(950,3514721),(951,4464548965583463874585),(952,29319845686888028321480733),(953,3481935),(955,139104395927753),(956,1134987379708313724),(957,864771402066083904),(958,1008886590141939808),(959,837749804301860922),(960,3579082729848245289008),(961,3481903),(962,1396217595149344806),(963,107214867234971),(964,14899970243),(965,3383607),(966,4464634531777360658488),(967,2398346976349900914710),(968,1544765462205054998),(969,1292563883072208918),(970,3449175),(971,2810143),(972,1292581477405999126),(973,3383639),(974,1950089428668399638),(975,1292580925569687590),(976,1292563332980850710),(977,819735405792378934),(978,9150548936445525671993),(979,1040432131183337622),(980,139103053611202),(981,9150593984536427307062),(982,2892119),(983,1589819052812451862),(984,9150593972441799458873),(986,1139516821147631770),(987,846779546229497995),(988,103366643826827),(989,122060220686486),(990,1085473625686343855),(991,1139540461117464759),(992,133606502359210),(993,53332488618058),(994,1135044010932404326),(995,15503966383),(996,1139547611231748312),(997,2744607),(998,1121524414682021974),(999,4966629402),(1000,1040432130981970062),(1001,1134992872366907451),(1002,8929061886975671803965),(1003,130857387450534),(1004,35737886392342),(1005,783706608773414958),(1006,8781492448984833335435),(1007,9150670558927857172656),(1008,1035930179346415643),(1009,842274297670213779),(1010,76171476923422911161360406),(1011,1949911),(1012,1441187618644942865),(1013,122059347935315),(1014,103366642786347),(1015,12550873242),(1016,64684099083895969310842941),(1018,16443203754),(1019,2028404386888058061867123749240838),(1020,1693488165703065656),(1021,13872496542762679066649),(1022,9298167940976408625341),(1023,100617260572822),(1024,1974487),(1025,13872496542762075086873),(1026,13208332681418425950255),(1027,72846562344933164576014480),(1028,130857051480203),(1029,11806461178466844139537),(1031,11807055738833969094712),(1032,139104597450972),(1034,9335052415876587913410),(1035,139102986404019),(1036,16980476124),(1037,1103514963975757970),(1038,1085497268072218825),(1039,1085498367650955313),(1040,14899765402),(1041,1139544860908855483),(1042,1080969473349263407),(1043,1080959577744744497),(1044,9039899958162292932664),(1045,133605092835482),(1046,1013431426757615810),(1047,139103389196475),(1048,999917328870465671),(1049,8191349782456284315798),(1050,122059885224090),(1051,1013429227600052418),(1052,1040449725516693654),(1053,1504258906900848657),(1054,123709890822338),(1055,13872496542762007986201),(1056,122059885076619),(1058,8486326530506415587462),(1059,684627416971264024),(1060,2250768520160596934678),(1061,1094477526070509718),(1062,136905573728361),(1063,1094477526070542490),(1064,8892402627248079315142),(1065,999920078119674058),(1066,1094496769738989718),(1067,139103120760986),(1068,1585320401323089945),(1069,999917328870744214),(1070,16175128798),(1071,131955825467451),(1072,396364601467551766),(1073,157786428899416),(1074,157236001456153),(1075,1094498968359362743),(1076,101167351906451),(1077,1071983718934585510),(1078,134156727935186),(1079,30790016974870),(1080,136905573990589),(1081,1441220604597829661),(1082,1022428728394137754),(1083,9187564047074940551344),(1085,3579064714900986707990),(1086,53332220182554),(1087,53332219740177),(1088,157234122432534),(1089,436896997308579865),(1090,139104194674893),(1091,193522167455817),(1092,130857051701387),(1093,2891802),(1095,941305654340567110),(1096,1950157048700657686),(1098,1135039063466459306),(1099,15090724729621026455581),(1100,1094477526070411403),(1101,1585335794821431325),(1102,2809878),(1103,48384350765078),(1104,1121530463943065810),(1105,1035929081647349934),(1106,396364600662245398),(1107,396364600662482970),(1109,134706483708114),(1110,9335115473417257050290),(1112,139104530219195),(1113,16309305554),(1114,16309346514),(1115,157236001693722),(1117,136905506963639),(1118,1139547611298758872),(1119,226505905635416),(1120,71939646596776410226426050),(1121,74962256325246109491986630),(1122,1121530463808970968),(1123,1139547611231781084),(1124,9335174031210750476482),(1125,136905506832567),(1126,1139534415011578050),(1127,122060556353741),(1128,1441218405574606873),(1129,9335052415876789240002),(1132,1974494),(1133,53332488568849),(1134,5369282586),(1135,8929224051753341321418),(1136,463924093839401040),(1137,8818566106408933826770),(1138,999914579554689163),(1139,193528878342224),(1140,436896997980028953),(1141,1396163716999209010),(1142,134156727894231),(1143,1076485120411271378),(1144,139104530301141),(1146,9335151509363584729282),(1147,116561857282242),(1148,873796744135131270),(1149,1540287703315832914),(1150,1139547608614191257),(1151,4464634531777360658457),(1152,101167352135815),(1153,1121530462130938039),(1154,139104597016733),(1156,9187573055923462799573),(1157,1139540462862344379),(1158,9039755842973612908600),(1159,9187573055923462873301),(1160,157784281153592),(1161,1139532765811146906),(1162,999917878962077719),(1163,71938244396500788295458962),(1164,66526292623385),(1165,931027632943218496799532130360),(1166,103674724075314193145274424),(1167,7626953570371634206016490371997718),(1168,710650429112027053534472577049),(1169,139104597278905),(1171,122060555247643),(1172,122060556353611),(1173,122060555313227),(1175,999917328870269063),(1176,103366643826845),(1177,16980074653),(1178,1085498367919333575),(1179,133603213631627),(1180,47832514355250),(1181,133606502359242),(1182,1139544311555875029),(1183,1094478076094660755),(1184,139104530219191),(1185,183624683593798),(1186,2343067),(1187,16980517084),(1188,139104597278907),(1189,1067477921022230682),(1190,1094492920508293259),(1191,846844682865367743344960528406),(1192,122060556165259),(1193,139104932954299),(1194,3547158),(1195,22416023632),(1196,12618099930801560543254),(1197,995407130697097394),(1198,132506990543024),(1199,16980345037),(1200,139104395952333),(1202,1139543211641413819),(1203,139104597409985),(1204,1094477526137757862),(1205,1139543212379734217),(1206,1585335794821365789),(1207,9298240007917235052746),(1208,12212194982943049449538),(1209,183625354764368),(1211,8892375605650314936494),(1212,8966117537701804040339),(1213,9335119975917305544858),(1214,139104395854000),(1215,1121515618656944322),(1216,183625354764362),(1217,1121515617918664857),(1219,1441220604597854264),(1220,1139540462862344349),(1221,139104932921527),(1222,139104932823227),(1223,842270998262898835),(1224,12550856861),(1226,133605830877331),(1227,2343063),(1228,157233853972505),(1229,1139543211440177346),(1230,1094477525197996179),(1231,999914029798981786),(1232,1094478076094898330),(1233,1585333595798167632),(1234,136905506832571),(1235,1504334232372830282),(1237,139104932790456),(1238,139104530170013),(1239,139104530301116),(1240,13209463093723271061574),(1241,9003105600339402604630),(1243,116009685147786),(1244,846779546028163211),(1247,102816284008602),(1249,102266796220470),(1250,1441220604597764125),(1251,15089733922307694616582),(1252,14315123796898765725730),(1253,14905419607257471377442),(1254,139100771664029),(1255,133605831155925),(1256,103366643802266),(1258,133606166700245),(1259,122060556288147),(1261,133603280773290),(1262,8929021365024385925136),(1263,8966158070648139251906),(1265,103366643761299),(1266,1008906933858443360),(1267,9335052415876453646490),(1270,1008921229120831632),(1271,8486502191235264069766),(1272,8486502191231237513350),(1273,133605831139506),(1274,16309305559),(1275,1040432681274695830),(1276,71939609680754869359984774),(1279,8523364152535621886146),(1280,71939609536631984769859759),(1281,1017935575335125146),(1282,8523413698176957669511),(1283,8486511180284925698087),(1284,76473524208156399027896474),(1286,71938244450550581296488618),(1287,16913399867),(1288,16913399994),(1289,138551350526011),(1291,9335174031211019157688),(1292,56630755123225),(1294,131953878859803),(1295,138553498271803),(1296,138553499009120),(1297,133605830893746),(1298,1085464278964977830),(1300,1094505566838505638),(1301,1035945574924869696),(1302,1094505566905884838),(1303,12550873258),(1305,1818799),(1306,72846562326919316359364784),(1308,73450730043779953600913542),(1309,127558852591782),(1310,1071980969685639343),(1312,67103352950441142543122578),(1313,71939314343690258917744775),(1314,1139540461520175292),(1315,122060555919499),(1317,1139516821147680944),(1319,132506990485680),(1320,914332989407846546),(1321,72846082666534655126831298),(1322,139104597450940),(1323,1094501165637755054),(1324,999920077649698973),(1325,133606166700233),(1326,8892398124748299206850),(1327,9150422813659485626426),(1328,9150404799260976144438),(1329,1121523865061171383),(1330,1134986279256858705),(1331,1117015867252736089),(1332,106115490046128),(1333,70428415494743934782554306),(1334,8929233021562488823895),(1335,586850076478031976435410927754),(1336,9150449805020680085568),(1337,58639839069350577686372486),(1338,122056126210131),(1339,16443203759),(1340,1135033558256771143),(1341,71938244396500787288752267),(1343,1071986468854382766),(1344,136904768463032),(1345,819740354534367366),(1346,968375087236792473),(1347,15973753047),(1348,1040432681274515591),(1349,103366643826731),(1350,1094496769738989703),(1351,15089733908563463725062),(1352,999920077112828061),(1353,1085463728873414798),(1354,102816619511965),(1356,842274297670353043),(1357,1094477526137757831),(1358,102816686727318),(1359,968375087236792467),(1360,1040432681274720431),(1361,71938244446040934288015515),(1362,139100771729562),(1364,1139547611231748280),(1365,157783140196394),(1366,837749804301860979),(1367,1139516821147631786),(1368,139104396001450),(1369,1139544861982597307),(1370,139104932995265),(1371,117657945169943),(1372,963872585039691799),(1373,117659959230487),(1374,463901001410535446),(1375,9150620988537844391975),(1376,133605092442262),(1377,1396163716999208998),(1379,103366643826863),(1380,292766964819116057),(1382,134703195054263),(1383,138554707279968),(1384,133055940132923),(1385,292764765258956817),(1387,1990851),(1388,1099011913835569335),(1389,1139543210836107409),(1392,8781523980780100255919),(1394,138554707198038),(1395,123315045737123898500644930),(1396,138552827920470),(1397,1071953480082636939),(1398,133055268962363),(1399,7895909093815544946774),(1403,1121530463808970936),(1404,1121530462734844057),(1405,963856087936098331),(1406,132507124736170),(1408,136905506881729),(1412,16980517089),(1414,35738154827802),(1415,35738087718941),(1416,227053110976534),(1417,963856641651556376),(1418,53332488618010),(1422,9187523495984113320089),(1423,19193618461),(1424,16980345011),(1425,123709823795354),(1428,16175055023),(1429,1139547611231649980),(1430,16980517049),(1432,14362820694),(1433,64684283546847403920375894),(1434,139104530260151),(1435,1085497268072161425),(1438,12685074598),(1440,157242512302119),(1441,75264524651099022461124785),(1443,1441218405574606903),(1448,1288135058758754368),(1449,12550791325),(1452,12987642814170781196376),(1455,292766964282376209),(1457,29058850871),(1463,94011398602774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187434683c900d1 0x258418640698bca 0x13bc4be82bf0f52 0x21aa15fc46105de) (w 0x5ac40e8007029a 0x1ea425584590816 0x9b427584e7074a 0xb5c17784ef057e)) (q (w 0x102453c414d88c2 0x1bcc06c840711ba 0x13342678a650c66 0x1a6034866082d7) (w 0x4441f7826502d6 0x764034416b8236 0x104088811b04ca 0x5340b5827107de))) (q (q (w 0x1020b5c0410236 0x46c0d441d98b12 0x5ac0ec804104db 0x994507806883b3) (w 0x4440b581d907de 0x287a034c0410236 0x1a43688681029a 0x1bca034c0410236)) (q (w 0x1a220a6c4cf099a 0x5ae0a6868d0996 0x1a6020821100d1 0x8440ecc24d04e1) (w 0x139c0e588ac857f 0x104034825108c2 0x176c39281f2885b 0x6e4284832c893f)))) (q (q (q (w 0x132c1fb86c70b42 0x17ac35f83c905fa 0xc1f786cb0c4a 0x13bc088842d049a) (w 0x1a408d82bf0322 0x9c2001c0410282 0x1a4020824d04da 0xe02082110006)) (q (w 0x1a62778b6f08b9 0x5342cc81f30cfd 0x1a4204810b0df6 0x50408881271442) (w 0x4d404c88a304b6 0x7a44808013059a 0x2a1417781eb015e 0xc105811b038e))) (q (q (w 0x6443af40698082 0x104c48187e4824f 0x71c0f58099019a 0x46c088820b03a6) (w 0x2404057801284db 0x1c0c47c42bf83d6 0x1a4136432d83da 0x2884020800304b6)) (q (w 0x1502034c04104b6 0x4d40bd82f70a0e 0x102c0f4815f103a 0x195425581cb08b2) (w 0x139c1df83a50f52 0x13bc23082d709d6 0x9c417781910282 0x9b609a875e82f7))))) (q (q (q (q (w 0xb5e0f581e90132 0x1a40a082710322 0x104e02080030416 0x298c0f9814d0cfd) (w 0x57c2968477036a 0x16641f7819102fe 0x42c29086fb0f06 0x2640668a210236)) (q (w 0x46c10581ed065a 0x260c205856c865b 0x10b61058af71206 0x10b2260cafb0cfd) (w 0x1302216c1cb036a 0x148c3b6810903e6 0x13242a081808993 0xcb409a842d1442))) (q (q (w 0x444177817b0826 0x1a408d82710322 0x50402080030416 0x9c408d81a907de) (w 0x104001820b00d2 0x4d43af87da80d3 0x7a448087b90132 0x6440d8817b83d6)) (q (w 0x1a43f1824d04e2 0xe02080030416 0x48a020c13309d1 0x422034c271034a) (w 0x133c375432d8982 0x5ea216c6870827 0x6440d881eb0e12 0x103c216817b84e2)))) (q (q (q (w 0x5e4001825b00d2 0xa5c37144c187e2 0x1302270c53f0993 0xbac39144c1840a) (w 0x974274849b022a 0x5e40018a670dda 0xf74275846107e2 0xde4345450784ba)) (q (w 0x8341f785068a17 0x602283c4c103e2 0x146e28485251682 0xbf42fb83790bb9) (w 0x2ad40ff83f507ee 0xfc40bc80030352 0x97413881150b42 0x141c13881910a36))) (q (q (w 0x1a4a12ec4c104ba 0x2412260c54b07de 0x1a6a283c1cd039e 0xfd4294c3bf128e) (w 0xde44d5869e8a57 0x1bec2cc852b06c2 0xc12e86030982 0x49428383f102f2)) (q (w 0xfc40bc800304ba 0x1306285860084bb 0x299a283c54b0c29 0xcb2285c3f107de) (w 0x2bbc365432d87de 0x1494196452b87de 0xcb629583f50b42 0x1334295c54b0c01)))))) (q (q (q (q (q (w 0x141e2d085250a0e 0xcb2296c0a11101 0x5e4001850b0a0e 0xf24318450787e2) (w 0x298c0e58b428a73 0x146c2d0454d9206 0xfbc2f5451b8322 0x13342f2455785fa)) (q (w 0x4542d9c2fd0b63 0xc28583f914ca 0x16fe08a83f102f2 0xd842a683ef0d89) (w 0x29922abc55707f2 0x183a2d9c3f90b66 0x16cc1b0836b0a9a 0x155c1f881790006))) (q (q (w 0x9c408a851b0b7e 0x133c308451b840a 0x1a4508454d8c02 0x5e400182050a36) (w 0x5e40bd406987e2 0xdac365406980d2 0x14e437a417b8c2a 0x1a610280688a37)) (q (w 0xe74147846914fd 0x108c57b843906aa 0x7ac4518903098a 0x13bc0e381d3167a) (w 0x1a41f881790006 0x1a341e4861c86ab 0x2fc0468497029a 0x142c19683f50682)))) (q (q (q (w 0x141c1f881790006 0x71c0e981eb1202 0x9341aa806904b2 0x1a2a034c20500d2) (w 0x8940c1414d899a 0xfc438383f4865b 0x1a41f386a086ab 0x264430f442384ba)) (q (w 0x218c2a545078792 0xfbc349850b86d6 0xfc40bc80030c06 0x97403486a10a0e) (w 0xbac39440698846 0x108e12d8b2a84bb 0x25a41a884251175 0x219a283c4f1041a))) (q (q (w 0x2244ce853988a2 0x108a2abc0bf0baa 0x16da2d9c4a30266 0x13822dfc26100d2) (w 0x1a41b585bf11b2 0x118453f44e184c2 0x10243a1461788d6 0x188e00f884a8c43)) (q (w 0x2362325c20d0259 0x24a328c26100d2 0xf7452c82351226 0xa44f7409381d2) (w 0xd5232ac1ed06be 0x34c1df81070e4a 0x125a1aac3bd076a 0x23bc4e74657839e))))) (q (q (q (q (w 0x3bc14e83a107ae 0x2b041af835b13de 0x2b5c2db865703c6 0x295a32bc31d09e2) (w 0x5e413080690b6e 0x8341f886568d77 0x98403486bb15d2 0x1af232bc4e1018a)) (q (w 0xd4235dc67d099a 0x195c37ec2050b6e 0x195e130806902f2 0x1bd2381c2fd0be9) (w 0x1baa38cc68b099a 0x5aa392c6ef0996 0x5e409646578cae 0x195c3a0c2050e63))) (q (q (w 0x132c36546578b7e 0x195618e86548e87 0x23e23a9c25b102d 0x228c1aa83b7009e) (w 0x264211831d0f12 0x16641fa83bf0176 0x5e4362810b0df6 0x1d5604c826100d2)) (q (w 0xc744f9844f06a9 0x78c04c80c50d8a 0x13840628755041a 0x98403484f10ca2) (w 0x1a1a270c5bf0cae 0x1384101475590be 0xd7c15c83a08407 0x81410143a186b6)))) (q (q (q (w 0xfc42ce87068407 0x314101820506c2 0x228a101c6510cae 0x16641fa83bf0ea6) (w 0x5e404c810b0df6 0xfd41b885a089c3 0x96c53483bf0322 0x7ac0f681350ea6)) (q (w 0x1bc21b8c20509c2 0x1c1e26084e1899e 0xde4383820d1355 0x195c062837106c2) (w 0x2502101c5bf0406 0xdc6128874708a2 0x80e10185bf0e81 0x1852228c1150bf5))) (q (q (w 0x177232bc601099a 0x2bc434445188a2 0x149450e81088bbb 0x1c1e17583f90b42) (w 0x6a23a0c6511421 0x80c307475382f2 0x82c50b47758ca2 0x195605b86548f67)) (q (w 0x124c13f87a90845 0x128c3d984390842 0x1bb4210c20b1552 0x1a4278877511b2) (w 0x972211c74104c2 0x1424196425d8236 0xcb61fc85a11116 0x4d4196811b05d5))))))) (q (q (q (q (q (q (w 0x82c12e809903da 0x1b1212ec6510eea 0x1944211825d06d2 0xcb6105865484bb) (w 0x1a4196825d0d0d 0x16fc328877504c2 0xcb6267868684bb 0x97612e86510859)) (q (w 0x13c2211c4e10d15 0xad610582b50842 0x5e430a86fd08bd 0x974101826100d2) (w 0x10860bc864a8407 0x1cc222fc9370025 0x974101820b0b7e 0xf403e80de8407))) (q (q (w 0x57c06980ce81bf 0x6440d88aaf046a 0x80c12e82511496 0x21740964203840a) (w 0x183c1b586c484bb 0x18041b5867e89c3 0xe8447189ce8b7f 0x2a32328c31d151a)) (q (w 0x11b4183465587de 0x1cc62778a42860f 0x1c22152c4710549 0x11d450047098116) (w 0x24e12b80928e83 0x17ba3bac3ad046d 0x132c3bc45ef88e6 0x1ee617e82f08f67)))) (q (q (q (w 0x29a2188c28d0621 0x27ba3edc25b0352 0x2b3a328c31d0ca2 0x133c34047e58406) (w 0x185453c853e8fe7 0x1bac26585b7101b 0xdbc2c5481395ca 0xe4c4098ae50b17)) (q (w 0x132c42e880c9027 0xa5c37248179026 0x205c308853f10ba 0xe4c572858b1026) (w 0x93a2c5c7e5023e 0x81445147e581d2 0x13344f286810c42 0x80c2c581790dae))) (q (q (w 0x204e14b86848c43 0xd2c53c84cd0dfa 0x11c4085851f0f2a 0x2ae240bc4f102f2) (w 0x28430a84cd0dfa 0x1bd41b786149087 0x205c37e8a5f099a 0x188408f81791086)) (q (w 0x1bf433f46218b16 0x5e431086cb099a 0x24c091458b8b16 0x292c12e81a88127) (w 0x162c0bc80930416 0x299c50c860a8127 0x16dc36780930236 0x1b4c3f982030d7e))))) (q (q (q (q (w 0x23643ed40938406 0x24c090858b02f2 0x97626785e48127 0x1b42310c4cf0c01) (w 0x294237ec20311b2 0x12641db83b50382 0xc4c1e883b5089e 0xd3414b86e6902f)) (q (w 0x147c3ca88171232 0x1b1430780a10216 0x47c46c85b706e2 0x24c27886fd0232) (w 0x11c432540938b16 0x1b4c26784f10d02 0xdc6101809302f2 0x5e436b85070339))) (q (q (w 0x676101809306e2 0xdc40ce82b50b65 0x24a0cec093041a 0xad62db816b0842) (w 0x4840498ab50fb5 0xad60bc82b5033a 0x28421b8c77312e5 0x24c15a850711b2)) (q (w 0x9fc249442182f2 0x119422283950a0f 0x167425183ff09ca 0x83415a842109e2) (w 0x19fa049c19d0126 0x136c351419d94be 0xad60de8012841b 0xffe33f83690d01)))) (q (q (q (w 0x24c210ca330281 0x1b5c1b486ca8127 0x162e26586ee89b7 0x81454d8a9f08bd) (w 0x24c39281bf15ae 0x117e14989148127 0xc7406188370e59 0x1bbc049819a8b67)) (q (w 0x9bc096409391b2 0x28cc049825114d2 0x66e5688680825b 0x50410181a90242) (w 0x24c12d812d14d2 0x29a2049c20514ae 0x28cc049412d84b6 0x192e26786848127))) (q (q (w 0x1bb436283690da1 0x1bf6267868a8cff 0x108c1b48aed07fd 0xffc34547db8336) (w 0x16dc46c8092902f 0x210e1e883b48127 0x2fc008808914e5 0x7a40c2823290bf)) (q (w 0xb341aa48638362 0x1645754869863a 0x125c19d83a090d7 0xc844bc81c10172) (w 0x21e60a8884a8643 0x1c9427884730aae 0x280c23445579422 0x3b4166816908b6)))))) (q (q (q (q (q (w 0x2e442244698816 0x11a42d14725837a 0x28cc2ab872508d3 0xc8449b85a28e4b) (w 0x1c962ab83f10e4a 0x1944166809906a9 0x1f9c18e83210b46 0x1c942ab816b07e2)) (q (w 0x2bc0a883f28643 0x28cc190846902a3 0x24dc56b801286ab 0xd54278847302a2) (w 0x8d20a8ca110642 0x5bc0a842b5856a 0x5be05b8b3282a3 0x3b4190c0eb0b45))) (q (q (w 0x1a720a8c15106ab 0xd6c5984469899e 0x15322abc36106d2 0x153604c80b710d2) (w 0xfd42cc879b11f5 0x2cc433f8313077e 0xb3441583bd0772 0x1a1c1f884cf0dd6)) (q (w 0xdea328c6e302a2 0xfe41fa82f90786 0x1b6c3578641161a 0x42437d8599047e) (w 0x15343aa89ee86f7 0x2344443837b0cfe 0x42437d855d0b32 0x34c073862d047e)))) (q (q (q (w 0x1a6c0a083f10ca2 0x39e0a886870126 0xef41bdc44f09e1 0x1bac0e083230932) (w 0x15362d18687099e 0x8fc3c681f103d5 0x38c24b862d0936 0x2442ab84cf0dd6)) (q (w 0x168c2a6808f0112 0x1a1c049869b01ce 0x59c44440e782a2 0x39a2a6c47302a3) (w 0xc6424b40e79466 0xfce05c83f28aaf 0x21aa328c3dd076d 0x39c376472588e6))) (q (q (w 0x21a6087861481cf 0x39a15ac9b90569 0x1334409488991b2 0xf2430f481394f2) (w 0x24424c488d8d42 0xefc1da4893811e 0xb143e748a38626 0x22b605c8ac09153)) (q (w 0x22be145846511e9 0xd622abc4a90aad 0x27c245cc27f04f6 0x243427548d18172) (w 0x23361be88cc91ab 0x2caa46bcaa50c2d 0xd62438c4a310e2 0x1ac414848dd856e))))) (q (q (q (q (w 0xba6174845891c7 0x198a114c2290cc5 0xd72477c699157a 0x13d2479c023003e) (w 0x129c46248f583fa 0x240e17e8b14918b 0x1d322e9c2e30ba5 0x1e4c0834905853a)) (q (w 0xc1e0d18306920f 0xaa486c461149d 0x24444404913826a 0x44405e4911847e) (w 0x1e76588879c922b 0x178a3a5c74b0d35 0x8d2492c5f1027a 0x384009492d8372))) (q (q (w 0x8f450640e181ca 0x1cb2072c2670322 0x19c24b1c3350672 0x42a4b4c6e3027a) (w 0x25d604f87938f26 0x25d2072c0e504d5 0xc2c03a4979827a 0x2684026874680eb)) (q (w 0x1d1e11e8766809b 0x26160d88a2f03d5 0x79c009801f031d 0xa042834993837a) (w 0x16ee2dd83468a0f 0xd3210dc13d0435 0x24e4337499d8f2e 0x1e1c41049a98d86)))) (q (q (q (w 0x26e60108152936b 0x17d222fc45f05e5 0xddc2b949bb821e 0xfbc468437386e6) (w 0x2346555810a86ef 0x26f6003800d017d 0x1e619780790ad1 0xf400c81550fed)) (q (w 0x4240c0817f00fa 0xf629285090216 0x27ba197c46d10ed 0x9a22b4c0090baa) (w 0xf62b2826b007a 0x20fa2eac00d14f5 0x1bec388855d101e 0x246a3fbc2010a3e))) (q (q (w 0x147c37d87110aba 0x21de0e781ea901f 0x172c48dc5250ead 0xb244bf49c1897a) (w 0x274e46c86ea939f 0x6ba259c4b309c9 0x1a72250c4a10a92 0x16943784115822a)) (q (w 0x1b4c1b08a6d06d2 0x15261f786c689cb 0x169644d8a950c5d 0x184453680a10e4e) (w 0x16924ecc1650da6 0x1696269816b02ca 0x1bc410787f5098d 0x1b1c0b2836106d2)))))))) (q (q (q (q (q (q (q (w 0x102c0a849e187de 0x1f8c4fb859713cb 0x1a724f4c4ef0e8a 0x27a40f8820b10e6) (w 0x159404c8a950c5e 0x27842d285a10e4e 0xfbc0b286c713b2 0x82e1f884d302d6)) (q (w 0x1d9a2d2c165145d 0x1d0411e869d0322 0x3b420582370b9e 0x27a42cb809902a2) (w 0x1ad42d287450fc6 0x15c20a8c16509de 0xa5442c83c70786 0x54430880a10e4e))) (q (q (w 0x27342b586c70c5e 0x1bcc35986dd07de 0x1b4c0b282190416 0x251c375415187d6) (w 0x5440b583dd0417 0x13a41df876e8787 0x73c0e686110de2 0x18421e3c2070412)) (q (w 0x1b942ee82971106 0xf1c39887410b2e 0x139443f85f510d6 0x1ad4096869d0faa) (w 0x1b4c1f786c709de 0x18bc06c816b07d6 0xf0e0a886890786 0x364229887f13b9)))) (q (q (q (w 0x6441df83dd0c5e 0x1b4c1e184e50416 0x5ac1f783eb0d8e 0xd220a8c1510d12) (w 0x6f44c7420b8f36 0x1a60348694837b 0x432070c0e102ed 0x36416a4177933a)) (q (w 0xf1e25788bc8787 0x8a2229c2c10989 0x11ac39b422982e6 0xcde19b881089cb) (w 0x279c16280d30afd 0x24ac17a456b876a 0x14843ca8773069a 0x15c62ed80ad0a3e))) (q (q (w 0x1a5434085d10c4d 0x19f426786b48e4f 0x118439b8a448e63 0x12bc51784c68e6f) (w 0x230415b84268e83 0xdbc0508348856f 0x99c3878864884f 0x125a387c5650a4a)) (q (w 0x9c23eac1d3038e 0x422431c24d10c6 0x734540470d8e1a 0xc96109832490cb) (w 0x126245ec11f0005 0x6e420382350762 0x62c4dc81889183 0x26fc1d884969257))))) (q (q (q (q (w 0x9940b281b90fea 0x26e60af88d0931f 0x273631281f51625 0x2aea4eccabb0f25) (w 0x276433449dd8236 0x278655d81de93b3 0x3924c7c98f1465 0x14c2072c16508e6)) (q (w 0x1d02298c4650592 0x14c60b285311306 0x1d0612a87f509cd 0x21ca4f4c1651561) (w 0x12d434987a50e2a 0x11bc0b2892a8e2b 0x2b94230874093d7 0x1d06362826502ca))) (q (q (w 0x29142c981a71219 0x644217871693e3 0x1e944f8847d08f2 0x1a4c35284af0d92) (w 0x139c275833d0936 0x99412a86c508c2 0x1b14235874108f3 0x100448186be8e2f)) (q (w 0xc09149f1877e 0x27c440e83e10b6e 0x2a942f580d301f6 0xa7c52581cb034a) (w 0x118438b890b1566 0x1b143a086a504ca 0x9244e643e18816 0x1c5e334826904d6)))) (q (q (q (w 0x235a1f0c3e115c9 0x206455983ad0396 0x2b94230845508f2 0x9941f087410d8a) (w 0x125a1f0c6c508d6 0x13a40dc892d0756 0x95413283e10956 0xc278447984ca)) (q (w 0x4bc2b785468e83 0x77c20d807f035e 0x26cc2a3c13d03b6 0x20762d3878b0902) (w 0x1024436856d0b55 0x151c36145ab886e 0x10bc24086a50b56 0x21cc2ae85a70f16))) (q (q (w 0x189434986cb0432 0xe643a045ab84a6 0x1e940fa84c70c12 0x19a434985ab03e2) (w 0x994362847907c2 0x22f427845ab82f2 0x99412685aa91af 0xe6444d86be8b57)) (q (w 0x7d4263860906c2 0x11e436586690f4a 0x263c1f0492d8d26 0x1b1423585ab0282) (w 0x4f44d945ab83a6 0xfac3e3498f8ca6 0x12fc533898f13d6 0x241c083851f0e22)))))) (q (q (q (q (q (w 0x6e43f781cf01a6 0x9c40f882111576 0x99436283e10cd2 0x263e36485ab085e) (w 0x21cc40ec81d0ab9 0x1b2c1f082190cd2 0x1a4c217826508f2 0x17ac40e880a9367)) (q (w 0x19a44d98625021e 0x10bc13283e10432 0x202c2f5481d8d26 0x172c3128565021e) (w 0x1b2c33484bb0e2a 0x1c56349842f08f2 0x12ec405c9550b95 0x2aec3b2826709ae))) (q (q (w 0x1b2421784790d96 0x207225dc7a50d26 0x12ec38a849b0372 0x1e94364826507c2) (w 0x5042378ae08977 0x1a944c784bb0e2b 0x12ee2d582650d8a 0x15142b289c904d5)) (q (w 0x1fc2a381af0b5e 0x1fe09e81df03b6 0x9ac0edc2ad025d 0x1e2c399855d0836) (w 0x18f4360807f0a9e 0x2a4203fc13d0432 0xc31285d30592 0x131c57c892d1306)))) (q (q (q (w 0x1b1423582650d4a 0x101420d85ad0eda 0x98409e8179069e 0x1fc0f881f50c12) (w 0x120421784bb0f9a 0x1fe132866907c2 0x7c410b855313c1 0x1a4c20d82710b5e)) (q (w 0x129c1a7807f080a 0x4f42d5842f07c2 0x1c5425d87cd0cd2 0x16ac13286c50d4a) (w 0x85e0dc8ac680ff 0x5f42a085231289 0x1024460417d827a 0x57c0be86c310ba))) (q (q (w 0x19a40dc8233046a 0x16ac13286c507c2 0x50203fc07f0322 0xf842d5807f042e) (w 0x1bec3ad407f84ca 0x64411e82690aba 0x1a4c1f082650372 0x6e456386c50342)) (q (w 0x25da10bc26507c2 0x5f4130c6c30812 0x6e4119823502be 0x1b141f08669049a) (w 0x194c0c8807f04ca 0x984362417d842e 0x98610b807f07c2 0x1c7c1308a8b0e7d))))) (q (q (q (q (w 0x19a40d387170aba 0x64413284790d96 0x5f434982170ca6 0x69c11e875c834f) (w 0x4f40be86930322 0x85c329866904c2 0x5f613283e10372 0x1d720d3c3eb11b1)) (q (w 0x276210bc13d0332 0x17ac087860903ea 0x3a41278693042e 0xfdc26c83c90c4a) (w 0x1684235847f05ee 0x99436284790d96 0x19a409e817d00fe 0x8ec0af8182842f))) (q (q (w 0x93e2848525128a 0x19a409e8265042e 0xc6c4ab83b4842f 0x11fc51a82f70802) (w 0x93c2c1846b07d6 0x6e410b86bf0d4a 0x9941f086c5027a 0x85e334817d00fe)) (q (w 0x11fc3528409056d 0x5f410b86c308da 0x85e36283e100fe 0x11bc0be807f0689) (w 0x99410b86530d8a 0x62c2ea805c849f 0x1fc23783fc84c3 0x85c329817d0d8a)))) (q (q (q (w 0xc443fe83ba855b 0x12c2488b29055a 0x9844df874f1012 0x11ec570847f05ca) (w 0x11bc0c58021049e 0x11e403f8165144a 0x5f436286a507c2 0x1fe13282170ca6)) (q (w 0x5f61b183670ae5 0x62e2ae85c5072d 0x198210bc36b07f1 0xc1441e424f899e) (w 0x9961c188cc84c3 0xab61da8a51076d 0x56a15bc0ed0b45 0x1ac415a415b8362))) (q (q (w 0xc8215ac15b028a 0xad40ad81b10f6e 0x6c40f7415b828a 0xdbc29f415b82b6) (w 0x63c02c81aa856b 0xfcc42f42e5831a 0x8c2188c15b003e 0xc440098163008e)) (q (w 0x78c0f286b1003e 0x79439e81cd02b6 0x99a0b1c20702b6 0x58c0f441e38dfe) (w 0x58c0a282b682c7 0x6c40ad81bd0476 0x63c023899282b7 0x5940ad416383ce))))))) (q (q (q (q (q (q (w 0x2e405d85a282b7 0x1a2c0fb867883cb 0x8c6102886283cf 0xd2c1a683290629) (w 0xc4606c862e856f 0xc56067821f0e09 0x342190c1651525 0x97c2754035806a)) (q (w 0x1184343434587ba 0xd161a289d3099e 0x13a21b3c1cb1565 0x2cc0b743978fea) (w 0xf861bc85c682df 0xd9e1b384610351 0x20fa067c15f019d 0x20a452a43f392b2))) (q (q (w 0x122c2ec43fd92ca 0x119c2084401890a 0x26742ed441b827a 0x11842724467815a) (w 0x11e62398a3c88df 0x11ee00183ef017d 0x1b5c0bd880d0d95 0x12ee11e8236890b)) (q (w 0xbd2270c4e10da1 0x1b42291c10b0f96 0x24cc091454785d6 0x11ec5b78a988a9f) (w 0x4d448082310282 0x6c40f5809903d2 0x102c22b4231840a 0x72c0f48aa1030a)))) (q (q (q (w 0x13bc255829f025a 0xe8c249445789ce 0x115e12d845688f7 0x4b40cf82eb0cb1) (w 0x96c3de81ed0132 0x8140f48b21077e 0xa0413e845c85d7 0x29ba2d7c4ef0b57)) (q (w 0x22404281d509be 0x6cc2ee81eb0246 0x12ac4f240858026 0x48a0d9c4ef09d2) (w 0x137c0ea80fd0196 0x104a065c1eb0366 0x21434380cb036a 0x5140a381850b5e))) (q (q (w 0x4b43de819f05d6 0x8c422b825b040a 0x32e0da87fe810b 0x133436b840f0335) (w 0x1b5c12d82310d02 0x3f61188681099a 0x7ac0da808502d5 0x51610280fd0462)) (q (w 0x61634284cd0dd1 0x3f411880851421 0x33407f40858342 0x197c19283ef0636) (w 0x336118816b1196 0x1bec2cc81f315d1 0x1f544db886b0216 0x3f411884ef02d6))))) (q (q (q (q (w 0x4b41388259167a 0x8140a28099010a 0x2140968145019a 0x72c16b408587de) (w 0x96c0968a550322 0x287c04282050282 0x8c40a082030d02 0x28c1a540cd810a)) (q (w 0x4a07fc36b01fb 0x1dd4590412d811e 0x24a0a2c251155e 0x9c425419b87d6) (w 0x8431141b38052 0x103413f8866840b 0x96638482318026 0x6f60de808d0a71))) (q (q (w 0x6fc0f581cd1341 0x11cc212887885af 0x6f40f782d71126 0x25820dec1bf0012) (w 0x3b42cb42eb87b2 0xda41fa440f81d6 0x10963cd89588827 0x115e146831713cd)) (q (w 0x96226fc2970ae1 0xc7405f404d809a 0xc6c24b42598646 0x249c17a45398952) (w 0x163429287730212 0x24c22b8c3470b22 0xfbc39c459784ae 0x174e2388a2c8b5f)))) (q (q (q (w 0x17722eac7210725 0x241bb45d9840e 0x17762358afc86ef 0x1cb22f5c28b1209) (w 0x22e453546239172 0x196614689628ca7 0x16ca0b1c22f02c5 0x1ea42b545b387da)) (q (w 0x19a625a88888ad7 0x115a360c287115d 0xa2432c445787de 0x15a605c85688cb3) (w 0x2c32361c3870ca9 0xe3432a46ff8332 0xd240ba84bc8e13 0x1c5614b846682eb))) (q (q (w 0x774198807b0941 0x28c0fe8803018e 0x16442a9851506de 0x82a03dc79b0b8a) (w 0x171a105c55d06c2 0x644136433186d2 0x12861f58a5284db 0x24a38bc1fd0b8d)) (q (w 0x80c36840cd819a 0x33404980850282 0xa5c29140858336 0x169c40984188127) (w 0x1804100868a819b 0x24006805c8337 0x79e0f386608407 0x19c434d81f70dd9)))))) (q (q (q (q (q (w 0x1874124868c8e43 0x1d14009472d8fa6 0x19ba39cc2070bb2 0xf6440c475b815a) (w 0x266a3bac16b08ca 0x5ac35a87a585d6 0x266c34347b78dd6 0x133c33e816b0eea)) (q (w 0xd140b547758f6e 0x14cc0aa8142868b 0x154c27e88eb03c2 0x88c06d82970532) (w 0x1cd443d85a101ba 0x190c35980ad07f2 0x295421640db899e 0x12bc3ba89ab039a))) (q (q (w 0x11a433c414382d6 0x50c4cd87c882ab 0xa6621d828b050a 0x50a216c9c30ced) (w 0x204c2dd4469894e 0x141c3d44533830a 0x1d4421f45bb8946 0x16ec0a1477590ca)) (q (w 0x1ef60e287608f6f 0x16b42c784e1068d 0x101437182970832 0x2cc418982150866) (w 0x10bc15d84390f7a 0x10e60a187c90b3a 0x15942cc83f50e4d 0x1832393c5910f36)))) (q (q (q (w 0x23ec1a4866f0146 0x262c3de83130e4e 0xf441df8143064a 0xb04598813303e2) (w 0xd8452d839b0712 0x50c25188d90872 0x10e61ee83d10f6e 0x17e2160c2c10b39)) (q (w 0x1fac1a645b18b62 0x1b8426686828e4f 0x102420c81848f6f 0xb344a647c9880a) (w 0xf0e0d683c28f97 0x10e646c84391421 0x1a1c2fec5fd0285 0x1ebe3d788588f9b))) (q (q (w 0x296c32b8ab91026 0xefc3e683610736 0x28840a183ef1662 0x10b21cdc43907d6) (w 0x4d404c80ad03da 0x204c10a841f0696 0x115449d8405030a 0x1664173879b0b4e)) (q (w 0xce41ce83f50522 0x2cc427783bf06c2 0xe6c1d2814307de 0x10e41f58a210cfa) (w 0x2b4465842c85cf 0xce60a183ef1662 0xb9e1738469098d 0x2cc432b85bf0f5d))))) (q (q (q (q (w 0xfbc1df82e7042a 0xe8c19c83eb1442 0x10d44b742e78872 0xb9c40982a50812) (w 0x2cc427783a50736 0xa960a1843907de 0xa942dd82990d0d 0x1ef42ce42998286)) (q (w 0x260c3de8132854b 0x128c28383ef054a 0x10e41d183d907a2 0x71409942a58286) (w 0xfbc1d1849707d6 0x22fa173c4390286 0x131421780cd819a 0xefc1b082e7042a))) (q (q (w 0xfac51083ef1662 0x21b40c2847b080a 0xa9421c83a30286 0x10bc0bd80cc85cf) (w 0xb9c26384c3042a 0x11ec4368405030a 0x50c1f78b31077e 0x28841d18299099a)) (q (w 0x129c152843907d6 0x213429940cd8286 0x204c22387c88533 0x10b41a780ad0812) (w 0x102429942a58286 0x232c45d8313080a 0x129c262842f054a 0x1f242b642a58286)))) (q (q (q (w 0xa92173c42f087e 0xd841c68b31042a 0x129c45d834e854b 0x10b420884208673) (w 0x13142c682090e66 0x14cc0c2842f11f6 0xc4c19c84050812 0xa3c1ce83eb0186)) (q (w 0xd0425383610516 0x16d2145c143054a 0xbf401681570a1e 0x7c41fc80c9052a) (w 0x10bc09c813f098a 0x1ccc2cc87c9083e 0x16442c6879b0a2a 0x1edc25a80a301fe))) (q (q (w 0x614253865706c2 0xa941a089df1026 0x1aec14583951442 0xb60a18339080a) (w 0x232c10483130531 0xce4202802d085a 0xa2c4ef84a706c2 0xb635d83410286)) (q (w 0xb459889cf0b5d 0xb635d80cd0286 0x23e4044840d0931 0x18d4166835b076e) (w 0x55e1f785af063a 0xa2e01685fd1421 0xa3e0a1837b1165 0xa3c18d828b0521))))))))) (q (q (q (q (q (q (q (q (w 0xa3e16486bb0286 0xa6601685c30285 0x2282152c43b1421 0xebc1458291094a) (w 0x1aec01682c9051e 0xb9c148428b8286 0xeec39984350636 0xd2c069858d1422)) (q (w 0xdac14580a11106 0x1aec01681571662 0x195c5108143019a 0x1334319428f854a) (w 0xa3c14c42a58c3a 0xc6c5298a10851f 0xb414783eb076a 0xa2c0a180cd0d76))) (q (q (w 0xa3e20483388517 0x52400942999026 0x2cc414c828a85cf 0x33435d802d02ae) (w 0x89c0a1428b8286 0x1dd2016c28b005a 0x11840e688650582 0x33401688c71656)) (q (w 0xa5c3ad402d8286 0xb92066c349068e 0xbec573414382ce 0x3da0e6c3f507f2) (w 0x195459840f78562 0x2862145c36106d2 0xdbc0c5429986de 0xb0608f8aba8317)))) (q (q (q (w 0x248a172c11d0c1d 0x3dc1fa4339839e 0x1664134826707ee 0x147437d85190aba) (w 0x32c21140f7847e 0xfbc364852d0c26 0x1a2c06c81070132 0xfbc598423f8c62)) (q (w 0x36411f8675116e 0x28e211fc6310d16 0x16aa1a7c00907de 0x39623980e502ca) (w 0x1e6c3c584870691 0x1a54587868086f7 0x1024449438d8c4e 0xbf41b885208737))) (q (q (w 0x99420143718216 0xfbc34886a10eb2 0x12744e043a58d2a 0xfe417b85950d42) (w 0x12fc217869b06f2 0xde448d85a10b96 0x180c11486630d3e 0xeee2ca869a875f)) (q (w 0x1dea03cc2b300f1 0x2cda159c0b1016a 0xbd434d8a2b08c2 0x1a7c4d2802c87b3) (w 0x15ec2cc841f8826 0xd0446d85e707b2 0x10862388a2887b3 0x25cc1b082e10d25))))) (q (q (q (q (w 0x424290877310fa 0xfbc18e892e8847 0xed41df841e8873 0x1a7c425802c883f) (w 0x23ec23383690cc6 0x180c001841f0626 0x16c4c08883058a 0x166421182fd0bce)) (q (w 0x148437d87950ee6 0x1a4c00f81090a3e 0x108421c8a2b0d32 0x107e1f880210046) (w 0xb1c21fc54311f5 0x29c20bec57902fa 0x15f43ca88fb005a 0x3740be82f912e6))) (q (q (w 0x198c4258679138e 0x18ec347869708ce 0x42c1a183f482fb 0x160c2bd85250b32) (w 0xedc16283bf05ea 0x179a223c313077a 0xdc401680030bde 0xdac1a1869f0c06)) (q (w 0x238222ac3f106d2 0xc02d85e705fa 0x111c22a853f0c06 0xfc420f80d302fa) (w 0x1a64349801f002a 0x8c21084391456 0x8145a8417d8042 0x13342c186790a4a)))) (q (q (q (w 0xedc162875905ea 0xfac21c8693077a 0x13343ac42058d2a 0x212c33c8571083f) (w 0x1a541f584670cc6 0x212c1e980ee888f 0x229c1628663076a 0xc4c10280d30f9e)) (q (w 0x1a4c010801f088e 0x111e34a83eb0872 0x155421785671361 0xb3c158883d0586) (w 0xb144b983b505ee 0x14843e785a90ee6 0x81408580d30a3e 0x120418983430652))) (q (q (w 0x7434786970d22 0x1a541f586990d26 0x28ac0be844706c2 0x8401184210872) (w 0x1f3c1e989288563 0xfac10280d301de 0x128434d42058d2a 0x81418d841f0d22)) (q (w 0x119c331884b0cf2 0x1a5422383610562 0x1a4c00f8a2b02fa 0x8401184210872) (w 0x11c071877a8043 0x5f63a789be81c7 0x84348805f07ce 0x12c32886a1040b)))))) (q (q (q (q (q (w 0xac601080e3077a 0x198c44488990059 0xd040108a2b08ce 0x291c1e98695082a) (w 0xac418983230ef6 0x25ca071c02101c6 0x14841638773059e 0x15e406c8b1f0f9e)) (q (w 0x5dc05380ab09fe 0x187c31d868f01b2 0x213c233866282ef 0xc4c51581770cf2) (w 0xe4024804b077a 0x12607184150682 0x1a843ac83d90f51 0xef41df82c5040a))) (q (q (w 0x1243bd8323076e 0x1a7a024c0210d22 0xb41df87590826 0xb142cc89d7099a) (w 0x19e458f87cf0df6 0x187c20a83411456 0x11c3bd80eb0ef6 0x84071804901a6)) (q (w 0x19e44be8a128093 0xbdc34d80eb0346 0x108c3bd805f00ba 0xfac34a80d3008e) (w 0x38e20a80210552 0x13340d1897d0d41 0xbf434d80030bce 0x220c211860305ee)))) (q (q (q (w 0x28ac1f5869501b2 0xeea0bbc341082a 0x10644b9842f05ee 0x148409785a90ee6) (w 0x14bc44b856f0a3e 0x18ec34786a109a2 0x4be1a084151456 0x179c001805902f9)) (q (w 0x25cc42c82fd0c06 0x148437d87730b32 0x81634a80210d22 0x42c331809905ad) (w 0xf2410242b18bb6 0x5dc33c82b1025e 0x1a54240861f01c6 0x8402482a907d6))) (q (q (w 0x382024c341082a 0x84348867904a6 0x1a841ee89ac81c3 0x12602480e1099a) (w 0x1dec19188ab10d9 0x1a6423884091012 0x2b02024c0210092 0x27cc3bd808b0736)) (q (w 0x8423884091012 0xa9a070c0490d26 0x84023877b0112 0x124349831d07de) (w 0xf841d240e381c2 0x126c266869f0452 0x180c24b8679005a 0x23e415e817d115a))))) (q (q (q (q (w 0xa4402f877b0566 0x20d402583bf0cb2 0x38c560882b076e 0x1a4c1f7831d01c2) (w 0x8601086910092 0xa42024c24d13b5 0xed202fc9d514b6 0xc7418689ed05c6)) (q (w 0x66401e40e1857a 0x1ba4124862a81c7 0x5de1b48346825f 0x3fa0bec6f711fd) (w 0x52421442058526 0xdfc18c862284a7 0x188a146c3ef051a 0x11cc44a42a791ba))) (q (q (w 0x200436342b182ca 0xb8e4dc86188567 0xb8a186c3691135 0x9c43638191015a) (w 0x21433986eb1002 0xb8e0e281c70cb6 0x1ac03982931225 0x64430888830ebe)) (q (w 0x2aec06086d30246 0xfac13888bd0d8e 0x7140e3865b07de 0x103c07480d3010a) (w 0x16dc372407385c6 0x140c0f0813d0183 0x19cc04f89990a3e 0x1c0c1fb4329810a)))) (q (q (q (w 0x1bcc37d83c90b32 0x46c36983670212 0x196c1948611023e 0x3a431780d3035a) (w 0x714138807305c6 0xfac0014073838e 0xca645e89d285c7 0xaca1a1c0ad0d8d)) (q (w 0x14942a5436794da 0xfd440085a10d8e 0xf244b286f286ff 0x1b4c1b3837f077e) (w 0xd9e19486eb0c22 0x257423f8a5d0dc9 0x23442828191027a 0x8cc0af846b013e))) (q (q (w 0x214339865b049a 0x984194861100e6 0xca61e686b50dd6 0xca415984df0181) (w 0x1bac042867307d6 0x1f941b3862e8183 0x1c0a039c0c100e6 0xfe437582f715b6)) (q (w 0xb42cc86f106f2 0x19cc3ab86fb02d6 0x1c0c1fc40c1810a 0xfc4400811b0fb6) (w 0x1bec2cc86eb005a 0x1a241a2862f163e 0xfc406086110006 0xfac4e9407380e6))))))) (q (q (q (q (q (q (w 0x2042039c0730da6 0x294379846111aa 0x295437940c1877e 0x1dbc24d823d09ae) (w 0xde437580c10b8e 0x1cc34e86110402 0x4d4093832e8183 0x10d41fc8a3b05ee)) (q (w 0x14fc37285990526 0x2842a58a190df6 0x11ac3f386c706d6 0x1bc4308865b0dd6) (w 0x69c36940c18182 0xf3a060c6eb0182 0x1bca093c391070e 0x206c37f88110492))) (q (q (w 0x275c1da80d3062e 0xc1417882c5133e 0x49c2018a5305ee 0x38c2c181130c5e) (w 0x1a7432186b30dba 0x1ad408e85f500e6 0x49e32d83eb0182 0x4c40b8802f00c5)) (q (w 0x13dc29b850d02c2 0x1f406b8511000a 0x1bfc3ae85610032 0x92413487670e0a) (w 0x20f41e882ab0de6 0x17d40cc8b0f024e 0x190c089811d0c5e 0x1a7432d86b50d66)))) (q (q (q (w 0x1bac06080c500e6 0x2ac40c889b8805f 0xda41a5406392fa 0xbc3a04073852e) (w 0xbe375846b0182 0xedc16283bf0f85 0x239c1da40c1877a 0x15fc37d82c50b32)) (q (w 0x31606080d30212 0x1bfc382801901bd 0xf2426c875d0ece 0x66407185a107ee) (w 0x37e4e886888033 0x49e0b2814508f1 0x1cf2098c2690d39 0x77a00fc025003e))) (q (q (w 0x85458e417183fa 0x28bc3fa84c48493 0x68409842ab82ca 0xdbc07e41318322) (w 0xace1d684ea81fb 0x1cda098c131005d 0x1ea44a34305921a 0x1dc2194c6b5121a)) (q (w 0xf74369862f0e06 0x1a744a383bf07a2 0xca40c881a10346 0xca626686f3005e) (w 0xb21b3c3eb1465 0xd0c339436f8432 0xd0e017815107de 0xca634483290dd5))))) (q (q (q (q (w 0x175a1bcc02f02ca 0x1ad4098837f9546 0x7ca098c23d005e 0x3a41d38b2115ee) (w 0x8dc1198a770346 0x1ad437581310ab2 0x1172098c4ef005e 0x1b9420582971152)) (q (w 0x15742cc8a2f0262 0x13bc1a181070df6 0x15241bc83eb0da6 0x3e408541318652) (w 0x5944df8189035a 0x1b1c39c8673015a 0x36434483ef0fba 0x1ad42fa89bb0c5e))) (q (q (w 0x4c406984ef005e 0xb1c1b1897081f3 0xfe401f82d103e7 0x1dcc2cc82f107ee) (w 0xa5408585210df6 0xfbc1a186c70e06 0x1b7435980f900c2 0x1861f586d30262)) (q (w 0xfe401d82d903e5 0x166403282f107ee 0x148437d85110ee6 0x1baa01dc2fd0216) (w 0xa5401d85f50346 0x1acc1f783430d8e 0x1b4c098802f0dba 0x18401dc19107d6)))) (q (q (q (w 0xbc10f80de80c3 0x196098823d01a6 0x5ac4df81c70ab1 0x4c4069802f0d6a) (w 0xc44344403b8076 0x1c0a06fc25504be 0x36c3178045022a 0x274434480d90446)) (q (w 0xfbc33986c714da 0x34c017817902a2 0x18441f586d30262 0x4c4032803b01be) (w 0x6aa017c9d300c2 0x28bc550403b849a 0x26f2022c1650362 0x81c3808b2906ae))) (q (q (w 0x21422c81ab08ee 0x2a840a381890f4e 0x1f44025805908ea 0x172025c0850ef6) (w 0x624025800d00d6 0x12e23a81470fa2 0x2340e7886d02a9 0x11402581670ef6)) (q (w 0x12e55087a7010a 0x12c013842102a9 0x1140a380850f4e 0x19340228155036a) (w 0x2e43bd4027810a 0x2a1a022c0850176 0xc64153404b88d6 0x1761f6840314a6)))))) (q (q (q (q (q (w 0x42a030c04b0c1d 0x10c41cf406588be 0x277a046c4610eee 0xba06dc4090ada) (w 0x10cc01740df8842 0x4564f9802e81f3 0x11e2024c1650091 0x2742098c28104fa)) (q (w 0x21f20a8c25101da 0x151c06886d106c2 0x1cf400e83d10246 0x544009801f0292) (w 0x72409881270816 0x34c07d823313c6 0x94441189d102ca 0x684137819f0092))) (q (q (w 0x1694138401d94ee 0x4ca00ec251003a 0x71452581a90242 0x7e55a84af003a) (w 0x12619f8087012d 0x3ec024821303a9 0x944257801f046a 0x1fb4437401f931a)) (q (w 0x7f4306404991a2 0x1d7c0248abf027a 0x4f428187848093 0x644371851f04e2) (w 0x19c404280490216 0x94403f81411576 0x126042801f003a 0x147c0af85030605)))) (q (q (q (w 0x21e09e810b0a0a 0x2aea04bc1a70091 0xa5c1a540d1810a 0x7f40ef85510b1e) (w 0x281c367866b0c16 0x7c53381410daa 0x74042807f012e 0x7f41fe40fb81a2)) (q (w 0x1642090c2510dce 0x48414b834b1236 0x25c00f8a670092 0x3ec068808500fe) (w 0x124043860c8093 0x34400e814104a2 0x1fc5338a188093 0x19bc2ff801f012e))) (q (q (w 0x21ea024c0850092 0x210a043c29705fa 0xbb41fc866b07d6 0x19c204bc313058a) (w 0x1ee433583eb10ba 0x1bec3b98599012e 0x42c29f89190a42 0x1fc53080491576)) (q (w 0x2142ff801f0cea 0x9c204bc0850bc6 0x19c4068c1a5165a 0x25e1288085012e) (w 0x112c48381350851 0x1fbc517829f01a6 0x51207dc47103e2 0xe9c1cb4121889a))))) (q (q (q (q (w 0x6442db89b9046e 0x50412880fb1496 0x7c02480971576 0x256a00fc085003a) (w 0x48448584e70396 0x34400f409784a2 0x16dc024401f84a2 0x7c2a7404987d6)) (q (w 0x7446b401f8092 0x740d44049803e 0x7c108811b1496 0x60200ec04908d6) (w 0x140c09b8ac302b2 0x7e29087830a3e 0x2aec024c09f00c1 0x3ee1e88b2281a3))) (q (q (w 0x1234090c499005d 0x1ab2093c313080a 0xaec41e406780ce 0x51614987ce826f) (w 0x2ada0a4c761005d 0x25fc4d540498092 0x5563d0810a82a3 0x1bb40acca550725)) (q (w 0x5620cfc1cb0842 0x175c1158a770372 0xac404b81aa82b3 0x5640dc840b08f2) (w 0x1ae42eb822b0ab2 0x61c02d8023033e 0x8ac04785590b72 0x8e2eb80470d72)))) (q (q (q (w 0x245a04bcb0d0d3d 0x11cc35c82030076 0x59401182330bae 0x16c07585b88077) (w 0xee2eb80470076 0x11cc35c81a31545 0x11e01d85d702ca 0x245c0c881a1012d)) (q (w 0x1ae401d80470406 0x8cc11e80d308e6 0x8e2eb81650046 0x180a01dc34f005d) (w 0x1a4c04c80a10196 0xc8433c404787de 0xdc406c85e70d36 0x28ac0108047114a))) (q (q (w 0xfbc34a86930c3e 0x1a401386990282 0xda432f869e8043 0x1a54349802106c2) (w 0x180a010c3eb07de 0xda41b5869f044e 0xfac34a804786c2 0x19e204bc3ef0d26)) (q (w 0x56606980d90bae 0xc1c43684ad0521 0x179c515869b0626 0x56443f88a510c2) (w 0x61e1f786930d22 0x102444682f700c5 0x166434c83f507f2 0x180c37d869b1432)))))))) (q (q (q (q (q (q (q (w 0x61c0a080030216 0x8433180ad012e 0x1a4c30f83eb0d2a 0x24ec34c402187de) (w 0x180c34d8a1908c6 0x18e1f786930006 0x179c34d81a30495 0xb24031815910fe)) (q (w 0x11c34a80210c3e 0xfac1f786930d2a 0x11e277871c8043 0xba031c03f09f9) (w 0xc7401740978f82 0x61e0da802e82b3 0xba0cfc1b9005d 0x129c01741a98376))) (q (q (w 0x6d6255802e8357 0xba0dcc495005d 0x125c01741bb8926 0x756204802e8397) (w 0xba0f9c74f005d 0x123c01742038922 0x84e251802e8423 0xba115c4a9005d)) (q (w 0xc6c01742338632 0x92e191802e846b 0xba0dfc1bf005d 0x70401741c38386) (w 0x97e415802e8383 0xba137c4810815 0x212c01742959166 0xb461ef802e8577)))) (q (q (q (w 0xba16cc909005d 0x24f401742ed921e 0xc1e38d802e8607 0xba188c8f1005d) (w 0xb8401743199276 0xc6e2f0802e85c3 0xba18ec48111bd 0xd4401743218cbe)) (q (w 0xca64fa802e8647 0xba19fca09005d 0x288c0174343927e 0xd4632a802e869f) (w 0xba1abc8ed005d 0x2b5c01743639536 0xe4656c802e86f3 0xba1c9c9a5005d))) (q (q (w 0x2324017405180a2 0xaf615e802e872f 0xba1cfcac1005d 0x120422d43a59162) (w 0xf2659a802e8777 0xba1e7c941005d 0x12042ea43d98ea2 0xf86203802e87bf)) (q (w 0x5aa1fec86d005d 0x16cc017416b8902 0x102643c802e880f 0xba205c995005d) (w 0x12043ed440f8aae 0x1086449802e883f 0xba211c5af005d 0x2c040174429918a))))) (q (q (q (q (w 0x10ce460802e8863 0xba21ac5d3005d 0x26840174325864a 0x111e3ea802e8873) (w 0xba226c47b005d 0xb5c01742318462 0x136026802e85af 0xba22ac709005d)) (q (w 0x14e401741bd837a 0x96612c802e88b7 0xba0d9c1b3005d 0x26b4017415782ae) (w 0xd16240834488bb 0xba145c28b005d 0x1204398445f8f96 0xe6e1cd802e88c7))) (q (q (w 0xba02fc05f005d 0x21c401744698d86 0x11ee49b802e88ef 0xba240c855005d) (w 0xa3401740e181c2 0x17602e802e851b 0xba06dc0db005d 0x4dc0174487935e)) (q (w 0x89e113802e826f 0xba065c0cb005d 0x22d401740218042 0xbe147802e891b) (w 0x1a1a147c46b0609 0x1e8408643058e96 0x12608f8048821b 0x19dc33387a50ce1)))) (q (q (q (w 0x214c18e448f8996 0x3643d5887c863b 0xf743d4861b057a 0x199c330842d049e) (w 0x192248c3f105ee 0x38c331801d07de 0x18dc33685930bc6 0x149417b86670cca)) (q (w 0x16842cc857b0ce2 0xbdc1eac3d507ee 0x124433386f9077e 0x34c1cf89dc8923) (w 0x132c08581090132 0x168429284910cee 0x124e17b83bf07ee 0xc3c41d885d0cdd))) (q (q (w 0xe7c03f8abb0006 0x42408580d30132 0x5e41f884930bc6 0x149424886770996) (w 0xfdc2cc857b0b42 0x18a187c2f7077e 0xbc44e5807d0036 0x15ec01e810b05e6)) (q (w 0x16842cc86630a4a 0x18dc33683f7061e 0x222c1df82f70cca 0x6e1df82f707ee) (w 0xa3455d80030189 0x164c08582d9066a 0x19c42d085e30a4a 0x18dc33683f70032)))))) (q (q (q (q (q (w 0xefc0bc82f70cca 0x8641f886670df2 0x6600d84cb005a 0x132c00c84310cc5) (w 0x6c33386f90cee 0xbdc00d802d07aa 0x6633386f9077e 0x6433582610ce1)) (q (w 0xdac39740198cce 0x266c185401b8a96 0xb6c148815706fa 0x261a031c423057a) (w 0x1fa062c6630452 0x30c02f428d8a7e 0x246414b83130cde 0xd84333807f051a))) (q (q (w 0xb24211428d891e 0x199c1468837057b 0xf4c33a85ff091e 0x296419b8676851b) (w 0x132c1e983eb0942 0x19c42478667049e 0xb6e0898aba85b3 0x19637d857b00c9)) (q (w 0x2bdc33181f10fb1 0xe640d583251576 0xbb451a81910852 0xa5c33782a308da) (w 0x172151c07f0cce 0xe141e98a5305da 0x25141db42ed87da 0xfac1e9807f02b2)))) (q (q (q (w 0xb6c08542f185b2 0x31216dc2f10682 0xb6c37d855d0226 0x31608c8661005a) (w 0x17fc55d87f70215 0x198c33a83410226 0x31433b83e30232 0x18c20142db805a)) (q (w 0xb641f183eb051a 0x199c01680c50cee 0x31608982db00fe 0xbdc3f480650ab9) (w 0x1743e384030c92 0x39202ec66707da 0x2b4c37d86490aba 0xf4c02e8abb0216))) (q (q (w 0xb64062828d0452 0x46433181170bc6 0xfac548405d8226 0x31417a82c507a6) (w 0x2aec08585210ee6 0x44c33382ed0546 0x17633882d900ba 0xd62032c1d50561)) (q (w 0x24d442840c587de 0xa8e12d8a54851b 0x1c00789ff13f1 0x1084045839e85b3) (w 0x226c33b42db822a 0x1bec33885991336 0x186c1b080990216 0x19ac0ac83ef14b2))))) (q (q (q (q (w 0xd4433382bd106e 0xaf40a2835e857b 0xedc0698423058a 0x10b20a2c3ef02b2) (w 0x199c16486711336 0x5160a283510846 0x72c15c833b11ed 0x224047835f0902)) (q (w 0xedc02781450f46 0x5641f786670846 0xeb44cb839e809f 0x19ac1fa85a10a4a) (w 0xefc1b08667105a 0x251412f4145809e 0xfd42d08525028a 0xd84333882d0cd6))) (q (q (w 0x19c2027c04f077e 0x198426686770b2a 0xd4404487a31082 0x75415386530902) (w 0x5641f7804f0652 0xa9e1498522828b 0x97c16282e10132 0x13c1f78481028a)) (q (w 0x5162358670809f 0x161404087970211 0x2ac2b98555138e 0xa444b586768103) (w 0xbdc04083270782 0x104c44383f905a6 0x199c33286370cda 0x7542b6804f00fe)))) (q (q (q (w 0xc4414682908103 0xa360ea856d08c2 0x1e6c1a383130529 0x19d43d580810b32) (w 0x199c0ea80db0852 0x2061f8804f00fe 0xe5c10987770ed1 0x3cc32440db88c2)) (q (w 0x6440d281a30cc6 0xbdc17e897d0bc6 0x10b406d87ab11c2 0xfc433880810cde) (w 0x13c03f86610cce 0x198458482408103 0x206040866b0ce2 0x10dc14882350529))) (q (q (w 0x75418386710ada 0x20414982970cde 0x206027807f0cce 0xa5c337828d0859) (w 0x13c0a2807f0cce 0xa142218066828b 0x1a4013406789de 0x1cb412186a08483)) (q (w 0x1e1c1e987888487 0xaf626d86f48573 0x90e121872d0cf1 0x2452021c04305d1) (w 0x2902170c085000e 0x28c0b842e992fe 0xbb6056891082e3 0x322178c1f512e9))))))) (q (q (q (w 0x1e616980c700f2 0x16f2169c49b0ff5 0x2b410643078412 0x74c0e5430b8d46) (w 0x119c1f786a2861f 0x64411e828e864b 0xc9e0fb826b168e 0xcd613a82730a85)) (q (w 0xcde2d6858105e9 0x9e613c82731009 0x9dc139832509e1 0x1aac19b8278864b) (w 0x193c13a827308e2 0x9cc0bb4279864a 0x28cc13c417784ee 0x1e54185427987de))) (w 0x9e413a82f50afa 0x2b444e427984e6 0x7541d280648617 0xcb)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,14647012050793696149510),(12,995410428828237871),(13,53332153073689),(14,139102583791803),(15,1292580925502513193),(16,1004408280489803840),(17,1116995523670302840),(19,127005874454574),(22,2039994),(23,16711999602),(26,65289410679054060817121415),(29,1035946121862733938),(30,130869909619371662828232738),(32,626472924513693461712236642456),(33,9298240007915623784587),(34,968374535333167168),(35,8523400165387843002538),(36,123708010586135),(37,16175079639),(38,6936818045460558168178),(39,118209714733110),(40,118208976740466),(46,123707273224246),(47,1040450824625995890),(48,123709487775768),(49,9335043411426581954674),(50,1080990916712718450),(51,1117024663950090342),(52,8265145753304180457519),(57,12618117938603604238358),(58,4868332963676597042799325387784328),(60,25577393817150391245302906748612830453105021763590),(61,849264348114804446113095409689),(63,14362787926),(64,837769593899892759),(66,1581239),(67,3800466176732372844561),(70,9335169526510336524440),(73,56630687907862),(75,129757875617906),(78,123615100178949695544115210),(82,4612231005115496538168),(84,102816619372694),(96,999914576332726352),(97,15101214925),(98,118761685926086),(101,100615582826610),(102,12618608874393092939858),(103,94011465785370),(104,1013409981917487127),(109,1139547611097219186),(111,127006881923186),(112,8265141262350682292338),(113,130869909619371662761017361),(114,1441254696840339512),(115,74962256289212361784475745),(119,102265051635847),(120,53332488683542),(121,35738087718959),(123,47688082829932397457944366957449158682),(124,139104932872306),(125,139103322128538),(126,12618117929805699014681),(127,12618009843414642122777),(129,252231819058167830),(134,247725469846421526),(138,124259243802738),(144,124258908258418),(147,97863179329587),(150,873796744403566726),(151,9298194926832661831741),(152,13087760559),(153,75264635291046463315312792),(155,8597196169775274279026),(157,122610379088057),(160,1425454),(161,8855509117656760631435),(162,8892168413121903910966),(164,1139547609016713330),(165,6715299469142836846608),(166,136351925117048),(168,9335174015815440154808),(170,30239925518358),(171,990910679707304050),(172,14430134386),(173,131953946189999),(174,11807051246232075247672),(176,1342104577746755594),(177,589318098501998861084173492375),(181,16912957555),(183,824242854582894678),(184,11437526309087280939033),(185,1116992773347090489),(186,511841506800300719987525046715560516452374),(187,1540297599524462659),(189,9298122867041077305433),(190,554661820739554943554306932761),(194,138553901662310),(195,12282388594),(197,1020135438933372122259186524185),(198,1071953480082833547),(205,9150422813657874776121),(206,9150548933144977547322),(207,12550824050),(211,1974497),(212,12013690994),(213,16712114290),(215,1378164162030886930),(217,896319142465953906),(218,16980549746),(220,134155586650226),(221,134155586912370),(222,1076463127560872050),(223,102816619585650),(224,100617327632498),(225,102816350888050),(229,134154512908402),(230,123323420671525002857349186),(234,15504007282),(236,106115422945456),(237,34458075653723773915750434),(241,292766964886224918),(242,1080982120351064202),(243,9150449853955188408377),(249,7158178972145177116786),(255,16980516957),(257,124808731189362),(258,12618469216075332902937),(261,1445774783236685846),(262,188030850195478),(264,134705409843314),(265,139104933027954),(267,1585320400987488281),(269,3800277004654618165270),(275,136903694426226),(276,1116998272919207993),(277,139104664330354),(280,6899906522572792053874),(281,118211795902578),(282,14295916658),(287,10552654625477481431160),(288,8523404690978776735808),(289,1135012671697158205),(290,206716307021912),(292,1121523864255873177),(293,14161174642),(295,102266796138550),(297,74962256325246109491781767),(300,950343094393421938),(302,102264246001680),(303,118211057238130),(304,1085491220087185602),(305,113643491624268673533354039),(306,1139534415347245250),(310,97317986623510),(311,15436898419),(316,548919),(321,130857722790027),(325,6862796847897752903769),(326,9335137999664616849522),(327,139104395690160),(330,15168323698),(332,66527366406169),(333,8523395679932774949014),(335,16980476089),(337,139104597450945),(338,138550948626460),(339,13355270166),(340,126458200121478),(341,136904768446639),(342,8191345276106266869906),(343,9150404801458388541468),(344,1135039062660833455),(345,1139540461721452699),(346,66526292525081),(347,103375628089502813068115986),(348,1013431975036797083),(349,842273746773524594),(350,9298276029016866521177),(351,7158165463548002771082),(352,1013427576856035351),(355,181424519471114),(360,1139540463198052466),(361,13873054991865252077593),(362,391843957598208026),(363,842273745968218226),(364,4827785482279489269639976083374219),(365,124259243548786),(366,121510599155912),(367,130857051988138),(368,869281049879920779),(369,14966702233),(370,131956496015384),(371,8523269556599998529674),(372,5050869701674220000043185760043154),(373,16980517069),(374,3210026235240592629789),(375,132504238899374),(376,35737819201561),(383,102816686727191),(384,1085491219483205826),(385,1139534964968824946),(386,1080969476168712253),(387,136901748514951),(389,23019053111),(390,12987070844371909402653),(391,115461405950066),(392,139104060350578),(394,292766414593712170),(396,129757875880050),(397,9335174016915689980018),(398,8191345279956436992115),(400,136903694671986),(401,8486344548204064129138),(403,11807055750379109621815),(404,15168364658),(406,16107651187),(407,1121528813870252208),(408,4464634536726975143992),(410,2809923),(412,16980345017),(415,76472749363838310507823218),(417,846779544618819698),(418,122058274218099),(423,124257230536818),(424,118761685311602),(426,131953945960582),(427,134155586953330),(433,842274297670066290),(435,1843375),(439,2039867),(440,463924093771759633),(441,123314123386405014953541657),(442,105565599457344),(443,126458267099283),(444,1597554),(445,1022573837773095336522956595222),(447,8781523980229606236330),(448,977399330331181209),(454,8265006138415385411632),(456,1098993770350174322),(457,136903292051570),(458,1121520016837673154),(461,127003996086386),(463,118207835979890),(464,614085967522769794793001386134),(471,74960485185570016083058752),(477,129755929460851),(481,6604326223994952278045),(483,139104932823256),(484,139103724560498),(485,307039356319737415769300418588),(487,139103389016178),(491,121509458231453),(492,139104932913266),(495,136355347628147),(496,15168151666),(499,105565599539264),(505,7627032798534148470356282938957846),(509,1085497268072161446),(510,134155922456690),(511,8265105217604838694970),(512,4464630027627306311705),(515,8486515702033475453042),(516,69520134534379144305754226),(517,124257096065138),(518,124804368777350),(519,1139528917520367730),(520,13208332681419566800943),(521,1585333595798208599),(525,3800470679780097130543),(526,138548666589208),(527,9150593984536695955545),(529,120960709116018),(530,15237537589268316872726),(531,1540297598853333017),(534,138550948839478),(537,124259780747378),(538,127558852329586),(540,846779546565034098),(543,3800425643785635577926),(544,9150670557827942711496),(547,14094409842),(550,1099002568859426930),(552,869278292845461520),(553,1121530462198112440),(554,1121514514984001650),(555,1139528917520498842),(557,139102516559986),(558,139102986150002),(559,118208037216370),(561,13087752307),(564,1013428123927109746),(567,16980517059),(571,1139547609688113266),(572,124258371461295),(573,102816619257970),(576,999917878961684594),(578,9298194964223574081660),(579,139104060145778),(582,15503868018),(583,119309226369078),(591,76171476923422911161360439),(592,8892344074404938547394),(601,139104060408021),(605,102815746965565),(608,9150422813660022513722),(612,131956831084615),(616,224308694499386),(621,9298167937122211668057),(622,1292599620019126359),(623,999920070468231223),(624,1080987070233772121),(626,16175169731),(633,14351864157160289263626),(634,4827785482278861670450123736801302),(636,1747451633954258978),(637,282280554242609088729612304402),(638,14942159955973048975366),(640,1842027226129039394),(641,3449143),(642,25841342136342),(644,3547439),(645,53332488675353),(649,3449113),(650,3547417),(651,37783396411920546150154262),(653,9298275991627162722397),(657,4966629398),(658,3547423),(659,1787984030600593442),(660,139101106577472),(661,1288131758210605114),(664,9335174004269427056793),(666,3186987),(669,1364693503376367672),(671,48384350666777),(674,3186995),(675,131956428898385),(677,19193847833),(678,15168037003),(681,3547447),(682,14315123807345938333762),(685,1035908187906162790),(690,3547457),(692,8486502191233452327059),(693,9335052415876453646416),(694,16175087821),(697,15052993570294320398402),(698,3187019),(701,3383631),(703,5369315354),(704,3514703),(706,3187027),(708,139101174431920),(709,16913399923),(713,1085484072456175761),(714,139104396050640),(715,139100771729565),(719,4612122915974116999197),(721,131951194357894),(722,12550873263),(724,3449191),(728,138550948528144),(731,1892574),(736,102816619552907),(740,9298240007917234913482),(742,1085497816552898754),(743,1139516821147566234),(744,1441187618846343197),(747,12550791322),(748,12282175635),(749,19193847863),(750,16174915754),(751,702640713217220636),(757,999917328266371207),(779,1139543212044009646),(780,12550750362),(784,102264782872600),(805,126456320385126),(808,1139532765609566362),(809,8597218688323234226386),(811,138550948593688),(812,1035949974918717653),(814,9335137990867450216649),(820,8486502173637977514081),(831,1117024664017354841),(861,16913031354),(864,139104597319885),(893,3383583),(894,136351925076083),(895,292766964282245137),(898,292766964349526058),(899,8855274910682847125592),(901,2941215),(902,35737886392346),(903,130873119857255742324539417),(904,3449209),(905,596759038729620380977033912376),(906,56630687973431),(907,36574286124867380446683161),(908,138555109621880),(911,3383599),(912,1117024661869609017),(913,4464634536726706651192),(914,96768768483467),(915,103371348841231314441519126),(916,53332220182550),(917,3088695),(921,3481959),(922,436897547735482390),(924,873798944769122442),(925,309521583406453126157295878199),(926,102816082608270),(927,11142297321521979711530),(929,138552827338838),(930,828762948495417479),(931,103908211294230),(932,157783073046566),(934,8191322754810400415879),(937,131953274781743),(938,131955825467578),(939,19193585689),(941,1035927976699158551),(943,26391433494550),(945,1139543212849643722),(946,2629654),(949,963850593868234838),(950,3514721),(951,4464548965583463874585),(953,3481935),(956,1134987379708313724),(957,864771402066083904),(958,1008886590141939808),(959,837749804301860922),(960,3579082729848245289008),(961,3481903),(964,14899970243),(965,3383607),(966,4464634531777360658488),(967,2398346976349900914710),(968,1544765462205054998),(969,30790016876566),(970,3449175),(971,2810143),(972,1292581477405999126),(973,3383639),(974,15976740386917927280662),(975,1292580925569687590),(979,1040432131183337622),(980,139103053611202),(981,9150593984536427307062),(982,2892119),(984,9150593972441799458873),(985,1134987379708313715),(986,1139516821147631770),(989,122060220686486),(991,1139540461117464759),(994,1135044010932404326),(999,4966629402),(1003,130857387450534),(1004,35737886392342),(1006,8781492448984833335435),(1007,9150670558927857172656),(1008,1035930179346415643),(1009,842274297670213779),(1010,106115422896285),(1011,1949911),(1012,1441187618644942865),(1015,12550873242),(1016,64684099083895969310842941),(1017,123157785501792),(1020,1693488165703065656),(1024,1974487),(1025,13872496542762075086873),(1026,13208332681418425950255),(1027,72846562344933164576014480),(1029,3088406),(1031,86749762600709384699387960),(1032,139104597450972),(1033,1135033562417520711),(1034,9335052415876587913410),(1035,9150593984536695742522),(1036,16980476124),(1039,1085498367650955313),(1040,14899765402),(1042,1080969473349263407),(1043,1080959577744744497),(1046,1013431426757615810),(1047,139103389196475),(1048,999917328870465671),(1049,8191349782456284315798),(1050,122059885224090),(1051,1013429227600052418),(1052,1040449725516693654),(1054,123709890822338),(1055,13872496542762007986201),(1058,8486326530506415587462),(1059,684627416971264024),(1060,2250768520160596934678),(1067,139103120760986),(1068,1585320401323089945),(1069,999917328870744214),(1072,396364601467551766),(1076,1134993427491946520),(1079,30790016974870),(1081,1441220604597829661),(1082,1022428728394137754),(1083,134702456782998),(1086,53332220182554),(1087,53332219740177),(1088,157234122432534),(1089,436896997308579865),(1090,139104194674893),(1095,941305654340567110),(1096,1950157048700657686),(1098,1135039063466459306),(1099,15090724729621026455581),(1101,1585335794821431325),(1102,2809878),(1103,48384350765078),(1105,122059347435603),(1106,396364600662245398),(1107,396364600662482970),(1108,13623672858),(1115,157236001693722),(1121,74962256325246109491986630),(1127,122060556353741),(1128,26391433527318),(1129,9335052415876789240002),(1132,1974494),(1136,463924093839401040),(1137,131955624083656),(1138,999914579554689163),(1140,436896997980028953),(1141,1396163716999209010),(1143,69520318997255801788555286),(1145,999917878961627271),(1146,4827785482278861670450123669446678),(1149,1540287703315832914),(1150,1139547608614191257),(1153,53332488175633),(1155,252231818252861462),(1158,139104395796656),(1164,66526292623385),(1166,103674724075314193145274424),(1167,7626953570371634206016490371997718),(1168,710650429112027053534472577049),(1170,8486322008206566809616),(1173,8781686107067412504746),(1177,16980074653),(1178,1085498367919333575),(1180,47832514355250),(1185,183624683593798),(1187,16980517084),(1188,139104597278907),(1189,1067477921022230682),(1191,846844682865367743344960528406),(1192,122060556165259),(1193,139104932954299),(1194,3547158),(1199,16980345037),(1202,1139543211641413819),(1203,139104597409985),(1204,1080990366620311591),(1206,1585335794821365789),(1209,183625354764368),(1212,463901551636111385),(1213,9335119975917305544858),(1214,139104395854000),(1216,183625354764362),(1217,1121515617918664857),(1218,102816619511958),(1220,1139540462862344349),(1222,139104932823227),(1224,12550856861),(1227,2343063),(1228,157233853972505),(1229,1139543211440177346),(1233,1585333595798167632),(1235,1504334232372830282),(1236,8486466144289054720050),(1237,139104932790456),(1242,122058878435484),(1243,116009685147786),(1250,1441220604597764125),(1253,14905419607257471377442),(1267,9335052415876453646490),(1268,1139543212044017839),(1270,1008921229120831632),(1271,8486502191235264069766),(1275,1040432681274695830),(1276,71939609680754869359984774),(1282,8523413698176957669511),(1283,8486511180284925698087),(1288,16913399994),(1289,138551350526011),(1292,56630755123225),(1294,131953878859803),(1296,138553499009120),(1301,1035945574924869696),(1305,1818799),(1312,67103352950441142543122578),(1321,72846082666534655126831298),(1322,139104597450940),(1327,9150422813659485626426),(1330,1134986279256858705),(1331,1117015867252736089),(1337,58639839069350577686372486),(1338,122056126210131),(1339,16443203759),(1340,1135033558256771143),(1345,819740354534367366),(1347,15973753047),(1348,1040432681274515591),(1351,15089733908563463725062),(1358,102816686727318),(1362,139100771729562),(1366,837749804301860979),(1367,1139516821147631786),(1368,139104396001450),(1372,963872585039691799),(1373,117659959230487),(1377,1396163716999208998),(1380,292766964819116057),(1382,134703195054263),(1385,292764765258956817),(1389,1139543210836107409),(1403,1121530463808970936),(1412,16980517089),(1424,16980345011),(1425,123709823795354),(1428,16175055023),(1430,16980517049),(1432,14362820694),(1443,1441218405574606903),(1449,12550791325),(1452,12987642814170781196376),(1455,292766964282376209),(1457,29058850871),(1463,94011398602774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac192c8d90d5d 0xd0640086ae866f 0xb8c30280a10a45 0x23ea139c27504e6) (w 0xbc1b086ab066a 0x9e433282770642 0x5da017c3410d46 0x1a9c1a086a3066a)) (q (w 0xbc35b4177866e 0xcd4106402f82ee 0x5944c2417787de 0x9e433284cf0cf6) (w 0xbe0bb8099005e 0xbc1f782730d45 0x11c44fc402f864a 0xbc04d809c82ef))) (q (q (w 0x2762c9847c8137 0x83619d83e509d9 0x12ea139c15b0d0d 0x7a40f6826902c6) (w 0x1c3437d81f10aba 0x5940c481910212 0x51c3eb8179004e 0x1ea4259402788e6)) (q (w 0x118417583fb0522 0x58e23981470fae 0x162a0c4c4b10521 0x2e441c41e99002) (w 0xeda05cc569063e 0x4920f6c3170cb2 0xb241dd42758e9a 0x25ec1dd427788ca)))) (q (q (q (w 0xa1c23788e284f3 0x20da144c2850512 0x55e0ac81570186 0x75421a87f90371) (w 0x7740ef81ad026a 0xa6a0dcc5030e22 0xfbc3dd829100be 0xa840ac835e83bb)) (q (w 0x8cc1ad429b87de 0xfbc3dd805f03ba 0xe7c096811480bf 0xb7c1f787bb00a2) (w 0x754238829b00be 0x45608b85f280bf 0x1b42096c361044d 0xc0c8838d0342))) (q (q (w 0xa343ef41dd87d6 0x1b44113c4ef08c2 0xb451087f303ba 0xa520eec3eb0d52) (w 0x19c2a680130496 0x13bc20a81d504a6 0x1f841b4887c80cf 0x268c11f42338dce)) (q (w 0x160c2bd85250b32 0x8ce4b98232847f 0x151c1f78b31047e 0xfac001806707d6) (w 0x107c383429583ba 0xa541f581dd07de 0x1bf42308318852b 0x146c119857f058a))))) (q (q (q (q (w 0x36417e8903047e 0x2cc434586310bee 0x8fe14a81dd07de 0xa4c0a2814701bd) (w 0x5ac0b1824e81bf 0x176c11982f301be 0x16642bd85a10a4a 0xfac001836907f2)) (q (w 0x2cc411f81dd052a 0xa342d840df87de 0x5162f484ef04ba 0x178c04c825d0195) (w 0x17c414b88a7114a 0xbf42f280d9028a 0x8fc1b480df0bbe 0xa540ee83ef1662))) (q (q (w 0xfac09180df805a 0x51606985d68247 0x104c36841dd916e 0x78a119c3bf07a2) (w 0x117c1008305143a 0x8fe34d802d0dda 0xb344a8816904f1 0x9762c5832d01da)) (q (w 0xfbc12e847b047d 0x183c0f28099010a 0x56441841e5816e 0x6fc0ad82bb108a) (w 0x17e0f2805f07de 0xb241488187081d 0x28443aa885b102a 0x7941f786b100be)))) (q (q (q (w 0x17c0d8832c80bf 0x57c13b8274847f 0xd74132853b0306 0x21434d86b10052) (w 0x165c0ad814107de 0x7c40f781350b16 0x17c196823f03d6 0x3ac05c402983ca)) (q (w 0x9740ad80290026 0xfbc358805f065a 0x119418182d88053 0x11c4032809703aa) (w 0x11c40ea889480bf 0x1324441406582d2 0x2e608d8122812f 0x72a09ac0eb0659))) (q (q (w 0x244047808910ee 0xea047c0eb065a 0xfac36840918112 0x2b4119807309be) (w 0x56c01d86c482b7 0x1664508802d0dda 0x42428f86fb0f2a 0x1b8c075808901a6)) (q (w 0xe6c09a808f0ce2 0x1b42044c0eb065a 0xe2441686ed0e2e 0xd62047c3bf06c2) (w 0xcf4148808f054e 0x22c30781cb0936 0x441cf80990162 0xedc1de82c5106a)))))) (q (q (q (q (q (w 0x2842045c24b0112 0x4d612580890ca2 0x4d431684dd1101 0x2241db83bf0da2) (w 0x2b437686870496 0x2842045c08b0d8a 0x92c044808b01f6 0x39a045c02d0ce2)) (q (w 0x5241e886d103aa 0x102c1db80091422 0x92c04581c10112 0x7cc43a81208117) (w 0xef404580110012 0x22e00680890496 0x240f9830f0685 0x92c044800d0022))) (q (q (w 0x183c08880b881cf 0x19c4376872103fa 0x23ac39584bc826b 0x6b40e08671026a) (w 0xb433f86ed0d8a 0x126c04583eb07de 0x444390413581ce 0x200c25e862d0c1e)) (q (w 0x1e6c29285c51102 0x75c05680730b22 0xafc307415b8dda 0x3400881f10402) (w 0x13aa0ebc0850d36 0xcc411e83bf1296 0x21434d81d70f1a 0x754371815b0ce2)))) (q (q (q (w 0x22424d81350242 0x1a1c36886c50496 0xb433f86ed1422 0x22c1f583ef01ce) (w 0x23ac25b8418826b 0x16442c685530e66 0x19c4056815b00e6 0x70420286e30992)) (q (w 0x72c0dd83fd035a 0xb4376867f026a 0x1b1436880e70d0e 0x92c04583ef07d6) (w 0x2a940db832d0117 0x226045858b0112 0xcb2073c11b0be5 0x13c2044c08b0112))) (q (q (w 0xbc002408b837a 0x4d601784fc800b 0x15520adc02f0795 0xbc2b941bb805e) (w 0x7060178a8e837b 0x225a0ebc02f09e5 0xbc01e41e5805e 0x7ce0178372807b)) (q (w 0x3da0e6c02f0399 0xbc07140f7805e 0xbe017807881c7 0x17a03cc2cb11c9) (w 0x4c042806502d2 0x17e0e186b10542 0x1ac41c0835300f1 0x14402f823a80cb))))) (q (q (q (q (w 0x1940ac80c506aa 0x2141f7800d017a 0x17e04485a2801b 0x14411d400d801a) (w 0xfa2032c05f06aa 0x2f42e78659023e 0xd5402883b7106a 0x17c0e182e102b2)) (q (w 0x2141f7800d00ca 0x341aa839e801b 0x1b4443f80e6801b 0x1961a8836108d2) (w 0xc6c274822b0741 0xfd437783bf04a2 0xfbc35883f11136 0x341a8836102b2))) (q (q (w 0x1e420386d080f3 0x183c4cc86fb0b32 0x216c1af82a100ca 0x21433883ef0d62) (w 0x55a032c00d02b2 0x1ac403cc383107a 0x1bb205ec00d06a2 0x94418d84e905a6)) (q (w 0x226c1fa86ef077e 0x1c442cc80bd0da2 0x41c307851f0df6 0xd840328099016a) (w 0x19c4358862d06a2 0x3a4069800d010a 0x168444881ca80cb 0x7f404783f50936)))) (q (q (q (w 0xba430786d10dda 0x2d41df82dd105a 0xedc41a83610132 0x5641a883bd073e) (w 0x19c4006800900ca 0x261f786b1010a 0x264006c3bf01e1 0x5641f7839f076e)) (q (w 0xfd2032c35106c2 0x144c2cc80c701ea 0x2b244cc851f0df6 0x7ba047c1f5013e) (w 0x1bba05ec1bf0176 0xe04390859f11a6 0x23c30785eb08aa 0x19406980e90c5a))) (q (q (w 0x1b44004869b0d62 0x2f4338835106c2 0x261f781591062 0xd542d180510c31) (w 0x312004c0890012 0xedc162882d054e 0x241f786b1077a 0x1e41a8405182b2)) (q (w 0x24358805106aa 0x1e424040518132 0xfbc358800900a2 0x14610c8b308013) (w 0x1202032c08500d1 0x214120406987de 0x23e1b58a1880f3 0x38205ec47504a5))))))) (q (q (q (q (q (q (w 0xfbc0f640c787de 0x39e239814281c3 0x32a06dc0db044d 0x36426788a50132) (w 0x8641f78b310c66 0x43c53288e081e3 0x1b5c10c83ef1662 0x136c30a80f107d6)) (q (w 0xfac04286a10402 0x248408540f187de 0x3d617b80a10dea 0x1a8427786ef005a) (w 0x2cc430a817b010a 0x18540bd80a10e52 0x4a0a1c2191662 0x83c3a287e30b82))) (q (q (w 0xdbc34641c385c6 0x10aa0e1c6bd0386 0x1bbc3e2832f04da 0x121417b8293052e) (w 0x18540bd801b0a7e 0x1b5c27781410006 0x7b63658677015a 0x7be20a87c50555)) (q (w 0x220a107c52503b9 0x18540f78a79028a 0x83c2c841458d96 0x24aa107c0ad0696) (w 0x13bc15881650346 0x17e4107812d04de 0x2b43748a7906e2 0x7bc0f6412d8cee)))) (q (q (q (w 0xb40f68145025a 0xfac36b83ef0d96 0x8245668af6825b 0x50c34686ef090a) (w 0xfbc35e812d0386 0x1bba096c3eb0dae 0xc30a801b01ea 0x1b5c15e86cb09de)) (q (w 0x6c07a8272828b 0x1b2c27786150286 0x72a00dc0850d42 0xc4c24d8483030e) (w 0x7ac0d8868c81eb 0x1ba437a81f101e2 0xfbc09686cb14f2 0x6f40f2815a8287))) (q (q (w 0x1c8c4a1832b05f6 0x26407a81430662 0x15ec3cd807311f6 0x1bd432386e10df6) (w 0xfac36b812d057a 0xfbc3658a790dd2 0x2bc3ee801281eb 0x3c40a187450d1a)) (q (w 0x11fc21784bf03e2 0xfe417b8a650346 0x13bc35e85990b8a 0x1a840a2801b0dea) (w 0x1b5c09682bd010a 0x29e437486ef07d6 0x3c607a83ef0d96 0x3d63d381c513ed))))) (q (q (q (q (w 0x6342cc81a316b1 0x2cc4cb87790df6 0x3c40a380f5015e 0x1a840a2801b0dde) (w 0xaf436b84ef010a 0x6e1f583ef025a 0x11fc217880b04c5 0x13bc17b8a650346)) (q (w 0x1b5c1f786cb015a 0x1bd400d867707d6 0xdec0dc40af825a 0xfe439185990b36) (w 0x1b5c0fb80af01e3 0xfac09682bd0dea 0x1b2c00d8677015a 0x2b407840af87de))) (q (q (w 0x2992078c6cb0cee 0x76434640f58236 0x1cd407880d903e2 0x1b5c088863301ea) (w 0x6843658677015a 0x12fc5b185ca81eb 0x3c417b847f085e 0x68407a861503fa)) (q (w 0x1b2c27780af0d42 0x4b415e86f50dae 0x6c33b83eb07de 0x24e424581b8815f) (w 0x1d5c0fe851f113e 0x3c605680030c2a 0x1b2c07880af0ddd 0xfbc09682bd0dea)))) (q (q (q (w 0x2be1f5801b0cee 0x2bc374830b00e5 0x1bd400d8677015a 0xfac36586d7025a) (w 0x5641db401b87de 0xbe0fe802e815f 0x3c6377801b11b1 0x7aa07ac01b09e1)) (q (w 0x1360df8363009a 0x1b2c096c0ad06e1 0x50423980f48287 0x1b844b9858301c6) (w 0x1a8436582fd0c8e 0x3d60a18677010a 0xfd20a1c1f7123d 0x1e6c3b6834914ea))) (q (q (w 0xd3a0a2c55d0ac6 0x5940bb414783aa 0x2ab41bc801282b7 0x26341d385b682ef) (w 0x11c42e488c3154a 0x6343b187b2831b 0x9f41188287050a 0x9ec23881770362)) (q (w 0x56a0c6c013081a 0x634009840d04f6 0x8bc410415b82ee 0x4c13f840d0242) (w 0xa2435e412189de 0x48609080130996 0x4c090846306f1 0x6363f3801c8243)))))) (q (q (q (q (q (w 0x211c04783ef0ed5 0x156c1f5877d0006 0x4c409084f102b6 0xae4410415b8026) (w 0x1d8c2d141b187d6 0x9f4206815b0d76 0x26d2090c1210026 0x3f20adc78907ba)) (q (w 0xa0a0dec60f0992 0xbdc43e41c382ce 0x130438b860083b3 0x7140e541e58d16) (w 0xe0403441cf839e 0x1eec42d829083db 0x2c401d41ef87de 0xfbc1a283288077))) (q (q (w 0x15dc16340b1881a 0x1db410b4005800a 0x2b34263420f85ee 0x1fc59886a50412) (w 0x12bc533421787de 0x89e30583ef02f6 0x181c3d4843b09c1 0x5ec11383c70986)) (q (w 0xd841f78a670c16 0xfbc0168a6682f7 0x5ec269841c844f 0xec43f784c682f7) (w 0x89c115c3930356 0xfbc5338361044f 0xdac10b417b82f6 0xd841f78a6702f6)))) (q (q (q (w 0x85e265801a82f7 0x1b5c1e3813b1355 0x299c01684cb06c2 0x299c11383ef02f6) (w 0x49a0bdc36107de 0x4f420881e1035a 0x5ee1f5817a824f 0x804006880f0215)) (q (w 0x2a7409d8338801b 0x1b2c00680991662 0xfbc36480850d26 0x4ee1f786bf0996) (w 0x2062113c3bf0a15 0x6c36a822707be 0x10942cc42278996 0xfca117c8590662))) (q (q (w 0x152a118c7110f2a 0x5ec10082310a3e 0x89e03c82270463 0x1b9c2a582970f31) (w 0x8bc1df891c8477 0xdd4325819b00e6 0x8be267817b0fe6 0x8fe0bd82310475)) (q (w 0x1940a089e90d35 0x9bc11d822f047e 0x6c042817b044e 0x5ec09d80a10996) (w 0x140c3ca894e8277 0x152c00e851f0452 0x2aec03f868b0cea 0x7f449c4227899e))))) (q (q (q (q (w 0x1a52117c24f0802 0x8bc00e8231075e 0x2aec265801b044e 0xfbc0bd813b00fe) (w 0x1c4c10785628277 0x83e2778461064e 0x20fc24d83130721 0x1c3c2c885cb084e)) (q (w 0x36a113c201037e 0x23c37340db8346 0x8be1f786c90792 0x133400d42318276) (w 0x146a118c68b0462 0x1bec2cc83f51322 0x8bc1f786c90a96 0x8be09d817b0462))) (q (q (w 0x26c38980d703b1 0x1894268800d08c2 0x2cc427784d30b2e 0x8041f7863d00a2) (w 0x5f426a876e801b 0x167c31280e90fe2 0x5ec362800d0036 0x80409d8b31037e)) (q (w 0x8bc1f780850d26 0x126c40584bc801b 0x80448c831307fa 0x5ec03c80518142) (w 0x5f61ee88108137 0x164c39181230936 0x1394188871305ee 0x24720ecc4ef08c2)))) (q (q (q (w 0x25c50e834b07ba 0x25e05082010992 0x3410081d90136 0x26e0bd813b045e) (w 0x84118c3dd08b9 0x26e09d80850136 0x2943b784d70661 0x6c1f3823f8402)) (q (w 0x8bc042817b0136 0x2d4c0a0409b801a 0x26c11380650042 0x3411780850276) (w 0x1961ee8626801b 0xd2c452891d01b2 0x1b3a04dc3ef0d7e 0x288404d82970792))) (q (q (w 0x5ec05082270d02 0x8041f786bf0276 0x21400686950daa 0x3fc1118790801b) (w 0x23d428f8293116e 0x28c27781d50372 0x1e742e2409b83fa 0x75427a40a38b96)) (q (w 0xfd400b802e8403 0x154c2cc80c903be 0x16443cd80dd0a2a 0x5e07f88a711d2) (w 0x25a017c4ef0401 0x5cc216805103b2 0xfbc03f813b02f6 0x19c2064c00d0cea)))))))) (q (q (q (q (q (q (q (w 0x3761bc84ef051a 0x178c17b8adb0ce1 0x77e14b808711d2 0x198c0ef80dd0cdd) (w 0x2aec216813b0192 0x5ec00683ef00fe 0x18c4118801a8193 0x37634582ed099a)) (q (w 0x6c1078051012d 0x5cc06e817b047e 0x341f7807f0276 0xa3437640518192) (w 0x25e266801b09de 0x17dc17b8adb0dd9 0x1b9c14b808711d2 0x1a2c266801b012e))) (q (q (w 0x1ec10240878d3e 0x25e0fe809b005e 0x1a5c33c8a2b002d 0x1a1204dc1fd0c76) (w 0x5a06ec07b00e6 0xa8c0fe84c90c82 0x28c40182450936 0xfbc04b809b01ba)) (q (w 0x14fa00bc4d303fa 0xbe0fe802f0526 0x5c01788130a7d 0x1fc0bd8051010e) (w 0x4ec1bc83ef1576 0x10ca00bc0c9001a 0x23c337402f83aa 0x5c09d802f00a3)))) (q (q (q (w 0x21e1f7800d00fe 0x6c03d820f0379 0x5cc017823b047e 0x2aec03f813b02f6) (w 0x5c10c800d07de 0x4ec0174097810e 0x28ac07f402f802e 0x864269801d00f6)) (q (w 0x26e50c869880f7 0x16643f2830d0c55 0x23c4d486fb035a 0x7f404d807f0a96) (w 0xfbc03f807b0036 0x5ec04b802f0476 0xfbc55d807f0276 0x5e0438017001a))) (q (q (w 0x5c407e84170d9d 0x140c3ca81b9097e 0x42a017c1fd0e22 0x19ac36a802f0a3e) (w 0x4ec0bd8abb002e 0x361f7800d00fe 0x3200bc79701f9 0x11843df400d87d6)) (q (w 0x3431086070c1e 0x1e540a18348805f 0x147c03dc7110a06 0xbc20e40878216) (w 0x18240bd80870bfe 0xbe006861307de 0x1832043c89d00e5 0xfbc30480870792))))) (q (q (q (q (w 0x341f5860b0c26 0x9640e98390812f 0x6fc1b1804d03d6 0xfd43d68072809b) (w 0x7c40a380a50c1a 0x6c32b81bf009a 0x1824309817b012e 0x341f5860b07de)) (q (w 0xa343074097805e 0x181c043860d0137 0x28c28b801a8147 0x13bc01780970452) (w 0xfbc304861302f6 0x3430183eb0c16 0xfbc17f8aba805f 0x25c596860e812f))) (q (q (w 0x25e006802f0c42 0x2640f8818703d5 0x25c1f7802f1576 0x76414f804c8147) (w 0x182c309817b08c2 0x2aec006860307d6 0x28c04b83ef005e 0x107204bc00d0c1e)) (q (w 0x13432b40a3801a 0xfbc55d80a303e2 0x3a416b404d801a 0x1342cf85fb0cae) (w 0x2aec04b801b0146 0xfac305802f0132 0x3430183ef02f6 0x1834310809a805f)))) (q (q (q (w 0x181c2778abb010e 0x182c04286090c26 0xfbc017801d07d6 0xbf4228404d801a) (w 0x1bec2cc83f9061a 0x2aec30a86130216 0x18240bd83eb0c16 0x134017808507de)) (q (w 0xbe016800d801a 0x12bc1d387ef0265 0xfac00683ef131a 0x114a017c217005e) (w 0xccc1d8839d0fde 0xfbc0d5822b0726 0xb401783eb001a 0x7400d400d801a))) (q (q (w 0x58c33f402f8996 0xfbc26582bd00fe 0x1d1a026c00d0006 0x2a2404c8a730322) (w 0x16944c2804701a6 0x5940988079004e 0xb9a013c00d0006 0x175c39e80eb01da)) (q (w 0x392011c1310046 0x77437d855d0f62 0x3400180270f56 0xda434a83ef083e) (w 0xfbc20f804d0046 0x2cc2023c00d0006 0x9e1f7807f004e 0x34001816304e5)))))) (q (q (q (q (q (w 0x136265801b099e 0x1ec2af83270d0d 0x133c12786fd06ea 0x104c0ff872080f3) (w 0x25e2ae859901ca 0x59408380d30c31 0x25c29484128137 0x8c04d86fb0b32)) (q (w 0x8e265801b00f2 0x29dc30c83a71291 0x8c056824f02ca 0x157a011c4cb0036) (w 0x1a0407280ad00f6 0x1b5434a87b10cd6 0x34001804d0046 0x8e01384cf008e))) (q (q (w 0x132c09885310035 0x340018023005a 0x2cc40b780a88047 0xfbc03f800d07de) (w 0x11e39c800c804f 0x4b42f2404d8a9a 0x175a03cc6850cc2 0x1e403dc4790766)) (q (w 0x4c433e407984de 0x15340138079009a 0x133c006800304de 0x1ec340404d8046) (w 0x9bc267800d0006 0x223a026c023009a 0x5ac3b1897d058a 0x1a1434583ff052e)))) (q (q (q (w 0xfbc2a6802709de 0x9e006800304de 0x13bc0b2813106fd 0x9c34040798346) (w 0x8c0d18079099e 0x9e026800d0006 0x34001807b0d0d 0x133c011802704de)) (q (w 0x131c21d8188804f 0x9bc03d404d8492 0x260c10a804c80f3 0x9c03c802c809b) (w 0xfac011800d0006 0x4ac09481828047 0x8c05c800c804f 0x1ee088800c80f3))) (q (q (w 0x34011811100f1 0x8e1f78023005e 0xf840da844d09d1 0x6d40be402f8046) (w 0x2f40d18a0480f3 0x12342a6824b02ee 0x34001802303aa 0xb400680df012f)) (q (w 0x4042b680548137 0x15341d883a300ce 0x754246809707c2 0x3404a80030046) (w 0x1f7a02ac02d0136 0x19e27784610346 0x8f4161820b04d1 0x13a4148807100de))))) (q (q (q (q (w 0xe8c232819100a6 0x1c940b383130762 0xaa416681c300b2 0x26422d82810396) (w 0xf3c0da8745081a 0x81c2ec80cb030e 0xc01183ef09de 0x84033843d001a)) (q (w 0x34001802301be 0x8c402a83ef1662 0x1c9402340678046 0x205c45240478346) (w 0x14c26680d31026 0xb3402c804302ce 0x13bc06587390132 0x11c00d83ef1662))) (q (q (w 0x34001802306f2 0x19c02a800d01be 0x6141b885b08087 0x288402a83ef1662) (w 0x19c00680cb0132 0x34021810f0046 0x8c11881228087 0x14e0568080808f)) (q (w 0x34001802301b5 0x92c0d481ca80b3 0x6d401780e7081a 0x54c00680030046) (w 0xd84182878080cf 0x63c0c88025006a 0x121c0e4844b1256 0x1ea422381cf0396)))) (q (q (q (w 0x6d427783bf0746 0xc033805b005e 0x11c02c8021001a 0x154011804306f2) (w 0x1be3cd80cc804b 0xd413483610aba 0xa4418989b70322 0x8f40e8892b031e)) (q (w 0x13a4225845b0396 0x20644af83391642 0x6d4006800309de 0x1e003802f0046) (w 0x189c33587b10785 0xe8c01281cb0d02 0xfbc5988021000e 0x164033805b036a))) (q (q (w 0x154021802306f2 0x8c4023800d0006 0x1cc0c240078046 0x2cc40a689550b22) (w 0x8c029801b07de 0x10c02a83ef1662 0xb40038a21000e 0x18641d881ca800f)) (q (w 0x594011819f14ee 0x1c001c00d0006 0x6e3cf85da800f 0x3405c807b000d) (w 0xe1f58003000e 0x44c52f40079466 0xbe41e283f6801b 0x14040f981cc8043))))))) (q (q (q (q (q (q (w 0x1c0a040218042 0x9600185b68047 0x209a017c39f1661 0x66c407403585ca) (w 0x2ca2021c52b14be 0x15630b80478006 0x133c343802504de 0x16e07a85f880b3)) (q (w 0x13a02cc05902d5 0x19443134067864e 0x192038c00301f6 0x2ec334406587a2) (w 0x1974343407b8006 0x34c410815913ce 0x1342040c0030d1a 0x5431c861d0382))) (q (q (w 0x10fa04ac0030cd2 0x19441dc8313058a 0x34c1b4809507ba 0x1a140408b31052e) (w 0x160a04ac0030d1a 0xb142f282f501c6 0xf441dc8043023a 0x11c0a080950d02)) (q (w 0x1a3431c868301a6 0x1a2c0408b31052e 0xc012868500b2 0x51419340438d0e) (w 0x25600180ad06d2 0x8d442b899b0941 0x25434080fb07a2 0x1984598868b1042)))) (q (q (q (w 0x20402186870006 0x10e06980590d1a 0xcfa040c07b073d 0x6440018857121a) (w 0x87c06988210e0a 0xc0238141044a 0x20441088616812b 0xefc3b78868812f)) (q (w 0x16343b989808137 0xc4c16280a391f6 0x16c404d83b70772 0x2041458b3101ea) (w 0x1ba410f80d30cd2 0x26e00180d90c66 0x45c0a08b5f0bf1 0x18cc04d86d71652))) (q (q (w 0x87c06c80950dea 0x1b8a04ac003044a 0xee418982c50146 0x2cc431683dd0ca2) (w 0x34c33480810516 0xd204dc00301b2 0x3cc04986d10142 0xb1437180070282)) (q (w 0x1940ac83b91662 0x34c376809b00e2 0x254377800301b2 0x1c60218059004a) (w 0xbe04c80ad005d 0xabc30d80958f1e 0x10b40fb80948137 0x1c404d82310dea))))) (q (q (q (q (w 0x10c06c8223043e 0x78a021c05901a6 0x197422040719092 0x15aa04ac00308c2) (w 0xc32e809505ee 0x2861e881568137 0xb24224820d03dd 0x1ea440a823d055a)) (q (w 0x1a442d8091168e 0x5640278329073e 0x26a048c00302b6 0x28e343815906f2) (w 0x25f422c8191019d 0xbcc17b846108d6 0x1f3c29082c50ee6 0xa5c02381410212))) (q (q (w 0x1a1c34280a31662 0x27b404b83b48147 0x25f404e87a90602 0x1184188846b121a) (w 0x87413440978006 0x64404b40a5862a 0x42437d855d014a 0x164023814106f2)) (q (w 0x9402c80430146 0xd1c01a867e8153 0xb141da8313084e 0x29411984c9134e) (w 0x2cc437680070282 0x1dcc28f87950052 0x1bec2cc855d0a42 0x2a405180030212)))) (q (q (q (w 0x28e02c8043004a 0xf5c14988a90845 0x1ec077885b06be 0xc0ac86690102) (w 0x4dc40f80f280f7 0x2ca40ab814104c2 0x11ac346807b0dae 0x228c47d40818006)) (q (w 0xc334828b0826 0x4740cc85f8814b 0x62c0a0861501e6 0xb1405286d71652) (w 0xa5c4b987cf05ee 0x1dcc2cc80811662 0x147c29086fb0f2a 0x11ac374868d0212))) (q (q (w 0x28c37a86ef0006 0x10c02c802506f2 0x26e0ac809a8103 0xf743d880f70c61) (w 0x137c03883bf07a2 0x42404d8b31015a 0x1b7c02c815b0086 0x1a2c01286e70c8a)) (q (w 0x28e00180810cea 0x19bc0398b090cd5 0x147c3ca832700a6 0x1bec2ae80671662) (w 0x252033c02500b2 0x19c08440a9818e 0x19e04080430146 0x216c04a87a900c5)))))) (q (q (q (q (q (w 0x2cc2031c00302b2 0x56c031809580a6 0x1a1a031c0030132 0x24404c80a380e2) (w 0x1bec2ae86ed03ee 0x1bb2048c04f0212 0x7dc05140b980ce 0x2cc402980b90ce2)) (q (w 0x20402180250122 0x1742029c06700b2 0xfd415285a10aca 0xb2421183bf07b6) (w 0xd841c383810dae 0x27c598861500d2 0x7dc0388099015a 0x1a3437a86bd0cee))) (q (q (w 0x164021808100a6 0x2ec166877e8087 0x14e1cf825f06ee 0x292033c0b30195) (w 0x1dcc2cc82f5058a 0x147c29086fb0f2a 0x8fc033865680e3 0x1a2c51088170cd2)) (q (w 0x134c06980531662 0x1e5439340678006 0x42c049851f058a 0x14c59888130d0a) (w 0x20600184d301a6 0xbd4167803f0009 0x4742d8400592e6 0x504002858301c6)))) (q (q (q (w 0x1f455c80ab06ce 0x2cc440980670102 0x1a0c26980d300a6 0x1ea01fc6850c72) (w 0x78a029c68b06f2 0x26405b82430336 0x55c061883307a6 0x134c0ac80531442)) (q (w 0x164021803f06f2 0x422029c003004a 0x1a143458a2100e2 0xada033cb311026) (w 0x15d42c282c70002 0x1f3c4b982cf0376 0x14843b9851f0f2a 0x22941b68365020e))) (q (q (w 0x134c40986850d06 0x90c37f85e480f7 0xd9c0a08113023a 0x19c03d8ab909a6) (w 0x1a2c01f80531662 0x16402184d3004a 0x160558004807f 0xfe02184cd007d)) (q (w 0xee05a803b0161 0x195c0f284d70edd 0x134c34083e90076 0xee1df86610d16) (w 0xf4c1218765168d 0x26416680e10076 0xe7c12f80af106a 0x10c269802502b2))))) (q (q (q (q (w 0xfc330868b00b2 0x1cea01dc00301a6 0x2cc43458681102e 0x2464089865680a7) (w 0x19e1e98b230626 0x4fc15b81c10b0d 0x16443c58ac31026 0x2d1c06a8b630aba)) (q (w 0x14c03382430c3a 0x34c01d8b31015a 0x18e402c804309a6 0x198401286850d16) (w 0x4a01dc03f03ce 0x12f403b836106a2 0x4e4388845f09f6 0x147c121824709ae))) (q (q (w 0x41c0f189070206 0x1a0c33e804309a6 0x1984342868b0c72 0xfc02c803b03ce) (w 0xf6c30e4013804a 0x1a04164859f0846 0x18041b083870702 0x4c04c809f00d2)) (q (w 0x198433e804300b2 0x5d2009c03f03ce 0x4e43888795001a 0x241c28f8243048e) (w 0x2b445b82d503c6 0xec0098b3100a6 0x1a2c342866103ce 0x9401f804309a6)))) (q (q (q (w 0x294a006c043099a 0x564054401385a2 0x36403c861e8077 0x28ac038403f8cf2) (w 0x1a4404d81091662 0xfc01286990d3e 0x3433c84cd0d42 0x1f9c598404380b2)) (q (w 0x41c28f879500e6 0x1a8401f804300c6 0x1a7c33c846b099a 0x1a5402c80250d32) (w 0x3434d403f801a 0x2c24509403f807e 0xfe01f800d0cf2 0xc0ac885b080d))) (q (q (w 0x3401f869a8087 0x1424013803c801b 0x14e1b08476807f 0x84c18d86530985) (w 0x201a02cc00302b2 0x233a033c461110a 0x8843a440718006 0x262203bc10d020a)) (q (w 0x1cc38c407987ba 0xba039c02d030a 0x86c371407b81a6 0x133c112807b0446) (w 0xe0403c861480f7 0xf5c21180710892 0x3bc4f7407182b2 0x1a4038c85b00e2))))))))) (q (q (q (q (q (q (q (w 0x94017832902b2 0x2cc404c87bb013e 0x13342678003015a 0x5044b48076805f) (w 0x504042807b005e 0x2143388025000e 0xbe21d85cc800f 0x1ee0018b29000d)) (q (w 0x254040c0d3073d 0x612048c099010a 0x86c22487e100f2 0x214027832904be) (w 0x24e0698141004a 0x26e0c2821b0859 0x6443f0841b0c35 0x185c04b8079080a))) (q (q (w 0x24c598809b08c2 0xbbc0a08025010a 0x36411182250122 0x27c0384091899e) (w 0x1a4027832902b2 0x2640128085073e 0x25426784cd0006 0x1da038c4cf010a)) (q (w 0x25a049c185027a 0x13c049803b034a 0xb42678025010a 0xee00382ef0282) (w 0x1cc230825b090d 0x133c012803b1662 0x1c4083851f0f2a 0x1c03d809105de)))) (q (q (q (w 0x281c03180768077 0x189c06c80470282 0x19ac510846100f2 0xb42678025010a) (w 0x1a1c003c03b000e 0x11e0018b290077 0x185c0d0811b00cd 0x18e235826f02d6)) (q (w 0x60c0af85dd03d9 0x4f408485210f06 0x18c0408b290282 0x2b404f8b310c02) (w 0x94342867d0132 0x1c01d80850cc2 0x1540b540638006 0x40d7405584de))) (q (q (w 0x14d42a281e102c2 0x7ec28f84f90a06 0x1e4c085850502da 0x11c0a0813d0ebe) (w 0x18e4341806300aa 0x21433080250d0a 0xec003802d0d16 0x1a01dc049000f)) (q (w 0x13c1604047823e 0xee00380850076 0x133c26680a10ddd 0x12600381b10d0e) (w 0x137a031c119000d 0x3643f082a500ca 0x18c00383f1004a 0x137c37140638006))))) (q (q (q (q (w 0x195a032c00307a2 0x19438c881301fa 0x41c28f8795008e 0x940248b3100c6) (w 0x1a1c267803b005a 0x11e0428671000e 0x126023802500a9 0x1a14300819d1431)) (q (w 0x156598802d004a 0xf44230808d0025 0x5c08340138006 0x10b4598805500c6) (w 0x4c38c88130cae 0xec08f804b1662 0x11c0038025010a 0x1aea003c049005a))) (q (q (w 0x1c140827d0ec6 0xd7a003c04708d6 0xc20140138006 0xee00183bc802f) (w 0x215a023c0030769 0xc4a840498006 0x156001865c8097 0x2902031c00311b1)) (q (w 0xc32940658006 0x1c600188f280cf 0x15a2039c0030bd5 0xc06040778006) (w 0x1ee001831c80f3 0x53a001c0030115 0x5e4191408182f2 0x2360bc84088117)))) (q (q (q (w 0xd203bc17900ed 0x1c006403582f2 0xc4c0234007805a 0x274017847e801b) (w 0x16c374402d8b26 0x11e10c8006805f 0x1a02dc18d000d 0x6dc00340919266)) (q (w 0x2560cf80068127 0x1a04bc24d000d 0x5a4003409b84aa 0x28e0768006813b) (w 0x1a052c0eb000d 0x8dc00340a981d2 0x2be11c80068157 0x582058c257000d))) (q (q (w 0x8b400340b3808e 0x12e0258006816b 0x1a045c08b000d 0x173c00340b7905e) (w 0x2ee4a980068173 0x1a05ec7ef000d 0xe4c00340c192ca 0x31e55780068187)) (q (w 0x1a046c08d000d 0xb5c00340c98872 0x11e02384fa8197 0x1a066c1b3000d) (w 0x11ec00340cf8f6a 0x7600e800681ab 0x1a06cc619000d 0xc00340db860e)))))) (q (q (q (q (q (w 0x1e00480068007 0x19d433b830d0c35 0xda403785988013 0x1c54373406f9346) (w 0x32037c54700de 0xbc36b400d858a 0x71c0e28270805f 0x186c4e2867681bb)) (q (w 0x1a206fc66300ba 0x38604c8abb070a 0x9c2071c1f70035 0x1fa04bc097017a) (w 0x24d406288d10eb6 0x1d8c0af87a90752 0x2ac423089471336 0x316024802308d6))) (q (q (w 0xcc04c806b0055 0x4844688753053a 0x57c04e82710522 0x2e405e84570126) (w 0x26c011801d019e 0x31437140338092 0x24e05e858880d7 0x1ac0c8828f0dc5)) (q (w 0x1d7a035c6e90136 0x8c0f48743015a 0x1544c0807e8173 0xea439f85410b02) (w 0x1d8c0af87a9058a 0x4f405c8ab1128e 0x1bb202ac46b0046 0x9ac0f881f702a2)))) (q (q (q (w 0x2b42ae807f0d36 0x6043af80330e3e 0x8c09e80b90092 0x1ac02a80230102) (w 0x1072019c26f0996 0x38c0fa86f5009a 0x7a43a184cb0036 0xa3a00dc4cb0d42)) (q (w 0x15b404b801b0136 0x3640568b6e8037 0x1a6a026c1e90e86 0x183a02ac1910126) (w 0x8c09e82f111fa 0x1b416140978092 0xe42d1829d0056 0x2640eb838b006e))) (q (q (w 0xa4417887930c1e 0x1c84071807f08ae 0x13e404b843d0dda 0x64c32086db0112) (w 0x4f40408055032e 0x24c412804900d6 0x6c02680230322 0x9bc265806b027a)) (q (w 0x6e01981910046 0x19c38887ab0971 0x19d42ca853d085e 0x126c00c83a902fe) (w 0x1d8c0af80bb0322 0xa3c52a89471612 0x8c2358ab108c2 0x123c33b86710136))))) (q (q (q (q (w 0x6613784cb0036 0xd3200dc1270699 0x1e540f0848b14f2 0x4f445b851f0a06) (w 0x1d0c3748677015a 0x34c01184cb03d2 0xeb4060402b8032 0x31a019c46b0ec6)) (q (w 0x60c0c8815f01ba 0x1e0c01989690302 0x9bc01181090a42 0x2d4159403381a6) (w 0x11ac55884610ec6 0x6401586e3006f 0x1224208403984de 0x8c01c813d021a))) (q (q (w 0x22dc28f85a9015a 0x1d2024c01901a6 0xe04018807300e2 0x168c178860f006a) (w 0x8c41281910d36 0xe409e818100ae 0x1fc08485210f06 0xcc01b80b70092)) (q (w 0x8c05480a50146 0xac00c80d304de 0x19c413780368063 0x9400c802b0062) (w 0xb3404e83ba8033 0xac27180aa8057 0xae04e804b0146 0x17a014c0290031)))) (q (q (q (w 0x1bbc00c802b01b6 0x8cc00640318996 0x16442d0898111f6 0x272c01e400d8b06) (w 0x42405380d7026a 0x5400685250216 0x19fc371862d00be 0x1b6c32086ed0d8a)) (q (w 0x8c048802b0d36 0xa40128019010a 0x5a006c58b0062 0x25cc16282f700f6) (w 0x152c01a40159302 0x542c18525007e 0x1b6c34d86c50dc6 0x8c00c808507a2))) (q (q (w 0x162c0068029004a 0x64c0cb8020801b 0x3200cc599002b 0xa5c002400d80c6) (w 0x45c097400580fa 0x6e14b801a8053 0x112c01d8203015d 0xae10984e70892)) (q (w 0xac018c0b10249 0x23c2ff402b801a 0x7c443789a90cd6 0x1fc55d82130082) (w 0xc40068149035a 0xc600683d900b2 0x34c1d5805310c1 0x2aec01883130056))))))) (q (q (q (q (q (q (w 0xf6407c805900fe 0x2fc046402b801a 0x94001805901b6 0x2ba001c00d0046) (w 0x254061844b0756 0x84c23b809b09ce 0xc015403181f2 0xc36083948007)) (q (w 0xe00682130062 0x1a62015c00d000d 0xc6301866312f2 0x183c362808f0dc5) (w 0x1e00680070da2 0x42404c80d30195 0x1a019c00d0216 0x3403180250142))) (q (q (w 0x1a7c15a8692800f 0x1b8a01ac6031456 0x1bb430786c50532 0xc0318025000e) (w 0x16640b680208007 0x4f437d88ef0a0a 0xc43ab81f9013e 0x198c30186a10d32)) (q (w 0x1e31d86970d2a 0x183436c80150dd1 0x1f643c98a07027a 0x8608586fb0b32) (w 0x19ac2ff80150ced 0x166401380210cda 0x42c29086fb0f06 0xb42f140158fb2)))) (q (q (q (w 0x11ac01181910332 0xb6031802a8043 0x183200ac0150045 0x140c01181f50036) (w 0x17fa01bc5a90f2a 0xdc01cc66b00a2 0x2aec00a810b0a3e 0x8c003802d00fe)) (q (w 0x2ca003c0250006 0x78429b80470002 0x14140b685030a4e 0x1d5c09e88ef0a3e) (w 0x1a6401881f901a2 0x18ec34b86630c06 0x186a000c023001a 0x5633b805d10e6))) (q (q (w 0x1e4c09e80291249 0x1bec2ae8267002a 0x2aea00ac10b15a6 0x8c00a80d1009e) (w 0x1c0008003001a 0x1843044015804a 0x5a014c1f5006e 0x84184838f079a)) (q (w 0x37c0cc86710296 0x147c37d855d0052 0x3840b980230216 0x540018173001a) (w 0x600380250002 0x1143bd80cd0025 0x1a4c03b80d502b2 0x1a64011800d011e))))) (q (q (q (q (w 0x401286950c06 0x17ec3148018800f 0x8f406480a90c4e 0x1574439826704d6) (w 0x14843c180270df6 0x4e011800d0066 0x56011800d0115 0x3c400a81f10025)) (q (w 0xc0008007004a 0x3540228042800f 0x82401a4013801a 0x9400a80070026) (w 0x4540ae40138002 0x157400a81f10fd2 0x4c01180330df6 0x1c0d38003004a))) (q (q (w 0x11141ab40018002 0x6d400e805b12ce 0x113c16d4003801a 0xd440328a8304be) (w 0x564000808500d2 0x5640614007801a 0x132407f4013801a 0x5e2a5851f0f2a)) (q (w 0x16a400b801b0d9d 0x152c28f85030f2a 0x4042807f0046 0x1fc03180390c1e) (w 0x4042802d1576 0xe0c0034017804a 0x940068a87080e 0x18c3714007802e)))) (q (q (q (w 0x6600d8022802f 0x140c3ca85a9002e 0x6200bc54b0a3e 0x183428187950b52) (w 0x1fc08580170a3e 0x9404280071576 0x21403186710002 0x1c2c40240018002)) (q (w 0x1e26486e30bb6 0x1b6c00381db0ebd 0x3434d864112d2 0xac03f80ad0046) (w 0x1e0318671004a 0x14942bd80050211 0x11a002c5a10b32 0x55400f81950106))) (q (q (w 0x41038014802f 0xc003c007004a 0x1c08d80008007 0x16644b6862c802b) (w 0x19c400cc5db0df6 0xbc2a3807f0da2 0x408880630026 0x940018007010a)) (q (w 0xc4c03c4013802a 0x151c00c806f0152 0x1c04280150da2 0xc0178671004a) (w 0x54015807f0026 0x660128007010a 0x6e00381110001 0x176c38a80170ebd)))))) (q (q (w 0x17b43678a07015a 0x3424f86cd0c7e 0x1fc01180150006 0x21400980251002) (w 0x3600380190036 0x19bc0048005010d 0x3431b866b0cea 0x94400807f0006)) (q (w 0x6400d80850026 0x4003811f000e 0x2001c00b0003 0x440004005801e) (w 0xc00285a28003 0x630002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h15 h39 h55 h56 h59 h61 h79 h80 h90 h95 h109 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1413,(R u80 Z2476 80),Z3924⟩,⟨(R u1 Z421 1),(R u98 (R u65 Z1695 65) 98),Z2912,Z4056⟩,⟨Z722,Z2051,Z3328,Z722⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2253,Z3686,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),(R u61 Z1465 61),Z2621,Z3947⟩,⟨(R u15 Z519 15),Z1792,(R Z2990 u26 26),Z4078⟩,⟨(R u80 Z823 80),Z2106,Z3464,(R u80 Z823 80)⟩,⟨Z1217,Z2275,Z3764,Z1217⟩⟩,⟨⟨(R u1 Z213 1),Z1504,(R (R Z2697 u84 84) u114 114),(R Z4009 u56 56)⟩,⟨(R Z561 u79 79),(R u98 Z1839 98),Z3111,Z4116⟩,⟨Z938,Z2170,Z3542,Z938⟩,⟨Z1277,Z2341,Z3849,Z1277⟩⟩,⟨⟨Z353,Z1606,(R u117 Z2781 117),Z4034⟩,⟨Z650,(R u98 Z1938 98),Z3222,Z4151⟩,⟨(R Z1048 u53 53),Z2223,Z3617,(R Z1048 u53 53)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2369,Z3900,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 Z1424 90),(R u117 Z2525 117),Z3929⟩,⟨(R u65 Z443 65),(R u98 Z1732 98),(R u61 Z2930 61),Z4062⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z2057,Z3339,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),Z2257,Z3716,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1478,(R Z2642 u123 123),Z3953⟩,⟨(R u15 Z529 15),(R Z1798 u103 103),Z2997,Z4086⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2119 34),Z3489,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u109 Z2307 109),Z3787,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1516,(R u117 Z2732 117),Z4017⟩,⟨(R Z590 u16 16),(R u117 (R u109 Z1886 109) 117),(R (R Z3122 u123 123) u128 128),Z4122⟩,⟨Z962,(R (R Z2193 u47 47) u59 59),Z3561,Z962⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2345,Z3861,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u80 Z381 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2805 u86 86) u114 114),Z4039⟩,⟨(R u109 Z654 109),(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),Z4157⟩,⟨(R u117 Z1069 117),Z2229,Z3632,(R u117 Z1069 117)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2381,Z3905,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1432 90),(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨(R u65 Z450 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2958,Z4066⟩,⟨(R u80 Z815 80),(R Z2062 u103 103),Z3395,(R u80 Z815 80)⟩,⟨Z1182,Z2262,Z3724,Z1182⟩⟩,⟨⟨Z172,(R Z1494 u95 95),(R Z2670 u56 56),Z3959⟩,⟨Z542,(R u34 Z1810 34),(R u90 Z3007 90),(R Z4096 u56 56)⟩,⟨(R u18 Z890 18),(R u34 Z2137 34),Z3496,(R u18 Z890 18)⟩,⟨(R u90 Z1262 90),(R u109 Z2315 109),Z3794,(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z239 65),Z1530,(R u117 Z2739 117),Z4021⟩,⟨Z615,(R u34 Z1910 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4137 u56 56)⟩,⟨(R (R Z966 u81 81) u84 84),Z2198,Z3578,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u109 Z2358 109),Z3870,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z395,(R (R Z1654 u95 95) u128 128),(R u127 (R u117 Z2843 117) 127),(R Z4046 u56 56)⟩,⟨Z671,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4165⟩,⟨(R u18 Z1082 18),Z2235,Z3639,(R u18 Z1082 18)⟩,⟨Z1394,Z2435,Z3912,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1447,(R (R Z2615 u55 55) u59 59),Z3943⟩,⟨Z512,(R u39 Z1764 39),(R (R Z2964 u123 123) u125 125),Z4073⟩,⟨(R u80 Z819 80),Z2093,Z3452,(R u80 Z819 80)⟩,⟨Z1190,Z2268,Z3758,Z1190⟩⟩,⟨⟨Z194,(R Z1498 u125 125),Z2681,Z3985⟩,⟨Z554,(R u98 Z1827 98),(R (R Z3092 u59 59) u64 64),Z4100⟩,⟨Z926,(R u98 Z2154 98),Z3524,Z926⟩,⟨(R u90 Z1268 90),(R (R u109 Z2326 109) u125 125),Z3823,(R u90 Z1268 90)⟩⟩,⟨⟨Z329,(R u90 Z1538 90),(R (R u117 Z2750 117) u125 125),(R Z4030 u56 56)⟩,⟨(R u15 Z621 15),(R u34 Z1923 34),(R u61 Z3187 61),Z4141⟩,⟨(R u18 Z981 18),(R Z2217 u123 123),Z3602,(R u18 Z981 18)⟩,⟨Z1349,(R u109 Z2363 109),Z3875,Z1349⟩⟩,⟨⟨(R u1 Z411 1),(R u34 (R u1 Z1669 1) 34),(R Z2906 u128 128),Z4050⟩,⟨(R Z695 u16 16),(R u39 Z2013 39),Z3321,(R Z695 u16 16)⟩,⟨Z1129,Z2242,Z3670,Z1129⟩,⟨Z1402,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3917,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1418 u26 26),(R Z2482 u128 128),Z3925⟩,⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),(R u61 Z2918 61),Z4057⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),Z2053,Z3333,(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2254,Z3688,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z127 65),(R u61 Z1466 61),Z2624,Z3948⟩,⟨Z522,(R Z1793 u103 103),Z2992,Z4081⟩,⟨(R u80 (R Z825 u79 79) 80),(R u109 Z2109 109),Z3465,(R u80 (R Z825 u79 79) 80)⟩,⟨Z1218,(R u109 Z2303 109),Z3765,Z1218⟩⟩,⟨⟨(R u65 Z226 65),Z1510,(R (R Z2699 u84 84) u114 114),Z4011⟩,⟨(R Z563 u79 79),Z1850,(R (R Z3118 u123 123) u128 128),Z4118⟩,⟨Z940,Z2174,Z3543,Z940⟩,⟨Z1280,Z2342,Z3854,Z1280⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z1617,(R u117 Z2782 117),Z4035⟩,⟨(R u109 Z651 109),(R u98 Z1942 98),Z3223,(R Z4154 u56 56)⟩,⟨Z1063,Z2224,Z3618,Z1063⟩,⟨Z1370,Z2371,Z3901,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1426,(R (R Z2538 u81 81) u114 114),Z3931⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),(R u61 Z2931 61),Z4063⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R Z2058 u103 103),Z3341,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R Z1179 u95 95),Z2258,Z3719,(R Z1179 u95 95)⟩⟩,⟨⟨Z139,Z1479,(R Z2645 u123 123),Z3955⟩,⟨(R u15 Z530 15),Z1799,(R u90 Z2998 90),Z4091⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),Z3491,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u109 Z2309 109),Z3789,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1525 u26 26),(R u117 Z2733 117),Z4018⟩,⟨(R u80 Z592 80),(R u109 Z1887 109),(R u63 (R u61 Z3125 61) 63),Z4123⟩,⟨Z963,(R (R Z2195 u47 47) u59 59),Z3572,Z963⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z2354 u45 45),Z3864,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u80 Z387 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u127 (R u117 Z2834 117) 127),Z4041⟩,⟨(R u109 Z663 109),Z1955,(R (R Z3227 u125 125) u128 128),(R Z4162 u56 56)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2230,Z3633,(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 (R u109 Z2411 109) 127),Z3907,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1433 90),(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨(R u65 Z452 65),Z1746,(R (R Z2959 u123 123) u125 125),Z4068⟩,⟨(R u80 Z816 80),Z2064,Z3434,(R u80 Z816 80)⟩,⟨Z1184,Z2265,Z3726,Z1184⟩⟩,⟨⟨Z174,(R (R Z1495 u95 95) u125 125),(R Z2673 u56 56),Z3960⟩,⟨Z546,(R u34 Z1812 34),(R u90 Z3010 90),Z4097⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2145 98),Z3505,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 Z1264 90),(R u109 Z2317 109),Z3799,(R u90 Z1264 90)⟩⟩,⟨⟨Z244,(R u90 Z1532 90),(R u117 Z2745 117),Z4023⟩,⟨Z618,(R u34 Z1916 34),Z3177,Z4138⟩,⟨(R (R Z967 u81 81) u84 84),Z2200,Z3579,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u109 Z2359 109),Z3871,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u80 Z396 80),(R u34 (R u1 Z1663 1) 34),(R u127 (R u117 Z2847 117) 127),Z4047⟩,⟨Z681,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3317,Z4166⟩,⟨(R u18 Z1088 18),Z2236,Z3641,(R u18 Z1088 18)⟩,⟨Z1399,(R (R Z2456 u47 47) u64 64),(R Z3914 u56 56),Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u61 Z1454 61),(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨(R u15 Z513 15),Z1780,Z2965,(R Z4075 u56 56)⟩,⟨(R u80 Z820 80),(R u109 Z2096 109),Z3460,(R u80 Z820 80)⟩,⟨Z1196,Z2269,Z3760,Z1196⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z1499 u95 95) u125 125),Z2690,Z3987⟩,⟨Z558,(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),Z4101⟩,⟨Z934,(R u98 Z2157 98),Z3536,Z934⟩,⟨(R u90 Z1271 90),(R (R u109 Z2327 109) u125 125),Z3830,(R u90 Z1271 90)⟩⟩,⟨⟨Z332,(R u90 Z1539 90),(R (R u117 Z2751 117) u125 125),Z4031⟩,⟨(R u15 Z630 15),(R u98 Z1932 98),Z3196,(R Z4145 u56 56)⟩,⟨(R u18 Z984 18),(R Z2219 u123 123),Z3613,(R u18 Z984 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u109 Z2364 109),Z3881,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 (R u65 Z1689 65) 98),(R Z2907 u128 128),Z4051⟩,⟨(R u80 Z701 80),(R u39 Z2016 39),Z3324,(R u80 Z701 80)⟩,⟨(R (R Z1150 u7 7) u31 31),Z2247,Z3680,(R (R Z1150 u7 7) u31 31)⟩,⟨Z1403,(R u80 Z2465 80),Z3918,Z1403⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1421 90),Z2488,Z3926⟩,⟨(R u65 Z434 65),(R u98 Z1730 98),(R u61 Z2919 61),Z4059⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z2054,Z3335,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1156,Z2255,Z3697,Z1156⟩⟩,⟨⟨(R u65 Z128 65),(R u61 Z1467 61),Z2633,Z3950⟩,⟨(R u15 Z524 15),(R Z1794 u103 103),Z2994,Z4082⟩,⟨(R u80 (R Z826 u79 79) 80),Z2114,Z3467,(R u80 (R Z826 u79 79) 80)⟩,⟨Z1228,(R u109 Z2304 109),Z3771,Z1228⟩⟩,⟨⟨(R u65 Z227 65),Z1514,(R u117 Z2727 117),Z4013⟩,⟨Z565,Z1852,(R (R Z3119 u123 123) u128 128),(R Z4120 u56 56)⟩,⟨Z960,Z2179,Z3553,Z960⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2343,Z3858,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R (R Z1628 u31 31) u64 64),(R u117 Z2787 117),Z4036⟩,⟨Z652,(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128),Z4155⟩,⟨(R u117 Z1064 117),Z2226,Z3619,(R u117 Z1064 117)⟩,⟨Z1375,Z2374,Z3902,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1427,(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z2932,Z4064⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R Z2059 u103 103),Z3352,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R Z1180 u95 95),Z2259,Z3721,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z164 u2 2),Z1481,(R Z2646 u123 123),(R Z3957 u56 56)⟩,⟨(R u15 Z531 15),(R u34 Z1800 34),(R u90 Z3001 90),Z4092⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2132 34),Z3493,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,(R u109 Z2311 109),Z3791,Z1235⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1527 90),(R u117 Z2736 117),Z4019⟩,⟨(R u80 Z598 80),(R u117 (R u109 Z1898 109) 117),(R u63 (R u61 Z3128 61) 63),Z4133⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2196 u47 47) u59 59),Z3575,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u109 Z2356 109),Z3866,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u80 Z388 80),(R u80 Z1646 80),(R u127 Z2837 127),Z4042⟩,⟨(R u109 Z664 109),(R u39 Z1959 39),(R Z3228 u125 125),(R Z4163 u56 56)⟩,⟨(R u18 Z1077 18),Z2231,Z3635,(R u18 Z1077 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 Z2414 127),Z3909,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1436 90),Z2594,Z3939⟩,⟨(R u90 Z497 90),(R u39 Z1751 39),(R (R Z2960 u123 123) u125 125),Z4070⟩,⟨(R u80 Z817 80),(R Z2089 u45 45),Z3439,(R u80 Z817 80)⟩,⟨Z1185,Z2266,Z3745,Z1185⟩⟩,⟨⟨Z176,(R (R Z1496 u95 95) u125 125),Z2678,Z3981⟩,⟨Z547,(R u34 Z1814 34),Z3071,Z4098⟩,⟨Z917,(R u98 Z2148 98),Z3517,Z917⟩,⟨(R u90 Z1265 90),(R (R u109 Z2323 109) u125 125),Z3800,(R u90 Z1265 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1533 90),(R (R u117 Z2747 117) u125 125),Z4025⟩,⟨(R u15 Z619 15),(R u34 Z1917 34),(R u61 Z3183 61),Z4139⟩,⟨(R u18 Z972 18),Z2203,Z3582,(R u18 Z972 18)⟩,⟨(R u90 Z1337 90),(R u109 Z2361 109),Z3872,(R u90 Z1337 90)⟩⟩,⟨⟨Z402,(R u34 (R u1 Z1666 1) 34),(R u127 Z2850 127),Z4048⟩,⟨Z690,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3318,Z4167⟩,⟨(R u18 Z1089 18),Z2240,Z3661,(R u18 Z1089 18)⟩,⟨Z1400,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3915,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u61 Z1456 61),(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨(R u15 Z517 15),Z1781,Z2966,Z4076⟩,⟨(R u80 Z821 80),(R u109 Z2102 109),Z3462,(R u80 Z821 80)⟩,⟨Z1199,Z2271,Z3762,Z1199⟩⟩,⟨⟨(R u1 Z211 1),Z1500,(R (R Z2695 u84 84) u114 114),Z3995⟩,⟨(R Z559 u79 79),(R u98 Z1836 98),(R (R Z3094 u59 59) u64 64),Z4102⟩,⟨Z935,(R u98 Z2160 98),Z3539,Z935⟩,⟨Z1273,(R (R u109 Z2328 109) u125 125),Z3847,Z1273⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1542,(R (R u117 Z2752 117) u125 125),Z4032⟩,⟨(R u15 Z632 15),(R u98 Z1936 98),(R Z3203 u64 64),Z4147⟩,⟨(R u18 Z985 18),(R Z2221 u123 123),Z3614,(R u18 Z985 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u109 Z2365 109),Z3895,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 (R u65 Z1692 65) 98),(R Z2909 u128 128),Z4052⟩,⟨(R u80 Z710 80),(R u39 Z2020 39),Z3325,(R u80 Z710 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2250,Z3683,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1404,(R u80 Z2470 80),Z3922,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1423 90),(R Z2513 u53 53),Z3927⟩,⟨(R u65 Z437 65),(R u98 Z1731 98),Z2922,(R Z4061 u56 56)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2056,Z3337,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1161,Z2256,Z3706,Z1161⟩⟩,⟨⟨(R u65 Z129 65),(R Z1468 u31 31),(R Z2641 u123 123),Z3952⟩,⟨(R u15 Z525 15),(R Z1795 u103 103),(R u90 Z2995 90),Z4085⟩,⟨(R u80 (R Z827 u79 79) 80),Z2117,Z3488,(R u80 (R Z827 u79 79) 80)⟩,⟨(R (R Z1229 u84 84) u86 86),(R u109 Z2306 109),Z3784,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),Z1515,(R u117 Z2729 117),Z4015⟩,⟨(R Z588 u16 16),(R (R Z1877 u45 45) u53 53),(R (R Z3120 u123 123) u128 128),Z4121⟩,⟨Z961,(R (R Z2191 u47 47) u59 59),Z3559,Z961⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2344,Z3860,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2793,Z4037⟩,⟨(R u109 Z653 109),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4156⟩,⟨(R u117 Z1065 117),Z2228,Z3620,(R u117 Z1065 117)⟩,⟨Z1381,Z2375,Z3903,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1430,(R u34 (R u18 Z2557 18) 34),(R Z3936 u56 56)⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z2946,Z4065⟩,⟨(R u80 Z814 80),(R Z2061 u103 103),Z3359,(R u80 Z814 80)⟩,⟨(R Z1181 u95 95),Z2261,Z3722,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z165 u2 2),Z1490,Z2647,Z3958⟩,⟨Z541,(R u34 Z1801 34),(R u90 Z3004 90),(R Z4095 u56 56)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2135 34),Z3495,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1260 u26 26),(R u109 Z2313 109),Z3792,(R Z1260 u26 26)⟩⟩,⟨⟨(R u65 Z238 65),Z1529,(R u117 Z2738 117),Z4020⟩,⟨(R u80 Z609 80),(R u34 Z1906 34),(R u63 (R u61 Z3137 61) 63),Z4135⟩,⟨(R (R Z965 u81 81) u84 84),Z2197,Z3577,(R (R Z965 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u109 Z2357 109),Z3868,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z391,(R u80 Z1649 80),(R u127 Z2841 127),Z4044⟩,⟨(R Z665 u79 79),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3260 127),(R Z4164 u56 56)⟩,⟨(R u18 Z1081 18),Z2233,Z3637,(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 (R u109 Z2420 109) 127),Z3910,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1439,Z2604,Z3941⟩,⟨(R Z507 u66 66),(R u39 Z1763 39),(R (R Z2961 u123 123) u125 125),Z4071⟩,⟨(R u80 Z818 80),(R u109 Z2091 109),Z3445,(R u80 Z818 80)⟩,⟨Z1187,Z2267,Z3756,Z1187⟩⟩,⟨⟨Z185,(R (R Z1497 u95 95) u125 125),Z2679,Z3983⟩,⟨Z548,(R u98 Z1826 98),Z3086,Z4099⟩,⟨Z922,(R u98 Z2151 98),Z3521,Z922⟩,⟨(R u90 Z1267 90),(R (R u109 Z2325 109) u125 125),Z3816,(R u90 Z1267 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1536,(R (R u117 Z2748 117) u125 125),Z4028⟩,⟨(R u15 Z620 15),(R u34 Z1918 34),(R u61 Z3184 61),Z4140⟩,⟨(R u18 Z974 18),Z2214,Z3591,(R u18 Z974 18)⟩,⟨Z1341,(R u109 Z2362 109),Z3874,Z1341⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1668 1) 34),Z2898,Z4049⟩,⟨(R Z694 u16 16),Z2011,Z3319,(R Z694 u16 16)⟩,⟨(R u18 Z1093 18),Z2241,Z3665,(R u18 Z1093 18)⟩,⟨Z1401,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3916,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u61 Z1457 61),(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨(R u15 Z518 15),Z1782,(R Z2989 u26 26),Z4077⟩,⟨(R u80 Z822 80),(R u109 Z2103 109),Z3463,(R u80 Z822 80)⟩,⟨Z1216,Z2273,Z3763,Z1216⟩⟩,⟨⟨(R u1 Z212 1),Z1503,(R (R Z2696 u84 84) u114 114),Z3999⟩,⟨(R Z560 u79 79),(R u98 Z1837 98),(R (R Z3096 u59 59) u64 64),Z4115⟩,⟨Z937,(R u98 Z2161 98),Z3540,Z937⟩,⟨Z1274,Z2329,Z3848,Z1274⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u90 Z1545 90),(R (R Z2776 u53 53) u56 56),Z4033⟩,⟨(R Z643 u45 45),(R u98 Z1937 98),Z3220,Z4149⟩,⟨Z1023,(R Z2222 u123 123),Z3616,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),Z2367,Z3896,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R u65 Z1694 65) 98),(R Z2910 u128 128),Z4054⟩,⟨(R u80 Z713 80),Z2026,Z3327,(R u80 Z713 80)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2252,Z3684,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1412,(R u80 Z2474 80),Z3923,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
