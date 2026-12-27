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
private def s2106619 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1663115) (lf 136905574121656) (lf 16241942642)) (node (lf 10537361547) (lf 122610110882003) (lf 3309875) (lf 10537361547)) (node (lf 106114751783057) (lf 16980353181) (lf 3482023) (lf 106114751783057)) (node (lf 103366643826842) (lf 130857051963562) (lf 138548935098396) (lf 103366643826842))) (node (node (lf 909820593553113227) (lf 614471) (lf 139104664527069) (lf 138553498501216)) (node (lf 12953297049) (lf 66526963769429) (lf 3522881) (lf 12953297049)) (node (lf 133603213631667) (lf 1013431976714764496) (lf 3309947) (lf 133603213631667)) (node (lf 35738222010417) (lf 16040911023) (lf 15033811040) (lf 35738222010417))) (node (node (lf 14161207443) (lf 1728595) (lf 3350935) (lf 14161207443)) (node (lf 56628540153895) (lf 136904298930377) (lf 3277139) (lf 56628540153895)) (node (lf 1396146674501730326) (lf 128108608643239) (lf 15436218470) (lf 1396146674501730326)) (node (lf 1646787) (lf 7852679251) (lf 133053121708086) (lf 1646787))) (node (node (lf 100615582834823) (lf 7852466261) (lf 3359007) (lf 100615582834823)) (node (lf 12550791339) (lf 122060556353690) (lf 3162467) (lf 12550791339)) (node (lf 12416639129) (lf 136905372803273) (lf 131951596797976) (lf 12416639129)) (node (lf 1646665) (lf 139104933028083) (lf 117660629778496) (lf 1646665)))) (node (node (node (lf 1597587) (lf 6241787981) (lf 1024059) (lf 16913031292)) (node (lf 837755303000948874) (lf 999917878962176150) (lf 3473719) (lf 837755303000948874)) (node (lf 131954281685136) (lf 9298167940976408625308) (lf 3178869) (lf 131954281685136)) (node (lf 35738222026797) (lf 62129722466349) (lf 12885426211) (lf 35738222026797))) (node (node (lf 97316510998665) (lf 7583965261) (lf 139104597409980) (lf 131956831289446)) (node (lf 12953264273) (lf 66526963769369) (lf 3260741) (lf 12953264273)) (node (lf 1548467) (lf 133056343859394) (lf 3383707) (lf 1548467)) (node (lf 106115490054320) (lf 1657386792527921232) (lf 16241770610) (lf 106115490054320))) (node (node (lf 10537345173) (lf 12470512450370236071954) (lf 3547567) (lf 10537345173)) (node (lf 127005875364007) (lf 8265118743802991411352) (lf 3473751) (lf 127005875364007)) (node (lf 101167352135830) (lf 1071984270166999206) (lf 16912613500) (lf 101167352135830)) (node (lf 116561924391106) (lf 13651113095330339110962) (lf 12482797626) (lf 116561924391106))) (node (node (lf 118209782145159) (lf 14564368595) (lf 3490079) (lf 118209782145159)) (node (lf 3020251149) (lf 1810525) (lf 3359079) (lf 3020251149)) (node (lf 12953526425) (lf 136355549880520) (lf 10469269532) (lf 12953526425)) (node (lf 14027399367) (lf 16980549875) (lf 131954281152576) (lf 14027399367)))) (node (node (node (lf 13356032135) (lf 100344827939109294114947084) (lf 8389566573) (lf 131955757547606)) (node (lf 10478020865789331144716) (lf 53332287348821) (lf 3391803) (lf 10478020865789331144716)) (node (lf 11289920813158002606098) (lf 1843297) (lf 3252619) (lf 11289920813158002606098)) (node (lf 12953559227) (lf 16980484301) (lf 16241279011) (lf 12953559227))) (node (node (lf 1204243) (lf 62128917192781) (lf 1958111) (lf 133057014022256)) (node (lf 123155772539024) (lf 123709622509769) (lf 3244363) (lf 123155772539024)) (node (lf 2007225) (lf 958565) (lf 1425552) (lf 2007225)) (node (lf 680003) (lf 132507057856721) (lf 105565330604086) (lf 680003))) (node (node (lf 3691192343) (lf 16309215443) (lf 3326229) (lf 3691192343)) (node (lf 126456052375686) (lf 14832787659) (lf 3318163) (lf 126456052375686)) (node (lf 35737953558553) (lf 66528037642343) (lf 100065759117336) (lf 35737953558553)) (node (lf 6912925767) (lf 134156727894226) (lf 12483076154) (lf 6912925767))) (node (node (lf 10330573028832560988168) (lf 16443449557) (lf 3227941) (lf 10330573028832560988168)) (node (lf 97318524510375) (lf 68725987057693) (lf 3539303) (lf 97318524510375)) (node (lf 1531963) (lf 15906660523) (lf 105563585773596) (lf 1531963)) (node (lf 14564335817) (lf 16980549845) (lf 14362001475) (lf 14564335817)))) (node (node (node (lf 11476770955) (lf 15906513101) (lf 8389500989) (lf 126458870415456)) (node (lf 8117414155484147122316) (lf 66526963769431) (lf 3408193) (lf 8117414155484147122316)) (node (lf 16308953267) (lf 193520556769360) (lf 3506553) (lf 16308953267)) (node (lf 139100906021021) (lf 16175194343) (lf 12886327360) (lf 139100906021021))) (node (node (lf 5570256915) (lf 123709085524113) (lf 3227907) (lf 138554706460786)) (node (lf 417827) (lf 136903762043033) (lf 3359055) (lf 417827)) (node (lf 1499191) (lf 1612345848116297766) (lf 1179715) (lf 1499191)) (node (lf 1728707) (lf 1085498367919390896) (lf 123157516910646) (lf 1728707))) (node (node (lf 5838659603) (lf 1744981) (lf 3277083) (lf 5838659603)) (node (lf 3288670217) (lf 14967005339) (lf 3473761) (lf 3288670217)) (node (lf 35737953443865) (lf 108807751488355205353373736) (lf 13087473688) (lf 35737953443865)) (node (lf 127008023044231) (lf 2007157) (lf 136351925076026) (lf 127008023044231))) (node (node (lf 1946378259) (lf 1540279456911474758) (lf 3211559) (lf 1946378259)) (node (lf 130853629149350) (lf 16980386013) (lf 3285391) (lf 130853629149350)) (node (lf 11584825526706189451290) (lf 130857723248842) (lf 10469810204) (lf 11584825526706189451290)) (node (lf 8560262142083443769480) (lf 1693419988130267192) (lf 15436636262) (lf 8560262142083443769480))))) (node (node (node (node (lf 1138823) (lf 1679437) (lf 136905573990584) (lf 16643981379)) (node (lf 12550643867) (lf 119311441748167) (lf 3326259) (lf 12550643867)) (node (lf 132504104607919) (lf 139103322218709) (lf 3506545) (lf 132504104607919)) (node (lf 103366643761306) (lf 1941613) (lf 1425443) (lf 103366643761306))) (node (node (lf 42334217805837) (lf 183623811153990) (lf 139104664395965) (lf 15435874405)) (node (lf 12953297041) (lf 53332287332377) (lf 3547567) (lf 12953297041)) (node (lf 133602945163411) (lf 1859683) (lf 3342715) (lf 133602945163411)) (node (lf 175926223011896) (lf 1974385) (lf 1425509) (lf 175926223011896))) (node (node (lf 12013756563) (lf 63227757764691) (lf 3449251) (lf 12013756563)) (node (lf 1324087979945549858) (lf 123709622395033) (lf 3342675) (lf 1324087979945549858)) (node (lf 1396146124410372118) (lf 131407143526567) (lf 16107307120) (lf 1396146124410372118)) (node (lf 1679561) (lf 7852679219) (lf 136351656640566) (lf 1679561))) (node (node (lf 118207768879239) (lf 5973385237) (lf 3408159) (lf 118207768879239)) (node (lf 11745452171) (lf 122060556288154) (lf 3228003) (lf 11745452171)) (node (lf 16711622839) (lf 136355549880550) (lf 133051108442136) (lf 16711622839)) (node (lf 5436416071) (lf 136905641320661) (lf 123158187999296) (lf 5436416071)))) (node (node (node (lf 106662426919046) (lf 7315529805) (lf 942139) (lf 123159664394326)) (node (lf 1286173) (lf 999917878962077846) (lf 3506487) (lf 1286173)) (node (lf 1466419) (lf 1843423) (lf 3277173) (lf 1466419)) (node (lf 35738222026781) (lf 13429788191944442740780) (lf 14362001443) (lf 35738222026781))) (node (node (lf 114910844559501) (lf 6510223433) (lf 139104597278908) (lf 133056342933606)) (node (lf 15100747921) (lf 123709622509781) (lf 3293509) (lf 15100747921)) (node (lf 1466517) (lf 827491) (lf 10201727000) (lf 1466517)) (node (lf 1597507) (lf 1657386792527921200) (lf 16644423800) (lf 1597507))) (node (node (lf 1237015) (lf 14430150867) (lf 3383707) (lf 1237015)) (node (lf 127005338427527) (lf 14967087315) (lf 3490135) (lf 127005338427527)) (node (lf 101167352037526) (lf 1071984270166769830) (lf 85772107743256) (lf 101167352037526)) (node (lf 1630279) (lf 134706483716307) (lf 13087752250) (lf 1630279))) (node (node (lf 963853893275631750) (lf 14832804051) (lf 3522847) (lf 963853893275631750)) (node (lf 4094042157) (lf 68725987057749) (lf 3424615) (lf 4094042157)) (node (lf 16711688377) (lf 16040960227) (lf 11678220316) (lf 16711688377)) (node (lf 14564270279) (lf 16443662549) (lf 133053792796736) (lf 14564270279)))) (node (node (node (lf 145140367032329) (lf 14832738507) (lf 8389566557) (lf 133055269191766)) (node (lf 10478164998020038606868) (lf 66526426882133) (lf 3522875) (lf 10478164998020038606868)) (node (lf 11289920815357025861650) (lf 1585320401323098192) (lf 3375481) (lf 11289920815357025861650)) (node (lf 139101174472891) (lf 139104396091597) (lf 16912449571) (lf 139101174472891))) (node (node (lf 1812111379) (lf 62128917192777) (lf 1949918) (lf 136355548954736)) (node (lf 123158188490896) (lf 136904298930391) (lf 3293515) (lf 123158188490896)) (node (lf 1548437) (lf 1892455) (lf 12214992950) (lf 1548437)) (node (lf 811075) (lf 132507057856689) (lf 12214362166) (lf 811075))) (node (node (lf 5838675991) (lf 14430134419) (lf 3490073) (lf 5838675991)) (node (lf 3825541159) (lf 14832787611) (lf 3375457) (lf 3825541159)) (node (lf 66524816023607) (lf 62129454243913) (lf 102264782405656) (lf 66524816023607)) (node (lf 127008023060679) (lf 134156727894194) (lf 126456320278586) (lf 127008023060679))) (node (node (lf 10268893333) (lf 16443482325) (lf 3309861) (lf 10268893333)) (node (lf 1071953480082866342) (lf 12839492372788570325020) (lf 3342697) (lf 1071953480082866342)) (node (lf 4094124083) (lf 15906463915) (lf 10469531676) (lf 4094124083)) (node (lf 15638077641) (lf 2039929) (lf 14362894422) (lf 15638077641)))) (node (node (node (lf 11476885643) (lf 15906611405) (lf 8389369917) (lf 131956428636256)) (node (lf 221207) (lf 53332287348761) (lf 3440961) (lf 221207)) (node (lf 16308986035) (lf 1585320401323098192) (lf 3539321) (lf 16308986035)) (node (lf 16980123837) (lf 16175194287) (lf 1425475) (lf 16980123837))) (node (node (lf 10134659219) (lf 132505178546321) (lf 3260675) (lf 138555109113976)) (node (lf 811043) (lf 136904298930389) (lf 3440975) (lf 811043)) (node (lf 30239992635415) (lf 1612345848116068390) (lf 1597584) (lf 30239992635415)) (node (lf 1859779) (lf 1085498367650955440) (lf 12214640694) (lf 1859779))) (node (node (lf 5838921751) (lf 6241820755) (lf 3326235) (lf 5838921751)) (node (lf 1400875) (lf 14966939803) (lf 3490145) (lf 1400875)) (node (lf 66524816023593) (lf 136905372803303) (lf 117657945423896) (lf 66524816023593)) (node (lf 963880284776317062) (lf 68727597867123) (lf 138550948364346) (lf 963880284776317062))) (node (node (lf 3959660571) (lf 1540279456911474710) (lf 3309863) (lf 3959660571)) (node (lf 1450033) (lf 15101304989) (lf 3375473) (lf 1450033)) (node (lf 103916399583387) (lf 130857723248810) (lf 131951865233436) (lf 103916399583387)) (node (lf 1663051) (lf 1693419988130136120) (lf 16107044931) (lf 1663051))))) (node (node (node (node (lf 1204359) (lf 6241755211) (lf 136904768684216) (lf 16644595832)) (node (lf 12550627475) (lf 999917878962176198) (lf 3359031) (lf 12550627475)) (node (lf 132503030849681) (lf 123709890928797) (lf 3539313) (lf 132503030849681)) (node (lf 102816283967642) (lf 68727060930637) (lf 12214255651) (lf 102816283967642))) (node (node (lf 112159850864778) (lf 1712209) (lf 139104127525053) (lf 16241279077)) (node (lf 15100780689) (lf 66526963769417) (lf 3178821) (lf 15100780689)) (node (lf 133603213598867) (lf 13060808269526108487714) (lf 3391869) (lf 133603213598867)) (node (lf 175926223011888) (lf 62129722695761) (lf 15436464230) (lf 175926223011888))) (node (node (lf 14161240211) (lf 47834460741651) (lf 3482023) (lf 14161240211)) (node (lf 1324114368224616482) (lf 136904298930329) (lf 3359063) (lf 1324114368224616482)) (node (lf 101717107859607) (lf 127008828350631) (lf 16241524850) (lf 101717107859607)) (node (lf 1745097) (lf 64329148424243) (lf 138550679928886) (lf 1745097))) (node (node (lf 118209782161559) (lf 6241820693) (lf 3440927) (lf 118209782161559)) (node (lf 12550758539) (lf 120960373571738) (lf 3309923) (lf 12550758539)) (node (lf 106115288719513) (lf 131957033582792) (lf 136349643374616) (lf 106115288719513)) (node (lf 5973352521) (lf 16712114419) (lf 12885729344) (lf 5973352521)))) (node (node (node (lf 11208417415) (lf 7315628109) (lf 207816020082746) (lf 14362124374)) (node (lf 33537051025429) (lf 999917328870719638) (lf 3522871) (lf 33537051025429)) (node (lf 32439284424723) (lf 15101321431) (lf 3309941) (lf 32439284424723)) (node (lf 68723839311931) (lf 16980517101) (lf 15435874339) (lf 68723839311931))) (node (node (lf 11879456905) (lf 7583965257) (lf 139104060407996) (lf 136354877866086)) (node (lf 15101075609) (lf 136903762043093) (lf 3342661) (lf 15101075609)) (node (lf 2007219) (lf 860261) (lf 10470162460) (lf 2007219)) (node (lf 581699) (lf 1657386792527724592) (lf 16912859260) (lf 581699))) (node (node (lf 1677910035) (lf 133605092925651) (lf 3326217) (lf 1677910035)) (node (lf 127005875298439) (lf 14967087307) (lf 3539287) (lf 127005875298439)) (node (lf 100617260679318) (lf 1071983720075411622) (lf 10200834072) (lf 100617260679318)) (node (lf 5839069255) (lf 134706483716275) (lf 117660227125306) (lf 5839069255))) (node (node (lf 1253401) (lf 16443416787) (lf 3178789) (lf 1253401)) (node (lf 7315267629) (lf 53332555767837) (lf 3457383) (lf 7315267629)) (node (lf 16711622809) (lf 16040960203) (lf 100066027552796) (lf 16711622809)) (node (lf 15638012103) (lf 139104933028053) (lf 136352327729216) (lf 15638012103)))) (node (node (node (lf 110510650499207) (lf 15906480331) (lf 8389566525) (lf 136353804124246)) (node (lf 10478164998020038606860) (lf 48934106603545) (lf 3350935) (lf 10478164998020038606860)) (node (lf 12550856883) (lf 193520556802136) (lf 3424633) (lf 12550856883)) (node (lf 12685107357) (lf 138554573168844) (lf 12215238710) (lf 12685107357))) (node (node (lf 3422724115) (lf 123709085556881) (lf 3162371) (lf 138554572243056)) (node (lf 319523) (lf 136903762043081) (lf 3342667) (lf 319523)) (node (lf 2007229) (lf 57731273252903) (lf 12483428410) (lf 2007229)) (node (lf 1630403) (lf 1085498367919587536) (lf 13087719478) (lf 1630403))) (node (node (lf 47832447000599) (lf 16309182611) (lf 3522841) (lf 47832447000599)) (node (lf 7046766631) (lf 14832722075) (lf 3408225) (lf 7046766631)) (node (lf 31339772715033) (lf 62129454243881) (lf 105563317338136) (lf 31339772715033)) (node (lf 118210990497927) (lf 134156727763122) (lf 131953878499386) (lf 118210990497927))) (node (node (lf 7969822186296669536392) (lf 1761367) (lf 3326245) (lf 7969822186296669536392)) (node (lf 130853696299178) (lf 15101305045) (lf 3244397) (lf 130853696299178)) (node (lf 4094124059) (lf 16040878283) (lf 117658213859356) (lf 4094124059)) (node (lf 15638143177) (lf 66527500640313) (lf 15033172035) (lf 15638143177)))) (node (node (node (lf 13624369291) (lf 15906480269) (lf 68727329366109) (lf 133055940280416)) (node (lf 19193348118) (lf 66526426882121) (lf 3473729) (lf 19193348118)) (node (lf 16308920467) (lf 15101321437) (lf 3187075) (lf 16308920467)) (node (lf 16980091037) (lf 1958119) (lf 1597614) (lf 16980091037))) (node (node (lf 10403111059) (lf 132506252353681) (lf 3293443) (lf 10403111059)) (node (lf 1315106069726691362) (lf 123709622493337) (lf 3457359) (lf 1315106069726691362)) (node (lf 1396146674501828646) (lf 1612345298024710182) (lf 14362476630) (lf 1396146674501828646)) (node (lf 696397) (lf 1990771) (lf 126456051843126) (lf 696397))) (node (node (lf 100615582834835) (lf 7852433491) (lf 3391773) (lf 100615582834835)) (node (lf 163830185680930) (lf 14161633435) (lf 3514795) (lf 163830185680930)) (node (lf 66524816023577) (lf 132506789404873) (lf 123155503644696) (lf 66524816023577)) (node (lf 1035937878814244998) (lf 68727597867093) (lf 12885450816) (lf 1035937878814244998))) (node (node (lf 3959644179) (lf 1540279456911376406) (lf 3309867) (lf 3959644179)) (node (lf 62126769446957) (lf 16980353237) (lf 3441009) (lf 62126769446957)) (node (lf 102816351084699) (lf 130857723052202) (lf 133051376877596) (lf 102816351084699)) (node (lf 181424519471170) (lf 1693419987324829752) (lf 16107724912) (lf 181424519471170))))) (node (node (node (node (lf 1204363) (lf 7315497035) (lf 1024115) (lf 16912449603)) (node (lf 12550627467) (lf 8191327264458147414166) (lf 3424567) (lf 12550627467)) (node (lf 132504104607889) (lf 139103322218701) (lf 3359091) (lf 132504104607889)) (node (lf 1548349) (lf 68727060930605) (lf 12482723875) (lf 1548349))) (node (node (lf 112160656171146) (lf 6510223437) (lf 139104597410012) (lf 16912449637)) (node (lf 15101075613) (lf 53332287234073) (lf 3227973) (lf 15101075613)) (node (lf 1515699) (lf 16309346531) (lf 3416479) (lf 1515699)) (node (lf 175926222979120) (lf 62129454063665) (lf 16107552880) (lf 175926222979120))) (node (node (lf 1243039678253408274) (lf 63227757748243) (lf 3514795) (lf 1243039678253408274)) (node (lf 100617059360903) (lf 136903761928345) (lf 3424599) (lf 100617059360903)) (node (lf 101167352135846) (lf 1071984270166999238) (lf 16644178040) (lf 101167352135846)) (node (lf 1745101) (lf 7718199347) (lf 105565599039546) (lf 1745101))) (node (node (lf 118209782145171) (lf 7852433429) (lf 3473695) (lf 118209782145171)) (node (lf 102266259726474) (lf 122059885199514) (lf 3342691) (lf 102266259726474)) (node (lf 136901614297241) (lf 136355080093896) (lf 138548666662936) (lf 136901614297241)) (node (lf 5436416009) (lf 139104664576213) (lf 126456722931776) (lf 5436416009)))) (node (node (node (lf 13355901063) (lf 7315496973) (lf 2072701) (lf 126458199326806)) (node (lf 51131384569883) (lf 1777753) (lf 3359035) (lf 51131384569883)) (node (lf 63225878470707) (lf 1827031) (lf 3342709) (lf 63225878470707)) (node (lf 68723839311901) (lf 16175177933) (lf 16107044899) (lf 68723839311901))) (node (node (lf 936845489248239752) (lf 7584096337) (lf 1139544861982818492) (lf 138553901154406)) (node (lf 15101075601) (lf 119311441764505) (lf 3162443) (lf 15101075601)) (node (lf 1548473) (lf 893029) (lf 1179683) (lf 1548473)) (node (lf 614467) (lf 1657386792259289136) (lf 102266795671606) (lf 614467))) (node (node (lf 47830433718291) (lf 16309199059) (lf 3178773) (lf 47830433718291)) (node (lf 126455515504774) (lf 14967087259) (lf 3244381) (lf 126455515504774)) (node (lf 1515577) (lf 1908841) (lf 11678187544) (lf 1515577)) (node (lf 6912811079) (lf 134706483585203) (lf 123157785346106) (lf 6912811079))) (node (node (lf 10330573028832560988180) (lf 14832836821) (lf 3195173) (lf 10330573028832560988180)) (node (lf 7315234829) (lf 53332555702301) (lf 3506535) (lf 7315234829)) (node (lf 136902151184537) (lf 15906660555) (lf 102265050841116) (lf 136902151184537)) (node (lf 13490512009) (lf 16980582645) (lf 138551351017536) (lf 13490512009)))) (node (node (node (lf 110511187370119) (lf 14832771277) (lf 8389501021) (lf 138552827412566)) (node (lf 14832345237) (lf 53332287348809) (lf 3375425) (lf 14832345237)) (node (lf 12282388627) (lf 193520556802128) (lf 3449251) (lf 12282388627)) (node (lf 16980091067) (lf 1974511) (lf 12483674170) (lf 16980091067))) (node (node (lf 5570224147) (lf 132505178579089) (lf 3187075) (lf 136355683172466)) (node (lf 352291) (lf 119311441666201) (lf 3391821) (lf 352291)) (node (lf 1098981675520901268) (lf 1612345848116297798) (lf 12886081600) (lf 1098981675520901268)) (node (lf 1663171) (lf 1085498367919587504) (lf 117659958689846) (lf 1663171))) (node (node (lf 3691175955) (lf 8929188018558074372242) (lf 3244315) (lf 3691175955)) (node (lf 3825606697) (lf 14967005387) (lf 3440993) (lf 3825606697)) (node (lf 66524279136281) (lf 66528037642281) (lf 10201096216) (lf 66524279136281)) (node (lf 127007083520135) (lf 133605831098546) (lf 133053390143546) (lf 127007083520135))) (node (node (lf 1269787) (lf 48934106488855) (lf 3162407) (lf 1269787)) (node (lf 130853696299174) (lf 15101305037) (lf 3342701) (lf 130853696299174)) (node (lf 3959840795) (lf 15235375275) (lf 123155772080156) (lf 3959840795)) (node (lf 15638012041) (lf 1693419988130267224) (lf 15435874371) (lf 15638012041)))) (node (node (node (lf 13624500363) (lf 663623) (lf 14020088509751603462204) (lf 136354475212896)) (node (lf 10537345169) (lf 66526426882073) (lf 3506497) (lf 10537345169)) (node (lf 102816619585683) (lf 15101305041) (lf 3219847) (lf 102816619585683)) (node (lf 1581121) (lf 1958063) (lf 14362722390) (lf 1581121))) (node (node (lf 12013723795) (lf 1080978823225868432) (lf 3326211) (lf 12013723795)) (node (lf 1368103) (lf 136903762026649) (lf 3490127) (lf 1368103)) (node (lf 1396146674501828630) (lf 128108608643271) (lf 15033565280) (lf 1396146674501828630)) (node (lf 11953940565911115726914) (lf 7852679267) (lf 131953610063926) (lf 11953940565911115726914))) (node (node (lf 118207768879251) (lf 6241853525) (lf 3440925) (lf 118207768879251)) (node (lf 102816082649227) (lf 122060556353738) (lf 3539297) (lf 102816082649227)) (node (lf 12953526455) (lf 136904835915977) (lf 126454038577176) (lf 12953526455)) (node (lf 1035945575395639430) (lf 13724936101522781798484) (lf 13087801408) (lf 1035945575395639430))) (node (node (lf 1270046982634954770) (lf 1540278906820018198) (lf 3162419) (lf 1270046982634954770)) (node (lf 62126769446953) (lf 16980353229) (lf 3457393) (lf 62126769446953)) (node (lf 103366643826858) (lf 129757540335786) (lf 136349911810076) (lf 103366643826858)) (node (lf 1679563) (lf 136905574121688) (lf 16241279043) (lf 1679563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a31ec2510509 0x8bc111463f865e 0x190e0f881c88c83 0x1182322c52909d1) (w 0x191e24b84618a52 0x192630c83510c3d 0x1282325c03d0301 0x1dc0c044a18892)) (q (w 0x193e28b85148c9b 0xc9c1a346518936 0x195615b81c88ca7 0x145432bc51709ad) (w 0xfec32dc3190cb3 0x197e1a883f68cbb 0x144a330c46109a5 0x14541fd46638a52))) (q (q (w 0x14a426945158886 0x199e33083188ccb 0x197c19b86450a25 0x14a4247466986a2) (w 0x19ae22284ec891f 0x1212333c6670139 0x6ec1bc466d8cc6 0x94416f466f836e)) (q (w 0x19ce29484fa8ce3 0xc6233ac65907f5 0x112e225867789a6 0x13d233cc44908d5) (w 0xe2c23884f58a22 0x13d4253467b817a 0x3e21c5c1bf0716 0x31c0a544f581c2)))) (q (q (q (w 0xf2c1bc467d80c2 0x1a06090817e8cff 0xa2a341c18b0af5 0xfd41d7468580c6) (w 0x134c27d81a70632 0x49400543f5892e 0x11b428e847e824b 0x4f2088c0bd0222)) (q (w 0x19cc274447f82a6 0x61c32646738752 0x1a1e1c683b48c9b 0xde2344c3e107a9) (w 0xd841ff468b871a 0x1a3e2f9800a8d1b 0x127c348c4dd09b5 0x69434ac3170d27))) (q (q (w 0x12f628084bc8d2f 0x121a25fc4dd097d 0x198418b44438886 0x12462938490890f) (w 0x2a34cc5df0015 0xc0c0e4469b8b96 0xabc32a4303860e 0xc1e34981a4855f)) (q (w 0xfea32ac5290909 0x195424b469d8ca2 0x1a86223848a8d3f 0x1194351c517098d) (w 0x1312353c27d0d4b 0x1aae28986a98a52 0x110c23246ad84fa 0x1ac62da800a8d5f))))) (q (q (q (q (w 0x1852359c6a30975 0x1ad62f085b702a6 0x72235bc0c90299 0xa642e146b985fe) (w 0x134a35dc5b90b6e 0x1afe13e86bd8d52 0x149c29246c1862e 0x111e22384688a4b)) (q (w 0x16e42f181530c3d 0x1b0e25281be88d3 0x110605e844108e9 0x100a23ac3e10805) (w 0x6c0bf46c587ca 0x6d40dc828c8d8f 0x1b2e070837c8d93 0xf4a366c1030351))) (q (q (w 0x14a425c46cf87c2 0x18d2369c4d30da3 0xffa36ac62f06b6 0xd6c30746d787c2) (w 0x19ac26446d98c22 0x1b7628b84ba8db7 0x1b7e06483a10695 0x175a370c0c901f1)) (q (w 0x16b2371c57d0316 0xd32372c56b031e 0x3e2373c1b50376 0x2a374c43101be) (w 0x37c07a46eb8b3a 0xedc0f983668ddb 0x47c0a446ef8772 0x111427f46f180ba)))) (q (q (q (w 0x167c14c85aa8de7 0x141e29485068deb 0xc6a37bc10b02fd 0x4bc0c0431b8cb2) (w 0x6042e646f9824e 0x1bf628e84348df7 0x1bfe05e800108da 0xfea380c34f07f1)) (q (w 0x10d400047038552 0x19b41fe4435886e 0x54c2b244378282 0x54c2cc466d82a2) (w 0x124a383c5950e0b 0x55c1fd44498892 0xc6c0ab87028927 0xe341bd431b8552))) (q (q (w 0x13fc222849c8e07 0xf640c3842a888b 0x1c2e1c684268e13 0xb7c35cc2fd0d71) (w 0x68c34f813e8e1b 0xabc02f82868d3f 0x4b421540098012 0x10b409a84268e1f)) (q (w 0x1c4e1ae83b48e23 0x1c560db81b905cd 0x12ba38bc34f066d 0x55c2f644af8a3a) (w 0x1c6e12882e68e33 0x72238ec51709d5 0xbdc16f471f85ee 0x34008828c8e43)))))) (q (q (q (q (q (w 0x1c9613781c88e47 0xb8225cc6630971 0xd9c1da46638426 0xaac15881c886cf) (w 0x1ca616081c88e4f 0x1cae1ff81310809 0xffa396c29f07f5 0x38c07c472f86ca)) (q (w 0x1cce10082e68e63 0x129239ac443027d 0x1bf60df80010dfa 0x100239bc1210299) (w 0x4840c24739869e 0x1cf613884268e77 0x140a183c3070629 0x1cdc2ca473f89ba))) (q (q (w 0x1d0612882888e6f 0x1d0e17f81ff05c5 0xf42342c2af0d09 0xa6c18a474584e6) (w 0x1d2617c842a8e8f 0x1a9604e86a504f5 0x274330c6610629 0x1c6c16f807705d2)) (q (w 0xb9a3a5c251061e 0x14c04e46638cc6 0x1d3e09083d68e9b 0xd2a3a8c1170291) (w 0xf423a9c1f303d2 0x4bc2014755864e 0x63e0c781a28eaf 0x8fa34ec69d0345)))) (q (q (q (w 0x71c0e28321014a 0x1d6e35e83188eb3 0xd54061475d84fa 0xeea3afc33d066e) (w 0x69c1fe80fb069e 0xaec394476182ba 0x4b409a817e8e53 0x1d9603d809c8ec7)) (q (w 0xd44154865b07f9 0x14c14d86a68cb7 0xe441bc47678e9a 0x1cfe39f84da8ed3) (w 0xd4e1a982330751 0x1dae20382510b51 0xf423b6c2010701 0x1dc6193876f87d6))) (q (q (w 0x1dce18c86d30445 0x4fc350c6a10995 0x1abe357813e8eeb 0x112e19b844b09d1) (w 0x4fa3bbc1270805 0xcdc1a78401029e 0x132c26e848b09de 0x42c2ca877984fa)) (q (w 0xafc02a854e8ef7 0xab42cf81d10ef6 0xf541918777051e 0x16942ca83e307a2) (w 0x131c32b83148ef7 0x1df602d827d0caf 0x168417481d10dea 0xc3c18582e50b3e))))) (q (q (q (q (w 0x16543b885a50ef6 0x1dfe3bb83d48ef7 0xea23c0c3e3055a 0x1543bc4783845e) (w 0x1ddc14782bf0a9e 0x16941f183d50216 0x1a9c04e47798b2a 0x1dc3c3c05b0f0b)) (q (w 0x16823c4c59f0dea 0x1de43c4878b8616 0x1654187859f03a2 0x1dec00d83810646) (w 0x1de63b885a50862 0xc6239dc0e50e75 0x10242d6477b8456 0x1e3617282fd0f13))) (q (q (w 0x1de439d878f8b2e 0x16843b3854e8e77 0xf543bb8729057e 0x1dc0e3859d07c6) (w 0x1e463b885a503a2 0xcf419b80d50185 0x9e426584dd09de 0x125423d84c30492)) (q (w 0x421e843f09a2 0x1e142c1859b00b2 0x1bd42cf81d100ee 0x4e412c83bd0f16) (w 0x10c400d83810646 0x1cec3c887710b4a 0x1cee3bc830f0b3e 0x1cea3bcc0990ad5)))) (q (q (q (w 0xdc40c2473b8402 0x16743c7812507ae 0x1e4620485968f1f 0xf541f385ad010a) (w 0x1cec005878f0086 0x4943c8478f8b3a 0xf441f385ad07ae 0x1cec3c7859d06de)) (q (w 0xb9403b87668e77 0x153c2cf81d10b42 0x1ddc39482bf04de 0x16741f1878107aa) (w 0x14c23c0c5a5038e 0x1cfc1d4478f805e 0x1e561178793862a 0x1e5e09083eb07a9))) (q (q (w 0x14c2256c4ad037d 0x2243b3854f013e 0x14001878d00ee 0x7442ca87970b2e) (w 0x1dc04e478d8b3e 0x1e6617483148f2f 0x11943cc879705c9 0x131c294851709a6)) (q (w 0x1e3402d827d098a 0x1e2c2cf81d10dea 0x169439d8781061e 0x1cec1b7876e8e77) (w 0x1dbe00883488e77 0x166239dc7710e75 0x1942a7477182ba 0x121633284848f03))))))) (q (q (q (q (q (q (w 0xffa332c673066d 0x1543ae43b18762 0xd4411786648ce7 0x1e3626e84ca8ccb) (w 0xc843cdc0ab047d 0x12840c7479d872e 0x128c246479f89be 0xa140078288891b)) (q (w 0x1e7e3cf83148f43 0x9cc1e8836b0865 0x1e421b5c73b05be 0xdb421947a38242) (w 0x13221b5c73b06d6 0x39a1b6c27d0a02 0x16c333473b82fa 0x1e840ee82848f4b))) (q (q (w 0x1ea611783168f4f 0x1cba3d5c22f0759 0x3406747ad8566 0x13b2067c1470292) (w 0x6c39d436d86da 0x1ebe1eb83810e77 0x1e923d8c0830ad5 0x1e8c2ca47a580ee)) (q (w 0xf34397828f0f4a 0xf521e6c59f0b42 0x16ac1e687a387ca 0x8bc3d783230cca) (w 0xc2c2cf85a103a2 0xb7c1728431061e 0x169c10d82150706 0xe3c2d283910b5a)))) (q (q (q (w 0xdae2ce836b0392 0xf361e8812d07ad 0xdae1b587a5864e 0x13fc28084d9062d) (w 0xc623d9c3a90f5f 0x13fe27f850109b2 0x1d6c13c47b58752 0xf94397475b845e)) (q (w 0x1ee602d809c8f6f 0x128c277846b0ebe 0xc5c26d84df09ba 0x165c041856b05e2) (w 0x139423d83250812 0xa440df84ab09a2 0x8bc0e8875b052e 0xef42d185830b36))) (q (q (w 0x9442cf85a50482 0x1dc1c785a70406 0x16b410d821505c6 0xdac12781c90722) (w 0xc82235c5a10b3a 0xacc0e4821b0432 0x1dc3a6475f849a 0x145c23287bb85c6)) (q (w 0x9b439747bd898e 0x9e23dfc1c90e52 0xb142a781d10f7a 0x86c10c8321051e) (w 0x167c12087bf042a 0x16741b5846b0ebe 0xec419042198b4a 0x724394826d04d6))))) (q (q (q (q (w 0xdac2ce8219071e 0x1dac2d6421988d6 0xec6055854e84db 0x6fc270851d0949) (w 0x8b41ee8325094b 0x13bc1d4865f066e 0x14a426e84fb0a26 0xd4413c84c50996)) (q (w 0x2ac298422d83a2 0x167c116829f0a9e 0x80c1c885ad0ed6 0xef42d185830b36) (w 0x11ac1b582410706 0x169410c85ab0b4e 0x8b612781c88433 0x8661b5859d0432))) (q (q (w 0x864235c38f0459 0x9b210cc36b0b3a 0x167412681c90722 0x1edc37a424d86d6) (w 0x9040e8875b051e 0x167c2d385a506d6 0xd4419b424d849a 0x864126878a84db)) (q (w 0x8661b5859d08d6 0x9361f2811907a5 0x9ac3abc7570855 0xe441f081c904d2) (w 0xe0439d82e28ebf 0x93c0e482150436 0xf941e9839d064e 0x16741b58219064e)))) (q (q (q (w 0x129e25381be8e77 0x1de23b5c4d30629 0xbc41e9812b0252 0xd1c1a7879307ca) (w 0x9041c1875b0396 0x16b410c839d064e 0x8bc2ce836b0ebe 0x1b140b6854e8ebf)) (q (w 0x8743af828f0536 0xc2c2cf81c90b42 0xb64128824f0596 0x169c1b5859d0e76) (w 0xd2400881da8e77 0xda41a34011868e 0x167c37a875a8ebf 0x169c1b5824104a2))) (q (q (w 0xe7439d875f0396 0x1dba3adc219064e 0xb8c00d800b06d2 0x72410a821b0702) (w 0x168412782550616 0x167439d875f0eb6 0x8641ce832706d6 0x1cee1ad83fe8433)) (q (w 0xdac2ce846b0431 0xdae37281a28433 0x1d2a235c3e1084d 0xa3c0ee828d0096) (w 0x16623adc59d0f4e 0x14439b4779831e 0x1c8c2cb874b0096 0x1e9c147875b0812)))))) (q (q (q (q (q (w 0x1e9c15c854f0b3a 0xb7c35c85ad0b3a 0x1cde2ce81c903fe 0x1cdc2d082b30f4d) (w 0x1e5a159c30f0b3a 0xba4117805b090e 0x72433181ff05be 0x16542cf85a70b3a)) (q (w 0x1c860ff87208e6f 0x72439b874b8b42 0x11aa39bc2b30b3a 0x1ef62d6875b8d72) (w 0x153c0b380610291 0x214090800b0ece 0x167c2048597010e 0x16740e4866300ee))) (q (q (w 0x1694159859f03a2 0x4641ea47378e6e 0x1cdc3a547c187ca 0x16743de859d0392) (w 0x14c2a747378432 0x1eda3e1c27d0e97 0xb923dbc6c1051e 0x1edc17482f10f62)) (q (w 0x8bc02d84090b2e 0x1ec62d281d10b4e 0x16543c881210f45 0xc2c0ff85a10f62) (w 0xacc2cf859d0392 0x167410c87bd0e6e 0x12ae25581be8567 0x11cc19b84d1039e)))) (q (q (q (w 0x35c1e880bd0646 0xff41d783d907ba 0x146427785030cbe 0xc4c1c384db09ba) (w 0x1cde11783510f26 0x1cdc17481ff05bd 0x166c2d087a7051e 0x80c2d285a30b06)) (q (w 0x16ac2d3859d0392 0x16740e487210566 0x168437a87368f47 0x7fc16f82e905ee) (w 0x168c2c1859b0f46 0x16740e482030b4a 0x1cde15985ab0b4e 0x8bc2d283510895))) (q (q (w 0x5740d1444b8b4e 0x16b40ff870c8f47 0x1c362ce81c90e6e 0xa8439bc0ed0715) (w 0x19dc1d483af054a 0xd442d1859b09f6 0x1ec632c83f68cef 0x10a417483d90626)) (q (w 0x107418947b7885a 0x13a429484d30cee 0x8bc19b86650cd2 0xde437a832303a2) (w 0x167c18581ff0b42 0xd443868431061e 0x8642d382b30b56 0x16740e482030b4a))))) (q (q (q (q (w 0x199611b83b88567 0xcdc19e80d506b1 0xa2402f854e81ab 0x10a21acc28f0552) (w 0xf841ea86698252 0x1b4e36983168cef 0xf941ea811b0f21 0x10ca33bc6770b5a)) (q (w 0x8dc298470d872e 0xacc1cb867706ce 0xace10c859d0392 0xdd4397826f05bd) (w 0x21c1734677872e 0x1ef617e846a8f23 0xf8c1e886770865 0x14c3ae46778566))) (q (q (w 0xafc3e3c54f0f8b 0x169c397822f051e 0x1c5a3e4c5a503a2 0x89426e83b509de) (w 0x14c13e875d0996 0x132e14782bf0a9e 0x165438bc05b027d 0x42c20485970242)) (q (w 0xcdc27685010912 0xffc201834f029e 0x16840e887c90996 0xc3c18585ad0b3e) (w 0xc8c33b84310f7a 0x8641f183d107aa 0x197a244c2b30b4a 0x1dca25cc6410972)))) (q (q (q (w 0xe5c1b384cb844a 0x1bd40e884b90b4e 0xb7c0fd87a70b3e 0x12242d582190b3a) (w 0x9cc13883d90b4a 0x16743d344b98566 0x14c35683f68cef 0x153c0e88351053e)) (q (w 0x10cc1cb879d0b4e 0x12e42d086770b3e 0x169424485ab038e 0xacc139827107b2) (w 0xf441ba82de84e7 0x9cc159843304de 0x1bd411783128973 0xb7c17482f50b42))) (q (q (w 0xcdc274852909a6 0x169c2cf835103a2 0x16741cb83750f4e 0x12242d582b30b4a) (w 0x12e413983d10646 0x12e617e842684e7 0x169a139c2730865 0x1e02274c5a504da)) (q (w 0x19de2cc870702ba 0x13a432086dd09d5 0xc8c22544eb8b4e 0x112e2d281d107a2) (w 0x1d7408c805b0b29 0x1bd42258367044a 0x16940e8830b0b42 0xf542cf84310b56)))))))) (q (q (q (q (q (q (q (w 0xd9e10c848904e6 0x112e1bc81fb0ee5 0xc3c15983eb06cd 0x104432f427384e6) (w 0xc4c26d84dd0a32 0xc0c21342b38f26 0xd9e0e886408607 0x2a208c1ff0391)) (q (w 0x89418c4489807e 0x9ce3d2827289b7 0x167438f86ad849e 0xc8411a85308dbb) (w 0x132413c828f0f03 0x74427484ed0a02 0x72436e82510b3e 0x10c42d282410d5a))) (q (q (w 0xe5c2ce82730646 0x119417b87ba89db 0x74413c84c70a2e 0xa3c162859f0a9e) (w 0x16ac39787ad0f7e 0x16741e5837509da 0x10c42d282730482 0x1aac13c44ed872e)) (q (w 0x1ab60ae869c8a03 0x5f418187890b2d 0x1e020bec59d079e 0x1d342a7430385ee) (w 0x119432f85ab058a 0x131c29485170a26 0xc0c1478279098a 0x1dc0be83d307b2)))) (q (q (q (w 0x7fc17b837f05c6 0x93c2cf81c903a2 0x90410c859d04a2 0x169c21885a504e6) (w 0xca20bec4ed072e 0x6d40ef42c58376 0x76e0da81da83bf 0x77212bc1b904ad)) (q (w 0xc3c38d41dd836a 0x2de05b80dc8607 0x7f206ec33107bd 0x2e408941fd835e) (w 0x30e05a80c28227 0x312124c1b10491 0x2ec19240b5816a 0x2e605c81108177))) (q (q (w 0x2062c3050eb1 0x10fc0004111887a 0xc9621c8000860b 0x2f2000c43b0001) (w 0x11bc05e432988da 0xf7e23880bc879f 0x6fa05ec4730179 0x12dc10841bf8952)) (q (w 0x10e6290840c8423 0x1172206c5230819 0x149c108443b8a4e 0x10f626e84528423) (w 0x138221fc4a308a9 0x147423b44538a3a 0xf3e28f83ce88ab 0xc9222ec51109c5))))) (q (q (q (q (w 0x14441ef43258a22 0x11b628884a687bf 0x6fa000c4f90001 0x134425941bf89f2) (w 0x446268811088df 0x1132238c4d10955 0x1254228444d892a 0x116e24a845a88a3)) (q (w 0xc12239c4950905 0x6cc05d4305892a 0x6ec00540bb8656 0x11de0d5800a8657) (w 0x2a241c6010015 0x1b6c19b44958bfa 0x9cc2ce822c8947 0xa741498470894f))) (q (q (w 0xa76280865e8527 0x5f4254c30b0865 0x16740ff822c82fb 0xc9c1bc822d84e6) (w 0x5f41ce82190957 0x69422283ac82fb 0xfec355827a888b 0x12de246813e8967)) (q (w 0x10ca135c26b0e89 0xc1427344c58732 0x69c32883fc898f 0xee41da80fb069e) (w 0x137605f834a89a3 0xb82066c0cd0dd5 0x138613d80770482 0xa32271c0530d49)))) (q (q (q (w 0x72c11144ed83b2 0xdae250836a89f3 0xbd62ce82f50391 0x68a259c0550965) (w 0xe0c1bc45018c8e 0x13e627c82848a23 0x12ca28bc3830751 0x1c241fd44b382ae)) (q (w 0x1284289851d8346 0x10ca28fc4cd0d52 0x1e6c2a74521873a 0xf43754523853e) (w 0x74293c2890f42 0x92c294c2df05c2 0xbd4185859d0392 0x11941e085148c8f))) (q (q (w 0xdaa271c74d09c6 0x90413d84cd0a3e 0x574271807705c2 0x2ac2cc854f00a6) (w 0x72411f80c5015e 0x148c0be85a90b3a 0xc2c19086470b3e 0x101c2d640c585ea)) (q (w 0x31606285aa847f 0xdae09f83c507f5 0x8f6190823d0a61 0x16a228ac30b05ea) (w 0x102c2cb4523880e 0x31628a80c48c8f 0x16b43a481930c8d 0x5742714515880e)))))) (q (q (q (q (q (w 0x14542cc464780ee 0xa3c18582e10c8e 0xaf4138859f0a9e 0x72406282ab04d2) (w 0x16a42d582f50b3a 0x18c37540c582fa 0x4bc21540098012 0x8fc1f687568557)) (q (w 0x72417a80c50576 0x3160be85a90b3a 0xed211fc0a50a61 0x9bc39e42bb869e) (w 0xebc06b83f8857b 0xd741a342f586ae 0xfb6096818086af 0x14560f681e90769))) (q (q (w 0xede1dc81f3076d 0xeea323c39d0ca5 0xc9c1bc4651820e 0xfda355c39d0ca7) (w 0xfa41e946dd81ba 0x82410282228e37 0x9f401b82488e5f 0xc14261473d84f2)) (q (w 0x9e413e80370492 0x8641ae8646806f 0x1d661c687108e8b 0x130413981e1037d) (w 0x168c13c873d0482 0x1baa260c5a90b36 0x191c12a81d783ae 0xba43ac85ac8f03)))) (q (q (q (w 0x136e26d83b48f13 0x10761d4841d07ed 0xbce23684cf05e5 0x8040ff82af0a4d) (w 0xc3c2ce82df05c2 0xe3c0ff837888db 0x1e6e0fe8222899f 0x1a1a3cec22f0631)) (q (w 0x1a42764687872e 0xebc106873680d3 0x169a276c3510752 0x166c2d184ed0eb2) (w 0x1cde2d682e90b56 0x14a618782510a51 0x61c183819b0b31 0xd7425547ad81f6))) (q (q (w 0x9e2255c6470e8a 0x195e0e582410cae 0x1eee18180810611 0x1a4e0d186930629) (w 0x74c32381f50509 0x7143dd47bd84e6 0x94413982010386 0x2600482868f77)) (q (w 0xa1423681d30d71 0xc0a236c30f0b3a 0xf1c13d40818102 0x73437e47bf827e) (w 0xbbc333877300b2 0x1dc041856b05da 0xba416f82e103f6 0x1f262c1859b0b46))))) (q (q (q (q (w 0x1cca066c6f10199 0x102c2cb8733810e 0xd3c066834a8f97 0x1f361fd83f7029e) (w 0xf0c1a784dd08fd 0x165438383fb07fa 0x21c10082e289bb 0x16641ce84dc8f9f)) (q (w 0x9e41e0865e89bb 0x134c26b86a90c9e 0xefc33584e88fa3 0x90413c829d0992) (w 0x8bc3e883130f92 0x16940e8870d0b4e 0x1bd42cf85ab0a42 0xa762d4840b0b2e))) (q (q (w 0x1e262d484070f11 0x1eb41f6c3ed0851 0x1c4435c82cf076e 0x1bd42ce838d0f12) (w 0x102c2cb84070b5a 0x1e2614e84310b52 0xf643d6c1970855 0x102c2cb84070b5a)) (q (w 0x21c10082e48f93 0x165c3e487cc8fa7 0xdcc0c147d58816 0x64c3cb842d05ca) (w 0x1f542ca84dd00b6 0x165c3e984070b5a 0xc1425a43738816 0x91c3ebc79b0fab)))) (q (q (q (w 0xdcc0e582790e5e 0x123436886a90c9e 0x137c26984d70cf2 0x160c2cd82e90632) (w 0x3340a547d9845e 0xf042ca83fb029e 0x1b0413c804b00b6 0x165c3e983730396)) (q (w 0x137c24686790816 0x135c32784d30d52 0xdc41a340cd8626 0x10941d48183069e) (w 0x65c21443738706 0x101c2d687cd07b2 0x1f4e205859701ca 0x1f4c26e819307d9))) (q (q (w 0x16b42d5837306fa 0x16a42058597080e 0x524095807486e7 0xf042ca83fb029e) (w 0x1b0413c804b00b6 0xdcc0e581eb03de 0x33435c82cd059e 0x123435486f30c9e)) (q (w 0x137c26984d909ae 0x16ac2ce87d90626 0x101c2d686f50b3e 0x8bc14e84310b52) (w 0x842066c7890b4e 0xca417780230712 0xbd4361845900fe 0x91c12184350002))))))) (q (q (q (q (q (q (w 0x193c13d82210782 0x135426b86a90de6 0xc640e684d309b2 0x102c029875d0cce) (w 0x42c1e44001845e 0x3941c081850646 0x72c2ca87c90f9a 0x193c13d827900b6)) (q (w 0x134c26b86a90a0e 0xb2c16b82d90632 0x42a780cd0482 0x168c3c485a7045e) (w 0x167c2d585830b36 0x16a420585970dea 0x1c42000c29d0862 0x169c1c68379059a))) (q (q (w 0x8e1628431045e 0xc62066c38d0895 0x8c06685a70fa2 0x42d282c503a2) (w 0x167c2d5829d0862 0x16a420385ad0dea 0x8e23d80b48003 0x75a066c3c104f5)) (q (w 0x194c1c0821901ca 0x129a0f7c39d064e 0x7bc0ff820103ae 0x1e9420482550b2e) (w 0xe7425587590b5a 0x7be20a81a283af 0x194c10c81c30729 0xd3c3234211873a)))) (q (q (q (w 0x1bcc13c83a90396 0xc6426984d90d52 0x90416b86530706 0x8bc1ce85210f4a) (w 0x1bd42cf81d70b4e 0x1d1410841d78002 0x1e9416886570ca6 0xba41ce86f50b3e)) (q (w 0xd340f683488443 0x194c1668432853b 0xc9c1ce83d10842 0xd3c3ca85a685eb) (w 0x194c32384ab0706 0x88417a82d10cae 0x167c1ce81d705d2 0xc4a0ebc0010dea))) (q (q (w 0x51c117814f0cea 0xf541a185a707b2 0x10cc090874f098a 0xf5421181808443) (w 0x169c1f4870a8687 0x6f40fe4373845e 0x1aa41828037096a 0xc643ae84d300b2)) (q (w 0x10242d683730ee6 0xef42c1859b0b2e 0x1d8a1c4c5a503a2 0x4843a783d506ee) (w 0xf243c385948793 0x74417082df00ee 0x40eb83890b4a 0x33a1e4c59f0dea))))) (q (q (q (q (w 0x4841ea80cf8262 0x1bd400081d70712 0xaec19b43898b3e 0xaee1e6832306de) (w 0xaea1f6c38d0859 0xd9c11185a7044a 0x19ac3cb82e503f6 0x13342648679097a)) (q (w 0xe242ca805b04fa 0x437a83c90862 0x167c0eb85a503a2 0xf260c583068713) (w 0xdc13c825d0cbd 0x134c26b86a90c9e 0x108e0e8822f0626 0xc2409a80830301))) (q (q (w 0x4840e181c507aa 0x16b4204859704e6 0x108c38685a68897 0xef40eb85a505d2) (w 0x160c2d5859f0dea 0x11661c480010b36 0x16641f4819b0851 0xe341db80fb0792)) (q (w 0x1df42ca44ab872e 0x1bd42cf83110896 0x16c13e44c585d2 0x134c09086a90b2a) (w 0x12ac2cb83150686 0x131435c83010ad6 0x108c2d38459059e 0x166c2ce838905d2)))) (q (q (q (w 0xef437a85ab0b06 0x75c2d281d10002 0x4d41e943438b3e 0x6040c283770713) (w 0xc5222cc12105c6 0x20c2b584c585e2 0x1c1c0f783fa89ab 0x144c26684a10b32)) (q (w 0x28c01341ef8d52 0x540f78107005e 0x129c2d382250a62 0x7ec0ff83670446) (w 0x1f3c37582e308b2 0x12f400082550b56 0x10242cb84d50992 0x9e435184d70b5a))) (q (q (w 0x16940e883430482 0x5637a859f03ae 0x13a419b834f09b5 0x6141e9832306e2) (w 0x16942d58121019e 0xd3c328402f8862 0xfec1fb85310e0e 0xc5418c8413044a)) (q (w 0x1aa428986a309ae 0x108a067c4310b56 0x169c1178351083a 0x135400a802f019e) (w 0x166c2d684090b2e 0x41de85ab0b06 0x135c26486f30cd6 0x9e435485130d46)))))) (q (q (q (q (q (w 0x74437a83430482 0x562cf81d70b4a 0xb8c0fd83730445 0x19fc385402f83a2) (w 0x1e6a067c397071a 0x2ec39784e508de 0x169c274822f0846 0x166c01782dd019e)) (q (w 0x19ac25e83bd0b06 0x74412082790992 0x14441d4402f8b4a 0x13a411783510646) (w 0xb5c2d280cf0b4e 0x16ac00a802f0862 0x1324379866b0002 0x1bd41a1824104f2))) (q (q (w 0x167c0eb85a503a2 0x9e435184d70f32 0x16940e883430482 0x637a859f03ae) (w 0x199c0e5804b0519 0xb7c03b81fb0ee6 0x1ed200ac30f05c2 0xd4411787110706)) (q (w 0x14842d585a70b4a 0x101c2d6830f0eb2 0xc5a017c0010b52 0x1b4426c84fb0e6e) (w 0xa1c0e58223097a 0x7ec2d286eb00c6 0xb8416f846d010a 0x1f3c3ac85a7045e)))) (q (q (q (w 0x60a067c5ad061e 0xa2a0ebc1850252 0x16741c881c903aa 0x1bac14784070b5a) (w 0xc3c20585970f9e 0x1bac03187110b52 0x153c06782530496 0xa3c15282a10552)) (q (w 0x16b42cb87cf005e 0x16ac2d484070816 0x199a017c001061e 0x1a1c02585a7045e) (w 0x7ac0f881f5051a 0xa3c20485ad04e6 0x134c26a406380ee 0x1a1c04e85ad08c2))) (q (q (w 0x8bc14685a70096 0x540f581f103ea 0x1dc294828f04e6 0x165c187825105c2) (w 0x94429482e100c6 0x56000830f005e 0xa3c017c5150509 0x16b41cb84ab071a)) (q (w 0x18e20585a90812 0x143c31f81bd0db9 0x3b406b844109ee 0x1bcc32783af07fa) (w 0xc4c3c984d909ae 0x121c04e40cf86a2 0xa24025807b03df 0x169c11780cf051e))))) (q (q (q (q (w 0xc042d2856b00c6 0x16b412882f50d72 0x167420584090b52 0xba418785830b46) (w 0x7c40fa868680c7 0xa2e1878432850f 0xbd600082dd872e 0x11540c987050185)) (q (w 0xe0c06b83290f6e 0xea41fe833901da 0x197c1a883bf075e 0x160c2d185210b4a) (w 0x169c11784070b5a 0x135c32286f30c9e 0x35e18984d309b2 0x1902076c5a7045e))) (q (q (w 0x21417381fb0da6 0x240e581d50dd6 0x3b414782a90a9e 0x169c117830f0f96) (w 0x16a417480d68013 0x1baa06bc5a7045e 0xe0c1bf80e50d0a 0x169416283510752)) (q (w 0x1364379859d0a42 0xdfa076c2e9062e 0xb1407283510a2e 0x7540e986eb0b4a) (w 0xc5c26c86f301da 0xb4406b82a90a9e 0x169c117800904a6 0x16b435c82ff05ea)))) (q (q (q (w 0xc3c2ce85a9080e 0x54031859705d2 0x612004c5ab0002 0xed206bc1d5024a) (w 0x35c14281f103ea 0x20c181837706de 0x70c0e283cd0612 0x167413983970f76)) (q (w 0x35e128830f0622 0xe5c1c68287005d 0x16540ab813e805f 0x1ae2076c10b0242) (w 0xc3c2ce80d7005e 0x55c32d40d784a2 0x72c14282b70a9e 0x20c18181fb09d6))) (q (q (w 0x16941e683090646 0x9cc3de81c3038a 0xc442d5844b0b2a 0x169c1178251061e) (w 0x1694110859483e3 0xf541ec865f0636 0x135c246864f01da 0x12c189854f09be)) (q (w 0xa14146828f056e 0x33a076c22f05d2 0x169411785830b46 0x80418140cf8b4e) (w 0x33c1ac86eb010e 0x1ae407681d503a6 0x35c2d381f1081e 0x165c00483bd04a2))))))))) (q (q (q (q (q (q (q (q (w 0xc3c00a82e900c6 0x600085ab0b3a 0x261f4811b07a5 0x56171804504ad) (w 0x71c17b81ff0e42 0xb0c3e140458616 0x74413c4063851e 0x35e1208278819f)) (q (w 0xec4076c6e50f45 0x16920f8c5990a62 0x8e429842218c8e 0x7c215bc17d04af) (w 0x12a42d041f1847e 0x1e9211fc3970002 0x3b217ac21105a2 0xff42a7851b0942))) (q (q (w 0x1e92076c28f0586 0x1aa406b42f78f02 0xff4041851305c2 0xb0c2a7815d01da) (w 0xc8206bc30b051e 0xc2c17b82b703ea 0x95c19040ed82fa 0x7441a880d705ef)) (q (w 0x5f42cf80ed0b4a 0x169c2cc84070b52 0xc2c3e785ab047e 0x10242cb80010b42) (w 0xe141d440d78b5a 0xf7432f40ed8452 0x139407682930982 0x7441a884e90176)))) (q (q (q (w 0x1bcc06b82f50b4a 0x127435486450c9e 0x168c0f884970936 0x16a42cf85ab0b36) (w 0x42d085ad080e 0x14c206bc23f0b4e 0x168406b823f815e 0x148c2d640d78002)) (q (w 0x5f415885288527 0x42d080d70526 0xc6e043852685eb 0xaec20483030b2e) (w 0x169424b83970c8a 0x72c0e98677031e 0xbec14282890ad6 0xc342d685ab04a2))) (q (q (w 0xa4c0be82b10b32 0x168417a831f01ae 0x74c27442bb8002 0xf3414283230396) (w 0x125c32285ab04a2 0x5f415882bb03e2 0x35c18685ab0526 0x168411f80010b42)) (q (w 0xe4438840d78002 0x1c42149c0d703e3 0xa4c06242bb8726 0x1682062c0010b42) (w 0xa4e062800105ee 0x147c02984e109c5 0x153c06b859902ba 0x42d080c50586))))) (q (q (q (q (w 0x16a42d58293051e 0x167c00085a1047e 0x8fc15882f6847f 0xbe400085a1018a) (w 0xc2c00085a101ae 0x51a062c0010b42 0xd74343423f8242 0xbd6000878a8527)) (q (w 0x8f218fc7090345 0x5f406b82f5050e 0x8f600085a1018a 0x42d082b70189) (w 0x42d0830b0642 0xff40578770856f 0x18c35485130a62 0x169c147835103a2))) (q (q (w 0xac42cf85ab047a 0x5f415b82c30a9e 0x88400085a1018a 0x5f415b81eb03ea) (w 0xbe400085a1018a 0x600085a101ae 0x18e1bc821b0729 0x1e6c062c4af0d85)) (q (w 0xa5c0e8820501af 0x8f612f822f06ce 0x8bc2d383610d0d 0x49c0a542b7844a) (w 0xa3c18c42f5829a 0x69c0a784008687 0x91c02c827e86b3 0xad415681c8848f)))) (q (q (q (w 0xdbe00d80e6855b 0xdce17582910625 0x461a381eb0021 0xafe16382bf0391) (w 0x85e13782170c85 0xdde0fd82d109f1 0x68a00ac01505bd 0x58c2004393831a)) (q (w 0x7fc3b443b187de 0xefe1f787ac876b 0x1caa1eec30f0a41 0x16741df86b906be) (w 0x5ec1bf441d8002 0x7fc3a18391085a 0x108e1df800082f7 0x16b4225c40b0b2e))) (q (q (w 0x169a22cc5a9080e 0x11b61a783610752 0x11b4243c3ef07fd 0xc1425a879b040e) (w 0x166c0e88223048e 0x1b4420e85a50b06 0x136437984d30d52 0x167435c82b7062e)) (q (w 0x1e3a255c2e90002 0xdfc07d80e5004e 0x11b42d38383075e 0xd3c1b081f703e6) (w 0xc3c1bb84870002 0x1b4437984ab0b3e 0xadc18b84d309b2 0xba435c82ff0602)))))) (q (q (q (q (q (w 0x167420e82c508b2 0x16b420585970b42 0x9e00085a9080e 0x3961da843102f5) (w 0x16520bdc39d0589 0xd2c05f81430762 0x7441e385a5073a 0x1f1424686a904f6)) (q (w 0x167c26f84d300a6 0x7d415a83130a9e 0x1ae415b81eb058e 0x9c147842305d2) (w 0x101c20585ad0b2e 0x16a4000859d0b42 0x74412387d6804f 0x16b417c844a83ef))) (q (q (w 0x9e01385a9080e 0x602123c1630805 0x9ca20ec195022a 0xe740f580110506) (w 0xa0e2ce8647064e 0x9cc211c1ed0509 0x91e1f282468897 0x112e128830f0895)) (q (w 0x8461af822d0421 0x1d6a116c25507ad 0x27222cc59d0432 0x4840c0446d80a2) (w 0xc3c21186b8890f 0x108e2ce852904a2 0x412882b504e5 0x8bc3cd44ab804e)))) (q (q (q (w 0x13941cb846f0b4e 0xcdc19180bb06f2 0x9e426484bd0cd6 0x7fc35585a503a2) (w 0x86425382410406 0x7d410cc3bd04e6 0x9c14785a1069e 0x1f1a257c4ab0b3e)) (q (w 0x13561478273058e 0x105c3cd83530189 0xd9c1898373040a 0x1a8c25e86f309ae) (w 0x135412082790992 0x16842cd85a3045e 0xa0c2d281d1051e 0x167c0138001095e))) (q (q (w 0xb1c3a540c58956 0x9e413e824104e6 0x46c1ea4353851e 0xf941ac44d587ca) (w 0x14c407d86510b32 0x135c1a182250776 0xd4c26686a30942 0x74406285a7072e)) (q (w 0x168400082830b4a 0x12bc255859f004e 0xd0e1b98036818b 0x1162062c0c50b59) (w 0x9c0628001056a 0x12d40de879a86a7 0x1b443548305006e 0xc4c36084d3009e))))) (q (q (q (q (w 0xd6617482aa809f 0xa0c2d281d1009e 0x7d415b854f0802 0xd4c2cf8459058e) (w 0x16841de85830b36 0x31400083e1051e 0x744110404f804e 0x9143ea40c58396)) (q (w 0x1aa4260879b04f2 0x1e4c26983850da2 0x8bc2c1859b0626 0x35c3d780ec8443) (w 0x3b425280ba81af 0x1b4438e84fb066e 0xa5c14880d70976 0x8442d281d10442))) (q (q (w 0x166c2d183a3045e 0x167c1a785ad077a 0x5b420140d78896 0xa6c1e5854f01db) (w 0x129c10c8273099e 0x167c1a78361072e 0x8f41a142198896 0x140c36886a90d22)) (q (w 0x105c0e883a909f6 0x84411780d70b4a 0x112c2cf82190b4e 0x160c2cd85a3069e) (w 0xffa06bc5ad077a 0x13c06b821187ca 0x35e00080270b42 0x10a210cc3830f65)))) (q (q (q (w 0x1e4c1c18221825e 0x61c34a81a2847b 0x8642144273829e 0x153c0b7859904e6) (w 0x108c2cf823d0536 0xd3c20185a1045e 0x9c02783e107fe 0x116210cc00101ae)) (q (w 0x13c1f083ff06c2 0x169c00080d7004e 0xf8420183590432 0x4013804f01ae) (w 0xc8c09383d2809f 0x63c24b8645066e 0x100c0a7816b0b32 0x13c013817d0582))) (q (q (w 0xd3c2d683e50002 0x1694225859f03a2 0xc8417d856b06be 0x5f416081f30616) (w 0x35e0278001004e 0x9f403c82950df9 0x14c23086a90e9a 0xddc18d83028433)) (q (w 0x16640c784970da2 0x14a417d856b02d6 0x53c0be82c104a2 0xd541ef423d8616) (w 0x12c422e80bb066e 0x107c1c283870f36 0x1b940c784990a4a 0xbec2b5816b0b32))))))) (q (q (q (q (q (q (w 0xef42c185a30642 0x16940a783ff07b2 0x1b44322830b0a42 0x165c11e859f018a) (w 0x5f416084050812 0x35c2d68001009e 0x13c0be8257004e 0x5ac3bc423d804e)) (q (w 0x53c19082fb0ad6 0x8f424b82570616 0x5f416080d7080a 0x13c2d68001004e) (w 0x2ec03c84c6847b 0x72c0258337013a 0xef4128863d0512 0x167c062821884af))) (q (q (w 0x149420f83a504ae 0x125c24c84610c8a 0x153c2cc86e5031e 0xbec05580af0ad6) (w 0x89411483210a62 0xc2c29085a5047a 0xffc20283d9029e 0x160c2cd85a301ae)) (q (w 0x9c0be82c103c2 0x2be2d68001009e 0x169c062c3610421 0x9c0be82c1015e) (w 0xbda057c001009e 0xb0405782e90616 0x4013804f02fa 0x2ec2298328815f)))) (q (q (q (w 0x78617c832081af 0x2bc1f083ff03e6 0x9c027817d0582 0xc2c02740018002) (w 0x1cfc1d640018002 0x196418a4027862e 0x3f407f8440809f 0x5f61e2813e815f)) (q (w 0x1c9210cc25107a1 0xc04215423d8426 0x9ce1a7834a84af 0xa0e12a808505cd) (w 0xe3414382bd0391 0xa563d883188523 0x100a15bc05b0d49 0xfa421542bd87de))) (q (q (w 0xb9e1f484288583 0x1d7a17bc32707a5 0x10400542fb864e 0x38c1be4313801a) (w 0xd0e06f81828637 0x170a1a5c2f10f3d 0x3840c2435382ba 0xd66193838086ab)) (q (w 0x1a4a1b9c4090b5d 0x60a1bbc2a902ba 0x9a41e843858106 0x3840c1438784e2) (w 0xf161938386874b 0x5fa1e5c26f0e3d 0xd4415943df8236 0x105e1ca86528567))))) (q (q (q (q (w 0x4420fc1f50391 0x108e193839d078a 0x11060c1804302fd 0x1434089840901b9) (w 0x81c1d4444b8902 0x13bc25f82290446 0x10da103c64509f6 0xd1c1a6834f017e)) (q (w 0x11760a8869e88b3 0xa3414481eb03b9 0x9441e641dd84a6 0x1206064814a84a7) (w 0x12960c3818d0df5 0x722253c3010ae9 0x107c20041d383a6 0xe44334441f824e))) (q (q (w 0x12be09384008957 0xf4425581b9083d 0x1ddc1c383e107a6 0xe02255c3e107a6) (w 0x18d210ac37b042a 0xd92258c5d50812 0x8bc3da44c183ea 0xf4c26084ae898f)) (q (w 0x175403d857a895f 0x173c03d857689b7 0x188226ec4db098e 0x1b62270c5cf0812) (w 0x137427084c7056e 0x131c2dc42b7869e 0x4ac04c82b70b7e 0x8741a781290236)))) (q (q (q (w 0x1aac20b80110706 0xb5c16c82cb0616 0xccc290839d0502 0xf4412081b90956) (w 0x46257828f07a6 0x441cb84cf083d 0xf4c1e881b9070e 0xdea008c3d30eee)) (q (w 0x1cc210ac215072a 0x44423e4281873e 0x151408085ea856f 0x107e09883d2870f) (w 0xd32027c04f07f5 0x7442f0434d864e 0xc9c1a444af8bce 0x49c097817e89bb))) (q (q (w 0x13a61cf843289c7 0xe02275c39f09e9 0x32c07b44f581c2 0x8d411c81c889ef) (w 0x8e635c842c846b 0x130620084c10805 0x4d43b1801b0301 0x1acc11144f9825a)) (q (w 0x6641c2450384f2 0xe161cc87128333 0x222283c397076d 0x1ae42154089803a) (w 0x145e1c684288a1b 0x191a291c23b0391 0x12ca292c1f503d6 0xba421644b3853e)))))) (q (q (q (q (q (w 0xa6414f855c8a4f 0x159414d861e8a53 0xaa42ad45318a52 0x14c430a854f8c16) (w 0xa140f687a68a63 0x158c14d861c8ad7 0x160e10e80248af7 0x1a5a2cbc0e10ec5)) (q (w 0xac41e5459d8316 0xc4e0dc83128563 0x133a1e5c30f0c79 0xe7c36544cf872e) (w 0x14a6294854e8b43 0x12e211ec1b70479 0xf0c22544b987ce 0x153e14d87c48897))) (q (q (w 0x3922d1c30b0e41 0xe7420b40e585fe 0xbee1ce82fa882f 0x76a2d2c3a10dc1) (w 0x169e32383270ede 0x6a22d5c19b0351 0x2fc07b45ad82be 0x18f60e8862e8bcf)) (q (w 0x18fe1cd80c90ddd 0xa761a4829d06d1 0x18ea1a4c1cb0dbd 0x1002321c62f06a2) (w 0xd4431b4653826a 0x1940a446578c56 0x3841cf80f48cb3 0x19d612887a08cd3)))) (q (q (q (w 0x3d203cc0790609 0x61233bc39b020a 0x5ec1bf467f822a 0xf40c2417b86fa) (w 0x8fc00681488d0b 0x4540a4423f8242 0x1b240f587248d27 0x51a34ac289051a)) (q (w 0x74401b46978192 0xa7c02a8436806f 0x43c09f443782ae 0x76e18781da8d67) (w 0x7e00d801f0605 0x522360c43109ed 0xecc20046c3825e 0x45c0a346c98852))) (q (q (w 0xfbc36481a88d97 0xf8420046c98336 0x1b66205869a8da7 0x1c0a36ec19302fd) (w 0x5ac36446df872e 0x174c205862a8d93 0x16c028855a8dc3 0x154c02985cc8dcb)) (q (w 0x154402985b68dd7 0x1a5417046e58dca 0x1bd618782510cc6 0x7b60f681f50795) (w 0x9ac1e5833f0ad5 0xc0c0f681c9047a 0xc3c17086630e2a 0x1ec23641ed84a2))))) (q (q (q (q (w 0xcfe0a881a284d7 0x2a10ec21d0729 0x3409a84f90c96 0x4b409881470292) (w 0x13e6205861c872b 0xf32239c4730a1d 0xdba37dc1bb0372 0xde41bf80e5073e)) (q (w 0xdbe09083d481cb 0xe5c1c681070771 0xdfe20485cc820f 0x35a381c4070c25) (w 0xc5a06bc40b0312 0xa94256823109da 0x2bc28742a18542 0x1c0e38186168e0b))) (q (q (w 0xa72152c2a50ef5 0xdfc30b47078192 0xd4406183388e13 0x836106838a8187) (w 0xc621c5c0e301e9 0x191434884fb0542 0xca422a80c309de 0xa8607f80fd015e)) (q (w 0xc9c22ac40b0c25 0x1c4e1ad840089f7 0x1c561c781ff06f9 0x117238fc0bf0285) (w 0x11762db855b0dca 0x149a390c19d0c2d 0x1a441d683170706 0xc5e24e849f0de6)))) (q (q (q (w 0x1c02293c21b057d 0x27c29e470187b2 0xd4417b860e8e4b 0x1274379822f0752) (w 0x178430a86b50346 0x2cc1f4874885ef 0x2cc17c87588e57 0xa3c3ce40b3820a)) (q (w 0x1a443b2804b00ea 0x182c24b849f08c2 0x424055802d034a 0x4bc09980b30c22) (w 0x17342ba85e10316 0x414395402d81f6 0x8cc13186fc8167 0xc5c118830700ae))) (q (q (w 0x18342f8860b0eca 0x24c24b84610b16 0x69424c843b00f6 0xb0417482f90316) (w 0x16dc01680b30c22 0x15d42f0837f0c2e 0xb607d85cd0e4a 0x2ce1bf870b0c2d)) (q (w 0x1094118c3b70d71 0x185c2f983e90166 0xd92059c39b06fe 0x1b4c20181f5064e) (w 0xe0c17b86cf02da 0x62c1bf8617084e 0x18442f085cd0aea 0xdfc1f486168467)))))))) (q (q (q (q (q (q (q (w 0xede117859c85ef 0x8bc0f780570869 0xedc07f80fd0652 0x1ec2c5860d0be2) (w 0xbdc11982e90b6e 0x17342f085750c16 0x1c9401680b30c22 0x8ce055853c8167)) (q (w 0xe3411840b38166 0x8c62f9839b07da 0x10cc17bc2cb07a9 0x1a443d443298582) (w 0xf8435a81a3093e 0xb04174860b0652 0xe7c2f085750316 0x2cc11982310c22))) (q (q (w 0x1734392837f0c2e 0x5dc04e402d805a 0x125c22e80b388c2 0x156c0a886e50346) (w 0x5cc39a42318b6e 0x8c40ba809d08ca 0x156c37285b702a2 0xb62e685e1005a)) (q (w 0x1732118c19d0581 0xb422a423388aa 0x1c8416043298b9a 0xfb622a82c18c2e) (w 0x2540488265008d 0x113c23e80b701d2 0x1d9402b84350222 0xfb42ba807b02f2)))) (q (q (q (w 0x1264230848f0876 0x162c2f881a5092e 0x3ec03685e10b6e 0xfb6094870e80db) (w 0xb02036c10b00d9 0x3ca160c23306fe 0x5e405f80db073e 0x125c32a848f08fe)) (q (w 0x16dc30a86b50346 0x10aa21ac07b0bc2 0x115421a83e10252 0x42c30b82c10aea) (w 0x17341bf832900da 0x1b40c3870e80db 0x1b61bf86170652 0x42c087802d0c25))) (q (q (w 0xb2087c5b70b9a 0x11740c386170e1e 0xdfc087806d0bc2 0x1b618582e0805b) (w 0xb62e6802d08a9 0x1d9405b8057056d 0x10ec0bc809501d2 0x125c24c8461091e)) (q (w 0xbfc15f405780f6 0x17cc1f08403016f 0x68c0a786b508aa 0xc042ba80570bc2) (w 0xba42db858b0be2 0x15c0c584a680af 0x62c34f40578bc2 0x1b940a883010aea))))) (q (q (q (q (w 0x43c01680570ab6 0xdfc30b85b70b9a 0xe6c219402d8bc2 0x3a61f0842a80af) (w 0x66c21583e908a9 0xade117865a821f 0x137c33c826b094d 0x16dc2ad8531062a)) (q (w 0x185a160c60b05d2 0x43c01643298336 0x43e2e6837f0c2e 0x14f221ac1010a79) (w 0x5a40d4444f8152 0x43c22782c082d3 0x17341bf8617005a 0xb06274810f063a))) (q (q (w 0xc76016837f0651 0x2c421485270805 0x66c1f7816b0602 0x7ba194c5f30202) (w 0xc042ba807b045e 0xc740d4816f0dca 0x18442e6860b0652 0xba401682c10d92)) (q (w 0xbe41bf8617021e 0x167c087837f0c2e 0x43e19384aa805b 0x5be1cc87530709) (w 0x7be1c683970771 0x3da11bc2370a45 0x4c411042c18192 0x4641f482f68443)))) (q (q (q (w 0x1c343ac845505ef 0x1c24308802d0b9a 0xca60b1802c863b 0x30a1bfc05d0d1d) (w 0x6241e780d708f2 0x12840d381a502b6 0xfd41d786450a0a 0x17342c5860d045e)) (q (w 0x30e1a8802d0272 0xa8405d80af09cd 0x183c061840b045e 0x17342c5860d0be2) (w 0x30e30a802d0272 0x173406184fb0e0d 0xe8c016859f0c16 0xc7438485e1081e))) (q (q (w 0xe8c1f784c08187 0xd7c28640d78652 0x1a5c1d883ef0252 0xb42f9832901ae) (w 0x1c242cf831d0186 0x35e08c871a8187 0x2fc19d4139864e 0xff413080dc8543)) (q (w 0x8ec1dd431d87f2 0xb1c202423b86ba 0x167a194c16706be 0x30e0618385873e) (w 0xec6094812f028d 0x30a091c1230459 0x30e1c284330616 0x1a72116c1530345)))))) (q (q (q (q (q (w 0x38407a43858826 0x3840ca81828773 0x160c04c41958106 0x113e0258692879f) (w 0x107222ec0c701ed 0x20c33f441d8106 0x11f605f84ea88f3 0xc96192845700fd)) (q (w 0x37c08a80870309 0x115e203863681bf 0x92403f845b0985 0x6c413f40398072) (w 0x384000407f835a 0x11fe07b800088b7 0x1ee2253c0fb017e 0x1522260c05b0d5e))) (q (q (w 0x116c0c144fb813e 0x3840eb445b830e 0x1d72286c0010a0b 0x7360e682970456) (w 0xa5e18a82990a8d 0xa5c29682f10a91 0x148e1178542852f 0x1be2242c485027d)) (q (w 0x115c31d4527859e 0x54402a869e88af 0x9bc0fa82c88a7b 0x15422a1c4030802) (w 0x15521a9c66d06a6 0x159a2c1c66d0e32 0x56405e460d880e 0x3b61f780ec817b)))) (q (q (q (w 0x10a20acc38d0c65 0x522307c197072a 0x1bcc3d5465b82c2 0xefc05b80ec8cdb) (w 0x19fe100837c816f 0x1a3e3d4873f0f05 0x12b205bc5f3016d 0x196a34ec2ef05da)) (q (w 0xcb41fb469f822a 0x6d41a3432d8662 0x106c1c243318376 0xe160b686c4868f) (w 0xe3e218838f0cc9 0xff201bc6a9006d 0x171a1fbc1530532 0x10242e3441b8816))) (q (q (w 0xe2609483888ccb 0xbde1f482f70855 0x1b1620584090c71 0x1b142ed84070bad) (w 0x1b2620586308d8b 0x74431446cf8baa 0x154c15485d88c53 0xbc6178857e8da7)) (q (w 0x158a383c4090a69 0x185a384c5530816 0x18ea386c5670536 0x10242ec42f185e2) (w 0x172c20486088e1f 0x1c6e20586368e33 0x159a390c0a30a95 0x14aa392c5530812))))) (q (q (q (q (w 0x1743a847218e42 0x1c6e38d85d88e57 0x18462b0829b0c21 0x1cc62a9829b0b99) (w 0xd6233ac30f0ce9 0xe6411d4359873a 0xe66218845c8477 0x192a22ec39d0b4d)) (q (w 0xe84160403f807e 0x836197820c8583 0x392197c2d50305 0x102c2e740e58722) (w 0x192e0e885d28b4f 0x151439ac40b0a69 0x1cfe20585528e6f 0x17c23a2c1b907a1))) (q (q (w 0x47c005474b80fe 0x173414c85ce8ea3 0x1d4e27480008b9b 0x185a3afc39f06f5) (w 0x1e9a3b4c6210532 0x1dbe12885a30e4e 0x16b227cc4f90b9d 0x102c2e945ad8336)) (q (w 0x1dde20585d88ee3 0x1c6c14c84550b99 0x17342ec445589f2 0x51c078817e8ef3) (w 0x1d440c0477b822a 0x196032837e8ea3 0x17aa1bfc0850929 0xdd4219477d8816)))) (q (q (q (w 0x10ce382831c86eb 0xe7c382c0e30ed9 0x38408f81848edb 0x1e0e1cf838a8f03) (w 0x3841c081b70015 0x19dc2a247818f02 0xd0e1a187508f13 0x1d4631e84090c95)) (q (w 0x6d60dc81b50509 0x74a033c06703b9 0xa120e9c3cb036a 0x8741be41dd83d2) (w 0x8762c185b083d3 0x1cea142c15708b1 0x41407b437d87ca 0x8ee082823a8b07))) (q (q (w 0x1d92283c38d0a0d 0x12da0c5c18b0a02 0x137c26984b78166 0x1a0e34185e88a03) (w 0x3d239dc4d30f39 0x1ea42dc478b81f6 0x1e2c0d3478f8b7e 0x121c00d86808f17)) (q (w 0x3ec05f80f28d03 0x128424681a70282 0x454271814881e7 0x1e5607a80008f27) (w 0x9e23a2c1bb0e89 0x27c2a244a38946 0xa8c15384ac8f2f 0x3ec16080008547))))))) (q (q (q (q (q (w 0xc5c0d342a7834a 0x19e1878066862f 0x1e001800700d5 0x99613280330df9) (w 0x13403780330139 0x1e660a985c08067 0x193c24b831f0e59 0xc7e0ae846508c2)) (q (w 0x118432784970a39 0x7fc156451d88ca 0x1e8e27485a88f3f 0xb8c12580e50391) (w 0x180435c830f05be 0x92e190861c81cb 0x92a171c3f1084d 0x44a125c225045e))) (q (q (w 0x17aa089c0dd08e6 0x3b431b43f18146 0x1874147857b0532 0x11ce1878612884f) (w 0x9f40e885a50c55 0x15f23d5c4d30d52 0x1eac3d7c4c508f2 0x18742b1857b00a6)) (q (w 0x3843d747b181c2 0x100a3d7c40f0d8a 0x18dc0b387b38ec6 0x184c070828f0532) (w 0xb1438247b5861e 0x1bc424084830f6f 0x17aa3ddc4310cfa 0x1eec0a78165031e)))) (q (q (q (w 0x128402584790afa 0x1ed43d784df0f56 0xc3c07086130f62 0x596188840f0d8a) (w 0xb120c7c0e109c5 0x1bc424187050b4a 0x384218818f0cfa 0xbbc176847088f3)) (q (w 0x14c3d581cd0e8e 0x15f423c85630af6 0xc3c0cc84390c26 0x18e418885ff0c4a) (w 0x1874070817102ca 0xb0432b41658616 0x18c41c183ef098e 0x109c3ac842d0856))) (q (q (w 0x184c180861d033a 0x594362830b061e 0x10ac17483768333 0x4c409785630c6e) (w 0x158a177c16102c6 0x18ac39581d10ece 0xbbc1cc82c10906 0x16b42f586e30716)) (q (w 0x187418786130862 0x15f403d86c50616 0x6660b285d70332 0xc042be83c9070d) (w 0xeb2160c0fb05d2 0x18c41c1822f09fe 0x109c16087590e22 0x184c30e819901f6))))) (q (q (q (q (w 0x175c362830f0616 0x1aa413d416582ca 0x47e08f86848333 0x1d5a160c07b0981) (w 0x7d420042ef87de 0x8761a9821c8717 0xe661f7812f0e91 0x18021e4c3970cdd)) (q (w 0x8e221cc5cb0816 0x100a11cc38d0cde 0x9ea23cc3ef09c6 0xa72260c29f00a6) (w 0x19343a644ff8862 0x15ee25086790346 0x193609a812907a9 0x19be0c8877b0351))) (q (q (w 0xff40d383a70631 0x1184327849709a6 0x4bc32943a788ca 0x60416c83d68ca7) (w 0xf520c0c11b0712 0x46c3b1835505b2 0x184c274802d01c2 0xe7c3c546858b3e)) (q (w 0x1d5e24b870581c2 0x16861c881ff0b41 0x3842d082bf08f1 0x156c05b86b488f3) (w 0xb42f085b702a2 0x2de34283bd0e06 0x195409e80e10ded 0x178405b8756827b)))) (q (q (w 0x4f22d0c02d0b3e 0x167c2db85a1032e 0xef438180b7005a 0x10d407a40b78d0a) (w 0x167c05b80e1073e 0x13ac2cf40b7805a 0xb605b80bf005a 0x1d8205bc0e10dbd)) (w 0x1cf209ec4970a26 0x130c13c825d0782 0x167e14d8318886b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,174),(3,117657945956491),(4,139104530219195),(8,1121530463943147702),(10,8929224051753341321418),(15,133605092581515),(17,222108194242599),(19,4169450602750603296816),(22,14362787926),(23,9335137990867450216649),(25,10552798666439797186579),(27,1022572930636008767783925465122),(28,4206235996808101986331),(31,103366643605651),(34,133056008208589),(39,4464634536726975152184),(43,16175055023),(49,9298240007917235052746),(50,6752197464743073595478),(51,1035946124077326470),(52,8523395679382683443335),(54,123709823795354),(60,1842008533760188443),(63,188022327369750),(64,1094492920508293259),(68,914332989407846546),(87,15089945614032249954338),(89,227053110976534),(90,161635054714919),(91,1139543212044017839),(92,34458075451054093767082002),(93,23757471843),(94,122105197422657603369189401),(97,117660630597718),(98,1121529914053034185),(102,12618099930801560543254),(103,1540287703315832914),(106,7302553858654636807934968194465862),(107,139104530219191),(110,1675407238955417684),(111,102816619552907),(114,76473487332688697566494834),(116,1139547611231649980),(118,139104932790425),(121,1072128011564532461971419095062),(131,1139543210836107409),(135,139104933011687),(136,222655534088210),(137,37481017459623293352304658),(143,842273747041968275),(145,133605830877331),(146,8965991420966902775942),(156,139104530260151),(158,1020135438933372122259253633049),(172,1139547061072363632),(178,1089993717652512882),(180,106115489988761),(183,1085497268072161446),(189,133056746307754),(190,93696068076206599713513494),(192,133605831205051),(197,292766415130435606),(199,12550873263),(202,12550791325),(204,1860035030454779926),(218,122060287959235),(223,14794739153262386675778),(230,53332153016342),(233,73450766937268655138439372),(235,12550750362),(237,122608969900166),(238,8191327264458147504329),(239,126458200121478),(240,1139534415682797776),(244,9298240007915624022157),(246,133606300901530),(247,139104395854000),(248,16980345037),(251,6937411063155531654070518642393122),(254,22146547787),(259,1616854395612930118),(262,37480722217142522764345388),(264,136905507012824),(266,1135039063466459306),(267,121510599205058),(268,134156727894231),(270,1116998272919207993),(272,16980476089),(278,1441218405574606903),(280,139104530170013),(281,133055269781590),(282,1013426478418247825),(283,1085484072456175761),(284,1139543212849430716),(285,1085494517279613073),(286,121510599155912),(287,1094477526137757831),(291,136905506881719),(292,1522279351851835410),(293,73148203431964465039286353),(294,136905506963639),(297,16309305559),(299,139104597016733),(306,247616118186611489771324923925),(309,1288061932712206361),(310,13208413754460270772294),(313,1071983718196101225),(320,11745411211),(321,1094496768799236243),(322,4827785482278861670450123669446678),(323,139104395927753),(325,1949911),(328,1139543211440177346),(329,1139543212379734217),(330,4464634540575601393744),(331,106394770402078996147478615),(334,9150666055327894225062),(336,1612380482799722566),(337,123314123386405014953541657),(338,193522167455817),(339,1441278886633021500),(341,139104597278905),(342,1121515618656944322),(343,977399330331181209),(344,1013431426757615810),(345,309521583996816496009782427728),(347,4464621029226963206169),(349,139104395952333),(350,139104932790456),(351,1121515617918664857),(352,3209999211993493815325),(354,16242229475),(366,1974487),(369,139104060408021),(371,139104530301116),(375,139104932823256),(376,9298275991627162722397),(377,307039356319737415769300418588),(378,12282282134),(379,1139544311354327223),(381,9150679567226287751366),(385,133605092835482),(386,224854557343762),(387,3579082729848245289008),(393,116009685147786),(395,626454483561325360477209296944),(397,1071986467243679883),(398,113652751979878864227467320),(399,86749762600709384632279065),(402,2435231445201625243666),(404,1121523314298642585),(405,124804368777350),(406,206716307021912),(407,995407130697097386),(408,130857454854339),(415,1441187618913443865),(417,58639839069354977142194310),(419,4612231005115496538168),(420,1044962119425318983),(421,4612122915974116999197),(422,1094505566838505638),(425,1116992773347090489),(426,102816284008602),(427,8892402627248079315142),(428,133606166577322),(435,12322934004627232448586),(437,7626953570371634206016490371997718),(438,1616840650576674838),(439,1099011913835569335),(441,102266796220470),(442,15235530955),(443,4464548965583463874585),(446,1121529914053157080),(447,8855279413732316332144),(450,136905506881689),(451,1089968428347703360),(452,16309305533),(453,1121530462198112440),(455,1085490119501545617),(457,1441220604597854264),(458,134703195054263),(460,139104932864185),(466,103366643802266),(467,86744892178375571109584952),(472,12685074598),(474,139104194674893),(475,34155733486830477644267549),(476,130854434504879),(479,139104932823227),(482,133606166700245),(484,16175169731),(485,133605160050886),(486,16309305554),(487,586850076478031976435410927754),(494,1892567),(495,133603280773290),(502,16980345011),(504,1089957431218159680),(506,124523824041332732282282032),(507,113643491624268673533354039),(518,224308694499386),(520,116561857282242),(523,9298253519815964197066),(525,105565599457344),(526,12550856861),(527,133605830893746),(529,8966158070648139251906),(531,9335142495559810228311),(537,511805285337479961771746383863414536937506),(538,15054083459546891345990),(539,4464580488031405129753),(540,16241942714),(541,3416349),(542,3514649),(543,3547417),(544,103366643761299),(545,3449143),(546,4169450593402942357552),(547,3514655),(548,3547451),(549,1819518576525467666),(550,3350793),(551,102816686727191),(552,3350805),(553,3187043),(554,9150675054829426393177),(555,138555110080632),(556,4827785482278861670450123736801302),(557,12550619197),(558,1094502268303753416),(560,3383583),(564,9150593972441799458873),(565,1139547611231781084),(566,157233853972505),(567,3318091),(568,14942313105852063088706),(569,133055873171542),(570,1139547611231617208),(571,80273610948675),(572,9335174004269427056793),(574,12550791207),(575,15973351590),(576,1040432681274695830),(577,1089951383434608754),(578,1589801458478759958),(579,1094478076094898330),(580,873796744135131270),(582,3547447),(583,3383611),(584,3416379),(585,13872496542762075086873),(586,1080944184179867760),(592,3547457),(593,31435871780660690543067206),(594,64684099083895969310842941),(595,15972311079),(596,1949921),(597,139104933011682),(598,15052993570294320398402),(599,1035945574924869696),(600,138554572750960),(601,4464634531228745654297),(603,15976740386917927280662),(604,139104530301141),(606,3481935),(607,3514703),(608,1540297598853333017),(610,1585335794821431325),(611,508966138500882520),(613,941305654340567110),(615,16175087821),(616,596759038729620380977033912376),(618,136905506832571),(621,1080966175620202523),(622,1094505566905884838),(624,138553499009120),(625,12550873258),(628,1818799),(629,12550791334),(630,500916249596007452038377671161135122415682),(634,1071980969685639343),(635,1071983716719779975),(636,133055940870240),(637,138549002444924),(639,9150666051479267958950),(640,1589803107813351446),(641,3247018815225808371782),(642,12550791322),(643,139104395796656),(646,1532058),(648,130857051963501),(650,1085498367919333575),(651,139104597450940),(654,86749762600709384699387960),(655,103674724075314193145274424),(656,1892574),(657,131951059804241),(658,133606166700233),(659,122610379088057),(660,1008923974476701785),(664,1117015867252736089),(670,3210026235790281293849),(673,75264635291046463315312792),(679,436896997980028953),(693,70428415494743934782554306),(701,130873119857255742324539417),(705,1085498363825406097),(715,16443203759),(718,29319845686888028321480733),(719,1585320400987488281),(721,15101214925),(722,127005875364010),(723,123157785501792),(725,139101174431920),(726,139101174423728),(742,8265105217604838694970),(755,130853696299047),(774,138548666589208),(775,1139540461117464759),(776,8855401009271242760281),(788,1080990361923018823),(798,1135033558256771143),(799,74962293209700666021634215),(800,1504264404458881094),(801,9298276032309361516649),(802,3383655),(803,133606233923782),(804,9150621011627119288416),(805,1035930174715650106),(806,16309174461),(807,3449209),(808,8892402627796627103889),(809,16712007869),(810,3383607),(811,9150675058121249792105),(812,968375087236792473),(813,100617260572822),(814,4464634536726706651192),(815,13872496542763753201752),(816,157786428899416),(817,122059885224090),(818,105565599539264),(819,436897547735482390),(820,12550799535),(821,3481959),(822,1914091971287982128),(823,869297544769233071),(824,1094496770007425226),(825,29319698144468883112124441),(826,133605160050823),(827,132502896590993),(828,3547423),(829,37480722248663320230166562),(830,828762948495417479),(831,130857722790027),(832,1094478076094898315),(833,8855301932278463569979),(835,139104396050640),(836,1139547611231568050),(837,1139543212849643722),(838,1121530463808848073),(839,508966138500882524),(840,3514721),(841,102816686727318),(842,8191349782456284315798),(843,1040432681274720431),(844,864771402066083904),(845,837749804301860922),(846,123314123386407213708361757),(847,102816619372694),(848,2810167),(849,3449175),(850,396364601467551766),(851,1292581477405999126),(852,3383639),(853,133606502359242),(854,4464634531777360658457),(855,1292563883072307222),(856,819735405792378934),(857,11437499272096421175318),(859,1040432131183337622),(860,139103053611202),(861,9150593984536427307062),(862,2892119),(863,1589819052812451862),(864,1040454121281675399),(865,103916131205270),(866,16913416378),(867,846779546229497995),(868,133057014005819),(869,101167352037523),(870,1085473625686343855),(871,133057014612080),(872,3383631),(873,9150422813660022513722),(874,9298280537558256320614),(875,1139547611231748312),(876,837749804301860979),(877,2941271),(878,1139516821147631786),(880,133056343523430),(881,8929061886975671803965),(882,117659959230487),(883,130857387450534),(884,1004405532986228875),(885,963872585039691799),(886,1071959527463968907),(887,9150670558927857172656),(888,842274297670213779),(889,3481969),(890,133605092442262),(892,12550873242),(893,1990851),(894,30226244885683271100547090),(895,3689646076509257220114),(896,1693488165703065656),(898,1441254696840339512),(899,12483428477),(900,133053390454808),(901,139104597450972),(902,9298122867041077305433),(903,136351925117048),(904,16980476124),(905,1121530463808970936),(906,132507124736170),(907,1396163716999209010),(908,16913031354),(909,136355683713144),(910,3449191),(911,1396207697397170198),(912,106113072857112),(913,999917328870465671),(914,138550948593688),(915,1013429227600052418),(916,1121520016837673154),(917,101167351931027),(918,13872496542762007986201),(919,183624683593798),(920,7896044216647773003834),(921,122059885076619),(922,12483428467),(923,16241868944),(924,136905573728361),(925,226506979418200),(927,102264782872600),(928,1094496769738989718),(929,139103120760986),(930,16376553667),(931,1585320401323089945),(932,139104597319868),(933,188030850195478),(934,157236001456153),(935,1094498968359362743),(936,1135033562417520711),(937,222),(938,134156727935186),(940,16980517084),(941,9335174031210750476482),(942,3579064714900986707990),(943,129757540114602),(945,16443203754),(946,157234122432534),(947,436896997308579865),(948,9298167937122211668057),(949,226505905635416),(950,15168037003),(951,73450730057294605136232642),(952,126456320385126),(953,436897547735875654),(954,1544765462205054998),(955,136351925076083),(956,9150593984536695742522),(958,133053792387131),(959,1121530463943065810),(960,589327769908555775917138460806),(961,11812593803),(962,396364600662245398),(963,396364600662482970),(964,1090003612720250994),(966,3514711),(967,12987588814959610134582),(968,999914579554689163),(969,102816619511958),(970,15973351594),(971,133051444306034),(972,8929043853335708835897),(973,1504383700329660486),(974,193521630584920),(975,1121515618656936130),(976,999917878962176135),(977,16242163826),(978,16309346514),(979,69521425955105635693035714),(980,193521630584924),(982,139104597278907),(985,1121515067021918378),(987,1090001967143837835),(988,157236001693722),(991,846844682865367743344960528406),(992,136905506832567),(1003,100948257759185388632817682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2106619,get4 s2106619 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2106619 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5a2d0c40b0b5d 0xdc13c81bd048a 0xc6426986d10d52 0x3ac37f424583a2) (w 0x1c40d3803301b2 0xb7c04482e081b3 0x3ae04384948113 0xd0a24ac1150d85)) (q (w 0xd0e24a80c70bfa 0x125408a86c706fd 0x5321a1c0c70686 0x68a0a6c343022a) (w 0x51427540d981b2 0x3aa0a2c147029a 0x47c0c28145018e 0x3ae0708115029a))) (q (q (w 0x108418087490161 0x57c337411f884a 0x53603d857c828b 0x1d20c2c0e10ced) (w 0x57432e4017802e 0x1d638d87090da6 0xd0e180819d0859 0x1d21bfc09f0e6d)) (q (w 0x28c39b4075845e 0xe342ea80750b8e 0xd0c1ec87a30816 0x29439b407586fe) (w 0x95c1f7807509f2 0x1840324075833a 0x95e32b83ae80cb 0x12ca1a1c0cd0e59)))) (q (q (q (w 0x13d21bfc3c3078e 0x184430d43c7873e 0x10b6291853e884b 0x224ac0e10ebd) (w 0xb141bd4145828a 0x4b40a3869701e2 0x10c41f482210b5a 0xb2c1e8412d8852)) (q (w 0x4b60cd812c86f7 0x9a030c061023d 0x18400540278a46 0x1b2c2d681010502) (w 0x51c1f6812d0296 0x51c08c843902be 0xe02030c14502be 0x47e21881bb036e))) (q (q (w 0xec09b8421079d 0x1cac0a480b1007a 0x1eda01dc00b022e 0x45e218842b07d2) (w 0x4dc04b80730161 0x1ce0a481170842 0x1cc1f682e9004d 0x47c01d80c901f6)) (q (w 0x18406386cd01e2 0xe0c0af85ad0202 0x1b22013c12d0336 0x9c2ea80730232) (w 0x324078811f0076 0x1b340808061018e 0x4b40cd815f0b5a 0x46432d4027828a))))) (q (q (q (q (w 0x188417b84f88077 0x66c0a285cf0812 0x5142e784090c42 0xb5c18d831280c3) (w 0xa02039c4310c9a 0x9c36240978192 0x1840a281490232 0x102431740f182be)) (q (w 0x1c1c2a441178ba6 0x1840a28027023f 0xdc407a40278202 0x10c4362838900e6) (w 0x16b40d483b1028a 0x9e0af80f1004e 0x1b2c33e80970015 0x9c00040618dce))) (q (q (w 0x1ce02a827c804f 0xcbc1f640978536 0x1d4a078c1930dba 0x6e43a7412d8616) (w 0xfe01f800b0656 0x4840a4812f090d 0x51617f82ba826f 0xc520afc2990cbd)) (q (w 0x4141dd41a98532 0x51e08a81468373 0xfa066c6a90199 0x944035403f8d02) (w 0x1724192406b84aa 0x1bc0ba808d0b0e 0x19e421f81a30066 0x1a9413d84cd0942)))) (q (q (q (w 0x93c1ea408d80a6 0xb0c19042bb87ce 0x1a5c00041f383e6 0xbde18786708587) (w 0x115a18dc39d09b9 0x584395415982b2 0x19e0028066865f 0x1c521d8c3a109ed)) (q (w 0x6d43d343cf872e 0x6d60da856a87a3 0x1dba1f3c39f0f01 0xc3c0e9430d861a) (w 0x99c01a811283a7 0x55c249806f027e 0x123421f829f00aa 0x44e3548513099a))) (q (q (w 0x66624b828f0331 0x232133c299009d 0x3ec07b408d853e 0x4b401387528843) (w 0x19143a88336804f 0x154c0ae85d88873 0x121e0ab82b688af 0x12ce0a186a104fd)) (q (w 0x584197867d0015 0x13d602d85bc89bb 0x13e4384822f0ce5 0x1cea27bc729057e) (w 0xa3c27b45238d52 0x16c3ae44f78c02 0x13dc02284f9045e 0x1c42022c275051e)))))) (q (q (q (q (q (w 0x1b1427bc39105fe 0x4440aa80228ad7 0x1f424687170286 0x1e7433384df02ee) (w 0x8bc2b582bf0e12 0x148418584f900b6 0xa3c02281d10c56 0x175c2c885ff0c02)) (q (w 0xb140ff80e48047 0xc3c29082ad056a 0x51414840458c02 0x2072c6c50c02) (w 0xbfc00a815582ca 0x1b8200ac1c703fe 0x8bc0aa8521048a 0x170400a872909f2))) (q (q (w 0x39411986310046 0x18042ff8591008a 0x1b1200ac28f0d8a 0x39c0bd402380ea) (w 0x16aa022c1ff0722 0x1a5a03ac10102d6 0x5442a185af07da 0x1d42e380d9029e)) (q (w 0x19e421f853507de 0x174c26f80010942 0x8bc2a781d10f3a 0xafc2ea87090dd6) (w 0x172c14786c50522 0x102c2e885c90b0e 0x13e41878233002a 0x1b1427b87530616)))) (q (q (q (w 0x6c2748044802b 0x1b141c8817b0e86 0x34c05a401b83fe 0x44438b814308f6) (w 0x5dc03e81d1091a 0xc64333875d09be 0x102c2c885ff00b6 0xba434786ce808b)) (q (w 0x10ac28b838309f2 0x4bc1108399069e 0xfbc00a82bd07fe 0x1df42e340158d8a) (w 0x5414886d680eb 0x2d61b081c30382 0x52069c3730b89 0x1d4425140e587ca))) (q (q (w 0x9c01640e7822e 0x1d1435c40c38186 0x43c1b2415587c2 0x49c344416b8ca6) (w 0x3b616380ec82f7 0x17420fac1f508e9 0x45a119c6270812 0xdce1918327066e)) (q (w 0xf2a1ccc22f0bd1 0x191c3a880c3056a 0x20223dc0150396 0x10641d640818402) (w 0xc8c19e84a7034a 0x1bcc32081fb00c6 0x136425086d10c8a 0x8bc3d484df09a6))))) (q (q (q (q (w 0xba42ed85d50b8e 0x106611784b0875b 0x30a160c10b0581 0x128e0e587510796) (w 0xeb2062c0c50029 0x105c08b84a30146 0x14d41668431018a 0x13840e181c50612)) (q (w 0x71600a87530616 0x1d441d6c6bf0e8d 0xb1c29287250dd6 0x30c17481c5051e) (w 0xc2c2708015061e 0x52c06941c58ea6 0x9f405f804b00b6 0x45c3a8816d067a))) (q (q (w 0x19141bc86ab0646 0x724269821b0d52 0xa3c13782c9062a 0xc3c061843105d2) (w 0x172c0e282cd002a 0x86e3a9830b09c2 0x30c02d87c101a5 0x100a163c015061e)) (q (w 0xeb2072c21b01ca 0x5b406187250e62 0x138418782e901ca 0x1d4c16582c70616) (w 0xc9c1ad806281cb 0x714072875108ba 0xc3c0618431059a 0xdea031c0150ea6)))) (q (q (q (w 0x1d4c03183e1064e 0xc3c061864b002a 0x3b42a940e58ea6 0x2d42ea822f0a9e) (w 0x39417c81550b9e 0x18c3a9830f0186 0x5ec23a4063802a 0xafc0bd8542816b)) (q (w 0xf843a2830f016a 0x1d4c16582ff05f2 0x49c2a140b5802a 0xc3c16583d50616) (w 0x1daa072c753002a 0x10041a780ed8872 0xba414780e502da 0xc2c270830f0186))) (q (q (w 0x1d5408b837b0646 0x2d43a982cb002a 0xd3c38680ec81cb 0x39420183ff02da) (w 0xdec3aa8323022e 0x5418780c305d2 0x138416580630812 0xf9405a87530616)) (q (w 0x148c0674063802a 0x39639c80e6816b 0xc9c3a8836d06e5 0x54069801100b6) (w 0xc8c19380e681db 0x3b43e0824d0482 0x541f28401069e 0xd941b984ce81cf))))))) (q (q (q (q (q (q (w 0x5b407340ed869e 0x39e14782b90186 0x461f2824d0021 0x70c0e3812d0591) (w 0x13ca096c0e704ea 0x73400980d5089a 0x10040a7879d00e2 0xdcc19e834f0182)) (q (w 0x1aa421f866b09a6 0x15404b84cd0992 0x1c94147823307e6 0x108c3a8811707ca) (w 0x1ca427080e704ea 0x441918719025a 0x9040724013802a 0x4c06987c102c6))) (q (q (w 0xf9414780110646 0x9d400a812d0846 0x1e7c17b40138e32 0x18c00a80130186) (w 0xcac1eb40138e32 0xa241708489007a 0xbdc12887a10402 0x31420c40c1861e)) (q (w 0x88c112832109c2 0x3160fd801300c6 0x30c3a8835f08f5 0x18c38c80130182) (w 0xdd41e640d5802a 0x14c13f40e5802a 0x30c06284bb0d46 0x90403180130182)))) (q (q (q (w 0x39412781c901aa 0x1c940ff8719002a 0x4b61a782a081cf 0xca4202814b022e) (w 0x34a0a5c01302ce 0x9fc025814b00b6 0x31425d86a30e3a 0x93c0e480d501ce)) (q (w 0x30406180e50482 0x5403187190026 0x84400a40c583fe 0xdcc00840e58026) (w 0x12c432084bb0e3a 0x354072834f06c2 0xc2c27081fb002a 0xf8c3bf40d5818a))) (q (q (w 0x31416b80d50392 0x5438c801303fe 0x93c07681c8818b 0x12c4172866b06b6) (w 0x9f411780770992 0x314029854f0ece 0x4c06080c30536 0x138400a80630e32)) (q (w 0x8bc2a740d58e4a 0x138406a83610962 0x1c6400980c10186 0x394392801500c6) (w 0x93c11a811e81ab 0x354185832105be 0x5403187190026 0xc9c00840c5818a))))) (q (q (q (q (w 0x2a06ac7510023 0x35406240e58196 0x1c6400980c10186 0x52062c01500c6) (w 0x4e0628013070a 0x4bc32981f502d5 0x4c23580e9071a 0x13d2009c01500c6)) (q (w 0x5613d827903a2 0x4f2031c4310f29 0x4c415540c5853e 0x19540be827a81ab) (w 0x9ac2be40e78d52 0x3b623e85c681d3 0x27401986b30649 0x146c33c843f091a))) (q (q (w 0x17bc1ed84c507f6 0x177418c82250d0e 0x4be02882a90b12 0x12340a086b301d9) (w 0x4bc1cc40ed80a2 0x146c18c83fd069e 0x17b415480ed09be 0x3b62aa821d0b62)) (q (w 0x2097c1e704c9 0xe741a640ed81da 0x4960928354827b 0x7220a5c19107bd) (w 0x158a0aac3c50a4a 0x9e20b5c6130e9a 0x14a4356416d8532 0x5f6354827882f7)))) (q (q (q (w 0xa720c8c1cb012d 0x7741e841c58196 0x8540a582c4838f 0x3841cf86690206) (w 0x3841cf821483bb 0x7d614c84c483cf 0x14423681570d5d 0x85602d86128423)) (q (w 0x86e0e8829904f9 0xf1a11ac3a50bad 0x10ca078c0e101e2 0x68631285910342) (w 0xebc0ad820b0cf5 0x6240d081a70756 0x160a0adc6250b22 0x6942f541a18736))) (q (q (w 0x93600684ea8417 0x1002132c1570281 0x9ae07084e30ec6 0x82e07d81030415) (w 0x120a039c29f00e5 0x170405c80c70062 0x11240d1817902a6 0x2ec19c84f10942)) (q (w 0x2bc07e80ff09ce 0x2fc2d486250b22 0x3f610585a88173 0x1d6207fc5070471) (w 0x82e30085070d72 0x16a410581050a89 0x15f2105c4090c72 0xbe4180861d076e)))))) (q (q (q (q (q (w 0x18c4204863905d2 0xc5a11cc5eb0416 0x67401181650f32 0x9fe00986370b52) (w 0x11440488035008d 0x83434e82a901de 0x10ec34882a50f3a 0x5e41768499093e)) (q (w 0x1b8c2ce81a5088a 0xfd4247827f0afa 0x82c31886250bfe 0x18dc20486390bd6) (w 0x1e8a01ac1710026 0xd601a861d0616 0x158c309831f02d5 0xc84055801b0e4e))) (q (q (w 0xd4117861d0616 0x18c420486390c02 0x4c31b85eb0416 0xd200dc23902e2) (w 0x82c084801b044a 0x5943d1401b81f6 0x67c1c340358b82 0x18da00dc5a90036)) (q (w 0xc2c27440478026 0x3be0b381488123 0x29c05680e90ac5 0x2b60b88012814f) (w 0xe7c24384a90c39 0x18c431580ad0c6e 0x1512074c5a90416 0xa2c30941098156)))) (q (q (q (w 0x5ae2d4839f0f72 0x56c0c381690bd5 0x193c379849702f2 0x119423384610922) (w 0x3a42b1816b08c6 0x2b431b86570036 0xd4204820b0c62 0x2e407b40358b52)) (q (w 0x195c315801b034a 0x82c31880ad0c6e 0x1db41cf803502e6 0x170401385eb058a) (w 0x11543ce40b98b52 0x42432c861d01d3 0x18dc0a7815d0ac6 0x95a084c0270bd6))) (q (q (w 0x143c05782390496 0xfe4147826101ba 0x1bcc348810907fa 0x126c24e849f0c9e) (w 0x9c0b285eb0172 0x5c431285910b82 0x18c405686370cae 0x102401a810b0416)) (q (w 0x78c0df40b98b52 0x2ec12b826d0452 0x142c2878453015e 0xfe418e82610a12) (w 0x191432786f307fa 0x68c24b849b093a 0x18942ff859102a6 0x37631b86570c56))))) (q (q (q (q (w 0x114c05d85e70671 0x193c38e831d0a12 0x252084c5a9073e 0xea4276857d041e) (w 0x11c418782290046 0x17fc0e881cf0c26 0x25622f84fd0c4a 0x81c0df81e50f35)) (q (w 0x114c05d809504da 0x112c284850b08de 0x17fc1fc831d04c2 0x2720adc4bb0c4a) (w 0x1d920b4c33b0276 0x139405d83390276 0x10240b98637012a 0x184c18780230afa))) (q (q (w 0xd4232816903a2 0x82c31880ad0cae 0x24a04ac1710c56 0x15f404a825f04c6) (w 0x744309830f0046 0x56c289864502d2 0x5c4084846508be 0x18dc315801b0812)) (q (w 0x82c31880ad0cae 0x8e01a810d02e6 0x1a443ce80a70c39 0xff428d85190cf2) (w 0x17ac31b86570046 0x2b401a817301ba 0x8e204820b0c62 0x55c2b180a90a89)))) (q (q (q (w 0x102406e85eb0046 0x2b431b820b0c62 0x8e05c803502e6 0x59418782150b81) (w 0x32401140358b52 0x16a43dc85c101ee 0x4c074401b8036 0x9d400d846109a6)) (q (w 0x18c4185861d0862 0x38423985d70416 0x3d200dc5a901b6 0x8e0c385a901fa) (w 0xa6431b85970805 0x24e2d4879d051e 0xb3c1f68713052d 0x5fc2cb81050106))) (q (q (w 0x18c401186690306 0x8e21885a90126 0x101403183b30c61 0x1e1c0fd828f06ce) (w 0x7441c084950c6e 0x8c31582c50436 0x12f424b84d309c6 0x119423384610d46)) (q (w 0x59401a85c1013a 0xc2c30e84310b52 0x11a011c4730036 0x16a2023c79d0532) (w 0xd404e40638f12 0x18c201ac4df0cf2 0x184c01a8063008e 0x187400d8023061e)))))))) (q (q (q (q (q (q (q (w 0x19a42eb401b8616 0x16a43cb857d00f6 0xd0416240238036 0x1b140f3826b09d6) (w 0x16a414c84270c6e 0xd618786130c3a 0xd402285050bad 0x15140828631045e)) (q (w 0x59418785c10c26 0x187400d80770b52 0x8e01180358616 0x1dc2d481750469) (w 0x1b12022c01b030e 0xd601a85a90cd2 0x65c0ce814d0bad 0x14f41f88544808f))) (q (q (w 0x175c03d81770afa 0xc3c2e08613074a 0x6c03b85a902ca 0x11401a80470ac6) (w 0x6e3d180230036 0x38408a84e30d2d 0x4c43aa80748047 0x169407186990082)) (q (w 0x1a5c35b80270046 0x3c09e8074806b 0x32401386b7006a 0x8c03a81190046) (w 0x1a5a007c0270b32 0xc9404e40358232 0xc9c26784228083 0x11e255801a808b)))) (q (q (q (w 0xf1a031c0e10295 0xe9203ac1bb036e 0x13aa049c193010e 0xb14049800b0196) (w 0x384220807501e2 0x4031c0630326 0x1b617c806c8127 0x1a7204ac3310bf1)) (q (w 0x1e604d8079039a 0x12c029803b0aa9 0x171a04dc30f0bc2 0x1ec29b8399030a) (w 0x12bc04d87850eba 0xc3c2f185e10ae2 0x17b204dc00f0002 0x26c1478299048e))) (q (q (w 0xc2c18785e30bc2 0x17b41c28554814f 0x2e614782990536 0xc3c2f0830b0bc6) (w 0x1ec28285c68177 0xfac0e440cb80ee 0xe64120823b0eaa 0x199c3528537095e)) (q (w 0x17842ef80cb0f0a 0x16c05d8001061e 0xc2c2f180a70b62 0x29e18785e10ae2) (w 0x14dc1cc8105071d 0x16c00080cb0cce 0x17842b8809b0b62 0x2e418785e3014e))))) (q (q (q (q (w 0xc2c18785e10bc6 0x29e218847e8137 0x6a05cc2510035 0x46c00d40bb8232) (w 0x36e08e801a8197 0x6a06ec3e50035 0xf4c00d40e987d2 0x3f61ea801a81e3)) (q (w 0x6a084c3270035 0x93c00d410d87c2 0x46e12a801a8233 0x6a08ec1210035) (w 0xef416241218606 0x4f61e6801a8277 0x6a0a5c7c10035 0x12e400d414d8c8e))) (q (q (w 0x596355801a82b7 0x6a0b4c3cb0035 0xa0c00d416b848e 0x5e617d801a82e7) (w 0x6a0bfc2530035 0x107c00d4183882e 0x64e33a801a830b 0x6a0cec2190035)) (q (w 0x1bec00d419f847e 0x6de1b7801a8347 0x6a0dfc4d50035 0x1d6c00d401f803e) (w 0x78e0f6801a839f 0x6a0f2c6f50035 0x4e400d40098012 0x35e06b801a8273)))) (q (q (q (w 0x6a087c10f0035 0xef40ac41ed86b2 0x82e1c4801a82b3 0x1b12106c7550035) (w 0xc3400d420f877a 0x48e091801a842b 0x6a10cc3bd08a9 0xdf400d422985ee)) (q (w 0x74e0e9801a846b 0x6a0c0c1810035 0x193400d42398636 0x91e1bd801a847f) (w 0x6a09bc1370035 0xaec00d403f807e 0x1ae035801a8497 0x6a060c0c10035))) (q (q (w 0x20400d42318462 0x5560aa801a8103 0x6a092c1250035 0xd400d424f8e82) (w 0x116022801a806b 0x6a128c2e70035 0x26c00d403b8076 0x94e3d2801a8137)) (q (w 0x3fa008c0110035 0x1a0c2ea401b872e 0x65e0cb83a481ff 0x9562d8821d01b1) (w 0x95e2d8821d0725 0x79a052c0a50a65 0x14541ab41e78212 0x66e0cd851684bf)))))) (q (q (q (q (q (w 0x197c19183d90339 0x74c0e585bd04da 0x8fc214419d82d2 0x197c26383d90706) (w 0x6740aa85bd06a2 0xbfc05c802f0b7e 0x19142da86b905fa 0xc5426b864f09a6)) (q (w 0x33a017c5c305d2 0xde354803704ba 0x67639184eb0b29 0x34a0e9c30f0172) (w 0x8bc12ec5bf0522 0x8540ff85b90ee6 0xa340e581d503b2 0x7ec05c830f0b6a))) (q (q (w 0x74c0c9828f0452 0x7fc3ce825c83ab 0x64c14782290b6a 0x1404480a50b72) (w 0x74c04e846109a6 0xb8403b81d50096 0x1042002c30f0172 0x93c07e81eb04e2)) (q (w 0x1ac401e8043051a 0x8a4170801d000a 0x1605c830f0b6a 0x5cc043819d0655) (w 0x1ae411e812101a6 0x140bf80b9061e 0xbc184401d8b6a 0xac42dc826f0116)))) (q (q (q (w 0x70c15a828f0b6a 0xbe1878005003a 0x17140aa82b30b79 0xba4017856d0602) (w 0x16d415885b9045e 0x170c00281c3051e 0x762df801d056a 0x12c34a82ff01a5)) (q (w 0x2e41878077013a 0x16e418a84df0cf2 0xba414785b50562 0x95c2e2402f800a) (w 0x15b429983010ca2 0x12c15682af0eca 0xbc0f181e50cc6 0x85c05c830f0b5e))) (q (q (w 0xc5426f86790942 0xa3c2da82b10b72 0x741cb800505d2 0x14cc3288254805f) (w 0xab4157804b0aa2 0xb5410981e303ca 0x85c2d985850b76 0x137c21f86790942)) (q (w 0x16d415885b9062a 0xe5c00282e9051e 0x160c2ca4043803a 0x1e4419587230a66) (w 0xe5c017804302e6 0x5fc05c830f003a 0xbe4343878e803b 0x118426984090b8a))))) (q (q (q (q (w 0x2042d7856d0eca 0xba401e86b10e66 0x93c0258193000a 0x5fc08481c7036a) (w 0xbe05c830f003a 0xc5411383050545 0x118425e84d30446 0xc04069403d88ce)) (q (w 0x4942d787650ada 0x16142dd803d0b2a 0x72c00282e90b66 0xc40fd81690096) (w 0x5fc195805f0aa2 0x16d401781210402 0x740c9830f049e 0x165409280d2807b))) (q (q (w 0x80401e85b905f2 0x142da802f0242 0x14ca002c01d0326 0x4c35d401d8156) (w 0x16cc2c28245005f 0x8bc1888005005a 0x134c35d817c807b 0x60c12487a9008e)) (q (w 0x7f410181bd040a 0xc140fd84b50986 0xb42d985850c82 0x4241d18311000a) (w 0x134c017879c8087 0xf42de80430da2 0x1bf2017c311000a 0xa4c2e2403d80b2)))) (q (q (q (w 0xf412c82eb0392 0xa9418c8209044a 0x16cc2c285bb0352 0x133c002802d0b6a) (w 0x97c0e4403d8212 0x424267838d02b6 0x9e4120813c8087 0x1aec01e84d30d52)) (q (w 0x42402282350b86 0xc44002802d0b6a 0x434143868c807b 0x1652022c38d039e) (w 0x8940f78533020a 0x34c02286bb048a 0xbc2df803d0b7a 0x16d42d985850622))) (q (q (w 0xbe002802d00b2 0x1b94017801d0b71 0xbe40f9401d800a 0x4a4217402f8616) (w 0x59410680f105a2 0x131c14a838307b2 0x5e401785b9045e 0x16fc069810f0b86)) (q (w 0xd3c08482770dca 0xb40e885bd029a 0xbe00e81cb000a 0xd740e481190279) (w 0x4240a6802f099e 0x740e581d10b7a 0x16002802d0b6a 0x10c40e083690129))))))) (q (q (q (q (q (q (w 0xbe08580f0803b 0x12ca01ec7690c75 0x2fc0e58345005e 0x6600c81e8805f) (w 0x62a023c05504c9 0x4bc038405f80b6 0x13a2037c20900de 0x16c3a54071861e)) (q (w 0x28c29c40818be2 0x22e187874a8113 0x14419f84970d52 0x63400d8606812b) (w 0x19a42e48095030e 0x2242ee8539020a 0x25618785f08113 0x2242ab809f0a71))) (q (q (w 0x1d9433485c88113 0x133429c8679020a 0x15cc04a805b00fe 0x6a03fc59b0112) (w 0x69c11680fb030e 0x1fc290401b82a6 0x40c0d385dc80ff 0x8941a783bb01f6)) (q (w 0x134c289831907fa 0x9e426686a90942 0x2260d881ad0532 0x8941a781b90a71) (w 0x12f43358223066e 0x6b402d874b0992 0x17dc2f881b3035e 0x1024303407f80fe)))) (q (q (q (w 0xd3c27586870b92 0xcf419b80bf044a 0x132425e866b0446 0x2560d981af035a) (w 0x15a03fc39700fd 0x180a02bc07f061e 0x15c2cd407f8026 0x17d4055855680af)) (q (w 0x6b40b640a58a72 0x1b6c040410d8362 0x6b4009860304da 0x43e02b85fb0366) (w 0x168c17c87270181 0x2e425f86410bea 0x181c136810f09de 0x102c00984090c06))) (q (q (w 0x6ac0d781ad0b92 0x15c2fd85f70366 0x43e274859a8183 0x1e340404119861e) (w 0x13ac2cd41198232 0x13bc19e80bf0182 0x17dc0d681b30232 0x54432080a48183)) (q (w 0x133426480f3097a 0x18c2ee808100b6 0x17ec0d781ad0be2 0x166c06083a100ae) (w 0x101c30380c107ba 0x166c20585c901c2 0x42400481e680c7 0x89418581e08013))))) (q (q (q (q (w 0x6b432082230bea 0x55426484bd035e 0x181c0bf83b50102 0x42400485c90812) (w 0xe8402b85fb0356 0x2606080630b36 0x3ba02bc0910b35 0x1d2c2ab86030096)) (q (w 0x140c351829b0532 0x6b4320822f0976 0x242d981b1035e 0x242d9811d0be2) (w 0x1fa031c0570bea 0x6b411785030532 0x17d403181b1035e 0x18e2fd85f100ae))) (q (q (w 0x242d980b90295 0x8040f6407f80c6 0x4240918477003e 0x180c13685f700d2) (w 0x190425d871d00fe 0x16cc0d981af035a 0x17ec02b85f50012 0x7e03180b9061e)) (q (w 0x254067406385ba 0x5ac008828f0bee 0x17c400485b30362 0x462cd801f00c6) (w 0x17da034c39b0111 0x1a40a78035012a 0x18c2f8810d003e 0x242d980570bea)))) (q (q (q (w 0x44301401f8b36 0x2543a54011803e 0x22a00fc5f7061e 0x17ec32084bb0d46) (w 0x17d40d781ad003e 0x17240708792803f 0x4400485b30816 0x43c2cd801f0096)) (q (w 0x128421081a6803f 0x1724011801e806b 0x242d980110816 0x2a004c0570b36) (w 0x1db403a83e7010a 0x2ac2d34011818e 0x7dc3a6822f0aa6 0x81c205858700ee))) (q (q (w 0x1e3425f84f10cf2 0x74419d873509de 0x4c3bb8351017e 0x904260401f8012) (w 0x102c055806d0aa6 0x15e0098777041e 0x8640af83050869 0x1cd400f80570b4e)) (q (w 0x13bc322878d0a26 0x30c1a881d10676 0x4c01880670eee 0x31c00885870d36) (w 0x4ec3b6840b017e 0xa5200fc0090666 0x8bc018c0b50782 0x1ddc1a885a70432)))))) (q (q (q (q (q (w 0xc202bc0c30026 0x15a018c22f06a2 0x7c27580710122 0x240268304803f) (w 0x15e07585d4809b 0x15a008c01109d5 0x7e3b8840b003e 0x1cd2031c63f01ed)) (q (w 0x7c1c68063020a 0x4ec0088013041e 0x1ae41714063873e 0xe340a2816f0392) (w 0x19e1cf80c90dce 0x8bc333804b05e9 0x148418585a70ef2 0x102c02b80c900e2))) (q (q (w 0x8c009820f00ce 0x1212031c00100c6 0x14402783150786 0x3c2034c2a902ae) (w 0x2fc08482390e02 0x193c09f81410216 0x10c377406d8886 0x14fa038c431071a)) (q (w 0x46c09e407f8616 0x71400e876d0016 0x7621883330212 0x150429782990489) (w 0xc3c06180090a8e 0x400e830b085a 0x47a040c73500fe 0x14ec21887350086)))) (q (q (q (w 0x12c39a803a8113 0x7443c387850a66 0x14d403d80890a82 0x30c2a382990a5a) (w 0x4c040807f061e 0x20618580b100ff 0x3640c481110179 0x199c00782a700fa)) (q (w 0x15bc2b4856d00a6 0x128418780c30af2 0xc6426f843f0cf2 0x1dc282407d8012) (w 0x17a2045c7b90113 0x18a43b340918202 0x2960548080812b 0xbca055c0090609))) (q (q (w 0x2425640b18012 0x2e60048324816b 0x10205ec00901b1 0x2403c40418012) (w 0xde004803680f3 0x30a004c00900dd 0xe840e2406f82e2 0x11602280708183)) (q (w 0x102c3c2804b0075 0xc3c061858100f6 0x1da42b384fb02e2 0xc2c01385ef02ba) (w 0x87c13e4071861e 0x14c31d80c50d52 0x18d400980c5844a 0x9c2f78431045e))))) (q (q (q (q (w 0x31e06185670e1a 0x2f40ae80130c75 0x137c2508679087e 0x1c3402980c70632) (w 0x30c2c986270ace 0x31e01385ef02e2 0x19f437880df0015 0x176a06cc00102ce)) (q (w 0x2b630480d9015a 0x36619986d504d5 0x1e7426f86790115 0x9cc1d740d981b2) (w 0x153c07d86f30396 0x1e7411780a709b2 0x2243b340a78862 0x1c3406c80df8c7a))) (q (q (w 0x1eca06cc6170ace 0x2a42f78705029e 0x118424b854901c2 0x171400080d90116) (w 0x18d2075c6210c2e 0x11841e784d30f3a 0xc3c30b808b01c2 0xa3c15f830b0c42)) (q (w 0x4c00080d901d6 0x188418786090b8a 0x58c0a340d98616 0x430b80df0192) (w 0x2b42b380c70bb6 0xc2c310830f01b2 0x137c0648034815b 0x17bc2a7859f0c7a)))) (q (q (q (w 0x31402b40d9804e 0x31c0ae80d9045e 0x18ec30b84310ace 0x10d2062c0270bde) (w 0x2bc1a786430692 0x189c32e81a707fa 0x9c2f7863b0b26 0x1ba40ba85da815f)) (q (w 0xb0c02584890cce 0x182406482a70902 0x193c057814f0cfa 0x128426986a909ae) (w 0x185c117879d09be 0x9c2f78001018a 0xc2c31080ad007a 0xc401b40af861e))) (q (q (w 0x193c057862f02be 0x164c3ce84d309ae 0x2b401e863b0c2e 0x2be1858621061e) (w 0xf641e080bb01f9 0x4542ed40c78482 0x18ec0a780710292 0xc3c05686170c7a)) (q (w 0x8ac05580b481b3 0x99c32e872f04b6 0x12c02c80c701b2 0x1b44354821b019e) (w 0xf431d85930c4e 0x18bc1858621015a 0x16618786170c7a 0x176c02e86ed0015))))))))) (q (q (q (q (q (q (q (w 0x53c03880d90cfa 0x4141dd834f07fa 0x144c18c82250a92 0x18ec218860909a6) (w 0x2b401e8001018a 0x2bc31a830b0c42 0x16418786170c7a 0x3242c1854880b3)) (q (w 0x4057863500b2 0xd428d40598862 0xd3c22c83f70682 0x8ec1d883bb03b6) (w 0x10c41128549020a 0xc3c30b805b007a 0x17140a9830b0c42 0x176056863b00b2))) (q (q (w 0x134c26b80e700d9 0x174038c3190cba 0xf431d862102a6 0x171402d830b015a) (w 0x176187861700b2 0x185c2e2805b00e1 0x2a6054854880e3 0xd3c21b80bf0341)) (q (w 0x1c411285490776 0x40c054856702ae 0x185c218805d0bde 0x2b401e863b0c42) (w 0x1642e2830b061e 0x17bc054856680bb 0x8bc038815302ae 0x1884000805d0c6a)))) (q (q (q (w 0xc3c056803d0c76 0x17618580590b8a 0x4140d0812d0775 0x8bc33586350002) (w 0x1d742648549044a 0x174317863d0436 0xf402c85c500b6 0x185c31080ad0c76)) (q (w 0xf6218830f0616 0x52202cc1570011 0xfe08e819f007e 0x120202ec15306d5) (w 0xcc0204071849a 0x1c5c245843d088e 0xcc05c404180a2 0x14608481848067))) (q (q (w 0x2a048c1050121 0x1ca005c6d90346 0x19fa054c5610c52 0x49c07e40ab81c6) (w 0x41400040ad8262 0x894348859e815f 0x58c1ca8402816b 0xc3c01680c30be6)) (q (w 0x1c341f785308173 0x1a3a062c55d061e 0xd7c212813b0a22 0x10c416686b906c2) (w 0xba41ff834f0ab2 0x157438680c505de 0x31e147830f0a62 0x33e18780130a61))))) (q (q (q (q (w 0x33c37c82d3037d 0xa3c20182ef018e 0x14c42ae870d018a 0x103c30640c5861e) (w 0x1be420140c5818a 0x31e0df80dd05b2 0x14c414780cf819e 0x2e2062c0c5061e)) (q (w 0xc3c29880c50536 0x101c01e40b9851e 0xbbc29382bc818b 0x4c203828f0c42) (w 0x33c18780b90a62 0xc2c147830f0a62 0xb3c22d83768173 0x22400040cf85d2))) (q (q (w 0x33c28e809d0113 0x2760ae830f0186 0x30c349852701a9 0x178430b809d0096) (w 0x101c1878615004e 0x143206cc30f0c16 0x56438840df859e 0x39e23084d30f3a)) (q (w 0x39c044c0890e99 0x2e430f85d901be 0x37e203803d0816 0x1974104808f0161) (w 0x90c1e0817b009e 0x17440e68063011a 0x57420584070b4e 0x99c06684d280c7)))) (q (q (q (w 0x1a8c1a140b18e8e 0x1c1400040cd8c9e 0x2e40ae80cd0936 0x3c06f8063019b) (w 0x1a9a031c30f0172 0x1764316808903a2 0x2c4174851e81bf 0x106c3b884570436)) (q (w 0x2c620580b90b4e 0x2e420580cd01bd 0x153c05b839881cf 0x39c2f184af0002) (w 0x18c09d80df0162 0x102c013830f0172 0x3640298407007a 0x1a8c3df40638172))) (q (q (w 0x24c232821d0886 0xb42ec85c30112 0x842058c40b0dca 0x1a40ab804100f2) (w 0x16842c385d106fe 0x178a020c40b0b4e 0x10404980cd01da 0x1b94203803d0162)) (q (w 0xc3c05c8063005a 0x19e421f80bc8083 0x18e2cf84df0942 0x127a004c0090629) (w 0xe3400d84d1016a 0x9040db40698862 0x146c260872d07b2 0x57408e857b099a)))))) (q (q (q (q (q (w 0x116082804480f3 0x151c000822f0c66 0x4e431681d10a9e 0x2c618786150c0a) (w 0x102401e40b58082 0xbc205ac5d9016a 0x11842698315083a 0x2c418786150112)) (q (w 0x22602080b9016a 0x103c206804d0139 0x136187858b00de 0x12940bd841306ed) (w 0xf41a585750106 0x30c08e80b9009a 0x9c2f0815d0082 0xe2026c089061e))) (q (q (w 0x19e43a68175011e 0x5ec027851b04b6 0x90410683d907f6 0x3c01cc15d011a) (w 0x1c2a027c0b9061e 0x197404083d90602 0x56c2688225046e 0x1be218838d0792)) (q (w 0x8bc311858d00c5 0x236029815d056e 0x136c13e83010a3d 0x14c0ae8629012a) (w 0x13c046c08d011f 0x224026815d00de 0x8c2027c0b90082 0x13c04d80958602)))) (q (q (q (w 0x99a027c041004e 0x5741a38377082a 0x13c01e8665013b 0x13404480270172) (w 0x26c0ca8000809f 0x10402780790163 0x1360268089004e 0x147c03d83010aed)) (q (w 0xc3c305827d0f0a 0x74409c8618809f 0x1e42e784e1009e 0x182c02080b900a6) (w 0x178c30f815d061e 0x1dd2026c027009a 0x72c3dc809702ee 0x424036828508ca))) (q (q (w 0x14e0ab80550862 0x15628d84b70a25 0xc5203cc10908b1 0x1aa421f84d300b2) (w 0x25c3c3854f099a 0x1e6218807880b3 0xe4037822f011d 0x2e41a980d300c6)) (q (w 0xc3c372802d0082 0x1342e185bb0b0a 0x1f4051853280c7 0x16fc117866700f6) (w 0x16bc0d184310086 0x8bc08385be80f7 0x7442a78533044a 0x1f403d85bc80fb))))) (q (q (q (q (w 0x34c02080630b62 0x134187802d0dca 0x25401e40638172 0x176402f84090afe) (w 0xc3c01c808c80bf 0x2e404e803d00d2 0xb4020835300be 0xe6031804d061e)) (q (w 0x2fc24680b30285 0x1e7405384df09a6 0xf421880430c66 0x41c319405f8812) (w 0x153c2a38225045e 0xf402f862d03a2 0x17e2f685d90812 0x14c03c81130321))) (q (q (w 0x12bc02c405382ae 0x174a03dc5890bca 0x16203ec1130436 0x1e7202cc6290b1e) (w 0xf640cd80590a02 0x1f402a8493065a 0x55c187805300f6 0x10fc0194053881e)) (q (w 0x25c3c381f5099a 0x1b40e5846509ae 0xce204815700f2 0x1aa421f84d30011) (w 0x25c3c3854f099a 0x10242c380330ea2 0x55c029803d0466 0xb405c803900be)))) (q (q (q (w 0x1040d1830f0dca 0x2004c063009a 0xc7c3a68077032e 0x2e4067809d007a) (w 0xce2e1830f005a 0x19a201cc1090301 0x14cc000822f0122 0xe42de81d10a9e)) (q (w 0xb400480410066 0x2019c30f009a 0x2a41d380538116 0x27401e811300d2) (w 0x2e41a9803901be 0xc3c372802d0082 0xcc0048171009a 0x24020803880b3))) (q (q (w 0x44c25780968073 0x17e0b8840f0126 0x17c05881dd0001 0xe406f830f005a) (w 0xb402080b900b2 0x5c4026830f0dca 0xba004c0330012 0x1e410682390482)) (q (w 0x13c0cd85e2805f 0x186432481d10c36 0xff41ec834f005e 0x173c27080550926) (w 0x1862017c61f02ae 0xff40238073066a 0x193c22186a300da 0x14c017403382ae))))))) (q (q (q (q (q (q (w 0x16e430f803308ca 0x10405c86e50012 0xc2c187804d005a 0x1a5c03884888013) (w 0xc3c34980070002 0x183a003c73f0ab2 0x157c0188561071a 0x156c2b285590172)) (q (w 0xbe004873f061e 0x1c019c18f0001 0xc2c2ae873f005e 0x17413d40078012) (w 0xbe32784430d46 0xe639f805308ca 0xe42a880070c19 0x1594187855b0172))) (q (q (w 0x2bc0f740078012 0x14ac112822f0ac2 0x157a01cc1d10eba 0x156c05c80390272) (w 0x24185855d061e 0x1ac09a81b68083 0x4740cf803f0292 0xc5435e821a807f)) (q (w 0x53c02883470abe 0xf4392811d007e 0x156c2b280b90082 0x24185855d061e) (w 0x1e742b04041800e 0x157c036804309ae 0x14a023c5590072 0xf439283470cc2)))) (q (q (q (w 0x1042a8821d008e 0x159405c8431000e 0xc2c2ae830f0ab6 0x1b92003c0090aaa) (w 0x1cfc019830f089e 0x522019c009000e 0x1b94025814f0176 0x106019830f000e)) (q (w 0xe340378221007d 0xc2c2ae85650172 0x1c37280090aaa 0x11e0208033061e) (w 0x8bc26980370cb9 0x157c02385610f3a 0x2e401980410272 0x15742ad85650a9a))) (q (q (w 0x1c37280090616 0x243064033861e 0x53c01f8724806f 0x2418786e5006e) (w 0x1c940418136807f 0xdc01f834b0a96 0x12c3728033007a 0x2e4185855d000e)) (q (w 0x1e0048555061e 0x1234059871f09fd 0x15843ce84df09a6 0x157c39f81090086) (w 0x2e421886e50072 0x9c2a8855b0ab2 0x24c2a9830b0aba 0xce004830f000e))))) (q (q (q (q (w 0x118426981f50e41 0x15442b2872500a6 0xc2c2ae8567004e 0xcc003830f0ab6) (w 0x2600980078012 0xfbc16786f90a85 0xc2c003830f077e 0xe2a004c0c50012)) (q (w 0x9a416c82c90df2 0xc3c06e80c7037e 0x4c004830b000e 0x2fc0a04007800e) (w 0x24c01e4009806a 0x53c0304027880e 0x3240038431006a 0x8e01180008067))) (q (q (w 0x13ac042808701c9 0x1c1201ac0750a0a 0x22c230849708d2 0xc3c01a8218806f) (w 0x8c06140398002 0x137a01fc30f005a 0x15c2d3879d0066 0x400780670046)) (q (w 0x3e203803d0816 0x135c00d879d0ba9 0x1ddc20d802f0936 0xf401a840b0b42) (w 0xb3c3d6401b880e 0x1684070859703ae 0x101c01e801b00b6 0x16c017849a8037)))) (q (q (q (w 0x11a42dc85cf0e0a 0x3c00d861f0bc6 0xfc20580390002 0x1d423c803c801f) (w 0x40078013080e 0x19434f400f800e 0xb4003830f0186 0x1374003401b861e)) (q (w 0xf1c16d85048047 0x409d8535005f 0x132a019c00f0816 0x83c34581ef03f6) (w 0x174c2ec85cd03a2 0xc3c3b6801b0862 0xee200dc0010276 0x173a01ac1050862))) (q (q (w 0x41401a840b0036 0x6e0198001001e 0x4ec0008011003d 0x173401885d48023) (w 0x401785d30bb2 0x6c008802d0276 0x16e200fc30f001e 0x7c2f185cf006e)) (q (w 0x41878011005a 0x46205801b001e 0x44009813b005d 0x3e185800f0002) (w 0x4600780a5000d 0x4200dc0a1000d 0x9c003800f0142 0x1234004400f801e)))))) (q (q (q (q (q (w 0x91c21540098862 0x46007820b01d2 0x2c06081050d81 0x424129876d0236) (w 0x1fc005c001001e 0x9200fc013000e 0xb2c00e8099099e 0x2c105876d05b2)) (q (w 0x4007810904a6 0x4c00f80070092 0xe3408286ee8017 0x6640d2401d8862) (w 0xac014818703f2 0x3ec010842b0392 0x90416c82cb0722 0x804055878301c6))) (q (q (w 0x92c0dd80fd03be 0x3a433e832b0096 0xcbc01d80bb01ae 0x3c187843102c2) (w 0x741b180070002 0x4007807f0136 0x2c18780c3000e 0x8a00ec00f012a)) (q (w 0x1e1200fc1050f06 0x102403b87510ef2 0x80400c80e30042 0x10c401d84dd0096) (w 0x7c01e830f0186 0x1c000800f0346 0x74005800700fe 0x27c00e811e8033)))) (q (q (q (w 0x20200cc0070032 0x1200ec00f012a 0x3c022400580b6 0x36c07e401f8002) (w 0x44140832b0236 0x344000800f01d2 0x136433680fe8043 0x5c1478315060e)) (q (w 0x3d407c80fb001a 0x944095838306e2 0x1ae411f80ad01fa 0x3a421882e90596) (w 0x1c00080210022 0x68c00e801f0136 0x36005800f0032 0xa3c24b86a90029))) (q (q (w 0xc4c07d8017034a 0x3d407c81c90482 0x92c07e81870266 0x3541f6842b06e2) (w 0x4218871103e2 0x4400780e9000e 0x11a416040038006 0x3f42e785770b72)) (q (w 0x26c00182cb001a 0x84074830f0186 0x2c00c800f0346 0x45a001c00f012a) (w 0x54c00484cd0436 0xc3c06180010e1e 0x140698665007a 0x2c18780c3001e))))) (q (q (w 0x1384001803d0032 0x3f2001c0130006 0x32c2cb81d705b2 0x1600080e1001e) (w 0x29400d80038006 0xc2c0028003000e 0x109d2 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h7 h15 h39 h55 h59 h61 h79 h80 h90 h95 h109 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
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
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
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
  have good : Claims4 f s2106619 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u117 (R u109 Z1898 109) 117),(R (R Z3119 u123 123) u128 128),Z4098⟩,⟨(R u109 Z653 109),Z2197,Z3560,(R u109 Z653 109)⟩,⟨Z1216,(R u109 Z2365 109),Z3830,Z1216⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),Z3960,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z244 u71 71),(R u39 (R u7 Z1971 7) 39),Z3220,Z4140⟩,⟨(R u80 Z815 80),Z2235,Z3619,(R u80 Z815 80)⟩,⟨Z1274,(R Z2482 u128 128),Z3871,Z1274⟩,⟨Z1617,(R u127 Z2850 127),(R Z4025 u23 23),Z1617⟩⟩,⟨⟨(R u65 Z447 65),Z2064,Z3328,(R u65 Z447 65)⟩,⟨Z926,Z2266,Z3703,Z926⟩,⟨(R (R Z1366 u31 31) u59 59),Z2624,(R Z3912 u8 8),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1730 98),(R u61 Z2918 61),Z4047,(R u98 Z1730 98)⟩⟩,⟨⟨Z546,(R u34 Z2131 34),Z3460,Z546⟩,⟨(R u117 Z1064 117),(R (R u109 Z2325 109) u125 125),Z3765,(R u117 Z1064 117)⟩,⟨(R u90 Z1423 90),Z2690,Z3936,(R u90 Z1423 90)⟩,⟨Z1799,Z2992,Z4068,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 Z1916 34),(R u63 (R u61 Z3128 61) 63),Z4102⟩,⟨(R Z665 u79 79),(R Z2219 u123 123),Z3577,(R Z665 u79 79)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2381,Z3842,(R (R Z1234 u84 84) u86 86)⟩,⟨Z1502,Z2769,Z3987,Z1502⟩⟩,⟨⟨Z391,(R u39 Z2014 39),(R (R Z3225 u125 125) u128 128),Z4154⟩,⟨(R u80 Z820 80),Z2242,Z3637,(R u80 Z820 80)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z2538 u81 81) u114 114),Z3881,(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),(R Z4031 u23 23),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u90 Z497 90),(R Z2089 u45 45),Z3339,(R u90 Z497 90)⟩,⟨Z961,Z2271,Z3721,Z961⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2642 u123 123),(R Z3917 u8 8),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2936 u59 59),Z4051,(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨Z558,(R u98 Z2145 98),Z3465,Z558⟩,⟨(R u18 Z1082 18),Z2329,Z3784,(R u18 Z1082 18)⟩,⟨(R u90 Z1432 90),(R (R Z2699 u84 84) u114 114),Z3941,(R u90 Z1432 90)⟩,⟨(R u98 Z1826 98),(R u90 Z2998 90),Z4075,(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1929,(R u61 Z3182 61),Z4120⟩,⟨(R Z692 u16 16),Z2224,Z3591,(R Z692 u16 16)⟩,⟨(R Z1259 u26 26),Z2435,Z3854,(R Z1259 u26 26)⟩,⟨(R u90 Z1527 90),(R u117 Z2787 117),Z4011,(R u90 Z1527 90)⟩⟩,⟨⟨Z406,Z2025,(R u127 Z3260 127),Z4162⟩,⟨(R u80 (R Z825 u79 79) 80),Z2254,Z3665,(R u80 (R Z825 u79 79) 80)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u34 (R u18 Z2561 18) 34),(R (R Z3900 u8 8) u23 23),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2897,Z4035,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u15 Z518 15),(R u109 Z2102 109),Z3420,(R u15 Z518 15)⟩,⟨(R (R Z967 u81 81) u84 84),(R u109 Z2307 109),Z3756,(R (R Z967 u81 81) u84 84)⟩,⟨Z1400,Z2652,Z3923,Z1400⟩,⟨(R u39 Z1763 39),(R (R Z2959 u123 123) u125 125),Z4057,(R u39 Z1763 39)⟩⟩,⟨⟨(R Z590 u16 16),(R u98 Z2157 98),Z3491,(R Z590 u16 16)⟩,⟨Z1156,Z2345,Z3792,Z1156⟩,⟨Z1447,(R u117 Z2733 117),Z3946,Z1447⟩,⟨(R u98 Z1836 98),(R u90 Z3010 90),Z4081,(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u98 Z1943 98),(R u61 Z3186 61),Z4135⟩,⟨Z722,Z2229,Z3615,Z722⟩,⟨(R u90 Z1265 90),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3863,(R u90 Z1265 90)⟩,⟨Z1536,(R u127 Z2837 127),(R Z4019 u23 23),Z1536⟩⟩,⟨⟨(R u1 Z424 1),Z2055,Z3321,Z4166⟩,⟨(R u18 (R u1 Z838 1) 18),Z2259,Z3680,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1341,(R (R Z2616 u55 55) u59 59),(R Z3904 u8 8),Z1341⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z2909 u128 128),Z4041,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u15 Z525 15),Z2117,Z3446,(R u15 Z525 15)⟩,⟨(R u18 Z982 18),(R u109 Z2315 109),Z3761,(R u18 Z982 18)⟩,⟨Z1411,Z2673,Z3927,Z1411⟩,⟨Z1792,Z2965,Z4063,Z1792⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z2191 u47 47) u59 59),Z3500,(R u15 Z619 15)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u109 Z2358 109),Z3823,(R (R Z1181 u71 71) u95 95)⟩,⟨(R Z1468 u31 31),(R (R u117 Z2747 117) u125 125),Z3953,(R Z1468 u31 31)⟩,⟨Z1850,(R (R Z3093 u59 59) u64 64),Z4092,Z1850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1905,(R (R Z3120 u123 123) u128 128),Z4099⟩,⟨(R u109 Z654 109),Z2198,Z3561,(R u109 Z654 109)⟩,⟨Z1217,Z2367,Z3831,Z1217⟩,⟨(R (R Z1497 u95 95) u125 125),Z2753,(R Z3981 u23 23),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z267,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3222,Z4141⟩,⟨(R u80 Z817 80),Z2236,Z3620,(R u80 Z817 80)⟩,⟨Z1277,Z2488,Z3872,Z1277⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z2859,(R Z4026 u23 23),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z2067,Z3333,(R u65 Z449 65)⟩,⟨(R (R Z938 u3 3) u23 23),Z2267,Z3706,(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2633,(R Z3914 u8 8),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),(R u61 Z2919 61),Z4048,(R u98 Z1735 98)⟩⟩,⟨⟨Z547,(R u34 Z2132 34),Z3462,Z547⟩,⟨(R u117 Z1065 117),(R (R u109 Z2326 109) u125 125),Z3769,(R u117 Z1065 117)⟩,⟨(R u90 Z1424 90),(R (R Z2695 u84 84) u114 114),Z3937,(R u90 Z1424 90)⟩,⟨(R u34 Z1800 34),Z2994,Z4070,(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u34 Z1917 34),(R u63 (R u61 Z3137 61) 63),Z4115⟩,⟨Z671,(R Z2221 u123 123),Z3578,Z671⟩,⟨Z1235,(R u127 (R u109 Z2411 109) 127),Z3847,Z1235⟩,⟨Z1503,(R Z2778 u53 53),Z3995,Z1503⟩⟩,⟨⟨Z395,(R u39 Z2016 39),(R (R Z3226 u125 125) u128 128),Z4155⟩,⟨(R u80 Z821 80),Z2250,Z3639,(R u80 Z821 80)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u34 (R u18 Z2551 18) 34),(R Z3895 u8 8),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1659,(R (R Z2881 u55 55) u64 64),(R Z4032 u23 23),Z1659⟩⟩,⟨⟨Z512,(R u109 Z2091 109),Z3341,Z512⟩,⟨Z962,(R u109 Z2303 109),Z3722,Z962⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2645 u123 123),Z3918,(R (R Z1392 u95 95) u123 123)⟩,⟨Z1746,Z2946,Z4052,Z1746⟩⟩,⟨⟨(R Z560 u79 79),(R u98 Z2148 98),Z3467,(R Z560 u79 79)⟩,⟨(R u18 Z1087 18),Z2341,Z3787,(R u18 Z1087 18)⟩,⟨(R u90 Z1433 90),(R u117 Z2727 117),(R Z3943 u23 23),(R u90 Z1433 90)⟩,⟨(R u98 Z1827 98),(R u90 Z3001 90),Z4076,(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u98 Z1936 98),(R u61 Z3183 61),Z4121⟩,⟨(R Z694 u16 16),Z2226,Z3596,(R Z694 u16 16)⟩,⟨(R Z1260 u26 26),(R (R Z2456 u47 47) u64 64),Z3858,(R Z1260 u26 26)⟩,⟨Z1530,Z2793,Z4015,Z1530⟩⟩,⟨⟨(R u1 Z411 1),Z2028,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4163⟩,⟨(R u80 (R Z827 u79 79) 80),Z2255,Z3668,(R u80 (R Z827 u79 79) 80)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2594,(R Z3901 u8 8),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2898,Z4036,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u15 Z519 15),(R u109 Z2103 109),Z3437,(R u15 Z519 15)⟩,⟨(R u18 Z972 18),(R u109 Z2309 109),Z3758,(R u18 Z972 18)⟩,⟨Z1401,Z2653,Z3924,Z1401⟩,⟨Z1780,(R (R Z2960 u123 123) u125 125),Z4059,Z1780⟩⟩,⟨⟨(R u80 Z592 80),(R u98 Z2160 98),Z3495,(R u80 Z592 80)⟩,⟨(R Z1178 u71 71),(R Z2354 u45 45),Z3800,(R Z1178 u71 71)⟩,⟨(R u61 Z1454 61),(R u117 Z2736 117),Z3947,(R u61 Z1454 61)⟩,⟨(R u98 Z1837 98),Z3071,Z4082,(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u98 Z1948 98),(R u61 Z3187 61),Z4137⟩,⟨(R u15 (R u7 Z735 7) 15),Z2230,Z3616,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u90 Z1268 90),(R (R Z2461 u16 16) u64 64),Z3864,(R u90 Z1268 90)⟩,⟨(R u90 Z1539 90),(R u127 Z2841 127),(R Z4020 u23 23),(R u90 Z1539 90)⟩⟩,⟨⟨(R u65 Z434 65),Z2056,Z3323,Z4167⟩,⟨(R u18 (R u1 Z840 1) 18),Z2261,Z3683,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1355,(R (R Z2619 u55 55) u59 59),(R Z3905 u8 8),Z1355⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z2910 u128 128),Z4042,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u15 Z531 15),(R u34 Z2122 34),Z3449,(R u15 Z531 15)⟩,⟨Z1023,(R u109 Z2317 109),Z3762,Z1023⟩,⟨Z1412,Z2678,Z3929,Z1412⟩,⟨(R Z1794 u103 103),Z2966,Z4064,(R Z1794 u103 103)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2193 u47 47) u59 59),Z3505,(R u15 Z621 15)⟩,⟨Z1182,(R u109 Z2359 109),Z3826,Z1182⟩,⟨Z1481,(R (R u117 Z2748 117) u125 125),Z3957,Z1481⟩,⟨Z1852,(R (R Z3094 u59 59) u64 64),Z4095,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z1910 34),(R (R Z3122 u123 123) u128 128),Z4100⟩,⟨(R u109 Z663 109),(R Z2217 u123 123),Z3572,(R u109 Z663 109)⟩,⟨Z1218,Z2368,Z3832,Z1218⟩,⟨(R (R Z1499 u95 95) u125 125),Z2767,Z3983,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2011,Z3223,Z4147⟩,⟨(R u80 Z818 80),Z2240,Z3632,(R u80 Z818 80)⟩,⟨Z1280,(R Z2513 u53 53),Z3874,Z1280⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z2871,(R Z4028 u23 23),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z450 65),Z2068,Z3335,(R u65 Z450 65)⟩,⟨(R (R Z940 u3 3) u23 23),Z2268,Z3716,(R (R Z940 u3 3) u23 23)⟩,⟨Z1375,Z2636,(R Z3915 u8 8),Z1375⟩,⟨(R u98 Z1736 98),Z2922,Z4049,(R u98 Z1736 98)⟩⟩,⟨⟨Z548,(R u34 Z2135 34),Z3463,Z548⟩,⟨(R u117 Z1069 117),(R (R u109 Z2327 109) u125 125),Z3773,(R u117 Z1069 117)⟩,⟨Z1426,(R (R Z2696 u84 84) u114 114),Z3938,Z1426⟩,⟨(R u34 Z1810 34),(R u90 Z2995 90),Z4071,(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1922 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4116⟩,⟨Z677,(R Z2222 u123 123),Z3579,Z677⟩,⟨Z1247,(R u127 Z2414 127),Z3848,Z1247⟩,⟨Z1504,(R u117 Z2781 117),Z4005,Z1504⟩⟩,⟨⟨(R u80 Z396 80),(R u39 Z2017 39),(R (R Z3227 u125 125) u128 128),Z4156⟩,⟨(R u80 Z822 80),Z2252,Z3641,(R u80 Z822 80)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u34 (R u18 Z2557 18) 34),(R Z3896 u8 8),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z2883 u55 55) u64 64),(R Z4033 u23 23),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u15 Z513 15),Z2093,Z3359,(R u15 Z513 15)⟩,⟨Z963,(R u109 Z2304 109),Z3724,Z963⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2646 u123 123),Z3920,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u39 Z1751 39),Z2947,Z4054,(R u39 Z1751 39)⟩⟩,⟨⟨Z565,(R u98 Z2151 98),Z3488,Z565⟩,⟨(R u18 Z1089 18),Z2342,Z3789,(R u18 Z1089 18)⟩,⟨(R u90 Z1436 90),(R u117 Z2729 117),Z3944,(R u90 Z1436 90)⟩,⟨(R u98 Z1828 98),Z3003,Z4077,(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨Z174,(R u98 Z1937 98),(R u61 Z3184 61),Z4122⟩,⟨(R Z695 u16 16),Z2227,Z3613,(R Z695 u16 16)⟩,⟨(R u90 Z1262 90),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3860,(R u90 Z1262 90)⟩,⟨(R u90 Z1532 90),(R (R Z2805 u86 86) u114 114),(R Z4017 u23 23),(R u90 Z1532 90)⟩⟩,⟨⟨(R u1 Z414 1),Z2052,Z3317,Z4164⟩,⟨(R u18 (R u1 Z833 1) 18),Z2257,Z3670,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2604,(R Z3902 u8 8),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z2906 u128 128),Z4037,(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z522,(R u109 Z2109 109),Z3439,Z522⟩,⟨(R u18 Z974 18),(R u109 Z2311 109),Z3759,(R u18 Z974 18)⟩,⟨Z1402,Z2654,Z3925,Z1402⟩,⟨Z1781,(R (R Z2961 u123 123) u125 125),Z4061,Z1781⟩⟩,⟨⟨Z615,Z2170,Z3496,Z615⟩,⟨(R (R Z1179 u71 71) u95 95),(R u109 Z2356 109),Z3813,(R (R Z1179 u71 71) u95 95)⟩,⟨(R u61 Z1457 61),(R u117 Z2738 117),Z3950,(R u61 Z1457 61)⟩,⟨(R u98 Z1839 98),Z3091,Z4085,(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R u98 Z1950 98),Z3194,Z4138⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2231,Z3617,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u90 Z1271 90),(R u80 Z2465 80),Z3866,(R u90 Z1271 90)⟩,⟨(R u90 Z1545 90),(R u127 (R u117 Z2843 117) 127),(R Z4021 u23 23),(R u90 Z1545 90)⟩⟩,⟨⟨(R u65 Z443 65),Z2057,Z3325,(R u65 Z443 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2262,Z3684,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),(R Z3907 u8 8),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 Z1723 34),Z2912,Z4044,(R u34 Z1723 34)⟩⟩,⟨⟨Z541,(R u34 Z2125 34),Z3452,Z541⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R u109 Z2320 109),Z3763,(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨Z1413,Z2679,Z3931,Z1413⟩,⟨(R Z1795 u103 103),Z2977,Z4065,(R Z1795 u103 103)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z2195 u47 47) u59 59),Z3524,(R u15 Z630 15)⟩,⟨Z1197,(R u109 Z2361 109),Z3828,Z1197⟩,⟨Z1490,(R (R u117 Z2750 117) u125 125),Z3958,Z1490⟩,⟨(R (R (R Z1877 u5 5) u45 45) u53 53),(R (R Z3096 u59 59) u64 64),Z4096,(R (R (R Z1877 u5 5) u45 45) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u34 Z1911 34),(R u63 (R u61 Z3125 61) 63),Z4101⟩,⟨(R u109 Z664 109),Z2218,Z3575,(R u109 Z664 109)⟩,⟨Z1228,Z2369,Z3833,Z1228⟩,⟨Z1500,Z2768,Z3985,Z1500⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u39 Z2013 39),(R (R Z3224 u125 125) u128 128),Z4151⟩,⟨(R u80 Z819 80),Z2241,Z3635,(R u80 Z819 80)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u117 Z2525 117),Z3875,(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z2878,(R Z4030 u23 23),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),Z2080,Z3337,(R (R Z483 u2 2) u26 26)⟩,⟨Z960,Z2269,Z3719,Z960⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2641 u123 123),(R Z3916 u8 8),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),(R u61 Z2931 61),Z4050,(R u98 Z1739 98)⟩⟩,⟨⟨Z554,(R u34 Z2137 34),Z3464,Z554⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R u109 Z2328 109) u125 125),Z3774,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1430,(R (R Z2697 u84 84) u114 114),Z3939,Z1430⟩,⟨(R u34 Z1812 34),Z2997,Z4073,(R u34 Z1812 34)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z1924 34),Z3177,Z4118⟩,⟨Z681,Z2223,Z3589,Z681⟩,⟨Z1248,(R u127 (R u109 Z2420 109) 127),Z3849,Z1248⟩,⟨Z1516,(R u117 Z2782 117),Z4009,Z1516⟩⟩,⟨⟨(R Z402 u71 71),(R u39 Z2019 39),(R Z3228 u125 125),Z4157⟩,⟨(R u80 Z823 80),Z2253,Z3661,(R u80 Z823 80)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u34 (R u18 Z2560 18) 34),(R Z3898 u8 8),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2884 u55 55) u64 64),Z4034,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z516,(R u109 Z2096 109),Z3412,Z516⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2306 109),Z3745,(R (R Z966 u81 81) u84 84)⟩,⟨Z1394,Z2647,(R Z3922 u23 23),Z1394⟩,⟨(R u39 Z1752 39),Z2948,Z4056,(R u39 Z1752 39)⟩⟩,⟨⟨(R Z588 u16 16),(R u98 Z2154 98),Z3489,(R Z588 u16 16)⟩,⟨(R u18 Z1095 18),Z2344,Z3791,(R u18 Z1095 18)⟩,⟨Z1439,(R u117 Z2732 117),Z3945,Z1439⟩,⟨(R u98 Z1829 98),(R u90 Z3004 90),Z4078,(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨Z176,(R u98 Z1942 98),(R u61 Z3185 61),Z4123⟩,⟨(R u80 Z710 80),Z2228,Z3614,(R u80 Z710 80)⟩,⟨(R u90 Z1264 90),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3861,(R u90 Z1264 90)⟩,⟨(R u90 Z1533 90),(R u127 (R u117 Z2834 117) 127),(R Z4018 u23 23),(R u90 Z1533 90)⟩⟩,⟨⟨(R u1 Z421 1),Z2053,Z3318,Z4165⟩,⟨(R u18 (R u1 Z836 1) 18),Z2258,Z3672,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 Z1337 90),(R (R Z2615 u55 55) u59 59),(R Z3903 u8 8),(R u90 Z1337 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z2907 u128 128),Z4039,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u15 Z524 15),Z2114,Z3445,(R u15 Z524 15)⟩,⟨(R u18 Z981 18),(R u109 Z2313 109),Z3760,(R u18 Z981 18)⟩,⟨Z1404,Z2665,Z3926,Z1404⟩,⟨Z1782,(R (R Z2964 u123 123) u125 125),Z4062,Z1782⟩⟩,⟨⟨Z618,Z2179,Z3498,Z618⟩,⟨(R (R Z1180 u71 71) u95 95),(R u109 Z2357 109),Z3817,(R (R Z1180 u71 71) u95 95)⟩,⟨(R u61 Z1466 61),(R u117 Z2745 117),Z3952,(R u61 Z1466 61)⟩,⟨(R u98 Z1841 98),(R (R Z3092 u59 59) u64 64),Z4091,(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u39 (R u7 Z1965 7) 39),(R Z3203 u64 64),Z4139⟩,⟨(R u80 Z814 80),Z2233,Z3618,(R u80 Z814 80)⟩,⟨Z1273,(R u80 Z2476 80),Z3868,Z1273⟩,⟨Z1606,(R u127 (R u117 Z2847 117) 127),(R Z4023 u23 23),Z1606⟩⟩,⟨⟨(R u65 Z446 65),(R Z2060 u103 103),Z3327,(R u65 Z446 65)⟩,⟨Z917,Z2265,Z3686,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),Z2623,(R Z3909 u8 8),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u61 Z2917 61),Z4046,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z542,(R u34 Z2128 34),Z3454,Z542⟩,⟨Z1063,(R (R u109 Z2323 109) u125 125),Z3764,Z1063⟩,⟨(R u90 Z1421 90),Z2681,Z3934,(R u90 Z1421 90)⟩,⟨(R Z1798 u103 103),(R Z2990 u26 26),Z4066,(R Z1798 u103 103)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z2196 u47 47) u59 59),Z3553,(R (R Z643 u5 5) u45 45)⟩,⟨Z1200,(R u109 Z2363 109),Z3829,Z1200⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R u117 Z2751 117) u125 125),Z3959,(R (R Z1495 u95 95) u125 125)⟩,⟨(R u117 (R u109 Z1886 109) 117),(R (R Z3118 u123 123) u128 128),Z4097,(R u117 (R u109 Z1886 109) 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
