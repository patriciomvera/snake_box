import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677491246) (lf 155655) (lf 155655)) (lf 15906218125) (lf 50033618214931) (lf 1693419987324829752)) (node (node (lf 1187857) (lf 136354072559706) (lf 1187857) (lf 1187857)) (lf 170427993702438) (lf 51133398278219) (lf 3359031)) (node (lf 120407060603019) (lf 1135011022027194524) (lf 827491) (lf 3359079)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 139104127639725) (lf 126453501706256))) (node (node (node (lf 1368199) (lf 12214640694) (lf 1368199) (lf 1368199)) (lf 3288702993) (lf 6241820755) (lf 139104127525053)) (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 94300641405253634983526424) (lf 6241869909) (lf 3440961)) (node (lf 8117288054694580748428) (lf 1745097) (lf 15638257891) (lf 3375473)) (node (lf 1384489) (lf 6241755211) (lf 202317388120112) (lf 15369175064))) (node (node (node (lf 9597722763) (lf 138550948364346) (lf 9597722763) (lf 9597722763)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3514795)) (node (lf 1761433) (lf 103916399583387) (lf 139103053717661) (lf 3293515)) (node (lf 2214797329) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3252619)) (node (lf 58827026571307) (lf 1695823) (lf 134156727894226) (lf 126454307012636))) (node (node (node (lf 43433863536647) (lf 133054732320846) (lf 43433863536647) (lf 43433863536647)) (lf 4094107701) (lf 5973385241) (lf 3260709)) (node (lf 14563942553) (lf 68723570860077) (lf 5973352481) (lf 3391835)) (node (lf 1859747) (lf 14564270279) (lf 130307900334251) (lf 3441023)) (node (lf 8633859947400709554314) (lf 5436465225) (lf 136905641320661) (lf 14631067738)))) (node (node (node (node (lf 1335431) (lf 11677769774) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 6493974569610265067656) (lf 15704342629) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101167352135846) (lf 12765570287955625000986) (lf 3506487)) (node (lf 12550627467) (lf 3825606689) (lf 1876195) (lf 3309929)) (node (lf 88858040197222780681601030) (lf 113813212455051) (lf 1925351) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 401425) (lf 5973385237) (lf 139104060407996)) (node (node (lf 12013756563) (lf 138554706460786) (lf 12013756563) (lf 12013756563)) (lf 136901614280857) (lf 68725718605853) (lf 3547567)) (node (lf 1319067) (lf 1876181) (lf 15504007335) (lf 3482023)) (node (lf 7046832169) (lf 5436448781) (lf 64329148555347) (lf 136349643374616))) (node (node (node (lf 11476885643) (lf 1876035) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 14564384979) (lf 3162383)) (node (lf 1499283) (lf 103366643826842) (lf 1135028616763703452) (lf 3457359)) (node (lf 10805813393) (lf 127008023109831) (lf 1117020815994978472) (lf 3449251)) (node (lf 58827026554891) (lf 12322848423588720623686) (lf 2007157) (lf 138548935098396))) (node (node (node (lf 113809185431691) (lf 14362124374) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3309863)) (node (lf 32437539397651) (lf 4094009373) (lf 1585318751787155488) (lf 3244381)) (node (lf 1482915) (lf 15638143177) (lf 15772246187) (lf 83572547584016)) (node (lf 7315234859) (lf 5436465169) (lf 139104933028021) (lf 15435874339)))) (node (node (node (node (lf 89070240874630) (lf 133052584837166) (lf 89070240874630) (lf 89070240874630)) (lf 11745452199) (lf 120410953375891) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 16643981413) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3825655833) (lf 121510733439131) (lf 3359035)) (node (lf 120409073868939) (lf 175925618933792) (lf 1892455) (lf 3441003)) (node (lf 100616656707719) (lf 120410416439435) (lf 1892527) (lf 95667712540696))) (node (node (node (lf 900812294652502150) (lf 117660227125306) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318457409680) (lf 16443416787) (lf 3187075)) (node (lf 86321931657363) (lf 33539064487979) (lf 6241755165) (lf 3260741)) (node (lf 10738679950) (lf 56630151028807) (lf 7047274569) (lf 3391859)) (node (lf 12416589993) (lf 15906480331) (lf 1666395641519816786) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (lf 133602945163411) (lf 1777753) (lf 3522833)) (node (lf 1761415) (lf 1548349) (lf 778327) (lf 3342675)) (node (lf 1335331) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3375485)) (node (lf 90068884532266470469812234) (lf 14027448523) (lf 68727329415253) (lf 12215148598))) (node (node (node (lf 11745239183) (lf 133055269191766) (lf 11745239183) (lf 11745239183)) (lf 16443187381) (lf 119311441666201) (lf 3359023)) (node (lf 10404368996933625331722) (lf 103916399665309) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 1482925) (lf 50033081294923) (lf 8389501035) (lf 95667175669776)) (node (lf 7315365933) (lf 663569) (lf 2039929) (lf 16241279011)))) (node (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 3288719401) (lf 1089988771796639890) (lf 1711436585663037500)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 8120639541) (lf 120960977617050) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 811075) (lf 1612345848116297798) (lf 3178861)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 7315726385) (lf 113259898847256))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 63225610018867) (lf 16443482325) (lf 3326211)) (node (lf 1253523) (lf 1414163272302936090) (lf 121510733455517) (lf 3211591)) (node (lf 2214830097) (lf 47834057990151) (lf 8121032777) (lf 3539315)) (node (lf 15637749897) (lf 15906611405) (lf 134706483716307) (lf 117658213859356))) (node (node (node (lf 918828891648401546) (lf 13825253454) (lf 918828891648401546) (lf 918828891648401546)) (lf 8929061900174174208146) (lf 5973401625) (lf 3490077)) (node (lf 10330428900450345582600) (lf 8389107771) (lf 6376054863) (lf 3490135)) (node (lf 811043) (lf 5973352521) (lf 15906726115) (lf 3539325)) (node (lf 102816082649227) (lf 936862535504150670) (lf 112434528969722038816768052) (lf 13825761358))) (node (node (node (lf 11745222791) (lf 15369715802) (lf 11745222791) (lf 11745222791)) (lf 31339772796967) (lf 1117012018962530504) (lf 3506479)) (node (lf 14698127515) (lf 139100906021021) (lf 1053968771944571042) (lf 3539297)) (node (lf 1368103) (lf 50033081278475) (lf 8389501005) (lf 117657408552976)) (node (lf 15906218155) (lf 50033618231379) (lf 66527500640313) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113261375242286) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433647) (lf 63227757748243) (lf 136905641238745)) (node (node (lf 26940249612303) (lf 138553095848026) (lf 26940249612303) (lf 26940249612303)) (lf 101717107957927) (lf 51133398212635) (lf 3408183)) (node (lf 120409073885339) (lf 4094107697) (lf 860261) (lf 3424615)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 130307900154029) (lf 128652524994576))) (node (node (node (lf 1630343) (lf 15369420854) (lf 1630343) (lf 1630343)) (lf 401453) (lf 7852433491) (lf 139104597410012)) (node (node (lf 1269907) (lf 136355146301546) (lf 1269907) (lf 1269907)) (lf 136901614297269) (lf 6241869901) (lf 3473729)) (node (lf 8117414157133615939732) (lf 1876169) (lf 128108608643271) (lf 3408241)) (node (lf 3288670247) (lf 7315497035) (lf 202317387923504) (lf 126454038577176))) (node (node (node (lf 11476770955) (lf 13825065027) (lf 11476770955) (lf 11476770955)) (lf 63225878437907) (lf 1540282755513507922) (lf 3547567)) (node (lf 12282175623) (lf 102816351084699) (lf 139103053652125) (lf 3342667)) (node (lf 270361) (lf 118211393167559) (lf 128108608430249) (lf 3375481)) (node (lf 58827831877675) (lf 44535523139655) (lf 134156727894194) (lf 128653330300956))) (node (node (node (lf 9961593089371192508422) (lf 136353267253326) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825639445) (lf 8120901705) (lf 3309861)) (node (lf 14564139161) (lf 68723570860061) (lf 1585318752055656528) (lf 3473755)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 130307900137643) (lf 3473791)) (node (lf 1417261) (lf 5436465225) (lf 136905641320629) (lf 1876003)))) (node (node (node (node (lf 1204363) (lf 15369355310) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 133605092925651) (lf 136905573990584)) (node (node (lf 7674566190327676371080) (lf 15705350250) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1515577) (lf 12765570287955624935450) (lf 3522871)) (node (lf 14698111115) (lf 175925887434800) (lf 1908965) (lf 3342697)) (node (lf 88859811120682653817520134) (lf 129207314784459) (lf 1925327) (lf 85772107743256))) (node (node (node (lf 110511187370119) (lf 136351656640566) (lf 110511187370119) (lf 110511187370119)) (lf 97318524526737) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 136901614182553) (lf 8389369941) (lf 3178821)) (node (lf 10805797007) (lf 125358554317000) (lf 1044962122311188646) (lf 3506545)) (node (lf 7046897705) (lf 7315628109) (lf 64329148555315) (lf 138548666662936))) (node (node (node (lf 13624369291) (lf 15435874371) (lf 13624369291) (lf 13624369291)) (lf 133603213615283) (lf 14564384967) (lf 3211535)) (node (lf 1761427) (lf 103366643761306) (lf 1135028616763637916) (lf 3490127)) (node (lf 10805780625) (lf 127008023044231) (lf 1925227) (lf 3506553)) (node (lf 58827831861259) (lf 12322848423588720623630) (lf 68727597867123) (lf 11677319203))) (node (node (node (lf 9731956871) (lf 15369683030) (lf 9731956871) (lf 9731956871)) (lf 12685058227) (lf 136903762043093) (lf 3162411)) (node (lf 50031738724379) (lf 8389107757) (lf 1585317652275527712) (lf 3318163)) (node (lf 1417385) (lf 15638012041) (lf 129207851638955) (lf 85771570872336)) (node (lf 4094042157) (lf 663629) (lf 9150688575524852891828) (lf 15436374118)))) (node (node (node (node (lf 1105927) (lf 136351119769646) (lf 1105927) (lf 1105927)) (lf 792729753094504590) (lf 133605092909203) (lf 68727329366109)) (node (node (lf 1204243) (lf 16644874360) (lf 1204243) (lf 1204243)) (lf 8120639543) (lf 121510733373595) (lf 3391803)) (node (lf 1286173) (lf 581699) (lf 57731273482311) (lf 3457387)) (node (lf 127005875314855) (lf 129206509461643) (lf 1695919) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 97318457376912) (lf 14295916693) (lf 3195139)) (node (lf 99516339658901) (lf 32439015923739) (lf 8389369885) (lf 3293509)) (node (lf 1318945) (lf 56630687899719) (lf 7047274537) (lf 3424627)) (node (lf 15637815465) (lf 13758980237) (lf 1666395641519816754) (lf 102265050841116))) (node (node (node (lf 86321394720907) (lf 16912449603) (lf 86321394720907) (lf 86321394720907)) (lf 133603213598867) (lf 5973401685) (lf 3522835)) (node (lf 1761463) (lf 4094124085) (lf 778319) (lf 3359063)) (node (lf 319523) (lf 1646665) (lf 1630362445917470762) (lf 3391869)) (node (lf 102816082665643) (lf 14027448463) (lf 68727329415221) (lf 12482723875))) (node (node (node (lf 13892722831) (lf 136353804124246) (lf 13892722831) (lf 13892722831)) (lf 16443220149) (lf 136903762043033) (lf 3408175)) (node (lf 10537361555) (lf 139100906021045) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 1876141) (lf 58829174317131) (lf 7315742797) (lf 100065222246416)) (node (lf 11879686315) (lf 114912858316945) (lf 66528306077785) (lf 16241680498)))) (node (node (node (node (lf 1122439) (lf 113261912113206) (lf 1122439) (lf 1122439)) (lf 3288719377) (lf 1089990970819895442) (lf 1711436585662906428)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 3825541145) (lf 120960977551514) (lf 3350935)) (node (lf 121508719730843) (lf 630857) (lf 1612345848116297766) (lf 3244397)) (node (lf 6715398561535624495238) (lf 1053962173263995018) (lf 7315529777) (lf 117657945423896))) (node (node (node (lf 2885902347) (lf 128655343566906) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 14832803989) (lf 3350935)) (node (lf 12282175635) (lf 1414162721943142426) (lf 139103053766861) (lf 3342663)) (node (lf 2214830097) (lf 56630151012359) (lf 8121032745) (lf 3277173)) (node (lf 8560118009301034123400) (lf 14832738445) (lf 134706483716275) (lf 119857237147676))) (node (node (node (lf 1171471) (lf 15369617486) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 48934106505241) (lf 3178789)) (node (lf 10330573028833030774804) (lf 33539064504349) (lf 6241853521) (lf 3539287)) (node (lf 1368227) (lf 7047094345) (lf 15906726091) (lf 3359103)) (node (lf 129205167022219) (lf 1712209) (lf 112434676543674628493180980) (lf 14362001443))) (node (node (node (lf 13892706439) (lf 126458467762266) (lf 13892706439) (lf 13892706439)) (lf 1396146674501828646) (lf 977398781112287384) (lf 3522863)) (node (lf 102814874558611) (lf 139100905971869) (lf 1089997568963535010) (lf 3162467)) (node (lf 30239724216359) (lf 58829174300683) (lf 8389500973) (lf 119856431841296)) (node (lf 12685025453) (lf 63227757764691) (lf 1693419988130267224) (lf 16912769148))))) (node (node (node (node (node (lf 1138823) (lf 117659421818926) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 82209907429036952849072140) (lf 15435874405) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416639155) (lf 50033349713947) (lf 3424567)) (node (lf 12550627475) (lf 4094107681) (lf 893029) (lf 3457383)) (node (lf 56628003266567) (lf 120410416455883) (lf 139104127393965) (lf 133050571571216))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 6241853525) (lf 139104597409980)) (node (node (lf 1466515) (lf 138554169589866) (lf 1466515) (lf 1466515)) (lf 136901614297257) (lf 8389369947) (lf 3506497)) (node (lf 8117414157133615939724) (lf 1745101) (lf 15638257831) (lf 3441009)) (node (lf 3825541159) (lf 6241787981) (lf 202317119488048) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 14362001475) (lf 11476787339) (lf 11476787339)) (lf 92484965266054652776169490) (lf 1540282755513507910) (lf 3383707)) (node (lf 14429659271) (lf 846779546229620890) (lf 1135028616763703500) (lf 3359055)) (node (lf 270353) (lf 113812943986823) (lf 136904835670185) (lf 3408249)) (node (lf 32438747488267) (lf 44535523139599) (lf 134156727763122) (lf 133051376877596))) (node (node (node (lf 9731956875) (lf 138552290541646) (lf 9731956875) (lf 9731956875)) (lf 7852204085) (lf 5973286937) (lf 3326245)) (node (lf 7969822190145161560200) (lf 4094074909) (lf 1585318752055656480) (lf 3490139)) (node (lf 1384611) (lf 14564335817) (lf 15772442827) (lf 3506559)) (node (lf 3288703019) (lf 663631) (lf 139104664576213) (lf 1335397)))) (node (node (node (node (lf 1335435) (lf 126455514972206) (lf 1335435) (lf 1335435)) (lf 1360113478899384334) (lf 133605361361107) (lf 1121530463204868280)) (node (node (lf 7674638247921714299016) (lf 16241279077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825655861) (lf 12765570287405265141786) (lf 3211577)) (node (lf 14698373275) (lf 175925887434784) (lf 1941733) (lf 3359083)) (node (lf 100617059377319) (lf 120410282221707) (lf 1925295) (lf 10200834072))) (node (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 14564368595) (lf 3129438)) (node (lf 14161436819) (lf 833265998702641304) (lf 6241820701) (lf 3195205)) (node (lf 1319055) (lf 1630279) (lf 1908841) (lf 3539313)) (node (lf 12416524455) (lf 14027432139) (lf 64329148424243) (lf 10940022812))) (node (node (node (lf 13624500363) (lf 15704342595) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 14430134471) (lf 3293455)) (node (lf 14429905043) (lf 846779546229620890) (lf 1135028616360984732) (lf 3539279)) (node (lf 88521223381137) (lf 963883583378350214) (lf 59930564976683) (lf 3187075)) (node (lf 90067113590792198824411146) (lf 12322848423588720590862) (lf 66528306159701) (lf 11678277678))) (node (node (node (lf 96216999387271) (lf 126458199326806) (lf 96216999387271) (lf 96216999387271)) (lf 16443154611) (lf 119311441764505) (lf 3244331)) (node (lf 50031738707987) (lf 8389107741) (lf 1859683) (lf 3375457)) (node (lf 1482921) (lf 8560262142083443769480) (lf 1062978719843958954) (lf 9663963152)) (node (lf 3288702989) (lf 663625) (lf 9298262528114529304756) (lf 15704342563)))) (node (node (node (node (lf 2617368583) (lf 138550143057966) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 133605361344659) (lf 68726792364093)) (node (node (lf 3422724115) (lf 16912449637) (lf 3422724115) (lf 3422724115)) (lf 66524279136281) (lf 120410684874907) (lf 3440955)) (node (lf 51131384569869) (lf 614467) (lf 57731273482279) (lf 3506539)) (node (lf 127004935774343) (lf 129207314768011) (lf 128658297176238) (lf 102264782405656))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 14832836821) (lf 3260675)) (node (lf 117108525703317) (lf 1414163272303001642) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 2214830105) (lf 56629748359175) (lf 66527500755017) (lf 3473779)) (node (lf 12416524425) (lf 14832771277) (lf 1666395641519685682) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 117661569302606) (lf 95118293082253) (lf 95118293082253)) (lf 6863008549520194945170) (lf 5973401673) (lf 3424537)) (node (lf 14429905031) (lf 4094124077) (lf 6376087639) (lf 3424599)) (node (lf 352291) (lf 5973286983) (lf 1630362445917274154) (lf 3416479)) (node (lf 102815948431499) (lf 13893198023) (lf 68727597867093) (lf 12483584058))) (node (node (node (lf 11745222795) (lf 138552827412566) (lf 11745222795) (lf 11745222795)) (lf 16443154581) (lf 136903762026649) (lf 3440943)) (node (lf 10537361547) (lf 103916399599773) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 1876149) (lf 58829979623499) (lf 7315742765) (lf 102264245534736)) (node (lf 12684992683) (lf 114912858284177) (lf 66528306077753) (lf 16643981347)))) (node (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 401455) (lf 1089990970954113170) (lf 1711436585126035516)) (node (node (lf 10109185075051814354963) (lf 136354877866086) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 8120639529) (lf 120410617757850) (lf 3375425)) (node (lf 121508719763613) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3342701)) (node (lf 8486285992611741450374) (lf 1679437) (lf 7047094321) (lf 119856968712216))) (node (node (node (lf 5033385995) (lf 133053390143546) (lf 5033385995) (lf 5033385995)) (lf 32439284424723) (lf 1761367) (lf 3449251)) (node (lf 1253511) (lf 103916399648939) (lf 121510733389981) (lf 3162443)) (node (lf 270365) (lf 56630687883271) (lf 108807751456828358694338600) (lf 3309941)) (node (lf 1400875) (lf 15906480269) (lf 134706483585203) (lf 10469810204))) (node (node (node (lf 43433863553039) (lf 126457662455886) (lf 43433863553039) (lf 43433863553039)) (lf 4094074931) (lf 66526426882073) (lf 3195173)) (node (lf 12416393365) (lf 68723570860085) (lf 6241853473) (lf 3211609)) (node (lf 1400995) (lf 7047159881) (lf 15906726059) (lf 3383707)) (node (lf 6862972516324592599178) (lf 5436465229) (lf 112434676557187076642734132) (lf 14362632278))) (node (node (node (lf 13892968591) (lf 128657491050586) (lf 13892968591) (lf 13892968591)) (lf 170428060852274) (lf 1117012018828214424) (lf 3162419)) (node (lf 120407060603027) (lf 139100905906333) (lf 1089999767986790562) (lf 3309923)) (node (lf 56628003282983) (lf 58829979607051) (lf 110016824868412175078228012) (lf 9664503824)) (node (lf 12684992653) (lf 63228026200147) (lf 1693419988130267192) (lf 100067235512366))))) (node (node (node (node (node (lf 1204359) (lf 119858445107246) (lf 1204359) (lf 1204359)) (lf 25841409253391) (lf 102157552558725185994768402) (lf 136905574121688)) (node (node (lf 114908697059469) (lf 15436914790) (lf 114908697059469) (lf 114908697059469)) (lf 12282388647) (lf 12765570287955625001034) (lf 3473719)) (node (lf 14698111123) (lf 4094042145) (lf 958565) (lf 3506535)) (node (lf 56628540137479) (lf 129206509478091) (lf 1067481769849749676) (lf 136349106503696))) (node (node (node (lf 9740205152083120300038) (lf 128655075131446) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 401449) (lf 7852466261) (lf 139104597278908)) (node (node (lf 1728659) (lf 136355683172466) (lf 1728659) (lf 1728659)) (lf 136901614297241) (lf 6241869853) (lf 3522881)) (node (lf 8117414155484147122316) (lf 1876173) (lf 15504007367) (lf 3457393)) (node (lf 3825606697) (lf 7315529805) (lf 1990771) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 14630469699) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 1540282755446358086) (lf 3293449)) (node (lf 14429905049) (lf 103366643826858) (lf 995415378645057692) (lf 3440975)) (node (lf 10805813401) (lf 127008023060679) (lf 1049465172316979368) (lf 3424633)) (node (lf 58827831894059) (lf 43435743043599) (lf 133605831098546) (lf 136349911810076))) (node (node (node (lf 96216999387275) (lf 119861129461846) (lf 96216999387275) (lf 96216999387275)) (lf 7852236853) (lf 8120901657) (lf 3162407)) (node (lf 1269787) (lf 8389107765) (lf 1585318752055590944) (lf 3539291)) (node (lf 1417379) (lf 15638077641) (lf 15772442795) (lf 3539327)) (node (lf 4094009387) (lf 5436465169) (lf 139104933028053) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 128654538260526) (lf 1335443) (lf 1335443)) (lf 1360112928808026126) (lf 133605361377491) (lf 136904768684216)) (node (node (lf 7674638256168252850316) (lf 16242221170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3825655849) (lf 121510733439179) (lf 3326265)) (node (lf 120409073868947) (lf 175925887369248) (lf 2007269) (lf 3391851)) (node (lf 96218610196615) (lf 129207314800843) (lf 1892559) (lf 10939990040))) (node (node (node (lf 900803498022609030) (lf 113262180548666) (lf 900803498022609030) (lf 900803498022609030)) (lf 97318457409704) (lf 14832804051) (lf 3162371)) (node (lf 15944596496403) (lf 1531963) (lf 8389369933) (lf 3227973)) (node (lf 1269903) (lf 47834058006599) (lf 8121032807) (lf 3359091)) (node (lf 15637749927) (lf 14832738507) (lf 63228563054643) (lf 95667980976156))) (node (node (node (lf 7453250302387237781643) (lf 16241279043) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213631667) (lf 118761685926086) (lf 3490065)) (node (lf 1499271) (lf 102816283967642) (lf 778331) (lf 3162451)) (node (lf 88521156264080) (lf 1035941177416278150) (lf 58830516477995) (lf 3219847)) (node (lf 90068884478223274941366282) (lf 12322848423038629232654) (lf 66528306159669) (lf 12214255651))) (node (node (node (lf 113809185431687) (lf 128657222615126) (lf 113809185431687) (lf 113809185431687)) (lf 12685090997) (lf 136903762043081) (lf 3309867)) (node (lf 50031738707979) (lf 95509714816837451367415836) (lf 63229100089443) (lf 3408225)) (node (lf 1876137) (lf 1663051) (lf 1941613) (lf 10939924496)) (node (lf 7315267629) (lf 5436416017) (lf 9298276040562678857908) (lf 15704809578)))) (node (node (node (node (lf 4764852231) (lf 102266795671606) (lf 4764852231) (lf 4764852231)) (lf 3288719405) (lf 981902380739747986) (lf 1711436585663037532)) (node (node (lf 3422773267) (lf 16913309820) (lf 3422773267) (lf 3422773267)) (lf 3825639449) (lf 120960977617098) (lf 3522875)) (node (lf 85837127663781805736280084) (lf 680003) (lf 56631493189671) (lf 3539307)) (node (lf 100617059360903) (lf 1053962173398221003) (lf 7315726417) (lf 10201096216))) (node (node (node (lf 2885804043) (lf 15369453626) (lf 2885804043) (lf 2885804043)) (lf 32439284441139) (lf 16443449557) (lf 3293443)) (node (lf 954862087250813074) (lf 1414163272303001626) (lf 139103053766869) (lf 3162439)) (node (lf 2214830105) (lf 56630687948871) (lf 66527500754985) (lf 3506547)) (node (lf 15637881001) (lf 15906513101) (lf 1666395090623021106) (lf 113260167282716))) (node (node (node (lf 112710479126669) (lf 119860592590926) (lf 112710479126669) (lf 112710479126669)) (lf 8929043885775664726162) (lf 8120901719) (lf 3277083)) (node (lf 963870386017157254) (lf 4094124061) (lf 6376087631) (lf 3473751)) (node (lf 417827) (lf 7047028807) (lf 1630361895557480490) (lf 3506557)) (node (lf 129205167038635) (lf 13893197967) (lf 68727597867061) (lf 13825064995))) (node (node (node (lf 13892706443) (lf 14630559834) (lf 13892706443) (lf 13892706443)) (lf 1499191) (lf 136903761928345) (lf 3457327)) (node (lf 12550643867) (lf 139100906021037) (lf 133606435250403) (lf 3514795)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 68726792478765) (lf 113259361976336)) (node (lf 11611234445) (lf 1728595) (lf 66528305946681) (lf 16644333688)))) (node (node (node (node (lf 1171591) (lf 119858981978166) (lf 1171591) (lf 1171591)) (lf 3288719377) (lf 5973385299) (lf 139104664395965)) (node (node (lf 1220755) (lf 138553901154406) (lf 1220755) (lf 1220755)) (lf 8120639513) (lf 1810525) (lf 3408193)) (node (lf 6936696433977169445004) (lf 1679561) (lf 1612345298024710182) (lf 3285391)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 202317388120144) (lf 10201374744))) (node (node (node (lf 5033517067) (lf 136351925076026) (lf 5033517067) (lf 5033517067)) (lf 63225878470707) (lf 48934106587207) (lf 3482023)) (node (lf 1499289) (lf 103916399648923) (lf 139103053766813) (lf 3244363)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3342709)) (node (lf 32438747504683) (lf 8707854109071898132620) (lf 133605898215603) (lf 15369207836))) (node (node (node (lf 43433863536651) (lf 128656685744206) (lf 43433863536651) (lf 43433863536651)) (lf 7852171315) (lf 8120901717) (lf 3227941)) (node (lf 12416458905) (lf 33539064438813) (lf 6241787937) (lf 3359067)) (node (lf 1466531) (lf 14027399367) (lf 130307900334283) (lf 3408255)) (node (lf 8633913991695816810658) (lf 5436465229) (lf 139104933028083) (lf 14630469667))) (node (node (node (lf 7600842263877932630150) (lf 133055537627226) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 170428060852262) (lf 1794139) (lf 3309875)) (node (lf 102814874558603) (lf 851282596235411612) (lf 1876069) (lf 3342691)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 139104127639757) (lf 15369109520)) (node (lf 15906349229) (lf 63228026216531) (lf 1693419988130136120) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f2456c40f089d 0x8743b848af8a0a 0x134c1e448b18452 0x146245ac3e51167) (w 0x146a45bc3130632 0xcaa45cc15302b2 0x8a43c3436586ca 0x22f63ae87009177)) (q (w 0x1e8a33ac7490ce9 0x1d7434e48bf88ce 0x230e05182c89183 0x2272353c6430d4d) (w 0x1d243a348bf917e 0x1c92463c6a1118b 0xc42464c7470e92 0x32c00848cb8452))) (q (q (w 0x11c419548cd81a2 0x23463ae8670919f 0x1d1e3a387490de1 0x14bc2fd48d389d2) (w 0x235e3b2862c91ab 0x1d6c31648d98c82 0x23763a188db8c8a 0x1d6a46fc75d0e85)) (q (w 0x238631686ed0eba 0x1d7434848e389d2 0x23961f887808d23 0x58c35986eb0cc5) (w 0x17fa474c31d11cf 0x18fc38248eb91ba 0x2352477c51f11db 0x230433848f191ba)))) (q (q (q (w 0x23ce20784968ce3 0x1d6c47ac75d0e41 0x14bc31685a511ef 0xfcc1fa832a91f3) (w 0x23ee083849887e7 0x23f61c8810b0935 0x15f435787410e35 0x1bdc327457d863a)) (q (w 0x23fe0c182088c9f 0xc42480c24f058d 0x190c3b34903843a 0x134431649058c5a) (w 0x24260518130920f 0x242e1f8814109d1 0x243626784d110cd 0x1692487c1c70415))) (q (q (w 0xc4427485f98bf2 0x244634e86ed0e42 0x244e0af82530021 0x91c32d874d0cf9) (w 0xa4c13d424782c6 0x245616c830a8cfb 0x186248bc2710bdd 0x1c0248cc5d705ba)) (q (w 0x246e2cf88f591ea 0x14bc30088c90b41 0x9a412a48c98ae2 0x7d40fc8624923b) (w 0x2486348869c923f 0x1712491c4730c1d 0x1d5437749258bbe 0x30440246ef8ea6))))) (q (q (q (q (w 0x30403e8854924f 0x1f409849298262 0x24b63ee80109257 0x19143a8492f80ea) (w 0x24ce37b86f49263 0x24de27389358d4a 0x1b2a49cc7290d91 0x24ee33c86cb8dee)) (q (w 0x1b7a31ec63d0d09 0x1d54349493d8eba 0x1f863f08010927f 0x424a0c937061d) (w 0x1f5400849438ff6 0x251607980f50fab 0x1a2a4a3c7610c59 0xe1424d4905920a))) (q (q (w 0x11b446749498976 0x201c03e8856919f 0x135c26c88669297 0x253e31f8676929b) (w 0x424a8c6a3041a 0x13443ee885500ee 0x1344402495389a6 0xcac3f3801092ab)) (q (w 0x41c08580108fcf 0x13643ee886712af 0x1d74340495989ae 0x9fc4aec69d12b7) (w 0x1906320868892bf 0x2586286850f0c45 0x1b4a4b1c7490da9 0x190c39649658eba)))) (q (q (q (w 0x1f4400849678b4a 0x25ae394876292d3 0x83433bc62d0cee 0x25be321867a92db) (w 0x20744b8c29310e5 0x25d625d832a92e7 0x25de40e84571055 0x1d4a4bcc9650dd9)) (q (w 0x1d3c32e497b8eaa 0x4c232ec1630d1a 0x25f6084868d80ee 0x5da4bfc1090021) (w 0xc724c0c86b0fba 0x143c31249838d56 0x1fec0bb49858a1a 0x18ec33247fb912e))) (q (q (w 0x98c473463b82c6 0x1d40984263863a 0x239e2ef860a8ccb 0x170a3eec7dd12fd) (w 0xb1a4bfc5090a1e 0xc3a4c3c2c90092 0x13444184989926a 0x42408287e09317)) (q (w 0x2a4008498d821a 0x264649f8682931f 0x139a4c9c5df0b85 0x1d74362499589a2) (w 0x1b824ccc6ed132f 0x13dc2e346e18eaa 0x26762ef86069337 0x125a33ac6750d09)))))) (q (q (q (q (q (w 0xffc43d46858722 0xb5c3e4499f9136 0x23043ad49a185b2 0xbb4460c62d061e) (w 0x20e416b87c09347 0x1f1416b883c934b 0x1ebc1768814934f 0x1f0c17688a49353)) (q (w 0x23d647a85a49357 0x1976448865d0541 0x424d6c7cd0021 0x143c2e047d98fb2) (w 0x56c0ce49af8a12 0x26c637b8764833b 0x26ce285850f0c11 0x204a4dac63f0e4d))) (q (q (w 0x17fa4dbc80508ae 0x1d7438649b98b96 0x86c4a883108e1b 0x1cce3a4873292a3) (w 0x126424e83af0731 0x26f632187389377 0x1cc0c189510ef5 0x134c26788571296)) (q (w 0x1ec008494b80b6 0x207c0c1887a937f 0x25460c189509383 0x270e39887550d05) (w 0x1cba4e2c3b50999 0x1d0c300472f9262 0x1d164bd87449263 0xada4e3c69d0619)))) (q (q (q (w 0x18ba4e4c30d1242 0xc32d89cb8e9a 0x7040e489cd82c6 0x273e2e685fe8383) (w 0x1cc24e8c4670bfd 0xa4c45147318eaa 0x82c338830e93a7 0x275e10d82d913ab)) (q (w 0x18be318862f0005 0x1874318c97b0e45 0x26464c882808e47 0x1ea24ecc42f0999) (w 0xae24edc2910526 0x204a490c30d1242 0x21824eec83f038e 0x134c40d49df89a6))) (q (q (w 0x278e269886293c3 0x12624f2c4d310c9 0x134c42b49e7821a 0x60c13f49e9899e) (w 0x27b611f82ba93d7 0x186a321c6430d2d 0xa443cd46978b96 0x274614a89d093df)) (q (w 0x13ea4f8c1830a3d 0x1a1a27dc1610a12 0x145413d49f38c7e 0x27de268885493eb) (w 0x18024fcc2930621 0x24c24fdc4eb0e8e 0x14bc30049318a5e 0x18fe31f86a293fb))))) (q (q (q (q (w 0x27224ffc5c90c45 0x18fc39349c985ae 0x172416886268c7f 0x272611f89c88e4f) (w 0x125c4bac4b712e9 0x27de26989f69403 0x280e08380a70939 0x9f22f5c4370bd5)) (q (w 0x27fa502c30d12ba 0xb2a4ffc5b10ade 0x43c24c4a078922 0x125c1a189749413) (w 0x1c4e39487129417 0xada4f9c9f30e09 0x1d543874a0d847e 0x283e26987d88e1f))) (q (q (w 0x18a2508c4310831 0x190c15a4a138ade 0x278403b89be942b 0x134c41747d18fa2) (w 0x285e0c1827a937f 0x217250cc4cf10f5 0xa4c4f14a1b89a6 0x1b3e3a686ce943b)) (q (w 0x27ee1f8852f13f5 0x1aac35ec74d0d79 0x26b250fc31d06fe 0x187203ec07b00fa) (w 0x25943904a218ae2 0x2896207849c9447 0x1c0a513c5710b45 0x10d41954a298e92)))) (q (q (q (w 0x1a2c4de85b69457 0x1b124dec28109de 0xebc24c46c591be 0x19d633a820891bf) (w 0x17b2516c58909f5 0x28be303860f04e2 0x8c2518c26b05fd 0x1542118c23302d6)) (q (w 0x14b4307423393fe 0xab2519c28b13ff 0x6dc2a34a3584d2 0x19ea51bc6070c16) (w 0x1e3c008467b92ce 0x19143a8861c8f1f 0x28e6018808a92cf 0xc7400189cb0d55))) (q (q (w 0x16442c684f88d57 0x8dc11e89cc9397 0x60c47a851a9477 0x9cc2f748f58a5e) (w 0x5940084a3d8c3e 0x181c2878a2e82cb 0x29060328130947f 0x2152521c4ed0b85)) (q (w 0x25364a6885709aa 0xb3a522c52d0c11 0xb443144a47849e 0x292e21b86229493) (w 0x293640184d91009 0x293e43380eb0f71 0x8fc44d81831021 0x1914340827d04fe))))))) (q (q (q (q (q (q (w 0xa02322c3110d3a 0x201a33ac1830cea 0x1e8a340c80509aa 0x9cc1804a518306) (w 0x142427c4a538c3e 0x2956269885e89f3 0x35a52bc4d31005 0xd841a64a59814e)) (q (w 0x26264c484e4869b 0x132626483250995 0x1caa265c3f109d1 0xe2c24d4a5b8dee) (w 0x10e42e04a5d8976 0x2986206849914bf 0x298e2a2846f0c0d 0x6de30381b70c15))) (q (q (w 0x257613e895d0621 0x232532c6271029 0x1272533c3b50776 0x93c2e348df91be) (w 0x29ae2e588ea94d3 0x1d7a536c8e109c9 0x18b42438a6f8dc2 0x29ce26784a514e3)) (q (w 0x29d61b883790d55 0x126424b804b0731 0x29e6176830c94ef 0x16da53dc10d0591) (w 0x1b7a159c5570566 0xb3a36fc48712ce 0x15ae086849d0ad6 0x13a24b3c5710aa1)))) (q (q (q (w 0x1aaa53ec44512f2 0x62253fc40107f2 0x2a0628f85190a66 0x2a0e1368273058d) (w 0x14bc23388d30c01 0x2a160a4890891a7 0x2a1e1fd823911d1 0x18b2544c4a50915)) (q (w 0x23643724a8b8ebe 0x2a3614f860091b3 0x168252dca5b0de9 0x58c2998a8f844e) (w 0xc7435986eb0cc6 0x1874213826705d6 0x2a4639087510c2e 0xc32549c24f0b85))) (q (q (w 0x187254ac2e704ca 0x186254bc4e7060e 0x2a661738a95952a 0x2a6e29883ed0b3d) (w 0x1cc0a480f70261 0x2a3e29d8a8e953b 0x52454fc0f90261 0x2416482827c9543)) (q (w 0x190436c4aa3846a 0x1dc2552c27d0c83 0x1d8c3164aa7828a 0x2aae1f2859e9553) (w 0x1eba556c13d0f5d 0x291a557c13701ea 0xf842744ab183b6 0x2ad623384e49567))))) (q (q (q (q (w 0x1d7437683e509d1 0x29b255bc62d0eb6 0x26c436c4ab9893e 0x2aee22289b18c5a) (w 0x12cc5364abd866e 0x205417c87ae957f 0x2994560c4a5094e 0x1d545454a65894a)) (q (w 0x185c562c7531587 0x2b262528a6c958f 0x1d7a532c49f14c9 0xc723a9c7530eaa) (w 0x25ac38246b58d6a 0x1c1629785190c5a 0x2ada3aac91b0a31 0x11b43c884d70286))) (q (q (w 0x168a236c44f08a2 0x15642e0475f952e 0x1b624b5c5e11237 0x135c55d46d98dee) (w 0x1d4c30e4a97866e 0x76c48947538c5a 0x20144db8a969597 0x200c1a7846d12d6)) (q (w 0x11b640688070b16 0x18b415d86430ecd 0x2b363e6895692d7 0x42236c46d093a) (w 0xd3c567c0a50726 0x2b3c4014ad1889e 0x157c2e387cd152e 0x17844db8807101a)))) (q (q (q (w 0x2b3e402855f0b82 0x2b3c1ca898f0931 0x171c21b843915a2 0x11b42af87cd0b82) (w 0x263e099813088db 0x113a345c6a90d15 0x162c4014acf8046 0x2a5e4068a9715a3)) (q (w 0x2012569c14314d9 0x201c23680d1152e 0x17844058a36952f 0x114423680d1136e) (w 0x1d5c30e4a97952e 0x246a3abc6f50dee 0x246e54b84970872 0x201419b89b71575))) (q (q (w 0x2b3c526880d0bc2 0xe3c2e08803086e 0x11b454b891b0abe 0x167c52d84e288db) (w 0x246e16387fe8abf 0x113a236c58908d9 0x1dc21a7cacf069e 0x20c0998215011e)) (q (w 0x1724563408380b6 0x1dc254bc8150b82 0x2a6c5484abb80e6 0x1d74376872109c6) (w 0x1f2c400862d0eb6 0x200c1f2880d1012 0x15bc2ac8a969523 0x15fc40a84a5099e)))))) (q (q (q (q (q (w 0x2a5e405846d0656 0x67256ac3e50b45 0x1d5256bc2890042 0x125c40347558a5a) (w 0xcac1dc83b1152e 0x157a236c80b08da 0x2a5e25289b707ca 0x12942b7858b1521)) (q (w 0x133c1ce857f102a 0x10b42188a369523 0x11b44058a910656 0x119c49387909523) (w 0x2a5c2af8ad9887a 0x133c2c5880307ca 0x15fc40a84a51026 0x2a44409852f0ade))) (q (q (w 0x288c2204a97901a 0x2b441f283370b3e 0x102c40289b71447 0x204c2978a970656) (w 0xfdc2b7880b1522 0x2a46267880d08da 0x13a42d180830799 0x1d2437687210d8e)) (q (w 0x110436986d50eba 0x1d52041c3e509a2 0xaac37e860f09ea 0x178c35981770dd6) (w 0x114c51b8791063a 0x20c228845508b2 0x162c40183e5066e 0x20243e687cb1002)))) (q (q (q (w 0x15bc2a585a71016 0xef4406846d07ee 0xcac1db839d0b06 0x103c402880b081a) (w 0x20e2368a91100e 0x204c4db852f1445 0x103c40284d10106 0xfdc2b78a91100e)) (q (w 0x1102041c80d08da 0x1d0c546446d9362 0x160e316875b0eba 0x1462363c8f70c59) (w 0x258c22147558a5e 0xc724d8c6f111ef 0x18c430b46af8d5e 0x16240414a238b3e))) (q (q (w 0x1a4e56186928107 0x9cc1644a8d8572 0x2a5e47084e29523 0x2a5a561c4cf094a) (w 0x20542ef8623093e 0x114426780831586 0x162c40183e5069e 0x2b6e2ef86229587)) (q (w 0x29b2466c7cd1199 0x18b256ec7af026e 0x1bd437b876514ae 0xd3c1f2845109c6) (w 0x127c2c5880314ae 0x2b0c403838b092e 0xd3a3b2c80b0656 0x29fc2234ac38b16))))) (q (q (q (q (w 0x1bf427a851f030e 0xde418e86b30dd6 0x138c45a845508a6 0x1bb436a87030d92) (w 0x1d8c3ae87490e52 0xcdc268875b0ec2 0x1b56401862d07ca 0x20243e588010b16)) (q (w 0x202c195839d0a96 0x201426887fd101a 0xa40454adf894a 0x16c3c8877112ae) (w 0xf3422c81330276 0x1bb436484e3132a 0x1d6c3b1875d0e52 0xf9431684d10f9a))) (q (q (w 0x1ebc2c58803066e 0x127c25e83bb076a 0x201c46f838b092e 0x202c19584d115be) (w 0x1d942d3880d100a 0x201c34086d48f9b 0x2b6c24f89750b16 0x20043fe87cd102a)) (q (w 0x152c2d388090f96 0x2014405832b073a 0x1a0640680830eca 0x13d454080150a3d) (w 0x1acc37586fd0cd2 0xf3422a8453063a 0x1bb438186c909c6 0x1d8c3ae87490e52)))) (q (q (q (w 0x1f2c400875b0ec2 0xf9419b84d11012 0x1d7436984448cd3 0x1b2626884e30dda) (w 0x151a369c3e5066e 0x19a431646d5835e 0x152c2d3858b1006 0x134413b880d073a)) (q (w 0x2012394c4a5100a 0x162c4018669120e 0x201c1c58497093e 0xe742a585a70e52) (w 0x1d94402880b0656 0x19a63408277101a 0x11442c586d31005 0x177c56d8a37093e))) (q (q (w 0x202c4068669102a 0x19a60418765100a 0xc72340c97909c5 0x1bac19886b38d66) (w 0x58c27686630a32 0x17542eb81a70b82 0x235430085a50b92 0x1bdc3a587070e56)) (q (w 0x157c271857b0dea 0x125a37ac3e50a5e 0x127c25288070716 0x295c1a784510dea) (w 0x1f2c400858b1006 0xcac1ce880d1012 0x1c1e33488131016 0x1724394c4ed0b81)))))))) (q (q (q (q (q (q (q (w 0x1d0c38188d50a32 0x1d6c3b0875d0e92 0x9b42f747038a5e 0x2b423a5c5c10b8e) (w 0x20044db84a50dea 0x204c1ce88090f96 0xcac40284d5101a 0x1d6e383880b0cd2)) (q (w 0x200c52689b70de9 0xe2c24b849f0b16 0x2004383875b100e 0xe7440688090f96) (w 0x19a4409880b0656 0x2034381862c8e0f 0x30423e4703899e 0x19a42c5834f0eb7))) (q (q (w 0x1d8e1c58a008ec3 0x162c40183370e05 0x201c409880d136e 0x202c40a8763100a) (w 0x202c19587070ec2 0x7bc2be46698cd2 0x11cc56987908afb 0x51455d470788a2)) (q (w 0x1d8e21e89268ec3 0x1b4a3b2c46b1585 0x2b6c40a86d3894a 0x200c51b8451086a) (w 0x2034041880b0b16 0x11d430547cd8bc2 0x1b9637b86e4920f 0x19a43b287cd1009)))) (q (q (q (w 0x28dc21a84968ecb 0x44424e47cd8aca 0x1d943e6880692af 0x19a42f085c11016) (w 0x162c36988028ecb 0x1d945618805136e 0x179440a8437101a 0x1c1440646d38cd2)) (q (w 0x1f36478880c8e0b 0xcdc45a86c511a9 0x200c1a78805136e 0x201c24b836f071e) (w 0x20343b288130da6 0x19a421c84370b92 0x1bd42bc855e8d8b 0xf942978807094a))) (q (q (w 0x1f2c4008565092e 0x204c2c588031012 0x11442e0880d0eca 0x19a421a8623102a) (w 0x1c0a041c0830d8a 0x201419b8813136e 0x157e406858b1006 0x127c4db83e509c5)) (q (w 0x1bb42af8807092e 0xcdc28c87010eba 0x200c1a788050a5e 0x204c406858b0aca) (w 0x1b142e084ed0eca 0x1a4c15b40838106 0x20c2c58a568abf 0x129431188148107))))) (q (q (q (q (w 0x23842734669893e 0x18b453784888d27 0x1b4e19b83c88d8b 0x113a37ac3371169) (w 0x162404143498692 0x1c0614883108107 0x96227cc16109f1 0x56c0cd425982be)) (q (w 0x17b628785ec8337 0x95a27ec16109f9 0x5740ee425782be 0x77e0ae81de83bb) (w 0x67a0f0c15d03c1 0x57c12a419f82b6 0x1c0e287891684ab 0x161a2f7c50f0bdd))) (q (q (w 0x142c2a345878a1a 0x152628585488a8f 0x1f23aec15f1239 0x143c2f5407d80ee) (w 0x1d960b089ca8bd7 0x73a48bc4391479 0x141c2ed41cf82aa 0xd0618983408bb7)) (q (w 0xe021c1c3150705 0xc541bf4381862a 0x7460aa81d086ff 0x177229ec5030a79) (w 0x141c2ec45dd8a0e 0x9160ab82448bb3 0x101a0c4c1530311 0x5540e64407862e)))) (q (q (q (w 0x62e0a9818a839b 0x13ca19fc313067d 0x56427844f382b2 0x13d60ac84f489e3) (w 0x91a48ec4cf1511 0x1fd432e424782ae 0x7060aa81c08cbb 0x29d24bcc4d114f9)) (q (w 0x133c56449cb862a 0x28f618b8a7e9403 0xa526c317150d 0x18e400146378c6e) (w 0x18ce31980028c73 0x272001c6350005 0x196c0b1409d8ca6 0x194e32f81628c6b))) (q (q (w 0x58a32dc66102c5 0x1ab418e41638cc6 0xc76358831c8cbf 0x1952316c7670c59) (w 0x1bdc32c46558e92 0x194635486508cb3 0x1bea04ec6a90139 0x1d3435b46618e9a)) (q (w 0x19263a686488cc7 0x19aa333c74d0ccd 0x1d3c319466b8e9a 0x197e3a7865e8c67) (w 0x1aba329c7410ca5 0x1c7c00146a98e82 0x196e38f865a8007 0x191a18ec71f0639)))))) (q (q (q (q (q (w 0x1bac32646478dd6 0x1ab637586c08c9b 0x1aca31bc6eb0c6d 0x1a6c34746af8dd6) (w 0x18e634d86388d1f 0x420adc15b0021 0x584008416982d2 0x5460a8801082c3)) (q (w 0x420aec15d0021 0x59c008415f82be 0x1a6e3f2801082cf 0x42358c7eb0021) (w 0x1eb400846b38fe6 0x1b063fb80108d6f 0x42375c7ef0021 0x240bb40118ede))) (q (q (w 0x3600681768013 0x13ca007c00f02ed 0xc6427841778632 0x13ce18c84f489e3) (w 0x13c20bbc50102ed 0x140427944f18a02 0x13d628484fc89e7 0x245a27ec5090ec9)) (q (w 0x55c52646f78a1e 0x1b4e1bb86d28df7 0x1d7238fc0f51359 0x240af4741850a) (w 0xb5c1864749801a 0x105c05685c28e9b 0x14d429b88e88e9f 0x14de00f80d68a6b)))) (q (q (q (w 0xc023b2c04903c1 0x7d40f0476783ea 0x1eb6167876f8592 0x1a723f2c00b0156) (w 0xcb41ec47eb91b6 0x1fce36385a28fdf 0x9f23fbc63f0b45 0x10bc52f49178d16)) (q (w 0x170c21885c6949b 0x29be11485a294bf 0x73253ac58f1005 0x1c4c5544a7d81da) (w 0x18ba53fc80f12ce 0x1abc4c1866f14fa 0xce419781e90756 0x155c243848d006e))) (q (q (w 0x1b941e583c90aa2 0x2aa446b89390e26 0xddc3e588011012 0x29f60ff85868cdf) (w 0x3dc1644a818c4e 0x2a26175863a950f 0x2aee06780c902c1 0x1ca2363c6c70b3d)) (q (w 0x1fac188472987ee 0x2b2605384169587 0x78256fc4ed0b8d 0x1140f04ae1930e) (w 0x1fde3fb830e95c7 0x1802572c1a90c75 0x26b2463c311118e 0x2b9e006800f0012))))) (q (q (q (q (w 0x8d4574c3f70b89 0xb1c2c2876495d7 0xfdc56f45858592 0x70c4744765846a) (w 0x290e11a8a4295bf 0x1d4e40785710ea5 0x12623f9c5710fe5 0x1dbc5234aed87ee)) (q (w 0xcb41e4476f849e 0x2b16562861a95df 0x1b7e2b883770dbd 0x186a578c7eb0619) (w 0xb444604af38b5a 0x2bde17c862695eb 0xfdc2408aef089d 0x188c2b7859e95df))) (q (q (w 0x2bee2e485b095f3 0x126a57ec6af0e11 0x28c4d64aff821a 0x12640258b01959e) (w 0x15e44744b03892e 0x15c42cf4b058af6 0x2c265408622960f 0x179c3114b0b8bce)) (q (w 0xfdc1b78496961b 0x258c36584470792 0x182a587c94711ae 0x186c1458b118b92) (w 0x17245114b1394f2 0x2c5e16c88c0962b 0x2c66188863f0b49 0x28f2538c37714e1)))) (q (q (q (w 0x22d41e58339006e 0x20241bb866f0aae 0x2a2c38783e50f96 0x203a337c8d70d96) (w 0x5dc3378b1b8b12 0x23c02d83ca8cdf 0x203c10a88b106ee 0xef42bf83b70b46)) (q (w 0x1c8427186690ade 0x235c46d86cb1266 0xfdc227408f87ca 0x121c58ec32d0cd3) (w 0x2b9e4058ae6963f 0x18a2590c13d1311 0x251a560c49f1582 0x2c8e1ff88f791ee))) (q (q (w 0xf0c2714b25900a 0x1b844998441090e 0x251c54588d712c6 0x22d400b83408787) (w 0x2a5a1a0c3e50796 0x18e435d4b2787ca 0xd042028035002e 0x121c24588b50796)) (q (w 0x130c19546bb87ca 0x3043c84b298982 0x2cb656c89b69657 0x10d45254b2f9026) (w 0xace159848c9497 0xc32598c1430f21 0x2cb45934b338286 0xffc2214b359026))))))) (q (q (q (q (q (q (w 0x1d8c59cc805166f 0x1d8e27481430f22 0xa642da825d0619 0x88c11381630b9e) (w 0x137457786af1222 0x1d8c22889b708c6 0xf9459a84a30942 0x24cc36c86cb11b6)) (q (w 0x1ccc31686a711ae 0x20043e58813128e 0x2c7c45a47639012 0x113c053841a95df) (w 0x2cae0a18b2a963f 0x2af44064b3b94da 0x2cfe19c8444967b 0xf3c2ab833702ed))) (q (q (w 0x180413285da9683 0x2d1659584e89687 0x2cbc1f288d71266 0x179420585c0968f) (w 0x2d0e5a185fa9693 0x2d2e22084811169 0x1abc37e866f1019 0xcbc19b88011012)) (q (w 0x235c4b186cb1696 0x201425084a3128e 0x2cbc3b18b35168e 0xe941d083c88cdf) (w 0x2cbe19784448ec7 0x2cd625a86e90d52 0x12625a3c3b10731 0x2d361fb8b4b81f2)))) (q (q (q (w 0x1ac5a7c0a71359 0x4c424c849b008e 0x167c30985fa96a3 0x2d562c4880c96a7) (w 0x7325abc30914d5 0xdec0f281631232 0x2d5c0bb8a7f0aa6 0x2d5440785710b46)) (q (w 0x25ec38787cb1012 0x1bf455489b51516 0x1aa4357866d0a5e 0x12ac5a9853b0a72) (w 0x23144008809095e 0x13a455489b5128e 0x7361f288d71266 0x24661d583090b45))) (q (q (w 0x2004404813d166a 0x4f459a4b5387ca 0x2b9a59ac8011012 0x16a42214b5785f6) (w 0x2cd41d583a10aa2 0x251c4b18b5311d6 0x2aa44da8a8b0e1e 0xf9446b893309d2)) (q (w 0x1aa437484b4966b 0x202409e8919096b 0x4f425a46e99002 0x170248cc8011012) (w 0x2d662218b5387ee 0xeac1d0855109da 0x1ba447585c91232 0x203c59a8811165e))))) (q (q (q (q (w 0x251c4b1880d0b12 0x2aa44da8a8b0e1e 0xf9446b893309d2 0x204c40289b7039a) (w 0xcdc22241cd8cde 0x258c4db8805039a 0x108422141cd928e 0x26dc4a38963039a)) (q (w 0x26c20341cd900a 0xe0a337c5b30b62 0xe0e1e683c90072 0x1ebc24f840f1695) (w 0x34456646e98966 0x7341f28b449233 0x204c56c88d71266 0xeac2be41cd839a))) (q (q (w 0x14bc59ac59f0b4a 0x2d2e168830c968b 0x2d6e1d583a10aa1 0x1c2a581c40f1605) (w 0x7345934b5d8c76 0x289408084cc839b 0x2d7e1a3844e8203 0x1bbe30d86ef09c9)) (q (w 0x4025b0c93509c9 0x20c1ca831f0642 0x2cb40e64101881e 0x7c4d641cd9026) (w 0x16c1b783ca96c7 0x2d9e05c89ac96cb 0x2da616782f703c1 0x2dae2e2861f0591)))) (q (q (q (w 0x2c824d8c9b109c9 0x9ac12b4b2185ae 0xb3c5b7c2cb16db 0x2dce07f82ca96e3) (w 0x2ac20c4b7583b6 0xa7448a4b778936 0xfdc2204b79844e 0x1f9605687e496f7)) (q (w 0xc2a5bec22302c5 0x1754582829d044e 0x2dfe30e861b0bae 0x2e061ef85790b3d) (w 0x126a5c1c3f70b69 0x93c1444b858732 0x2e2617b8ae6970f 0x2e2e47587270619))) (q (q (w 0x1cfa5c6ca49061d 0x24cc4ca4b8f8c76 0x2c3e19b8b0e932b 0x12cc2208b4d0f5d) (w 0xcdc4a38a6d12c6 0x168c0d4853c9723 0xfdc2d886130b3e 0x1c24587849909e2)) (q (w 0x260c35780f90cc2 0x115425984af0f5e 0x24cc27484e708a6 0x2aa446b8733136a) (w 0x200440483e5128e 0x20542a581cd0be2 0x2f45a74b0f9022 0x3e424c849b072a)))))) (q (q (q (q (q (w 0x4f40a187af0f22 0x235a587cb0f169f 0xcaa4cac3e5132a 0x2d9a25cc4bd0972) (w 0x3e4098801f00ca 0x4f40a287af0ee2 0x2c9c22c87910266 0x2656587849f132a)) (q (w 0x19b6329866d039d 0xe54587c0d11359 0x2d9e24c849b0822 0x139c25987af01f2) (w 0x20541f288d71266 0xf943494b939656 0x20145c9849f172b 0x5043b84b97932a))) (q (q (w 0x4c4466879100ca 0x249e0998805124e 0x249c2488acf1599 0x127c5cb8b2708a2) (w 0x26564ca88051726 0x1af61c186bd1305 0x1bd422a83370742 0x2d9a5c9c42507ca)) (q (w 0x13a45c988051232 0x24e449983e509ce 0x16244068aa911ae 0x152c40388011012) (w 0x139a48cc807169e 0x235c49983e5027a 0x127c25f87af169f 0x201c4ca891916cf)))) (q (q (q (w 0x265657e853c9233 0x6a41ae84ab095e 0x167c2d184e709d2 0x2aa446b89b51266) (w 0x202428883e50ae2 0x203c0e685f11002 0x184c2a84afd902a 0x126c337836f0c27)) (q (w 0x260c5c880f90d9e 0x12cc25584db0f5e 0x13bc40388011012 0x2a2c38789470e66) (w 0x2d425c8c3dd07c2 0x2c4a5a8c0f90292 0x2a2c4bd88151352 0x2d443d7862d0d4e))) (q (q (w 0x1dc45c88a6d08a2 0x73440a880707ce 0xdbc30985b09627 0x3e424c849b07ee) (w 0x139a309c4b30f5e 0x1c3c49986131626 0x251c54588d70e66 0x201c57e880d09de)) (q (w 0x139a309c815101e 0x1d5e25982e30eae 0x2bf640284590f21 0x1944d680cb0172) (w 0x2042589c131003e 0x2d8a309c9190c26 0x126c09880a7008e 0x4cc55680f90932))))) (q (q (q (q (w 0x2e4602d83cc96c7 0x184a5c9c05b0261 0x8ca309c80716c6 0x126424d83f706de) (w 0x8fc06787fc8467 0x22c42b985a296c7 0x20240898b51096a 0x182a5cbc8071002)) (q (w 0x1164508879101be 0x260c3318341087a 0x29c5cb87af0962 0xf2c1aa805b0262) (w 0x126424d836f116a 0x114428888011012 0x23a21a0c807084a 0x167c2d181a906ba))) (q (q (w 0xb7c16d86290ade 0x1ff411f82b705a2 0x1ffc3d784b1019e 0x39c0868acd01f2) (w 0x139c27484250682 0x24fc49c89b51266 0x20245458aa911ae 0x184440887cb1002)) (q (w 0x16ca16dc1cd100e 0x1ffc5b182b70e4e 0x8cc073810d159a 0x2a2c399893f0e1e) (w 0xb6c40684ef128e 0x201c407881107ca 0x126c5b2813085b7 0xb7c07c8aac85bf)))) (q (q (q (w 0x4cc554893907ca 0x2464403861305b6 0x24cc2b8875e85b7 0x2aa446b897b136a) (w 0x127c1f2880f1516 0xf9427342df902a 0x4c419b8b908683 0xc42309c133124e)) (q (w 0x2d9c16f47278516 0xb6e403891905b6 0x1dc216fc0cb1359 0x11ac195475f9626) (w 0x1240ee446b88de 0x12ac22984e283bb 0x249e11f87fe9233 0x2b3623b84750655))) (q (q (w 0x1ad429982230c75 0x2a6c54c859f0b46 0x2a663e588011012 0xd9621a83b506c9) (w 0x2b9a5b1cb77092d 0xaac5734b6584de 0x14b4303860f0bd2 0x116422a8791166a)) (q (w 0x202427384e9084a 0xc325b3c6111002 0x6a44ca4b7785b2 0x167c2d1835d1723) (w 0x3f607e8498972f 0x2be25ccc2d9061d 0x1822301c52d0c06 0x1ad257cc5e90546))))))))) (q (q (q (q (q (q (q (q (w 0xbcc3134b9b8842 0xb042b64b9d8bd2 0xe2c52e857f0c52 0xb2c05482568583) (w 0x14b42cf40a9858e 0x28b651682c0973f 0x2e861908367145d 0x18725d1c36f16c5)) (q (w 0x1ccc2d84ba58b36 0xcdc2234ba7928e 0x1b642c4880d1753 0x204416d83ff11ae) (w 0x2c0455787909757 0x39c24483f70182 0x20341f284e70c26 0x1bb436586e50b12))) (q (q (w 0xb6c25288db11ae 0x184e5d58805102a 0x18a2557c2730bd9 0x2d5a5d5c58105fa) (w 0x2b9a5abc627036e 0x14b43078af9054a 0x2eb62b785810b3e 0x15045d7c2a50c1d)) (q (w 0x2ea61ff8ba89763 0x58c12e89f50b65 0x1e440a18223061a 0x14b4307828b0556) (w 0x168c2cf87fd0d5e 0x20242b78bad1536 0x27d60d087cb1002 0x120c33581cf0571)))) (q (q (q (w 0x22bc45a871906f2 0x14b459a859f0662 0xc3c14582230c1e 0x128c4008809061a) (w 0xb4459583e50942 0x27d456086290ffe 0x17242f48ae707ca 0x2eac5d4880516ae)) (q (w 0x128c25084a70f5e 0x734308854b093e 0x236c390869d0c26 0x18f446b86d90d96) (w 0x2a2c49f89470e66 0x1624406881105b6 0x235c36c8ba8839f 0x139a309c81105b6))) (q (q (w 0xf9437687199656 0x73c309880513eb 0x73e2c4880d11b6 0x184e2a3816d0bd9) (w 0x2d2a59ac36f0ad9 0x16a45114b4b8266 0xddc53f83e50ae2 0x204416d84a514e2)) (q (w 0x185a2d4c52d101e 0x1d4430385c90ae2 0x129440781cd11b6 0x73c40a85a905b6) (w 0xbec17e8ae68b53 0x129c3d786291447 0xd5435d4b57893e 0x2d5c5388b2707fe))))) (q (q (q (q (w 0xf9445a859f0ade 0x1f2c40085110a82 0x14b42d48377039a 0x1b9436588db0e42) (w 0xb6c0e7880f11ae 0x101431c46bb9022 0x1ad43ff82b30396 0x202425184a11582)) (q (w 0x15bc2ab87cb1002 0x19a453842b38aa2 0xcec19888050566 0x13bc28c832d066e) (w 0x1ccc38786bb101a 0x251c54586e51452 0x203c1bb881111ae 0x14b42d482db039e))) (q (q (w 0x167c1ab8b90880b 0x15bc1f288b50b46 0x14442f888011012 0x2d5c0d6852a8d77) (w 0x183c35d88b5065a 0x1e4235dc4a10946 0x1ff41538b579666 0xa2c2d982b1047e)) (q (w 0x1ffc303860f0b92 0x15442ab856f1582 0x1c3c35d880d09de 0x1a7439086cb0e66) (w 0x236c46b89471516 0x203c1bb84f51022 0x7342d482db039e 0x2bbc4024405880a)))) (q (q (q (w 0x29c436586e507fe 0x203c1bb881111ae 0x73e20282db039e 0x1e44202c1431401) (w 0x2eac3d745a988e6 0x2ce235dc49f094e 0x235c36c81cf08a2 0x13a216dc81105b6)) (q (w 0x1e441f28ac18286 0x236c37682db08e6 0x73e0e681cf08a2 0x103c0418363089d) (w 0xb6e20a85c68107 0x1eba59cc97515b5 0x127c25386271446 0x265c49e8aee9753))) (q (q (w 0x2eb62b7862495df 0x125a556ca231559 0x2b6a1d8c3b90762 0xec42354bb38976) (w 0x24cc2744bb5881e 0x180c3d7872b027a 0x11442a08a2307ca 0x17042b88b148c07)) (q (w 0xd8c1a783e50a46 0x205440783c10a5a 0xcaa395c44f093e 0x11645604b15876a) (w 0xb22153c2a70f22 0x11442024ac1849e 0x732202c4730f22 0x2cf22d4c4510b52)))))) (q (q (q (q (q (w 0x2d0259ec4510b12 0x1abc01d80350dfa 0x24741f083dd147a 0x1b9438784e3167e) (w 0x2a2c37686cb0db2 0x203c1bb88db11ae 0x20141e183f9167a 0x200440484a50b52)) (q (w 0x11440e785a70f96 0x1e443748ad28787 0x201c22881cd08e6 0x2c1a1e1c1cf0786) (w 0x2dec2e045a987ca 0x2c1e40684f9066e 0xf0c59ecb3d1009 0x178c12585c49683))) (q (q (w 0x12bc5978b9096f7 0x2af459389190b46 0x1bb41f285710b52 0x235c36c88db0e42) (w 0x20145a0880f157b 0x200440488150786 0xf0e22881cd0be2 0x2b6c24f84c315b9)) (q (w 0x11ac239857f0f22 0xf0c0e684511016 0x2c9a56ecb3d039e 0x177c22885411752) (w 0x2cbe0e783c3039a 0x23a59ec451164d 0x2cf424f86271696 0x114459786090516)))) (q (q (q (w 0x73c1e181cd0bbe 0x11ac2ca88db0d3a 0x2b740e683c11016 0xaac1688b56811f) (w 0x2cf424f8ba90c4e 0x177c59786090516 0x1a740e783c3039a 0x23c4028b0711b6)) (q (w 0x177c22888d70db2 0x2b740e783c3039a 0x11ac5da8bb2811f 0x9f45758442960f) (w 0xc3434e895b12ca 0xa943c887fd0286 0xa2c1378ae70556 0xb440ff86030c12))) (q (q (w 0x2cf424f8adb0c4e 0x2c1c40285df08a2 0x73c1e1808f100e 0x11b2301c80b039a) (w 0x13e419b85c107ee 0x2c1c4028603101a 0x177c56e808f100e 0x73c40584510786)) (q (w 0x16a458d408f839a 0xf0e29688db0e42 0x201425288db13e9 0x2b9c1548b3088db) (w 0x11b623688148c07 0xf942d2830709cd 0x1aba4fac5c90c36 0x121c22a845306e2))))) (q (q (q (q (w 0x170437e83f70882 0x13b42d3854b09e6 0xd400a86aa95bb 0xfe420083e107ba) (w 0x29c4369891d079e 0x1b9436584a506ee 0x2b7248ec33711ae 0x147448e880f13ea)) (q (w 0x1b9451483370a32 0x1bb439087510db2 0x236c46b8947101a 0x2004404852d0786) (w 0xf0e25281cf0f96 0x247604786070399 0x146417385331609 0x115435786fd09e6))) (q (q (w 0xf9459385791232 0x169c3e588011012 0x186c4a38a290dda 0x162440683370a96) (w 0x24742e48617039e 0x129446d87510786 0x27d62b8880e8dfb 0x24742e486170dfa)) (q (w 0xf0c25288db0ea2 0x1caa1e1c81508da 0x20e2078b030106 0x2b3c581810105bd) (w 0x23c1e18807081e 0x172430b89f5039e 0x23c0e680830c0e 0x73c1e18807102a)))) (q (q (q (w 0x2c4a041c8db0ea2 0x22c409e87af01f2 0xcdc5aa41018266 0x1aa435f838305bf) (w 0x2c9c5c0891908aa 0x2004404854b07ca 0x1c8437683c3102a 0x201446b86cb11b6)) (q (w 0x203a236c52d0106 0x2054296846d0b52 0x1d7a236c8db0e42 0x26a40a287ff0206) (w 0x404145830b122a 0x40609988150c1a 0x172430b85790d79 0x139c48c84550202))) (q (q (w 0x200440483e5164e 0x201c40a808f039a 0x1d44376869d0786 0x152c46b86cb11b6) (w 0x20c402846d05be 0x185c2e481008107 0xf94593857109ce 0x201c40a808f039a)) (q (w 0x1d44376869d0786 0x20c407846d11b6 0x1afc22a86a88107 0x152c16f8383088a) (w 0x2a62080c8011012 0x15c455e8b9709ba 0x20241f28101101e 0x1c8434e85f11002))))))) (q (q (q (q (q (q (w 0x1b6436588db0ea2 0x205425784ab11ae 0x20c24f8b03100a 0x73c1e18807039a) (w 0xf943644083811e 0x1ebc08181308203 0x2eb216fc133027a 0x1c84273859f155a)) (q (w 0xbe426343c38dda 0x11b62ef8adb0c4a 0x6dc1f288db0785 0x23c2ef86070a5a) (w 0x1aa60e68083039e 0x2d92364c26f1711 0x127c56d862703fe 0x177c0db860b0d52))) (q (q (w 0x7340e7808f0106 0x23e3a785c08107 0x4c20e6c08315a1 0x1ebc0e7c0730292) (w 0x1eba354c0e701d6 0x6cc2a346fd81ee 0x15c418385a08e57 0x236c390880f0ea6)) (q (w 0x11442028b248e9f 0xfe01f8a1e880b 0x1d7e30b85530ba2 0x15c41f683eb14fe) (w 0x138c2c7880d09de 0x2a2c37687510e1e 0x2004404840511b6 0x204422880831006)))) (q (q (q (w 0x101640a81cd101e 0x24763c8845115a5 0x114440887071649 0x2af61c28b629533) (w 0x11dc23a89750656 0x2a644038707123a 0x101404188031016 0x174c0d188e8880b)) (q (w 0x167c1cf81e70ba2 0x154c30b85a11536 0x13bc2b88a7f0a36 0x163c407880d0ea6) (w 0x1d44514870f0b16 0x236c4a38a8b0e42 0x200c3e588011012 0x205429688110106))) (q (q (w 0x185c2c589f48ba3 0x20c40188db0ea2 0x174430385c9102a 0xc842f38a368ba3) (w 0x24760c387fc8e0f 0x139c4fac59d0621 0x2cec23481431533 0xa2c1fe865f0dba)) (q (w 0xe742e4860f0b62 0xcac51b852d0a62 0x2c7c19683430a32 0x203c40684ef0e0e) (w 0x28a4399858b0b1e 0x236c4a3869d0dda 0x200c40088091016 0x204423f85f10106))))) (q (q (q (q (w 0x174620285d1087a 0x1be03780691359 0x18bc296833d0a31 0x16dc2e480970c0e) (w 0x1772568c4ef0b62 0x97e2d885b704be 0x20341ba8ad11305 0xf42c5858f101e)) (q (w 0x28a439984870912 0x251c22a84530dca 0x20044048b2311ae 0xffc04188030f96) (w 0x1d8409843759022 0x1bf43ff4ad18266 0xa9c3fe823f027a 0x16dc56885c90c16))) (q (q (w 0xdd440246fd8b62 0x29d21bac4050ba2 0x116422145d18106 0x2b46585832a94eb) (w 0x201255ec3251579 0x15c43af47198e32 0x20c400880914fe 0x2a2c38788db0ea2)) (q (w 0xe44466475f901e 0x113c208806f07b2 0x20c4018519065a 0x23364a38a29100a) (w 0x16c41fb8a0b089d 0x181c2a885c906de 0x2054466852d0b2e 0xfb41f887710ebe)))) (q (q (q (w 0x1c3c38c83db07d6 0x251c54586ed0e66 0x162c40784ef11b6 0x20c401880b100a) (w 0xcaa38cc811100e 0xc3a466c975161a 0x18942cd82d1155a 0x282e2b7869d0786)) (q (w 0x1d7c303839f173d 0x15c430b8a9b0b92 0x1d4439084ef14fe 0x1d7e407880d11b6) (w 0x1dc41f8813b09cd 0xf6425f87af00e6 0x10f4041880316c6 0x2b7619688db0dda))) (q (q (w 0x1bea505c8db1415 0x8d414487fd02fe 0x172430285b10b66 0x15cc2ba85451416) (w 0xdbc1c285510656 0x146c199817915ba 0x2024405852d0a32 0x28a427780831006)) (q (w 0x2a2c38789470e66 0x1a7454c46059022 0x4f414588db0dda 0x2b7425f85190f5e) (w 0x251c514843d16c6 0x72c556891a9417 0xcf421f862f14da 0x72e0de87cb1002)))))) (q (q (q (q (q (w 0x165c37d82a70ff9 0x260c0e585190a66 0x15cc2ba8353036a 0x15442ab832b06da) (w 0x282c1b7838507aa 0x16cc1fd8403046a 0x181c30785c90b62 0x1d7c40a87070c0a)) (q (w 0x13bc40088091016 0x1ccc51488db0dda 0x203c545870f128e 0x201c40687190b16) (w 0x72e40880831006 0x1ff43b082df124d 0x183c2e482a70b66 0x10fc28c852d0c0e))) (q (q (w 0xf6c27384e30dfa 0x1bb451487330396 0x203c27788db128e 0x174440687190b16) (w 0x20c4018375100e 0x18320e5c4051022 0xb7e2e482a78516 0x13921baca5b0b45)) (q (w 0x1ae419f44058e8e 0x173428d865f0032 0x1f3429783ed07d6 0x20c40088090e0a) (w 0x138c4a38a29101a 0x203446d86ed09de 0x204c56c843d1026 0x7942a946059022)))) (q (q (q (w 0x6940b185750b42 0x173c300851b0d5e 0x14bc1f683eb0b9a 0x1f2c40088090f9a) (w 0x236c3a1872109de 0x2a2c38789471452 0x26dc27186fb901a 0x204c46d86ed0c0a)) (q (w 0x1ae2302c811101e 0x174430246b98cbe 0x131a0e5c1cb039a 0x89c31d46058642) (w 0x1cf42ec46fd8446 0x144c3a747198d5e 0xcb41ec836f14fe 0xfdc056844100de))) (q (q (w 0x185c2e485c10b86 0x236c46b87510db2 0x20142c7880d09f2 0xf6c1f887711656) (w 0x15c447084e509c6 0x200c40a81cd101e 0x22a3a3c1cb0106 0x104c312806f0402)) (q (w 0x17043018aad06d6 0x182c30381b7146e 0x163c3b8847309f2 0x50c1ed83f10f22) (w 0x238427284e30266 0x177c04188031016 0x72c4098747039a 0x1d3e1d78a2a8c07))))) (q (q (q (q (w 0xe142478a8115b5 0xfdc47b475f8bbe 0x20142e884f90b82 0x1d1c2ef81cd0c06) (w 0x2d62301c1cb1026 0x1f3446b85c90db2 0x2cec402858b09f2 0x20c40186030ba2)) (q (w 0x109c38c46038396 0x1d1e30e861704ce 0x1cec29981eb0cb5 0xfac2ec859f0b46) (w 0x185c3a3842704ce 0x1d4c39087511536 0x734407857111b6 0x202440a85d1101a))) (q (q (w 0x72c2d387cb1002 0x121c40341eb8c06 0x1bc1ec836f0ebe 0xf0c37283f10ee2) (w 0x20c40188db11ae 0x170c05683f70bbe 0x13e41b183670b82 0x14b40e685d1146e)) (q (w 0x7ac2ef8607036e 0x11440e5880b1026 0x17c4596406f8c06 0xcfa037c06f0c06) (w 0x11e20e5c51b0032 0x29b20f5c31f064a 0x9ac12a43c388a2 0x180e12982ce88f3)))) (q (q (q (w 0x181a3a9c8dd0c01 0x1abc39e475f8a7e 0x238652d84e891bb 0x2a6c01f48f78b3e) (w 0x29fc38789b50aa6 0x20242778a8b1552 0x203c2b880831002 0xfc2c7880c807f)) (q (w 0x12ac0418803039a 0x204403784a5095e 0x201c374803f902a 0x1ba60378815094a) (w 0x1dc207ec41501f9 0x12cc3d784cb16a2 0x201c46d86ed093e 0x246e40a806f094a))) (q (q (w 0x168c1b683f51161 0x236c2b88721173e 0x26b419583450056 0xe441c2840d101e) (w 0x202c24d8499071e 0x3e40418803102a 0x114426d84590f22 0x1ba440280fd1236)) (q (w 0x12cc40387af007e 0x1bc24f8815094a 0xfe216841a8057 0x165c28d80190a31) (w 0x97c24085510566 0x203430884ef0df6 0x1cc438788d70dca 0x1cf44a38a291516)))))))) (q (q (q (q (q (q (q (w 0x200440483ed0d5e 0x3f603784a30942 0x13a407e81cd101d 0x174401588db0dda) (w 0x2d1207ec8071022 0x24721a2c4db08c6 0x16c424082b301a6 0x14b41ae86070b92)) (q (w 0x1c1428c851f1026 0x13bc228802b00de 0x1cc438788d70dca 0x20344a38a291516) (w 0x14bc334825e8567 0x1cf419f80190a36 0xd544c186af0cc6 0x200440482b3065a))) (q (q (w 0x1284251802b0c22 0x1144041880500de 0x28a4545873109de 0x203c2c7880d128e) (w 0x20c40180fd039a 0x22c2159c8071022 0x1b94187848d0d52 0x200c46d88d70d3a)) (q (w 0xb4418746698106 0x1ba636c87368d53 0x183a48dc5c90b69 0x2d9a48ec5410556) (w 0x1aec46d86ed0e42 0x1aee037802b0a96 0x13bc545873104bd 0x174440686bb101e)))) (q (q (q (w 0x26dc22a86af0e7a 0x3f422884db08ae 0x1284159843d07fe 0x200440488070946) (w 0x2044015861100de 0xace083807c81fb 0x15442b7859b1719 0x127c1fb849706de)) (q (w 0x237412f46bb89de 0x1aec2d8842b124f 0x13a45ad86fb07da 0x1a74376870f0e62) (w 0x203c27788db1516 0x1bc40088090b16 0x200c07e802b0c22 0x20442e8880d0106))) (q (q (w 0x1bee3428b008d77 0x204a0e5c1cb0a31 0xcb41a18705146e 0x12542d883d90b92) (w 0x200c40586fb07ee 0x1c9c30747058106 0x10fc28c852d0b32 0x1cf41b7825f0aa2)) (q (w 0x115438386af16c6 0x202c40289b708ae 0x114430888011012 0x1c9e406881109de) (w 0x189c31183b714f9 0x1c141fb85b10b92 0x8cc15987270df6 0x1c3c3988a2916b6))))) (q (q (q (q (w 0x236c54589470d3a 0x10942c5880f09de 0x174440686bb08a2 0x20c401881101fa) (w 0x3f6015806f093e 0x17242ef87cd1025 0x1c8445e81ca8467 0x118c22b834509e6)) (q (w 0xa6431d41cb8a5e 0x17240d085fd0567 0x15d431486231446 0x2314390859f0ade) (w 0x14bc0e5894711b6 0x184424f80830f96 0x1ebc01580fd0b4e 0x203435a84db094e))) (q (q (w 0x118c4c186630cc2 0x128c25088091002 0x120c15b41cb80de 0x8d45458669127e) (w 0x170c16887ff07ee 0x127c3138a650b82 0x13e4037802b01fa 0x8cc0e58812868b)) (q (w 0xd1407e802b0bbe 0x20c401858b0b1e 0x27d430041cb900e 0x24cc462869d09d2) (w 0xd1646b894711b6 0x1a1424c80a3161d 0x3f4037849f081e 0x120e04188030396)))) (q (q (q (w 0x132c331ca5b0b49 0x7fc17f466987e2 0x189c51182a90d92 0x2b6c0db860b0f22) (w 0x11444db84590bbe 0x157c3ff46bb900a 0x161c4a480e7057e 0x170c16881ff046a)) (q (w 0x20c40186230c4e 0x1aec0e684f90466 0x3f40e584830ba2 0xae037849f0056) (w 0x2a140e780bd0e3d 0x1ebc0a187610f22 0x200c015806f094e 0x201c0158aa70106))) (q (q (w 0x1ebc037849f16a2 0xac553802b027a 0x1be48982c88057 0x22b2041c8db1261) (w 0x14bc2c140fd8686 0x1ce411f89168397 0x95c16485b10ffe 0x113c065812907ee)) (q (w 0x7363fe881106be 0x8ce30484370bd9 0xd0e1f883750995 0xd7e2eb85d51609) (w 0x56a1bac0eb0911 0x742241c021014e 0x25a20e8c6350cd6 0x160e542813101ea)))))) (q (q (q (q (q (w 0x160c05c806512d1 0x50c3b987b10f26 0x17460998145027a 0x12622b5c56b0b8d) (w 0xbe43d8466b9572 0x1aee25284a7105a 0xb2a364c1490ee5 0x10a413146fb83b2)) (q (w 0x45c0d381ed0752 0x2f42c141178232 0x46403585d08233 0x50c3b987b10f26) (w 0x4660998145027a 0x82a0f6c0f312d1 0x236c4884263837a 0x10a616b88c08753))) (q (q (w 0x1e4a2c1c29f1055 0x24dc5cc45d18182 0x119c2e84705894a 0x1c7e41589770ba3) (w 0x7b2393c7eb1229 0x76c16741ed81ea 0x1d8631f8a268e73 0x18d23e6c46714d9)) (q (w 0x2c8248bc2170432 0xa5c1864931894e 0x9ac167493785a6 0x344b449b78596) (w 0x18ea4fac823001e 0x244fa4a0b853a 0x10dc21685c093eb 0x28ae21684169447)))) (q (q (q (w 0x125a532c26b0c4d 0x2b2253ec49b0156 0x4144b44a7f885a 0x23745a14a818212) (w 0x27d641189f491bb 0x231a542c2530591 0x170a463c21d0a5e 0x185a54cc24b0bc6)) (q (w 0x1ca44b345f38be6 0x48c0fe80588e53 0x25d424c41fd8242 0x28bc3098a36954f) (w 0x1afe32986be8c27 0xa2c2d889c304fd 0x270e303860f0b92 0x57a241c483089d))) (q (q (w 0x147a517c0a5003e 0x25bc10549f393e6 0x19ee33d820c955b 0x281255cc29112a1) (w 0x9ac1804a058522 0x281256cc1fb1593 0x8d45024add85ae 0x2b9e16582cf05a2)) (q (w 0x2572580c287059d 0x257c188495d8522 0x2c2e052815e9607 0x127424d842f1629) (w 0x17041368254961b 0x15dc30c4b0f8b8e 0xa444af830c9627 0x42c507495f85ae))))) (q (q (q (q (w 0x27a4065813101a2 0x32c5074b1593ee 0x2c5403a80791637 0x8541094b2193ee) (w 0x2c96148827c9647 0x2cae2db87310d06 0x171a596c40f0b8d 0x2cbe20785c104da)) (q (w 0x103c59782550b8d 0x134c0688854965f 0x11ac3054b3189a2 0x28741fb85c911be) (w 0x9f42db85b30516 0x2cee4f4863d0e66 0x219425f8add0f6d 0x127424c836f12ce))) (q (q (w 0x1c4406087990266 0x32c3ec810b1676 0x295427789e91662 0x2c842c88a1b0b1a) (w 0x134c42d84d110aa 0x2b741fb8b2a95bb 0x295427780c10f32 0x21542c88a1b0b1a)) (q (w 0x2dc256ec4d309a2 0x8fc56e4b2b83b2 0x1f640858b2b105e 0x134426988550196) (w 0x277c598827713d2 0x244c2b5839895bb 0x17021ccc10d11be 0x13f40fd811d14a6)))) (q (q (q (w 0x11c0ec82130596 0x43451284990732 0x13f45974399881e 0xe6413b8b1b0016) (w 0x27a45908b3115ba 0xe6626884d310aa 0x27a40858107141d 0x8a43b08b988ad7)) (q (w 0x2154065815a8ec3 0x2cc41cc84d109a6 0x278c50e89b895bb 0x2c6e4f184671373) (w 0x4cc0a4895f0f6d 0x256c34e88ca9677 0x2c84099829104fe 0x3043cc839902f2))) (q (q (w 0x134c3bb84d110aa 0x27ee23389fa967b 0x1e644178b3b1679 0x5e426888550182) (w 0xe662698b210732 0x1e641cc81d915cd 0x2cc42b58add0182 0x4cc26884d310aa)) (q (w 0x34c4f043999642 0x134426988550732 0x15ae1488b028733 0x27ce27789f30501) (w 0x1f821ccc5930731 0x27a256ec0d10196 0x3043ce4b038b1e 0x2c82598c1431643))))))) (q (q (q (q (q (w 0x1eea590c90d0522 0x1e7407a883312be 0x4c40608add131a 0x2c840688b311296) (w 0xe64403890d0306 0x24324a5cb031432 0x71c104495f81a6 0x257c4a5881e9607)) (q (w 0x26444f6494b899e 0x2ae43e8495f847e 0x51406080d30f1e 0x1f400889530d62) (w 0x1ec039807700b6 0x252c2c783d71406 0x8fc167882e92a7 0x28944ae89df046a))) (q (q (w 0x11c02281431162 0x1f643e8879900ca 0xe6400f80d30182 0x134c4a988550196) (w 0x1f46097894b09a2 0x1e6c4a9c0cb0f1d 0xb5c25f87b89323 0x71c4eb89d510ea)) (q (w 0x127424c838f10de 0xb5c49049d78436 0x39c086898b038e 0x252c2c5813110de) (w 0xe6440289f70fa2 0x27ba490c13709a2 0x2a7c3dc49ed89a2 0x2f43cd89ed1242)))) (q (q (q (w 0x248626887d11296 0x20724f6c10b0261 0x27b449680cf1242 0x24863e884d11296) (w 0x2cbc0e3895f0d65 0x39c08681830faa 0x163c09886eb0d62 0x26b44b481610b16)) (q (w 0x257e06880d313da 0x2c52501c3470655 0x252c1cc892112be 0x41c09849218fa2) (w 0x1f464a587d11242 0x2732490c21d0411 0x131a4a5c18502fa 0x257e31386250772))) (q (q (w 0x1f424e6c29f118d 0x26cc4494ab98252 0x27ee14a89fa962b 0x1e74590c1830ad5) (w 0x4cc1cc8807043a 0x2cee06084cf0fa2 0xcfe18986b9067d 0x53a35cc4510c0d)) (q (w 0x15ec2d14b3d8226 0x1a8c31b89b502c6 0x8e4120818702fe 0xa442b588cb1022) (w 0xe441148a2512ba 0x20043e589ad0066 0x15aa3e5c1331012 0xfc43e58183043e))))) (q (q (q (w 0x32c3e881330732 0x8742b547cb81a2 0x4cc465c1831013 0xb3c0ed880e9683) (w 0x1a7c3ff897b1442 0x204453c8235047e 0x26a45128291140a 0x26b40a483910f5e)) (q (w 0xe643e58b410ee2 0x34406587d10266 0x1e942b7856c8f5f 0x824510861d037a) (w 0x1a7434f88d112f6 0x19d23e5c21d061e 0xb2c16481bd046a 0x1f2c16882d90f2a))) (q (q (w 0x289427d8183043a 0x1ebc4c887910722 0x10f43e881330732 0x1ebe06880c10a22) (w 0xe443c78b411359 0xe643d7849f0936 0x34406080cb0fa2 0x1eaa3d7cb3b1572)) (w 0x4cc1cc88151196 0x1ebe3d780c10fa2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(21,11677712430),(31,1089990971155439762),(55,8965964399367460831366),(62,113809252540462),(65,544992186069614648),(71,9003105606939157643476),(78,15975249690491451768851),(84,8929070911221921120426),(126,8966104026902922125513),(128,414379550068826182),(139,212523165492200682788326650029407069528578917757329434),(140,12214255649),(168,80273610948643),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,194621209362531),(196,10846928735012546469894),(197,10847144912192706764806),(205,819750800968704134),(206,1035923583082487942),(207,1035927981128999046),(219,136905573990569),(224,2170465435547780508135207559380998),(229,544992186069614617),(230,181105631541566780667959945294745299270739659122475054),(231,113809990828177),(232,2150183023526277184971203076702218),(238,837765199746654363),(239,1053944579064430763),(240,1053937981860438154),(245,136354006221005),(246,819741454247182390),(254,544755278406032920444406988938),(280,11879694480),(281,76171514204269013099806900),(290,11289668611578937106450),(291,282280554095039643588122443794),(298,837769598330101906),(299,1089971177462849682),(300,1089973376486105234),(303,921139219441970303187357958226),(305,1360181098931675150),(339,1121530463204868153),(345,123617129618052972596756514),(352,76473229078274415552733371),(365,1094498968963268755),(367,1121523865060548665),(398,14794739153262386675778),(415,247614002861602096447494873094),(416,1585318752055582752),(417,3984920106667969085457),(418,544987237864374304),(420,1040450275608510671),(422,977398780709625990),(423,8486475169637500305608),(431,2535600817311067929355453626384418),(434,125359158403281),(442,104575551798932480008347677),(447,12175256455500821782538),(448,12175328513094859710474),(449,6775141880085588885621298107613254),(460,1433695),(468,544987237327437856),(472,130306826453197),(481,119303320600608),(505,1026937277300465809),(514,1697908742739918880),(515,12470404365078758055954),(532,423370803787333661),(565,1121521666105204940),(566,626472924476854018960980017339),(572,851282596369686674),(577,972895730300936330),(602,2515266406971510306941989988876316),(604,1026942225773822109),(612,138553297944732),(613,1585318751786762257),(632,194620672491619),(633,194621209395299),(634,16242262243),(636,15705358563),(637,16242229475),(638,1859759),(666,20106703344301110340738612848971055138),(667,963870386017157263),(670,13282196222757367775272),(675,128108541313192),(676,136355079848104),(687,423371354281492506),(693,247724370334842905),(702,2515288693821595292415957181939761),(705,1116992766971658265),(706,626469297367214153663883133102),(707,130307833036972),(724,1657393389530579023),(744,968373983563685942),(748,13724918087124272185396),(749,13724936101522781667380),(750,13724936103172250435636),(757,1117027414004408500),(758,1135041812513849524),(759,1135043461982617780),(761,114852565094403134571905113),(764,13577348622738778431536),(769,1094477525197996179),(770,995415378108162204),(777,623997044361362754163825082568),(790,3539038),(791,14351864145614343323654),(792,3121521),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,3449143),(799,3023169),(800,2810167),(801,3547451),(802,599232498668484575047677509664),(803,3318025),(804,3186959),(806,3318031),(807,3514641),(808,3547409),(809,14647165183078376472610),(810,3449113),(812,3514653),(813,14794739135668052885538),(814,614054529363309102598229131288),(815,14499591248083033849922),(816,3187043),(817,194070782279728),(818,96218006110347),(819,3186983),(820,3837346154078292672529),(821,8080619744875235704864),(822,2150183021712667094620374800023562),(823,916177787583101432530488442964),(824,2629935),(826,3800277004654685315114),(827,2482270),(829,3837283081693209870350),(830,1396182408629731366),(832,1544786355409322064),(834,990912328639307915),(837,3547447),(838,113810192154763),(839,3350841),(840,3383611),(841,51683221176352),(843,14020088512500852293692),(845,80273610948709),(851,3547457),(852,175934544412704),(853,2028448957264014187361744988487686),(854,3318091),(855,14942313105852063088706),(856,1035908187906162790),(857,1089951383434608754),(858,15052993570294320398402),(859,702641815480746012),(860,136905574121561),(861,6973711533054328791094),(862,3724368744495445259213762556098501381221564482),(863,12212194965348715659298),(864,1116972981198831736),(866,423388948615282714),(867,59380607991888),(868,819743653404000272),(869,3514703),(871,3187027),(873,826976288808761382545797021775),(874,1049465172316979367),(876,3514711),(879,309517352055422027111600873532),(880,3416411),(882,3514715),(884,3039575),(885,1053922586415644778),(887,37783211930971210739318816),(890,1504258906229694538),(891,136355885326525),(893,846779546028163211),(894,1842027226665984034),(896,1441182120549810201),(897,1135043461982617785),(898,37782400260714569620914208),(899,9335174024063388156117),(902,3383659),(903,3416427),(905,3481963),(908,2434178864865468816033824912195636),(911,136351656386614),(913,1661896989224960060),(915,563001634427699248),(916,109416789780675346681192522),(917,128108541313201),(919,3121523),(920,3416435),(921,3449203),(924,1058448728715903115),(928,102266997989522),(930,3121529),(931,517249969341432039186687935647780430217282),(932,8412526043962317013138),(933,76171477315282266889027794),(934,1441184320109936669),(935,1026942225639629000),(937,544992735825428536),(938,1612355193965133894),(939,37782916783059432370339869),(941,1117012019029639368),(942,837771247731761298),(943,1121530463137759433),(944,4612167947571941343249),(945,12322848430735546228806),(946,133597307232307),(947,1135011022027186332),(951,73450877460088965743984778),(967,684627416971264024),(982,8633918497494601515146),(983,9298127400875865137207),(998,544987238132613145),(1000,1310815),(1002,837749804301860922),(1004,927821796849270862),(1006,7896048721899956518998),(1008,981864992377716826),(1010,1053958323832209555),(1011,7822338331537795268742),(1013,2629726),(1015,936862535503691847),(1017,563008783602286640),(1019,486432744248049696),(1021,1135006073687965820),(1028,247723820579029017),(1110,1094495120471548102),(1111,13429788191944845393964),(1112,11678122033),(1113,1504246261309063238),(1114,183623744045126),(1115,196819561537603),(1116,196819561537571),(1117,136349106503729),(1118,3383655),(1119,1117019161626460249),(1120,51681073430560),(1121,103366643826835),(1122,3449209),(1123,4464575984981600755744),(1124,37783396456964790304571440),(1125,463901001343303705),(1126,76473745632148873740386504),(1127,1026940026482163865),(1128,3383599),(1129,36573806496004065898790937),(1130,1693419988130259032),(1131,3506270),(1132,2842718),(1133,3383390),(1134,511805285337479959051515661745160391819330),(1135,120410617782426),(1136,1661879945452453920),(1137,51682952740896),(1138,126453501706321),(1139,1139547611231617208),(1140,2028448957264014187371642338213922),(1141,544999332895195192),(1142,3481959),(1143,1914086473058533414),(1144,544999333499224152),(1145,1094495670428688586),(1146,36573806514018464341295151),(1147,3984965145965462421536),(1148,544992186069549104),(1149,120960977617043),(1150,120960977592459),(1151,11142297321521979711530),(1152,1094478076094898346),(1153,175925618925600),(1154,51680805052466),(1155,1121530461929537689),(1156,10738622606),(1157,1585318751786704913),(1158,14631485535),(1159,11142315338119512449038),(1160,15200662103973997969440),(1161,1094477525801844870),(1162,1441220604195176496),(1163,14315123789751940145186),(1164,12987070829527831322704),(1165,1666466560019677234),(1166,1121523315305160857),(1167,139104596893867),(1168,166029410254886),(1169,1121523864993988761),(1170,1139547611231568050),(1171,503638508511097500995821946896978467684418),(1172,6457081086411386044494),(1173,113811198836890),(1174,963850593868234838),(1175,7895994673756424421462),(1176,3468397761805957857309),(1177,3514721),(1178,2892097),(1179,1441184319908610073),(1180,3481935),(1181,2744623),(1182,3383643),(1183,3416379),(1184,3468402261007605825568),(1185,1134987379708313724),(1186,837755852756664378),(1187,3440734),(1188,1139531116141191322),(1189,17115838850114959986196219847254360074),(1190,119861130412127),(1191,3481903),(1192,31131906138136776894717966),(1193,968357492030488600),(1194,117659421892654),(1195,986403780672577675),(1196,963855541401804879),(1197,3383607),(1198,247725470517559321),(1199,9335151499467107565724),(1200,16980418780),(1201,3449175),(1202,3383639),(1203,1630371791766306890),(1204,819735405792378934),(1205,423370803921633306),(1206,423364756406321166),(1207,3547439),(1208,1117010361103884343),(1209,1117010367546572857),(1210,1139536064883155144),(1211,1117010367546597430),(1212,396364601333694496),(1213,3416445),(1214,113812004143243),(1215,16309330098),(1216,963869287847886934),(1217,14315123807345938333762),(1218,16980418748),(1219,103366643826827),(1220,3468402265405652336672),(1221,117660227199034),(1222,102814740168794),(1223,10335928353),(1224,684623018655924248),(1225,1139547611231699122),(1226,2434149150677748508063339809095720),(1227,3383631),(1228,2892111),(1229,1094503917571162290),(1230,1139547611231748312),(1231,8929260079443331440723),(1232,138548934582331),(1233,563001633689305117),(1234,1035930179346415677),(1235,1089973374874959933),(1237,1135035759427665981),(1238,783706608773414958),(1239,16309330130),(1240,3468402265407464554528),(1241,16711983288),(1242,3481969),(1243,102816485294234),(1244,931005870544043645283024437303),(1245,8634062630277010899082),(1246,34760565381068207904145446),(1247,113262180687930),(1248,8486484158686758821927),(1249,616564265231168433073143865382),(1250,1135028616361025692),(1251,226503422312480),(1252,34758794281953104350126106),(1253,2028466290842674116885172300431366),(1254,4464575984980996653081),(1255,13872496542212319518776),(1256,1693419988129865753),(1257,1117021357562339383),(1258,2213825487468602064910),(1259,298122914531447910983448430293942414745614),(1260,1135028616293875868),(1261,136349642858551),(1262,9150422825756194070571),(1263,133054732320863),(1264,113261912252470),(1265,136353267253343),(1266,138552290541663),(1267,120960977617083),(1268,14631419999),(1269,1396172513092231215),(1270,120407261823115),(1271,963853888912826423),(1272,13208332681418425950255),(1273,34760565381061610834378790),(1274,819754099772031030),(1275,14362984543),(1276,1441218404903419936),(1277,36573806486983121138032657),(1278,1693419987257720888),(1279,136903694680169),(1280,68725584363552),(1281,8523422700980582056135),(1283,8154447284909110681770),(1284,990912328639144083),(1285,123617129618052973133660194),(1286,11585073225236054728730),(1287,927821796849270879),(1288,1103514963975757970),(1289,139102986403949),(1290,1950091627960090666),(1291,11437445227251558137903),(1292,126458467762271),(1293,126457662455903),(1294,1117005963661353015),(1295,2028463814962558657141726528421898),(1296,1711436585058926652),(1297,133605831155925),(1298,1094495120404332698),(1299,1657393389530382384),(1300,3449191),(1301,981904030141407378),(1302,76473487373223844132790459),(1303,12013658250),(1304,851282596168302748),(1305,136903694032953),(1306,833265998635532440),(1307,9187577553475574890696),(1308,4219236424356049666835867795292294),(1309,16616688732438838669006218255830958086),(1310,2028466291749516060052333485178886),(1311,9298280542513307254996),(1312,87971266175115),(1313,134156726853683),(1314,136905573728361),(1315,1094477526070542490),(1316,139104060407869),(1317,139104060383445),(1318,133605831188693),(1319,8043744272225300602907),(1320,8486186851289478258712),(1321,1103503417425625244),(1322,128656685744223),(1323,113261375381550),(1324,963886330949075078),(1325,3023201),(1326,1139539913039519898),(1327,133605831123122),(1328,1094498968963555482),(1329,1121530462063894697),(1330,1139544860908757171),(1331,8154384215269987958920),(1332,1094498968359362743),(1333,4612231017210527285304),(1334,51683221241888),(1335,202317387923473),(1336,3948026620722459328591),(1337,68725584314442),(1338,1540282755446358041),(1339,8634067138824709456076),(1341,120409141239986),(1342,120960977551507),(1343,119861331804371),(1344,842273196279382070),(1345,134702725243050),(1346,1094478076094660755),(1347,103366643826845),(1348,123617277192007761833295906),(1349,3407966),(1350,423371354281426970),(1351,202318260568105),(1352,1103484725191131290),(1353,1099011914909311159),(1354,114859759342606276786298912),(1355,51683221241936),(1356,1121529913046163637),(1357,202317388111945),(1358,113812004118673),(1359,120407261945998),(1360,120407060521102),(1361,98412599377975),(1362,188570002710578),(1363,9335079442422691332250),(1364,3473502),(1365,202317388120143),(1366,1950085030084952078),(1367,1135041812513849533),(1368,8966176068551893532811),(1369,12986931214640310984736),(1370,12987052815129656950809),(1371,51682952732704),(1372,1269855),(1373,15235211402),(1374,8929215044004330725581),(1375,563001636373659677),(1376,1094478076094898330),(1377,51680804995104),(1378,563013731404709948),(1379,563013732344250460),(1380,1135011021960085660),(1381,8966176068551625236614),(1382,1121521666105114777),(1383,118761685926023),(1384,76473745623141674552754376),(1385,51683221241881),(1386,202317387915312),(1387,8486331036855090659496),(1388,1135011021960126620),(1389,1139547611231781084),(1390,119861196963930),(1391,145657470096019569166547312004427082432546),(1392,70729097265498520043225259),(1393,1053937981860438159),(1394,123616539322239865447612450),(1395,6899847980170111877145),(1396,134156727500883),(1397,134156726722611),(1398,120960977158227),(1399,1022603762376506637685833195594),(1400,51681073496096),(1401,114852565067372739238002739),(1402,103910157451296),(1403,1139544860908806301),(1404,1139547610493149365),(1405,1666466560019808338),(1406,963865987970179118),(1407,120960977551547),(1408,842273747042099354),(1409,11142315338119512449062),(1410,2535571101611267883558907536539682),(1411,76473745663674071132086487),(1412,1139544861848600780),(1413,12013617286),(1414,8412701700842472407194),(1415,8966135548799832473746),(1416,136903694680181),(1417,14020088509751536091181),(1418,15369437304),(1419,563001634427633696),(1420,468418345470132256),(1421,931005870544043645283024166937),(1422,118761684885575),(1423,8929206035155875692742),(1424,3800277003555106455577),(1425,788223404419432497),(1426,170427993702425),(1427,51683221241935),(1428,1139536064882999453),(1429,73146911988719982226849931),(1430,1094498968963571890),(1431,73450582456316567458594962),(1432,119861196570657),(1433,175925887434777),(1434,1062978719843696715),(1435,12618090912057635045463),(1436,76473745663678469782593736),(1438,88520887762973),(1439,12617996333166656872455),(1442,500916249595990120877827675837286534676546),(1443,1067481768373346442),(1444,1139544311555875029),(1446,120960977182803),(1447,51683221168157),(1449,134156727894099),(1453,1630361895557636173),(1454,13318999609771288756258),(1455,1040450275608510665),(1456,1445707163607171104),(1457,8929215044004330766538),(1460,626468389012561405766419038346),(1461,76473524203656097062863002),(1462,1089975025887764626),(1463,73146911988722182323912850),(1464,8929066404872709161106),(1465,846779545692643467),(1466,1058449279075721355),(1467,1441220604195176480),(1468,1441220608355950633),(1469,1121529911972421813),(1470,14905419600110645739554),(1471,63144820480378256014618095235520495650),(1473,1666447868389384242),(1474,70730278001249820706291850),(1475,1094477526137757862),(1477,792358097817846380900806754336),(1479,13761721467540317995042),(1481,10738679823),(1482,51683221168160),(1484,1441220604195110944),(1485,123314123368387317909225538),(1486,1139547609687875765),(1488,76171514204266814009647305),(1489,8929215044004330766411),(1490,14020088496555651727409),(1491,522480785271013458),(1493,1139539913106366621),(1495,1121523865061089449),(1496,1121523315305275561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2e233829f1191 0x10241ec8ba10c25 0x20ac24e8449089a 0x208c288821d0f96) (w 0x133c40f8391144a 0x1e4c2c58827105a 0x32c06080d112d2 0x34c3d783990ffa)) (q (w 0x287c2ab46139572 0x13ac0e3857308c2 0x1c4c49988170b46 0x1cd439b82c9136a) (w 0x17a430f85b104ae 0x208440c86070b92 0x25d41a9849f1052 0x13aa39ac81f1046))) (q (q (w 0x20ac38f852f0cc6 0xfd43b9821f0e6a 0x13bc1ec83db06ce 0x25d41fb8449089a) (w 0x126c24e8829093e 0xcc1c88827144a 0x3444b487930b16 0x133c40f80cb0182)) (q (w 0x4cc1cc88230ffa 0x2ae406983c10fa2 0x1cc42da44eb8c26 0x1f4409988088e3f) (w 0x87c47a47358306 0xfd44e187690f52 0x1e9c4ba84ef06ce 0x60c39a87a10f4a)))) (q (q (q (w 0xa2c0e6473787b6 0x183c2e485e90c3e 0x1dc44fd88130c0e 0x25d4277836707ea) (w 0x202c3c88811101e 0x30409983990e6e 0xf642c5849f0fa2 0x12741fb8449089a)) (q (w 0x34c1c88a250936 0x73627586131572 0x13aa309c96f0411 0x133c3ce47358e6a) (w 0x1cd426788068e6f 0x3041cc81cd0e6e 0x26b4465878e839b 0x32c06080d1039a))) (q (q (w 0x13ac3e881330732 0x13ae11f827a839b 0x227239ac58f110d 0xa5614582950c1e) (w 0x203410f81330c89 0xb2411a895c8c8b 0x53c39bc133023a 0x87c14a86451072)) (q (w 0x2c341b383f50f02 0x1274224844d07b2 0x1e8c1c88a250936 0x163c3588825101a) (w 0xe6406580c101a2 0x1cd455c80d30fa2 0x4cc5734295839a 0x191610e870086cf))))) (q (q (q (q (w 0x73414a858f1431 0xa563388208839b 0x22b2338c4d310b5 0x17fc1958451068e) (w 0x8d42e285c90872 0x19c44f18a1d04fa 0x237c24c80d313c2 0x1f4409481cd13d2)) (q (w 0x17143ae860c8e03 0x148c1a3832b0872 0x2314380846b115a 0x155c38b87110d16) (w 0x19c459784ed09f2 0xdbc46f849901a6 0xe6452b81c7055e 0x4a424e839514aa))) (q (q (w 0x32c0688a0f0fa2 0x1e62380c1cd13d2 0x15c42aa471189a6 0xa4413e86870e26) (w 0x27a41a38aa713ca 0x30438887d10252 0x8fc1cc8a57038e 0x113c06989e113be)) (q (w 0x1cd60e6867108d6 0x1cd450d818313e5 0x295c235844f065a 0x277c11f86710732) (w 0x1cd60e680d313c2 0x27a45538b1b13c9 0x18944f247718ce2 0x11442ff89b90b92)))) (q (q (q (w 0x286c3b88347089e 0xad42b784ef05a2 0x24fc3a185550aae 0x1a1c341895b0e26) (w 0x1cd44f18a1d04fa 0x71c38089df047e 0x34c4f0839914ae 0xdbc46f80c10e22)) (q (w 0x4a424e839514aa 0x32c0688a0f0fa2 0x26fa1a3c1cd13d2 0x1274026834706ce) (w 0x27843e8812913d2 0x32c0688a0f01a6 0xd1e0e680c10e22 0x279434185cb0e3d))) (q (q (w 0x278c50e862504fa 0x2784295853f0b0e 0x277c22683f701a6 0x19c4195840f09ea) (w 0x7344f483470812 0x1a0e0c189bc86cf 0xd9c18f860b0a91 0x13d43418a1b0a56)) (q (w 0x66c16581db14aa 0x5c4135826904da 0x295c11a825702da 0x27843e881290732) (w 0x32c0688a0f01a6 0x277c226844907ee 0x7344f48347081e 0x4cc4ad89c68337)))))) (q (q (q (q (q (w 0x321b3c2d10fa2 0x150e4ba82f30a86 0x172c34b87450bf9 0x14ac296854313ca) (w 0x28741b3827f02f2 0xb4433889e913c6 0x9bc1564543893e 0x2aba2a4c60b036e)) (q (w 0x27ac50d46718c3e 0x295c50e854306ce 0x126c33885490732 0x76c02681d509ea) (w 0x3040cd82cf0592 0x34c4f087d10252 0x112406580d1141e 0x103c4ef8409089a))) (q (q (w 0x66e0e689e9068e 0x19121b3c63d1649 0x26fc11f83670d42 0xd1c20789df0336) (w 0xe6452b89e90266 0x1c4406989e10fa2 0x15b20cdc1cd0182 0x7361c5849b0772)) (q (w 0x66a1a3c6a90595 0x27520cdc7d1025a 0xb3c16481bd05a2 0x66c1cc895486cf) (w 0x150e2c5886e8733 0x27dc3e881330ec2 0x15261f884d10336 0x10c40508275016d)))) (q (q (q (w 0x1444eb862b024e 0x3e40a384bf0ade 0x193c3dc8555010a 0x19e416882d70e1e) (w 0x71c10589d50ce6 0x4cc1b7838f10de 0x3e425f849a80a3 0x27540e3854284eb)) (q (w 0x9d43dc854385ae 0x262c2a4887500a2 0x24344fb87d10266 0xe6410f84d10336) (w 0x239c4b8405187e2 0x2fc06f881d12a2 0x1f44099814f01c2 0x21b404083990336))) (q (q (w 0x29c25b84190b1e 0x27dc13a849d0936 0x15260cd890d021a 0xa2c4f78acd13fd) (w 0x60c4a889710cf6 0x66c43587d10266 0x24b2327c399043e 0x21b2338c0cf0192)) (q (w 0x2074327867b8b1e 0x25242a483910ce2 0x66c486810d13ee 0x193e0c1867a8a93) (w 0x289c396896f041a 0x2712341c38f10de 0x8c3cd83d90e6e 0x29c217892d017a))))) (q (q (q (q (w 0x1f44341849d0936 0x2434086839913ee 0x13a341c19b10ea 0xeec4ea8697837a) (w 0x10bc3dc84cd05da 0x255c06b849b028e 0x1a0c002800b0722 0x27dc3e88133103a)) (q (w 0x21d4486810d0732 0xb4439146838336 0x21bc1648571144e 0x10bc20c8ab1049e) (w 0xe444ab849b093e 0x21d434180c90ce2 0x27dc028810d0a92 0x87c268819b121a))) (q (q (w 0xb22028c3f10732 0x4b4028454996d2 0x162c4fb40518fa2 0x4cc2a1412d8336) (w 0x8740cd89f70fa2 0x98c16745438732 0x257434e823511a2 0xd9a131c21d0c8a)) (q (w 0x126c2178419049e 0x324338839112ae 0x20c40868263103a 0x1e6c3dc821d0a86) (w 0x1443bc814b0292 0x24344fb87d10266 0x14626883990336 0x170c131c58f09f1)))) (q (q (q (w 0x93c164811d14a6 0x75424d842f0832 0x324338839112ae 0x193c1044367821a) (w 0xb44187869d11a2 0x193e33a867a8a87 0x20742a182c9046a 0xd9e086813306ce)) (q (w 0x255c20c842f0935 0x19c412783910a87 0x2943278675903a 0x4341b382cf046a) (w 0x1400580d686cf 0x27dc1b387d08c9f 0x2434268812d0732 0x1a7418743678336))) (q (q (w 0xb2c168813312b6 0x19ec14086748cf7 0x81c1678235014a 0x27dc3e88367037a) (w 0x43402884d10732 0x21b2103c19b121a 0x13b428a852d0a56 0x8242ab85a502f2)) (q (w 0x1a8c468870d136a 0x20459e43678d3a 0x192c32b806301e2 0x20743198003017e) (w 0x540c18035012e 0x1a4410482b9056a 0x4cc187869d11a2 0x243423f84d30fa2))))))) (q (q (q (q (q (q (w 0x66c42287db0732 0xd9c322881c8007 0xe441ea83f10ce2 0x9d43cd877906de) (w 0x1ee443a81470292 0x21b400182d705b2 0x4b443781c70b1e 0x14410e82071316)) (q (w 0x27dc3e8813309a2 0xe1cc819b121a 0x14614480cf1615 0x822040c42f0831) (w 0xb7415a409782f2 0xd8c1a840f1846e 0x66e1b08350825b 0x16ca103c0f50261))) (q (q (w 0xaf412a42dd89de 0x18941d7826b0ada 0x15b21b0c57f0c46 0x188c312848f057a) (w 0xe663108a0686cf 0xe6431382bf0935 0x1d741b3855b0aba 0x11ac1b4808f0c12)) (q (w 0x170405683610656 0xafe51185df0b86 0x143412a836708d9 0xd8451182bf02ea) (w 0x177c2e185c1015a 0x160417b8624857f 0x1d74134850b0e92 0xafc30581b70c0e)))) (q (q (q (w 0x177c2e185c1015a 0xd8619b83cc857f 0x83a1b3c3e90b49 0x2f423d420f8cee) (w 0xe66511836901a2 0x2b2a1eac0030055 0x151c0b682550732 0x170c2e080ad06d2)) (q (w 0x156e1f288f68733 0x7342aec449011d 0x170451183690656 0x288c2ae41cd8a16) (w 0x43404746218b82 0x170c056816d04aa 0x288c2a38399039a 0x170422483690b82))) (q (q (w 0x38e071847a839b 0x9f4180805d0d91 0x4c4156816b0056 0x1a2c49c83cf00b6) (w 0xcdc22086db0dae 0x263a1ccc28b08a2 0x24cc1e584e900b6 0x9ec34386891272)) (q (w 0x2074402818307ca 0xe6614584510732 0x1e8c32bcaa514e9 0x29d233ac86d104a) (w 0x1e640c1827b0c82 0xe64401881b10aa 0x16342b482cb0cea 0x8d41b78495071e))))) (q (q (q (q (w 0x2b43ae828b07ee 0x195c3cc439984d2 0x15a640d88550b16 0x1af2320ca170055) (w 0xf940808919095e 0x190440c8821105a 0x259434589390dda 0xcdc22086db0dae)) (q (w 0x127c57f410188a2 0xf94344893309c6 0x15a4080881d0c82 0xe642c6858b0cea) (w 0x103c071835308ee 0x8d415f854b08fe 0xa2c511845107ee 0x734304875d0006))) (q (q (w 0x38e2e185c1015a 0x40635381430c89 0x288c2e080e30ab9 0x73625984e481c7) (w 0xab2071c58901c5 0x182c13483998182 0x157607185c3036e 0xab22b4c3e50795)) (q (w 0x9a41ca815f017a 0x8742d04641815a 0x19d608682ca8caf 0x23c320856d03fe) (w 0x162451b83210aba 0x9a4285874903ae 0x182c0db86070eba 0x170c2e080ad01c6)))) (q (q (q (w 0x75e50a862c81c7 0x24359455d85b2 0x1f52320c88f001a 0x19ee41b800d0012) (w 0x67a341c10d059d 0x19ea0cfc2130b22 0x424165467b801e 0x1a2633084f28d0f)) (q (w 0x1aa62e18a5f0e05 0xb1a202c4050bfd 0x2ac2e246c984de 0x1b6e21784168daf) (w 0x1c06295858909e9 0x206a134c2690d91 0x6b410946c98b26 0x129c3e441ad8362))) (q (q (w 0x13f42e14703894a 0x1f1c233878a8e23 0x2204233879c8e47 0x18ec37f81768e5b) (w 0xf261bb83c88e6b 0x4239bc3770795 0x1d1603c807100ea 0x1c0c3dd84b31105)) (q (w 0x4c402282ca8ee3 0x28bc16447af8212 0x177c31247cb8262 0x1ffe27788248fa3) (w 0x28f23d7c7af0f95 0x161a1b8c37906e2 0x24e445a45878772 0x20262e48ae88f97)))))) (q (q (q (q (q (w 0x2c405c0a71375 0x1b5e36b8a84902b 0x161e31285870c4d 0x63c464c06d0425) (w 0xda436a48f5845a 0x183a47bc6090c16 0x17b421b83210daa 0x14bc2d0443791ee)) (q (w 0x1892486c21d0dab 0x16da4a4c5e905e6 0xc56949518e66 0x25760a18af092ab) (w 0x1b1a4b2c3770915 0x71c2a946c78ae2 0x24ee49d820c92e3 0x2b0a4c5c49f0c51))) (q (q (w 0x2aa24d4c1430522 0x1b02477c4ef11de 0x1ea222ec78f08ba 0x1e6a4d6c45708b2) (w 0x26e64d6887308ce 0x21524dec3771149 0x18624dfc79908b2 0xd8c1a7472f8e5e)) (q (w 0x11643d249c3889e 0x271e22c87a6938b 0x9621c0c6bf0701 0x16da4eac289014a) (w 0x1ba61ff8b370dd2 0x275e22783630c1d 0x26e24bcc33712f1 0x2c2a4efc4510c1e)))) (q (q (q (w 0x278616482cb03b2 0x140c189832f1329 0x127c50985a2932b 0x206a4f2c72113c7) (w 0x2f44b449e987ca 0xc9423d49ef8172 0x112453f49f3863e 0x19c6069867093ef)) (q (w 0x1d224fdc0bf13dd 0x135459b4749801e 0x1b4e26b86d2940b 0x156a48cc4d11231) (w 0x11bc4eb455b89a6 0x1d2e4d7874a93af 0x1c62383c3290e0d 0x26cc47b47198a0e))) (q (q (w 0x2056083881491ef 0x2cfa4cac3371329 0x14145824a0789b2 0x1c162678704941f) (w 0x252a1afc50506bd 0x140c29a494b82a6 0x15a626985688a6b 0x1b5a1a0c4d30681)) (q (w 0x12ec16046d784a6 0x24c626789308583 0x2c9a50ac00b1655 0x135c5384a1789a6) (w 0x286e25d8a2c9433 0x124e02584930735 0x170a33dc8370cf5 0x12622f7ca5f0bde))))) (q (q (q (q (w 0x7c44744a1d893e 0x28b6277851a943f 0x622517c93309c9 0xf9c3c441898032) (w 0xcdc28e4a5590ca 0x1ee43ab887494af 0x964003819c94e3 0x219419b889e84b3)) (q (w 0x227c29788aa94eb 0x29fe5ae853c94f3 0x28f2552c5290b85 0x56c0284aa78666) (w 0x1440cb815a955f 0x2ae61398608832f 0x2b9e44d852f114d 0x2ba644c852f1145))) (q (q (w 0x24006800f0d81 0xddc2ab4af19126 0x25e61f38978960b 0x1aa21b5c36b0061) (w 0xffc2d846a9849e 0x223c2e58896961b 0x172c3204b1b9126 0x3400786c11286)) (q (w 0xb1a320cb1b0012 0x582141c2130506 0x1424004800d001e 0x2c9612487489637) (w 0x1a62593c4310bd9 0x172c41546998cb6 0x2cde20785c09657 0x126a59dc40f159d)))) (q (q (q (w 0xe544ab4b3d8206 0x2c9417a82ca967f 0x28843188a269683 0x2d065a082ce8c63) (w 0x17b25a1c6fd0d69 0xb3a2f6c24f0492 0x28c1624b4b8146 0xfdc50e4b51849a)) (q (w 0x1224404861a96ab 0x235c46d86e50ea2 0x2d5e11f827c9013 0xb6411f872f0b65) (w 0x2d6617982c88e5f 0x2892548ca911525 0x182a5aec049009a 0x3444c84b65855a))) (q (q (w 0x33c3c74991887a 0x3c3c74b678192 0x1e8400487a1001a 0x1f963f285c496d3) (w 0x2e06007800902b9 0x3c00680090fb1 0x60c40d4b8990b6 0x177c3044b8d90ba)) (q (w 0x205c0e388269723 0xc3e68794972f 0x1adc25387e08f9b 0x1adc09d8010973f) (w 0x3400780091743 0x4ec09b87689753 0x209c39b881a8277 0x2eb600680108e6f)))))))) (q (q (q (q (q (q (q (w 0x3400780090d61 0x184c3164bb3910e 0x20ac0c1889c8c27 0xd8c1b488ac976b) (w 0x57c1c889c286c7 0x22b42e28523014a 0x1d3c21c8a4d1676 0x237c51283630656)) (q (w 0x290a1b1c40f0932 0x17f433e851b0b92 0x290e462863d1452 0xc3a5dbc01f0261) (w 0x8f41404bb9843a 0x1ee425f86269777 0x181a5dec87510ce 0x22625dfc50f0a16))) (q (q (w 0xf341e5833706ee 0x2f0e0d8822e9783 0x772561c2931585 0x7762b682c10b1a) (w 0xb0627e856703c1 0x2cca5e2c00311b5 0x12ac3574bc78d4e 0x2f2e14f8b329793)) (q (w 0x24b2544c2e71511 0x2f3e05e8bcd81ea 0x24245e8cbcd0261 0x1a72484c0bd00e2) (w 0x3dc3d74bd3978a 0x1aba5ebc13317ab 0x1cfa5ecc45f08c6 0x99c2ed8bdb8dfa)))) (q (q (q (w 0xc3430085fd08be 0x238c2b98bd897bb 0x167e55489b50b3e 0x1ad25d2cba50d25) (w 0x17625ecc4af0956 0x2aca5edc26517b6 0x12bc5e44ab388c6 0x2f7e2d389d49793)) (q (w 0x1cd62e585d70e69 0x62a5f0c9730619 0x62e104820b002a 0x282a5f1cbd30621) (w 0xc3c48182d505a6 0x17cc2714a0b843a 0x2f9607b82ca8be7 0x62a5f3c0fb0591))) (q (q (w 0x23525f4c6350cce 0x199c536818b0856 0x1ad431a896f08be 0x71c50582d50c5a) (w 0x240c14e8299061e 0x282e03881308317 0x62428d4beb81ce 0x1a4a0c4c52f0eaa)) (q (w 0x1c4c2a94bed894e 0x2fc625284e697df 0x2aa25f9c0f51481 0x2d5a5fac57117de) (w 0x51c494495b92b6 0xd9e11483669253 0x24b409f80b90f35 0x1c403c80750ef2))))) (q (q (q (q (w 0x2fe65e2875097ef 0x17245fdc5710c32 0xb642c6871110de 0x297c20b4bfd9062) (w 0x256c34e4bff8b8e 0x207443882d9061a 0x1144296855a92b7 0x1cbc2e4860b0c12)) (q (w 0x2154437857109de 0xa2c4b985930b1a 0x20c440e887112b6 0xa445ab472f90da) (w 0x1a5405e863d0f36 0x39c2af82b712b2 0x164c5fb88550262 0x8fc16c872f0266))) (q (q (w 0x1644418881d10e2 0x2f3c3dc469597fa 0x28c09f81390f36 0x4e65fb81330262) (w 0x21ba09fc3f117e1 0x1cbe2c683f10ec2 0x2c2a4acc14b0ef2 0x256e05e813100ea)) (q (w 0xb6411a855f01ce 0x25724acc9590006 0xc4ac879b0522 0x20c434a82d9103a) (w 0x2f407a8b0a92b3 0x50c3dc879b12b6 0x25640998695027a 0xbec17e89808d2b)))) (q (q (q (w 0x139c2b7898a92b3 0x1a944da89330b46 0xfac5a1495b8d46 0x1a9c2ef8be092bb) (w 0x262e001862d0c4e 0xdd25e7c9b911d5 0x108c2ee4be1894e 0x199e33386348bbb)) (q (w 0x2fc6277859110d9 0x2e0a518c1ff1461 0x2fde24c8b838b92 0x24b25fec5df0e21) (w 0x2e454f80bd008e 0x18b2600c14704ea 0x2ff44b94c038006 0x21d460186a7061a))) (q (q (w 0x8fc43882350d2a 0xc32602c831103a 0x30261488c0797a6 0x2e44974c0b8f36) (w 0x18bc009892f8262 0xa3c14681e50c6a 0x3bc076830d056a 0x157c353864301ce)) (q (w 0x219c001862d1182 0x21a442281471802 0x21d440e88310fb6 0x20746058c050d2a) (w 0x30160a1879a9803 0x2f4605c80bd17a1 0x4cc09c89090ef1 0x4e66008c051802)))))) (q (q (q (q (q (w 0x24bc03a80f31259 0x24260a380bd17a2 0x21cc5e7c003179d 0x21d431385c90bbe) (w 0x8a44d44bd18d2a 0x30060a480030ef2 0x24b4079809f0245 0x241204fc07900ea)) (q (w 0x27c54f8593129a 0x2f44438823f1802 0x2074484879b0522 0x27e418813905a2) (w 0x296209cc3f10b45 0x293c0988499003e 0x8a4214494d81ce 0xc418809f0f72))) (q (q (w 0x2b6a52cc14b0ef2 0x302a518cbfd1462 0x1ee416b881d14b2 0x301a52cc831013e) (w 0x1a5443a8a3112e6 0x20c404f87b905ae 0x2ff6001855e97a3 0x24be05e892f01ce)) (q (w 0x1e6c4a682911391 0x2f44438823f125e 0x1ee416b881d14b2 0x21d2497c831013e) (w 0x1ee416b86951316 0x25364978831013e 0x293c3998bf70c4d 0xc2af894701ce)))) (q (q (q (w 0x24bc4a68871047e 0xb5c34a8875103a 0x1a56418809f0f72 0x1a52497c5df0c4d) (w 0x27e04f87b9027a 0x215234ac23f0abd 0x4f44a6c593172a 0x50c4a6498b8006)) (q (w 0x127c48480030f36 0x127c4c5494d813e 0x27e4a687b9013e 0x2c5a4a6ca450b49) (w 0x3cc5e6498b843a 0x1e6c3bc81cf017a 0x4f40a181450f72 0x21d410e87269393))) (q (q (w 0x27c40289730006 0x3b42af4a459062 0x2a7c3178867047a 0x6fc02d80610c6a) (w 0x834147828d038a 0x21a442287270412 0x25bc0c182d90fb6 0xc244f54a4f8c5a)) (q (w 0x4cc09e87b9149e 0x21544c5862d0d16 0x2482527c86d0b16 0x293c52cc86f038e) (w 0x21b4316896f0306 0x2f364c58874949f 0xd5c27184a50705 0x18ec53f84510d86))))) (q (q (q (q (w 0x14b42bd85790c1e 0xa341f285a50b46 0x21a4393828b051e 0x1b2c28885f10fb6) (w 0x236c39088d71266 0x272442a821d0a96 0x1b0e43a8a4f179a 0x25bc39382790411)) (q (w 0x71c10e855d0c5a 0x291443a86c310de 0x201440e88310006 0x15c42d046c3813e) (w 0x2726279851a8e4f 0x75a522c46309c5 0x1a2c4f541d7838e 0x8741854a4f8c5a))) (q (q (w 0xc4b98a4e979b 0x8d40eb4bd1903a 0x2fde15f899310de 0x1824296851b09da) (w 0x251c51481830bbe 0x8fc1404c01903a 0x3004605c871180b 0x18b434589eb0516)) (q (w 0x300640e81830006 0x3036296828b1721 0x20144188c0117a1 0x21ba5e8c6c3013e) (w 0x1a2c13f4c018b12 0x18b43538bcc981f 0x304604f88050006 0x3042102c2050615)))) (q (q (q (w 0x13dc52c4c1392e6 0x21b4316896f17ee 0x9e40eb8c0094b3 0x21b452c881d1822) (w 0x27c40286c30006 0x17742db4a599062 0x1cfc27885dd8b66 0x2fde31a863b0cc2)) (q (w 0x9ea600c28f051a 0xad40df8c01040a 0x24fc39886a70d16 0x8fc0eb8a8b0c5a) (w 0x1f6c4348a5910e2 0x27c402881d1062 0x17c400186c30c22 0x296627b82be840b))) (q (q (w 0x8165e882051825 0x19f633e82b11241 0x155c01c821d121d 0xac451d858910de) (w 0x1f6c16a8869108a 0x18d43308177120a 0x1a2c33e818102f6 0x2a2c316870f12de)) (q (w 0x21b416982d50b4e 0x8144398973149e 0x207404f88050006 0x19f643487db1062) (w 0x19f4438823f1209 0x25cc4188003103a 0x2b344d4879a8cfb 0x146c2968607043a))))))) (q (q (q (q (q (q (w 0x130c25f808f09da 0x21ac2ef892f0982 0x28a460581830006 0x60c31689470d16) (w 0xb5c3dc82d10006 0x50c5178714949f 0x2b34437879b12e2 0x181c27684f708a2)) (q (w 0x130c25f853f011e 0x15bc24f84c11652 0x21ac2ef87d1125e 0x3002517c86d0006) (w 0xb5413d83031606 0x12fc509427b847e 0x3bc01e88670aaa 0x26448d8bbc8aab))) (q (q (w 0x25ac2aa863701da 0x1cfc2ee84f1038e 0x58c31a863b0cc2 0x1a2c13d818102f6) (w 0x18b4387873112de 0x28bc438823f1516 0x1f6c4348845149e 0xb5416880030c22)) (q (w 0x17c416b87b905a6 0x207441882050cfa 0x27e361809f100a 0xc841928a4d15a1) (w 0x9ee0df8208840b 0x14f212ac0ad04a9 0x2fc3cd455586b6 0x236c34e8bcb0cfb)))) (q (q (q (w 0x27c41882d90006 0x1ae2361c87510e6 0x2aac27485c90a5a 0x25ec4da89330c32) (w 0xf9434f86a30d4a 0x197c36e84688d73 0x197e0e382b488d3 0x19f236ec003162d)) (q (w 0x262c402491b8286 0x4c407a8196945f 0xc340a480c90516 0x15c403886b914e2) (w 0x2154437877907ca 0xc2c9858d0e5e 0x1b0c418887505b2 0x21d40018a2f013e))) (q (q (w 0x1ae604f891b1062 0x9c6138826f0c49 0xc42361c4ef0b6d 0x1cbe34e874317ba) (w 0x62205dc0bb1259 0x89c11182d30cce 0x28a4188830d09de 0x236c4a3869d0e5e)) (q (w 0x1f6c434886d0a5e 0x20c4439809f04ee 0x2e441b4872a8313 0xda4594466791ce) (w 0x1cae4738b91125e 0x17a42a383690c15 0xfac5cd454795f2 0x114431d88e314da))))) (q (q (q (q (w 0x16cc5d3860f0476 0x14b4298853303c6 0x23dc28d89810b92 0x21144ea8179031a) (w 0x21c404f87db10d2 0x251c5148a8b0e62 0x240a397c83110da 0x109c2ed47eb8fd6)) (q (w 0x62a517c5fd0c02 0x62e48883eb07da 0x62a527c21d1181 0x87446d869d0e86) (w 0x90c39f85dc8317 0x69401c894b0c76 0xc442ab890f0412 0x1a743878731129e))) (q (q (w 0x13bc46d8a8b1552 0x1f6c434884510e2 0x12fc0474a71838e 0x2c0e2ef8205125e) (w 0xb5c16987b914e2 0x21b427c88c105aa 0x8742f8861110d6 0x17a42c34a7190de)) (q (w 0x2a2c38785569737 0x27943494bbd89de 0xf9446082d111b6 0x162c4028855043a) (w 0x167c5be49e58b1a 0x14bc460829d0532 0x21b442a818907ca 0x211440285910b26)))) (q (q (q (w 0x167e43987db10d2 0x1f6c43488450315 0x20c4439809f04ee 0xc0c488418b8b3e) (w 0x21540c483e511b6 0x21cc40285910b26 0xa7c33e41898316 0x14d22cfc09f0622)) (q (w 0x238c300842b074a 0x2fc4dc8bcf14da 0x1a743a1859f0606 0x1f6c422886d11b6) (w 0xb544398003013e 0x167a33ec83105a6 0x215410e83e512b6 0xb440c4867d0b1e))) (q (q (w 0x21bc30888730316 0x25320c4c00313ca 0x2fc4390872f0bd2 0x1ee4395887111b6) (w 0xc3c18882d70516 0x20c44358af512b6 0x15bc59c418b87ca 0x114429683690ab6)) (q (w 0x8144738b91011e 0xa940c689d50bbe 0x27c435895905f6 0x2fc42f4872e840b) (w 0xa2c438860b0ab7 0x127c228830d1462 0x236c34988e30d3a 0xb441f2859110de)))))) (q (q (q (q (q (w 0x13f42c98855040a 0x1ae400189e50312 0xa2c2ad8870840b 0x127c186892f0c4e) (w 0x156e46d86930d3a 0x1ad22cfc86b1605 0x18a437e856f1536 0x127c21282d316b6)) (q (w 0x238c2ad87210e1e 0x236c5f88a8b0d26 0x1f6c434884510e2 0x2aaa2adc86d1062) (w 0x1a9c4da830d181a 0xd0416b86f90de6 0x167c2b7849f0f72 0x8142ad87d1125e))) (q (q (w 0x164c42a83e50316 0x21bc41884fd0b22 0x1ae40c4800313ca 0x62c52788048317) (w 0x20c2102c2d10006 0x25c4ea455b94e2 0x189c2f48677012f 0x25bc04b459f843a)) (q (w 0xd0429f86f915f2 0x1cac2cf849f1652 0x240c16b828b0f72 0x8741f2895b061e) (w 0x8142ad858f10aa 0x6240c58805038e 0x20c443589e510de 0x246c35c8003013e)))) (q (q (q (w 0x9bc1444097813e 0x6344ea418984d6 0x8162f489d48317 0x2dca2adc2930f61) (w 0x3fc5a0459f83b2 0xb243b382ce8cef 0xc4c18b84468cfb 0xbbe34c82ee8d73)) (q (w 0x27c234cc2ed0f6d 0x16fc071472f866e 0xf943bb40e38b7a 0xfc427345bd87e2) (w 0x8ce119860e8ecf 0x17b248dc2151181 0xda423d45ed8872 0xda63058609086a))) (q (q (w 0x1e4a4a6c4a51589 0x2e022c1c9db0b06 0xaa43054959801a 0x60c4b6495b8bd2) (w 0x279631f85a092db 0xb1a518c9af111d 0xa4c3b94a7195c2 0x158c5a34ac58f0e)) (q (w 0x87456a4563809a 0x2b5452d834095ab 0xd0452d8aaa95c3 0xf94331834094b7) (w 0x1e24252877a8cc7 0x2be649a890295eb 0x12b435a4b038682 0x28644264b478962))))) (q (q (q (q (w 0x18ba5b9c317108e 0xf1424584870132 0xd825bec06100be 0x157a49dc1831276) (w 0x3ac3db4b81846a 0x140c2fd4bcf90ae 0xacc1864bd18a0e 0xe7c24542b3968e)) (q (w 0x128c54586930dc2 0x30060b08bfe97bb 0x2d6202ac0550249 0x2f62605c00d164a) (w 0x3c5d64c0d9512 0x28044164bad8012 0x15617e80549823 0x2ce05982fb0245))) (q (q (w 0x228a609c4a311d1 0xbf43e849dd93ba 0xd6c38c4c158b02 0x306610e8ac2982f) (w 0x268a60dc3e50fe5 0xddc3e149a3827a 0x4f40a2876a983b 0x30860bc8612983f)) (q (w 0x182a522c3e11489 0x295a2f1c2a90bc6 0x115c3004a578306 0xcdc28f4c238526) (w 0x309e2b8885e984b 0x218a2adc55b0f8d 0x2bc2614c81b0526 0x18ea615c9f50526)))) (q (q (q (w 0x3c35b4c2d851a 0x1822617c00d0012 0x19ea304c2ab0a82 0x10a217dc2fd05f6) (w 0x12fc31442fd827a 0x30ce09e87b69863 0x21dc3ef884711d1 0x2294252887c986b)) (q (w 0x3b40778636986f 0x30e617b874881db 0x1112355c3fb0d55 0x28b2553c443154e) (w 0x71c4514c3b8306 0x1d245ff4c3d907e 0x6ee0bc81ba987f 0x30fa620c3690c4d))) (q (q (w 0x218a007c00f1636 0x20fa61fc79908ce 0x1dfc5d64c4388ce 0x1e2c0a0876a975b) (w 0x4dc617413b8276 0x119c4554c2f96d2 0x310c3ca4c458f56 0x311e25987c69887)) (q (w 0x31263db84b310c9 0x312e3d5845910e9 0x30fa623cc471155 0x313627284e707ca) (w 0x1dea627c4590f45 0x2192628c85700ba 0x4dc3db4c53984e 0x12943d54c558f32))))))))) (q (q (q (q (q (q (q (q (w 0x2a5c57a81410f3a 0x1efa62bc9b90b7a 0x2da66178b69026e 0x30be4328c270c39) (w 0x47c092843b016d 0x31663a489928877 0x239c511854508f5 0x159c3b74a239722)) (q (w 0x237621588dc8edf 0x312262dc32508f9 0x317627284e907ca 0x317e42081c71149) (w 0xfac1f684610d69 0x215c25387b698c3 0x177c31088e698c7 0xfac1f688dc8c43))) (q (q (w 0x238c53688f10e86 0xa2246ec52f11b6 0x9644ea4c219842 0xfc4513425995ae) (w 0x2b5e10f866893ab 0x317646d86ed18b9 0x1e1a563c571158d 0xe4455741398272)) (q (w 0x319e4e2886e98cb 0x315e2de8c5711c5 0x20c2346c0f50d19 0x1ee2634c79508b2) (w 0x1e22635c78b08b2 0x27b2636ca7915ae 0x6640284c6f80ca 0x172c4784199955e)))) (q (q (q (w 0x29b450b8c5498e3 0x1ac404186c098ab 0x124e1d7849298e7 0x26421b5c1b906d5) (w 0x2fc5b349918182 0xd8e285836296cf 0xd8217dc2f905f5 0x135c1e4436189b2)) (q (w 0x13662678be08793 0x230a5f0c14917e5 0x92454848c3814a 0x2ace2698ab29523) (w 0x29fa09fc4cf027d 0x56439a4a7f8a06 0x1f9612987e48e6b 0x28ea5e0c4d51781))) (q (q (w 0x13443b3415782ae 0x10de4d9843689a3 0x2a9a3b3c4d716f9 0x134c5224a3b89aa) (w 0x135e26b896489a7 0x1ba239ac5070e69 0x133c4a644d589aa 0x7762bf81dc899f)) (q (w 0x572374c0470a85 0x2e124a6c0cf0192 0x26ec20c842f064a 0x1dec253876a92cb) (w 0x87c2978668948b 0x87e41c883f0eea 0x13e2334cc650935 0x7cc0f04aa78ab2))))) (q (q (q (q (w 0x2df649c836083e7 0x31ca26ac4ef09a9 0x29ac53c445d88ba 0xcdc43d4b858ea6) (w 0x31962228a0517e7 0x57a35cc6b91089 0x115c4184c73849a 0x1d4c5c28ae69063)) (q (w 0x2e1622b887495cf 0xcfa63ac8dd113d 0x23a200cc51b0032 0x2bd219fc5330a62) (w 0x2bac1ba48e987e2 0x2bae348893d056e 0xcaa0c5c16d0315 0x29343a54b5f96be))) (q (q (w 0x260422b8af098ef 0x20c6418883e98f3 0x4e263dc4a71101 0x4e645588a30ae2) (w 0x1e3a63ec3e506c1 0x1e3a63fc6b1139a 0x23f43b84c81853e 0x29b424f8be118ba)) (q (w 0x1e8c63887a698bb 0x31c6573829f0f56 0x31c257ccaf909d1 0x5143a24c719372) (w 0x320e0a187948e8b 0x17bc5c382111505 0x93c27e87110d52 0x13e454885ee8423)))) (q (q (q (w 0x424354c24f1562 0x291a548cc7f1507 0x29c0518a690ede 0x8440158a910016) (w 0x87a108cc711372 0xac636821d162e 0x262c419421f98ba 0x214c63a476f9402)) (q (w 0x236c3a18bd10ede 0xe541c885948edf 0x26e4108821e90a7 0x28c20a866a843f) (w 0xac3b7821f18fe 0x26e463882110b4e 0x1e6416c8bca843f 0x19ae2c9882f10ca))) (q (q (w 0x19aa22ecc8108b9 0x84446d869d156e 0x2d9a108c9b9043e 0x315a10fca830286) (w 0x19ae4dc806500ee 0x11143b7c3db0fdd 0x1dc40258c5509c6 0x1b6433582070262)) (q (w 0x26e446d88d70dda 0x16f434084428cd7 0x126c03b83f7093e 0x31bc4298131093a) (w 0x25c4dc866b0216 0x1fbe064845c8d03 0x87c04b81330d02 0x19aa340c21118e2)))))) (q (q (q (q (q (w 0x1a043f7807513da 0x844099821f012e 0x1e72108c0d318e2 0x8420e5c87b0396) (w 0x21345074211817e 0x31c04b421f8fda 0x2ffc30f849a8cd7 0xb3c27c804d1526)) (q (w 0x302a340cab10592 0x1a023f7c2cb05ee 0x7546054681849e 0xa7c3b447ef8fde) (w 0x231e29788c715ae 0x1e8c472829f15f1 0x2c34048c7918e 0x24342b7862a8d03))) (q (q (w 0x1c842e4849f05a2 0x236c4788a6d1182 0xa7c3f548e5843a 0x84401588e50f46) (w 0x1fac06989b88fd7 0x2a0e17c8bd48fd7 0x4cc09e81430f16 0x1fae05f82110fd6)) (q (w 0xb2c164824d02b9 0x2ee06380ba9523 0x2b5e08280f70d6d 0xa541874af98212) (w 0x23944d28a4e852b 0x34c4dc88c717c2 0x1fae3f5802b0422 0x126c1fb849f1361)))) (q (q (q (w 0x2fc3f548c7893a 0x238647085a48fd7 0xa7414c8505143d 0x24341f588b71172) (w 0x1c844888a291206 0x236c4a38a4f0d3a 0x118c4d8c52f043a 0xea2472c8e508be)) (q (w 0x239401543a9843a 0xea61f283a891cb 0x50c05f8a410ed1 0x287e3f58133028a) (w 0x117c46e85cd11e1 0x243445b89b10a0a 0x23e43908a2907da 0x14bc10e88db128e))) (q (q (w 0x239406486b0921b 0x26c650f88e58422 0x3245e5c0bf0f1d 0x26c650f89b10286) (w 0x19ae22b866b117d 0x1e3a3f5c7eb11c9 0x1e2a472c0a30176 0x4f450fc0f5017e)) (q (w 0x26c43f58c0b8286 0x50c0518bca98af 0x1fae4d887eb18ae 0xb44143891b0425) (w 0x246e0ec89e1059e 0x23744d8c59310b9 0x1b645e886b9140a 0x236c46b8ab70e86))))) (q (q (q (q (w 0x72c57684428d73 0x29b435c86d9093e 0x246c04b861111ae 0x1d406980bf1372) (w 0x29b20e5c7eb0422 0xd0235ccab718c6 0x215443387b9094e 0x1ae62c986b89237)) (q (w 0x18ec46081f10da9 0xa6421586b50dfa 0x22e404188f1053a 0x28a4390852f116e) (w 0x236c3a18bd1128e 0x22de06980968dab 0x3d408586b908ae 0xfb436a46b98212))) (q (q (w 0x1b564718a6d07d6 0x72e0e586b90fd5 0x1e6a205c40b0b89 0x33455740bb8176) (w 0x2a44168830d0516 0x1b5422b84670176 0xaca05dc8db0d3a 0x29b434e822307da)) (q (w 0xace46d88c111c6 0x115c45f80c710d9 0x25643e081a10566 0x2d6416882f905ee) (w 0x1ac41268a91059e 0x1fa44258885110e 0x31c3c740bb8176 0x115c2338097019a)))) (q (q (q (w 0x2adc4d842b38daa 0x84405d82b30cd6 0xb3a05dc1cb0fd6 0xace0af821182ba) (w 0x1b5422b846711c9 0x72c05d80a30d62 0x72e25f84988177 0x2f2a335c1330cc9)) (q (w 0x1fac064866b0286 0x50c3c546b98176 0x2fc22e46d5827a 0x2ec35c8c0b0146) (w 0x2ec35c8c0b0ce2 0x1a41b7869688bb 0x13bc43189670aa6 0x228c02985711836))) (q (q (w 0xb443e38b750272 0x293c4d187210e1e 0x1aa445388db1516 0x1a610e889d1156) (w 0x154c2ee8575171d 0x76c45388a309de 0x98411a824f037a 0xb4448182c90596)) (q (w 0x293c34e870f0e62 0x22443fa88db1516 0x1a430887ef0342 0x1a6409889d1126) (w 0xb1414581bd1841 0x293c34e82d11206 0x1a4360824d11b6 0x22aa034c813043a))))))) (q (q (q (q (q (q (w 0x14c460941399316 0x169434984250a66 0x1c8437683f10996 0x52452042c591b6) (w 0x1fd444082c50f0e 0xb4c16a889110a2 0x20fc17e87c7149e 0x184a162c813043a)) (q (w 0x277445a85570a2e 0xe441ca88631146 0xb1425f849b06de 0xbf4365870f0f8e) (w 0x204c10e88d71516 0x204c44e8139107e 0x1a622e8069107e 0x1a409cc0c90d81))) (q (q (w 0x164c431406988ba 0x1fbc5a08c46858b 0x19c1a08213031a 0x8a42c9878710c6) (w 0x236c46086ed042a 0x117444982cb05a2 0x117409c806903b2 0x107c12d8b4280cf)) (q (w 0x29b45ee855f07da 0x3ac5f684d9061a 0x1a7416b84a705fa 0x4e646b86e511b6) (w 0x2c5c16c84a51749 0x132a0c6c8db0ea2 0x73c0a387871372 0x1f1c46d86ed0cca)))) (q (q (q (w 0x224441f88810272 0x1a406987f510a2 0xcfa20fc45d00ce 0xd042d284a30942) (w 0xb4c20f886307ca 0x21443fa88c105aa 0x236c39086ed1122 0x2204033883f113a)) (q (w 0x2f843c3433f88ba 0x4e43e3833f0452 0x224442887f51102 0xcfe22e8067107e) (w 0x22da034c59300d1 0x127c24d836f0dea 0xcfc03488630682 0x236c46b86ed0d96))) (q (q (w 0x19e22e8067113a 0x26e216dc25105b5 0x1a44318ab70172 0x33422e80670d82) (w 0x19e22e80670d82 0x3d43e340698212 0x21443fa88810272 0x1a4085883f1122)) (q (w 0x1b02034c45d00ce 0x19c22e8069020a 0x4e407987c6867f 0x20fc44888510fea) (w 0x19c03486c11102 0x1b04083845d067e 0x19e033845d00d2 0x1a608281090d81))))) (q (q (q (q (w 0x1e1c0648be10d81 0x19c09e81450f8e 0xffc361406788ba 0x107e05f87aa867f) (w 0x117646d869d1715 0x2a44026800b0a85 0x1bec54845178cea 0x2c1ca85428abf)) (q (w 0x31e0638c448d2f 0x2992354c15f0a91 0x50c3b4426d84da 0x4f456b46b9828a) (w 0x34c28b46c38212 0x1aae20186aa8df7 0x150a205c5e50815 0x125a2a1c00b0222))) (q (q (w 0x1044504438d871a 0xe361c68a768823 0x28822f2c3910a85 0x15c410f476985da) (w 0x1fae08687ae843f 0xae2409c41511f5 0x280c45642b9979e 0x6dc51a85c2910f)) (q (w 0x1da443a48bf8c16 0x2da3b4c7b910de 0x135c44140a18142 0xe5a05bc8a510ca) (w 0x4cc27348e5875e 0x51427348f18006 0x5143bb48fb8006 0x26c60a287829347)))) (q (q (q (w 0x1e9246cc00311b1 0x34458549dd8286 0x280e0608c8293c3 0x20260018b811011) (w 0x282618f83210989 0x197c2ab8765090d 0x24f43488377038e 0x1ae2348c0030e1a)) (q (w 0x23ec3c447658182 0x60c10748fb94aa 0x13b463b420f8006 0x295616c8c2e946b) (w 0x2d7a3c1c2290f05 0xc36f4a65935e 0x228c2698b7e8dbf 0x15c430e85050fda))) (q (q (w 0x29545b982d90c3a 0x235c353897b1266 0x2956001862d1516 0x295253bc32d0791) (w 0x1f5c1c04a55893e 0xd7e269835e8703 0x22e41af4a918fd2 0xc541c08a910a5e)) (q (w 0x3bc1a783f7090e 0x15e42bd85d70a0a 0x187430d8b790006 0x1b8431686a71012) (w 0x235c4998a8b12f6 0xb6400189471452 0x50c06087a886bf 0x16241af8003031a)))))) (q (q (q (q (q (w 0x29542a5849f1412 0x1ab4198838286bf 0x175c2c4816310f6 0x186c18d83e30af6) (w 0x1b2c5bc8b7f0c3a 0x2a2c46b86a712f6 0x211c2a5849f0c5a 0xb6442b87df10ee)) (q (w 0x29541af88810006 0xe0606087a486bf 0x15c40c683838286 0x2a2c4bd82d90c3a) (w 0x6362c4849f0006 0x25ec30d85c9146d 0xc9c16c80031516 0x127c1a7842f098a))) (q (q (w 0x6361af818d1412 0x17021afcbbf146d 0xaa2bdc6070a46 0x15ec22745d78b22) (w 0x1ea600186928af7 0x215c1f2849f1662 0xc577418d831a 0x50c06087aa8fbf)) (q (w 0xf94001849f0d26 0x1d6a0c6c18d10ca 0x6345048693886a 0x1a9c1488b329013) (w 0x28de5a98a189173 0x2ccc14880d31035 0x50c27286f90d4e 0x2956001879905b2)))) (q (q (q (w 0x2954228849f142d 0x202424f845108e6 0xf9442b4a55831a 0x2b5e1bb89669523) (w 0x20242398ad30f55 0x63452a8451093e 0xdd43e1418d8006 0x2c3a404c0031432)) (q (w 0x202252ac0cb01a6 0x20260018a8b0dc2 0x24cc4518ab50f49 0x2ad600188d71432) (w 0x30fc576cad30f31 0x2bbe001849f0182 0x2b4a58bc49f1569 0x1cb6001879d0e5a))) (q (q (w 0x1cb458b8a1913b9 0x2bbc569c0c1093e 0x4f409c4b1787ee 0x210c3eb88570f6e) (w 0x31325a0c00310b2 0x2d0e00188d71266 0xcb445a4b538182 0x202436583f7089e)) (q (w 0xe0c001837711ae 0x2d6609e87ba9013 0x20265a08b531012 0x136642b84d90f6d) (w 0xd02404c49f1011 0x235c50c89330706 0x29941fb8003093e 0xe0e57784c30982))))) (q (q (q (q (w 0xe0c396c0c10e59 0xe0e0c68809093e 0x243462689290055 0x1e62486c00310c6) (w 0x39c48681430182 0x235c37089330912 0x127c21e885d1516 0x63456980030c22)) (q (w 0x13e452a83f71012 0x127c39682af0706 0x181618f86048707 0x235c49980c11899) (w 0x1692396c003093e 0x14bc22f8aab0afa 0x1f0426983e5142e 0x13643e387bd0f6a))) (q (q (w 0x1bb439086e506ea 0x2d6400188db11ae 0xfdc21784c7073a 0x127c2c48605069e) (w 0xe0c396854b0c22 0x2f844c84383831a 0xe0c0a1876509a7 0x9bc1cc43838e5a)) (q (w 0x34c3ae840b12be 0x32c2ef81b711ce 0xe660c68383055e 0x270c2e184130e81) (w 0xe64594853f09f2 0x181c5df88e7055e 0xe660c683830bbe 0xafc156855904e1)))) (q (q (q (w 0x239c1cc80c101a6 0x6341c185df036e 0x10d4302875a8707 0x25543cc43998706) (w 0x29b450b8c328817 0x87449845598006 0x285c576457d8f86 0x216a3a0c00308a2)) (q (w 0x11443a088cf142e 0xe642618383093e 0x160c1884399831a 0x190c34882b88e83) (w 0xae60e386f90dda 0x139427183e51865 0xae42be46918006 0x121c60e84d88573))) (q (q (w 0x13e42e083f706ea 0x24f415c802b0b22 0xb4422886910dda 0xe642ef843512be) (w 0xc24f818d0706 0xdd60758aea8573 0x2ccc14880d3103d 0x4dc27286f90d4e)) (q (w 0xb4424f84510f76 0x6342ef843512be 0xe0c1cc84730f3a 0xae615c84d98006) (w 0xb442438bc70dcd 0x26141fb828b06ee 0x26bc4d9888b0f42 0xae4594887910b6)))))))) (q (q (q (q (q (q (q (w 0x11bc239818d093e 0xae600183830732 0x26221bac00306e9 0x1e2c2bec21d0286) (w 0x1bb42c6802b06ea 0x11cc2ef84510d22 0x257c26c800305a2 0x63415c85df086a)) (q (w 0xdd61c18399093e 0x1634168857d0055 0xdd459487a1130a 0xe64239846f0572) (w 0x127c0c6838308a2 0xc460418d8006 0xdd634c88648573 0x286438785c90e51))) (q (q (w 0xc1bb8a8b158e 0x113c2938c768707 0x1366148879c8733 0x15f63c081830ee5) (w 0x1d22348c075009d 0x1ba34cc24b03a6 0x30fc205406f8b3e 0xb2c34c82c88817)) (q (w 0x1b9e48987ac8d33 0x2b0402480fb02b9 0x2c5c3a547299202 0xd3a3aec4f9149a) (w 0x1cd21e1c3f70786 0x1d4456b8617151e 0x1b8c49e89b50e26 0xddc36f848705d6)))) (q (q (q (w 0x16a236fc0030ae2 0x24cc39087510be6 0xf942b887150e1a 0x28d456b45f38006) (w 0x20fc36f83f70be6 0x127c417883b1082 0x2b8c09845f38a22 0x46c17a811d059e)) (q (w 0x16441cc85bf150e 0x1a4c0c684c90be6 0x2f843c743999412 0x2ad435c81430be7) (w 0x104c06080d10816 0xe64526874b07ee 0x289a1ccc4c9093e 0x24cc3908341060e))) (q (q (w 0x1a4e1f287150e1a 0x154a348c0f70d21 0x1b7e432885f184e 0x244c07d815d058d) (w 0x18c2037c59f00de 0x2b5c10e83e50d26 0x20bc41d88410056 0x4043cc459f8006)) (q (w 0x183436f82ab0e2e 0x261c16585bb037a 0x13b4461816101fe 0x3fc48941019636) (w 0x1f62349c2c70596 0x1a4c0ea891317ce 0x148c5bd881b0202 0x2b3c394802b089e))))) (q (q (q (q (w 0x4cc58141018006 0x183414582ab0876 0x3fc4c380430b76 0x2dec58d88c303c2) (w 0x57236fc0030056 0x1b7c0ea891317ce 0x148c0808acf0d26 0x1644276859f089e)) (q (w 0xe6424f818d0992 0x50c5b086448203 0x148e001881b0f32 0x2c1441386450f49) (w 0x1be437686a70e1a 0x10ec0de813309ca 0x13b40b080ff0596 0x2a1221dc00308a2))) (q (q (w 0xf3207dc43b01f6 0x148a21dc00307ca 0x127c394802b01f6 0xeec239845116f6) (w 0x344001850908d6 0x1644276859f0202 0x127c0c684c90732 0x3ec2df8a8681f7)) (q (w 0x13242c884ed0b3e 0x134a07dc49f031a 0x1a9c2de8bb90286 0x30bc10e87590c62) (w 0x406432885f1006 0x10ec36686a70615 0x113c306832d0516 0xb3c10e85bf0b76)))) (q (q (q (w 0xac098805b15c6 0x167c08085410006 0x40624f84ed031a 0x5845f085bd152d) (w 0x40422880030196 0x2c6c08e811b05a2 0x167c07d82f505e2 0x127c0c684c909da)) (q (w 0x4745db85910732 0x3ee26480fb0236 0x1c8464184730fbd 0xf942b88a2715c2) (w 0x21040158377043a 0x406001882f1076 0xc44104828b0375 0x23c437c86a712de))) (q (q (w 0x7544ac85410b7a 0x8740178913037a 0xb2416581330462 0x3dc06087af0292) (w 0x198a017c0030056 0x2a6401741bb843a 0xc9c24f8101005f 0xc4a0423181a2)) (q (w 0x2f8410e85bd0d72 0x4c457182cf1226 0xb44001802b0182 0x1504295443b85ea) (w 0x141a580090906 0x46c17a811d0876 0x40454c83270462 0x3440174231893e)))))) (q (q (q (q (q (w 0x23ea017c327093e 0x19e44bd89330c36 0x14ac0bc820d0ce6 0x170410e85410b92) (w 0x112c4fb8be1001a 0x2a6409886e700b6 0x14aa21dc0030056 0xd2c0048541032a)) (q (w 0x46c17a811d0876 0x2a64118802f05a2 0x293426283270202 0xe64504859101f6) (w 0x26264818d093e 0x2b82017c9330681 0x15c42c888071662 0x2442b888310fa))) (q (q (w 0x3ee3ae8009893e 0x20bc41d849f0705 0x244c16741019082 0x6560ec815c8237) (w 0x842118c1d90d21 0x34411889130196 0x13141dd88e501ee 0x63408084f9149a)) (q (w 0x242ca84c90012 0x25ec29887468203 0x211c5458a170d8e 0xc1f2857110ee) (w 0x169c24f84c5073a 0x21ec42b85f1149a 0x3ec080887d1106 0x1f32004c00909f2)))) (q (q (q (w 0x20fc24f8a030182 0xd3a080c18d01f7 0x290a108c42f086a 0x159c2f742318526) (w 0xbc616482cf05e2 0x16fc2b680d11595 0x30423e834f05e2 0xee41d7821101ee)) (q (w 0x4042648211098a 0x40600485891412 0x20bc24f8a030681 0xc0c688db0dda) (w 0x76c068815c85e3 0xd7c20985b90ada 0x1ae4460434b869e 0x3440b08be11162))) (q (q (w 0xb2c301856d05a2 0x230a1c1c00301ee 0x344098815d023a 0x874105439981ee) (w 0x6f40ed839900b6 0x18b44b7802b0706 0xd2e1a584730006 0xe0e0a182911605)) (q (w 0xee4080834b0991 0x1314178858d075e 0x2450485890422 0x2dec0db8b648013) (w 0x28da080c42f0872 0x22e2178c83b09f2 0x257c3ca86f905a2 0x114421a847309ca))))) (q (q (q (q (w 0xc3d9813d093e 0xa2c58185d68697 0x1ecc09e834b11ce 0xc2ef8817093e) (w 0x2ca4235875e8733 0x177c17883990986 0x20dc004849f01f6 0x3ee0c6882f1066)) (q (w 0x8742d282310e49 0xac0c183e50a5e 0x20e441f882f0b1a 0x205c001818d0b12) (w 0xd7a178c18d01f6 0xd2e2ef86050696 0x14b42b78c8314b5 0x239c30382710552))) (q (q (w 0x30542358a631636 0x127c1a584c31652 0xafc2ef8817106e 0x20bc07d82f114b2) (w 0x251a07dc009031a 0xc561418d8006 0xbc6060840a84e3 0x135c0738aa316d5)) (q (w 0x28641fb8a8b0dc2 0x1f0a1a5c003093e 0x1cb41a58399827a 0x2d3c3e343af8526) (w 0x164440344398006 0xebc3dd813d1606 0x2424f84390526 0xebe07d849f05e2)))) (q (q (q (w 0x206c21ccb4f0f61 0xebe001849f075e 0xf0e00183c31431 0xd2c21dc0c113b5) (w 0x234c1c0434b8732 0x228c44c829307ca 0x30d21c0c0030786 0x1804172846308be)) (q (w 0x89c35388c5061a 0x198c37c86f10446 0x21ec29782930682 0xe061c087bb1102) (w 0x18141c0834b16b1 0x13e45a484c7073a 0x3ec1d782f10012 0x127c1788439093e))) (q (q (w 0x8c435042f18006 0x14bc40d8b8d1206 0x3043d0423190ba 0x218c61482308697) (w 0x127c21d8b028463 0x14bc0dd43818462 0x8c41c0882b104a 0x162424f858d0056)) (q (w 0x1e2a0ddc00305e2 0xbc609e81430182 0x306443141bb8376 0xac24f8b950006) (w 0x20aa1c0c0030b22 0xac1c0881b0752 0x1ba1c0c0030b22 0x8c42058803018a))))))) (q (q (q (w 0x3ec17c849f172a 0xc1c080090376 0x6ec07d82f917ae 0xc362406f8012) (w 0x8c60d886668377 0x13e42e089f706bd 0x1bc30285df0b22 0x27dc45f43818012)) (q (w 0x10d408043998b82 0x19403581648203 0x2e445e181b5011a 0x26221d4c5211636) (w 0x1144001821d0276 0x14841d48607075f 0xc2ca802b0bbe 0xe0424f87e50732))) (w 0x257c17b82f305a2 0x131c1dd83b50bbe 0x2403780fb0202 0x203)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,95),(4,9298253509369731408078),(6,1026919682631073931),(7,73450656238788712510881960),(8,657604719695413264),(12,487301631484064890391735115939970007236679),(21,11677712430),(23,235851418820640),(31,1089990971155439762),(40,101167352037514),(42,76472675437228434505547921),(51,1117019163707097182),(52,1116995522328051832),(55,74962366929142210520268982),(62,113809252540462),(64,1089992620221554834),(65,544992186069614648),(71,9003105606939157643476),(75,14362820694),(78,15975249690491451768851),(79,117660227911766),(80,954879131560116373),(84,8929070911221921120426),(89,76472675473257231524511897),(91,856730678146176996341057290266),(93,74961887142613322434330656),(99,9298276024066983821401),(113,9187573052623585460403),(118,122407096840672632358789126),(120,11585118260682304167978),(125,73450397984372232077918390),(126,8966104026902922125513),(128,4929204956426936753499415917068440),(139,212523165492200682788326650029407069528578917757329434),(140,12214255649),(141,8965959886421984624774),(150,1049465171377447046),(156,247616420971441690193850269725),(157,85772108693537),(159,1585335794418319377),(168,80273610948643),(171,2028404386284037923462673126735878),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,194621209362531),(196,103916131229862),(197,8929061902373466005673),(198,420),(202,842269349062525062),(203,828762948495360138),(204,1040432681274458250),(205,1035947225669755014),(206,1035923583082487942),(207,55012618834602977764950150),(214,833262149740863630),(219,136905573990569),(221,50583642456090),(224,2170465435547780508135207559380998),(229,1139531116342124698),(230,12987070829527897997341),(231,113809990828177),(232,2150183023526277184971203076702218),(235,3948026603128125538351),(238,626468692609219500911581560987),(239,1053944579064430763),(240,1053937981860438154),(245,136354006221005),(246,819741454247182390),(249,1053939631262097546),(254,544755278406032920444406988938),(258,626472924550667999259517182118),(259,87971467477131),(263,463901001343385614),(264,8486497687635838484680),(271,70726772624412777812230184),(280,9335174031210347634857),(281,9298280542513306992820),(290,11289668611578937106450),(291,282280554095039643588122443794),(298,950361788171845811),(299,1089971177462849682),(300,599232499111769452597506064552),(303,921139219441970303187357958226),(305,15705333967),(308,102816753819818),(310,139102986346675),(312,66524144861216),(314,139102919409821),(317,11142099159290017587238),(321,465521978879489530049099808910),(330,2213825487468602114080),(339,1121530463204868153),(345,842257802512646278),(348,4026925088),(351,9335174031210683580598),(352,124806113878154),(354,136351186878542),(365,1094498968963309715),(366,13651113095330943262770),(367,1121523865060548665),(375,2515266397298923014271456770277404),(376,14429683745),(381,1139514620849135674),(382,51681006321693),(398,14794739153262386675778),(415,111829881547431942942285874),(416,193520221151264),(417,3984920106667969085457),(418,544987237864374304),(419,11806758473773254836256),(420,1040450275608510671),(421,15369691160),(422,977398780709625990),(423,8486475169637500305608),(431,1121530463070650568),(432,12322888959833724805134),(433,1094502817254269082),(434,125359158403281),(435,202317119479825),(436,9187577548526832779416),(437,128103306305670),(440,2028466291749516073564784185065478),(442,1135020366264647741),(447,12175256455500821782538),(449,414374600118755353),(454,8634067138824709456011),(471,65589981782870944479936559),(472,130306826453197),(484,12322906976431257542726),(490,1425454),(505,1026937277300465809),(514,36574286111356581564579872),(515,12470404365078758055954),(520,990912328974688403),(527,138550747037720),(532,423370803787333661),(539,76171514204267911373553831),(558,76472675203004965367250976),(564,2434136767347830231678982132613144),(565,1121521666105204940),(566,626472924476854018960980017339),(572,851282596369686674),(585,128657693171867),(602,2515266406971510306941989988876316),(604,1026942225773822109),(613,1585318751786762257),(615,68727262109756),(616,1585317652208025617),(618,34760565381073157921366066),(619,12765628834750780792858),(620,981868287690743863),(629,11437499272096421175334),(632,194620672491619),(633,194621209395299),(634,16242262243),(636,15705358563),(637,16242229475),(638,1859759),(651,599229175598801197092744413318),(657,62266395009593959575568431),(666,2454431560583041301546289728946210),(667,963870386017157263),(670,13282196222757367775272),(673,8929210537655118815371),(675,76473745605103084304244904),(676,76473192009122789901680778),(682,13282196222757367849000),(684,113260167397464),(685,1116992773615460380),(686,563001634427650090),(687,6936818045462168944774),(689,130305953980587),(692,183623744045070),(693,247724370334842905),(701,75264635376620353927962834),(702,8486322008206566809616),(705,136351656902713),(706,626469297367214153663883133102),(707,1139544861848338604),(724,1657393389530579023),(734,13825605713),(744,968373983563685942),(748,13724918087124272185396),(749,13724936101522781667380),(750,921139219441970303187357696050),(753,1121529912375025817),(754,8929210537655454359691),(757,1117027414004408500),(758,9298262516566905512115),(759,9298276039463032750258),(761,5792962266562240233496),(764,13577348622738778431536),(770,121510666248348),(772,1121530463137374361),(777,423364756406353958),(784,9335174031210079535288),(791,14351864145614343323654),(793,14499438098204019736582),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,3449143),(799,3023169),(800,76171477310752275358351477),(801,3547451),(802,1441182120482701337),(803,3318025),(804,3186959),(806,3318031),(807,117659959230603),(808,3547409),(809,14647165183078376472610),(810,3449113),(811,202317388120111),(812,3514653),(813,14794739135668052885538),(814,614054529363309102598229131288),(815,11585037196439035723823),(816,3187043),(818,96218006110347),(820,544759813611972031365770264710),(821,96217603334177),(822,2150183021712667094620374800023562),(823,916177787583101432530488442964),(824,12282052694),(826,120409141239978),(827,68915671624569631903293579),(829,837768498281513018),(830,9298001285247925452954),(832,626471110608410154864590667915),(833,120409074057386),(834,990912328639307915),(835,103366643761291),(836,213862662881379),(837,3547447),(838,113810192179339),(839,3350841),(842,4243174508307478405146),(843,73148683042805687247913099),(844,73450656103665879947215002),(845,80273610948709),(851,3547457),(852,626468388938715869480406302854),(853,19109680895795185690677187267669344262),(854,3318091),(855,14942313105852063088706),(856,1035908187906162790),(857,1089951383434608754),(858,15052993570294320398402),(859,702641815480746012),(860,10201727009),(861,6973711533054328791094),(862,3724368744495445259213762556098501381221564482),(863,12212194965348715659298),(864,1116972981198831736),(865,102814740168737),(867,563008784273490000),(868,100067302817846),(869,3514703),(871,3187027),(873,100949254004974105169363023),(874,10470228001),(875,1099011912359174291),(876,3514711),(877,995415378779332754),(878,68723436552224),(882,3514715),(883,73450877460084016599351430),(884,599229175598796675348692066443),(885,1053922586415644778),(887,37783211930971210739318816),(890,1504258906229694538),(891,136355885326525),(893,73148092607368896418365574),(894,1842027226665984034),(896,1089998668676251814),(897,138548934844507),(898,4612095889977903546400),(899,1139547610359202005),(903,3416427),(904,134156727500975),(905,3481963),(908,297140974714950986839901093940),(911,1878064824006098994),(913,1116978479696125980),(915,1657393389530578992),(917,76473745663674069051441309),(919,108202661326189092844003375),(920,3416435),(921,3449203),(923,6774904225824438227951665614864398),(924,1058448728715903115),(928,11807033199947459985440),(930,96217066496033),(931,517249969341432039186687935647780430217282),(932,1026919683100868776),(933,9298276039463033012434),(934,1441184320109936669),(935,1026942225639629000),(937,544992735825428536),(938,1612355193965133894),(939,37782916783059432370339869),(941,1117012019029639368),(944,4612167947571941343249),(945,12322848430735546228806),(947,64640729236572871077548868048787881999),(948,114857251076362892229705814),(951,932356183070220359),(952,138553096110173),(961,128652524994609),(967,684627416971264024),(980,6174670880),(982,8633918497494601515146),(983,103366643679386),(997,233651523108934),(1000,1139547611231781052),(1002,837749804301860922),(1004,927821796849270862),(1006,7896048721899956518998),(1008,981864992377716826),(1010,9003105611335123452051),(1011,7822338331537795268742),(1013,120409141239968),(1015,76472970648196653763477643),(1017,563008783602286640),(1019,486432744248049696),(1021,1135006073687965820),(1023,8486321992267675230262),(1029,8634062628074497925258),(1033,133605428519059),(1034,128657558978707),(1048,1117010367815032890),(1065,1035948324442980491),(1091,601708682971479263127449272524),(1110,1094495120471548102),(1111,13429788191944845393964),(1112,11678122033),(1113,1504246261309063238),(1114,183623744045126),(1115,12483747926),(1117,136349106503729),(1118,3383655),(1119,75264635376617605148623000),(1121,12617998483),(1122,3449209),(1123,66196141802112751541870624),(1124,6494042137350181625991),(1125,463901001343303705),(1126,76473745632148873740386504),(1127,1026940026482163865),(1128,3383599),(1130,1693419988130259032),(1131,3506270),(1132,347),(1134,2515318406800500533303746083962912),(1135,120410617782426),(1136,3837346154080440287264),(1137,51682952740896),(1139,1139547611231617208),(1140,1135026962529230929),(1141,544999332895195192),(1142,3481959),(1143,4243233078744483151910),(1145,1094495670428688586),(1146,788223404620783751),(1147,1121530463070388391),(1148,544992186069549104),(1150,120960977592459),(1151,11142297321521979711530),(1152,1094478076094898346),(1153,175925618925600),(1154,51680805052466),(1155,1121530461929537689),(1156,963866538062061654),(1157,1585318751786704913),(1159,11142315338119512449038),(1160,15200662103973997969440),(1161,1094477525801844870),(1162,1441220604195176496),(1163,14315123789751940145186),(1164,1585335794150318160),(1165,106393515870387085163282464),(1166,1121523315305160857),(1167,139104596893867),(1168,166029410254886),(1169,1121523864993988761),(1170,1139547611231568050),(1171,503638508511097500995821946896978467684418),(1173,113811198836890),(1174,963850593868234838),(1175,1139547611231649980),(1177,3514721),(1178,2892097),(1179,1441184319908610073),(1180,3481935),(1181,2089320948200596116642836349575182),(1183,3416379),(1185,1134987379708313724),(1186,837755852756664378),(1188,1139547610761617589),(1189,2089335797133173826439968242941962),(1190,12282323082),(1191,3481903),(1192,1896078671618916402),(1193,968357492030488600),(1194,6174736409),(1195,986403780672577675),(1196,1026919682631098536),(1197,1139547609419391129),(1198,247613398287984797593985490978),(1199,9335151499467107565724),(1200,16980418780),(1201,3449175),(1202,599233709255209296722970951818),(1203,1630371791766306890),(1204,819735405792378934),(1205,423370803921633306),(1206,3800452647788931833870),(1207,3547439),(1208,13355929156955920621615),(1209,1117010367546572857),(1210,1139536064883155144),(1211,1117010367546597430),(1212,3800425643785433907217),(1213,3416445),(1214,113812004143243),(1215,16309330098),(1216,963869287847886934),(1217,14315123807345938333762),(1218,16980418748),(1220,3468402265405652336672),(1221,563001634427625504),(1222,102814740168794),(1223,10335928353),(1224,14429536280),(1225,1139547611231699122),(1226,297137346941367964621597106216),(1227,3383631),(1228,2892111),(1229,1094503917571162290),(1230,1139547611231748312),(1231,8929260079443331440723),(1232,138548934582331),(1233,113259361976353),(1234,1035930179346415677),(1235,1089973374874959933),(1236,51680737886233),(1237,1135035759427665981),(1238,136349643120727),(1240,128652524994593),(1241,16711983288),(1242,3481969),(1243,102816485294234),(1244,136353804386393),(1245,8634062630277010899082),(1246,9298212923638247186507),(1247,963883580156223566),(1248,8486484158686758821927),(1249,8597218685024632193230),(1250,1053925882802675799),(1251,1089954680358510679),(1252,108211921663782136115421222),(1253,2028466290842674116885172300431366),(1254,4464575984980996653081),(1255,13872496542212319518776),(1256,1693419988129865753),(1257,1117021357562339383),(1258,1657393389530120209),(1259,1121514518809747640),(1260,1135028616293875868),(1262,128653061865505),(1263,1044952773643403353),(1264,14429872266),(1265,13577943152316289515568),(1266,176478864867376),(1267,120960977617083),(1268,113261912137782),(1269,1396172513092231215),(1270,120407261823115),(1271,100065826914358),(1272,13208332681418425950255),(1273,119311374590104),(1274,819754099772031030),(1275,14631510227),(1276,1441218404903419936),(1277,10268786742),(1278,1693419987257720888),(1279,136903694680169),(1280,68725584363552),(1282,1540294300586934359),(1283,1540279456911450119),(1285,96218006110353),(1286,11585073225236054728730),(1287,309517956149306867213540851746),(1288,1103514963975757970),(1289,139102986403949),(1290,8929066404873044705419),(1291,6174736463),(1292,481935743771099215),(1293,9335142501614171562171),(1294,120410617364573),(1295,824243953288314904),(1296,1711436585058926652),(1297,626472924476808980763803721880),(1298,1094495120404332698),(1299,1657393389530382384),(1300,3449191),(1301,981904030141407378),(1302,13208386729564038815782),(1303,931043344219167655751412285492),(1304,15369650290),(1305,136903694032953),(1308,4219236424356049666835867795292294),(1309,56826586155609843855182518111602556934),(1310,2028466291749516060052333485178886),(1311,9298280542513307254996),(1312,87971266175115),(1314,981870490338172944),(1315,1094477526070542490),(1316,139104060407869),(1317,139104060383445),(1318,133605831188693),(1319,51681073422368),(1320,8486186851289478258712),(1321,1103503417425625244),(1323,108202698242195238399959087),(1324,9335174031210683621558),(1326,1139539913039519898),(1327,133605831123122),(1328,1094498968963555482),(1329,1121530462063894697),(1331,8154384215269987958920),(1332,1094498968359362743),(1333,4612231017210527285304),(1334,51683221241888),(1335,202317387923473),(1336,8633923006042299809964),(1337,68725584314442),(1338,9298194954321929101383),(1339,12323321316393806856271),(1340,1135043460975263849),(1341,120409141239986),(1342,120960977551507),(1343,297137347494716228791800496162),(1344,842273196279382070),(1345,139100771582109),(1346,1094478076094660755),(1347,103366643826845),(1348,15089999657227509891106),(1349,3407966),(1350,423371354281426970),(1352,119860592590929),(1353,1099011914909311159),(1354,114859759342606276786298912),(1356,1121529913046163637),(1357,202317388111945),(1358,113812004118673),(1359,120407261945998),(1360,120407060521102),(1362,1099011915244781735),(1363,15906685155),(1364,3473502),(1365,202317388120143),(1366,1950085030084952078),(1367,828762946549137542),(1368,8966176068551893532811),(1369,1585333594590093344),(1371,51682952732704),(1372,1121523863249158325),(1373,15235211402),(1374,8929215044004330725581),(1375,563001636373659677),(1376,1094478076094898330),(1378,1116992772810154000),(1379,563013732277141596),(1380,1135011021960085660),(1382,1121521666105114777),(1383,118761685926023),(1384,76473745623141674552754376),(1386,202317387915311),(1388,1135011021960126620),(1389,1139547611231781084),(1390,119861196963930),(1391,145657470096019569166547312004427082432546),(1392,486439342592876576),(1393,1053937981860438159),(1394,123616539322239865447612450),(1395,623996742129907791674471022648),(1396,1117021365884239977),(1400,1116991675178483832),(1401,114852565067372739238002739),(1402,1135026962529230864),(1403,1139544860908806301),(1404,102814740168732),(1405,1666466560019808338),(1406,963865987970179118),(1407,120960977551547),(1408,842273747042099354),(1409,414374600185864224),(1410,13355924648408021327914),(1411,76473745663674071132086487),(1412,1139544861848600780),(1413,12013617286),(1414,13651113095330339184727),(1415,8966135548799832473746),(1416,136903694680181),(1417,14020088509751536091181),(1418,15369437304),(1420,468418345470132256),(1421,124806650757288),(1422,118761684885575),(1423,8929206035155875692742),(1424,3800277003555106455577),(1425,788223404419432497),(1426,8412557571359201657000),(1427,1135041812513841332),(1428,1139536064882999453),(1429,9150404784419448447030),(1430,1094498968963571890),(1431,73450582456316567458594962),(1434,1062978719843696715),(1435,1099011914909573335),(1436,76473745663678469782593736),(1437,1094495120471548039),(1438,990912328102273181),(1439,1058466323049701515),(1441,1117005967486844960),(1442,500916249595990120877827675837286534676546),(1443,15052993575241854238749),(1445,102816283967635),(1446,120960977182803),(1448,846779546565165203),(1449,1117010918913048608),(1450,120406858768467),(1451,1396179110363332663),(1453,1630361895557636173),(1454,1094495120404078731),(1457,8929215044004330766538),(1459,12282052632),(1460,6641602578040793268257),(1462,1089975025887764626),(1463,73146911988722182323912850),(1464,8929066404872709161106),(1467,1441220604195176480),(1469,1121529911972421813),(1470,15680196381248863199246),(1473,1666466566462398514),(1474,1135024762164027481),(1475,1094477526137757862),(1476,927840490828922958),(1478,8486430115490425069607),(1480,1139547611231748280),(1481,10738679823),(1483,8633913996085943459883),(1484,1441220604195110944),(1485,9335174026259726770348),(1486,1139547609687875765),(1487,8043483057952845250653),(1488,5756041755717075517473),(1489,8929215044004330766411),(1491,522480785271013458),(1492,68915413320611903751454753),(1493,1139539913106366621),(1494,810742502202146832),(1495,1121523865061089449),(1496,1121523315305275561),(1497,1035926881885814886),(1498,9150620988537844391975),(1499,10738679943),(1500,175925887361056),(1501,1396148323769171987),(1502,4243233078744483184682),(1503,16711983320),(1504,827014676888993628745944915982),(1506,413),(1508,14942425704639981224002),(1510,175925887434799),(1512,206716307021912),(1513,321),(1514,103366643679389),(1516,15053106169082238533698),(1517,297140974715023048830978760738),(1518,423388397919535130),(1519,6863017558368784269427),(1520,10537279627),(1521,3758489632),(1522,103366643761309),(1524,411078048925814595148352666896638757109794),(1525,96218006036507),(1526,423388398120861725),(1527,1914089222441812010),(1528,7895994656711577985110),(1529,8486484108109022879815),(1530,563008783870836778),(1531,4125806661722910743014263376384913609589063714),(1532,381),(1533,68727262240828),(1534,32989308665882),(1535,8966135553199758000274),(1536,73450287285873046319087750),(1537,432),(1538,1396179110363324454),(1539,4026990624),(1540,32989040082969),(1542,309515236398254127625273671714),(1543,238048025960486),(1544,9297978718315480530976),(1546,9335174031210683146397),(1547,2434178864865653283477311055216692),(1548,544987235649708064),(1551,10470162465),(1553,1693419987324821559),(1554,13208332681419566997542),(1555,1053955570891857998),(1556,1117005969499996217),(1557,9150404814659709632569),(1558,123616354661145993307029538),(1559,114857251076358489888112700),(1560,1139540462795194525),(1563,1135035763588415581),(1564,76472970657206052846985384),(1565,108203104088588605979025455),(1566,9150639005135377129515),(1567,1117005967486820430),(1568,76473745668169972097417368),(1569,1116994972370542650),(1572,1135020366264770638),(1573,1135024764043100249),(1575,1035911484024758359),(1576,8043708236831480209423),(1577,1135035762783133774),(1578,7600761203479397761112),(1580,626472924476817994559859818664),(1581,1117012018358452376),(1583,9298212957725321977899),(1584,15052993573043434962969),(1586,846820508149126330986011484239),(1587,1053959970750283865),(1588,963872585039945786),(1589,963856092365529116),(1591,120407261847691),(1593,842273747645841542),(1596,9150548929847785488473),(1597,1117012562409136157),(1598,1504258906229694478),(1601,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8444c98c3912bd 0x1bc2ef80fb09f2 0x31621c0c6050012 0x257c17b83999636) (w 0xaa41c0857b085e 0x11cc5df88e7036e 0x1bc2ef80fb0202 0x1ac08d41018012)) (q (w 0x24453380650256 0x127c0dc83af0237 0xaa0dcc3bb076a 0x46c00182d1075e) (w 0x159c0dc8b91036a 0x1634015849f0462 0x131c1dd83b505a2 0xbdc58d81b708e6))) (q (q (w 0x1814108895f05e6 0x40415f80fb0b12 0xc03780090bbe 0x57c07f811e8057) (w 0x94c06280dd01be 0x13e41008993117e 0x181c29f872b0b0e 0x177c17c898508d6)) (q (w 0x15841348b1a818b 0x298c06282bf0b02 0x2ca42ef84c30e56 0x130423682f9130a) (w 0x3ec037802b0986 0x12448040098012 0x34c004402b9582 0x12600184048013)))) (q (q (q (w 0x13a2037c0030881 0xc27240c58006 0x3ee001890a81bb 0x122207fc0030915) (w 0xc24341018006 0x47e00184e68237 0x11120dcc00309c5 0xc22342018006)) (q (w 0x8c600184428423 0x2442134c0030919 0xc1e542a98006 0xea600183cc8703) (w 0x29b21d7c003079d 0xc4c443c38006 0xf3600184ca8797 0x24121e7c00314d5))) (q (q (w 0xc47544058006 0x10d60018a8a8817 0x2aa221cc00311ad 0xc4b5443b8006) (w 0x110e00187628883 0x1af2222c0030ead 0xc1a144478006 0x11b600188e28687)) (q (w 0x1b1a23ec0030ab9 0xc47744838006 0x12260018ba6890f 0x10a2245c0031351) (w 0xc39b44298006 0x13060018bf4891b 0x1fca0ebc00303ad 0xc4c544c58006))))) (q (q (q (q (w 0x132e0018bec8993 0x184a269c0031779 0xc4b644e38006 0x139e001893a89cb) (w 0x2a32274c00317b9 0xc17e455d8006 0x15ee0018c1885fb 0x1a522cfc003149d)) (q (w 0xc46e45b98006 0x16fe0018ae68b77 0x2b1a041c0030105 0xc63245d78006) (w 0x73600181cc8c07 0x2afa302c0030ea5 0xc62a46138006 0x18b600188e08c37))) (q (q (w 0x1bba033c00300cd 0xc05d46318006 0x198e0018ab68177 0x23e21a2c0030689) (w 0xc46346678006 0x4e600181388ce7 0x802001c00308b9 0xcdc108445d8db2)) (q (w 0xddc5e0886e8cf3 0x168c0f88a7e8d23 0x119435a46938b4a 0x16441ea469588c2) (w 0x2ec41a6852a8d43 0xeac2d1434d8a82 0xfac3768721023e 0x1b164ff85a08d7b)))) (q (q (q (w 0x1b1e1ee84a3023d 0x7640888b010425 0x8260d282088dbf 0x2f6431d8a891529) (w 0x71c5cc88ae8dc3 0x1bbe0d58a7e8dc7 0x15bc30a86291151 0x2fa2386c49f05a2)) (q (w 0xb4c18542098412 0x71431b8163051a 0x82c0bd8181037e 0x18de353896f041a) (w 0x1c5603580650d65 0x1aca38bcbc50dd9 0x1c9605c80bd17c2 0x5143d387c50f0a))) (q (q (w 0x1aca394c143027a 0x1cd605e872d8172 0x396090836501c9 0xc2a1b2c1090e71) (w 0x71c220473797a6 0x1d4e1768bb88e73 0x4e23abc1490f89 0x68c5444139827a)) (q (w 0x2d2a0d1c311061a 0x43c4054759849a 0xc0408e849a821f 0x93c27c868117fe) (w 0x162c24946819582 0x5ac0cf449387b2 0x2c8a0cfcac915b2 0x2c1c473475d82f2)))))) (q (q (q (q (q (w 0xffc0dd46218c42 0x25c5ce89808ebf 0x1d962c584f88ec7 0x181a3dac28b13ad) (w 0x4243f747cd9386 0x4061ff81008fbf 0x8423f7c9750c4d 0x24d408f47f387fe)) (q (w 0x20261ed87a89007 0x1694423cbc50e41 0x22fe10e8b189173 0x10e2199c3330a31) (w 0x26d42fc48c18db2 0x10122fcc43b17c6 0x1b6410848c7847e 0x235e3458c0291a7))) (q (q (w 0xe0246dc21d17c5 0x1c7c21a46918d22 0x237649c843a8e3f 0x1272470c21b0571) (w 0x2e449648e3871e 0x1e6c472c0bd17c2 0x23ae09e87b90286 0x23ae47581450ef1)) (q (w 0xd1a477c0f7012d 0x21d21a3c21b0d4e 0x2bfc17c8867094a 0x1be2092c49f024a) (w 0x494475811f068e 0x114023885507ce 0x2f449680770082 0x2e447281310ef2)))) (q (q (q (w 0x24244028147012e 0x129406e404191de 0x4860588120808f 0x2ae2092c8eb0f51) (w 0xbdc3e8434784de 0x23be2b7857110ea 0xa2c47789e50621 0x181c30589810a5a)) (q (w 0x8ba478c8eb036e 0x260247cc16d02e2 0x15c447788751292 0x2b3415648ef8ade) (w 0x2416389843a91f7 0x92c16381bd0aa6 0x13dc43788ef09da 0x13de04f816d1532))) (q (q (w 0x2a6427b8521068d 0x23ac2cf4347813e 0x13de1688591100a 0xfb42b882eb0dc1) (w 0x21d422880c50786 0x1d441458b910c1e 0x2f145f186a70dda 0x1624437859f1806)) (q (w 0x21143ed8869043a 0x1a842a081a111d6 0x168438585548343 0xb9c4da828f0c76) (w 0x13142cf843b17c6 0x2b341b44555843a 0x177c435870b91ce 0x242447d88f09213))))) (q (q (q (q (w 0x177c49787d10772 0x21bc477855510ea 0x27c402821d0b12 0x207447587db10d2) (w 0x13dc2f8851110d6 0xd1c0d0898103c6 0x15ec40241a18b22 0x21cc40e88eb0b22)) (q (w 0x23b421d41a18342 0x122a27bc51b068f 0x15ac3cd4555843a 0x4c22b5c21d11d6) (w 0x2e40a580bd0fba 0x49625381248fbb 0x239c35389731205 0x131408f88750df2))) (q (q (w 0x179447e886f093e 0x2f4070892d0b16 0x494433810d0262 0x1de41f8805d10aa) (w 0x10405c87b90fba 0x60c475821d0ad6 0x27c02d8805103a 0x49656688e68083)) (q (w 0x13922b5cc61023d 0x201440e88ef843a 0xb442cf40418082 0x246a47dc8eb11e3) (w 0x1bb45ea87eb0b1e 0x21b44758bc511f6 0x23ee020809f100a 0x194408a805d0109)))) (q (q (q (w 0x300c2cf87a910aa 0x1ee43bc83f10b1e 0x15543cd81470296 0x23ec402821d11d6) (w 0x106020886d103a 0x95a042c29117c5 0xfc408f40ad815a 0x201447588da822b)) (q (w 0x300a020c0410516 0x20741458555981e 0x23ee1f280c48ca3 0x16a2484c8eb08a2) (w 0x239c30788750a5a 0x2f1437687211212 0x164c2c6885510de 0x21c4328855512e6))) (q (q (w 0x102328c041103a 0xc0c362490b8b1a 0x15c430585c90c32 0x25cc145890b10de) (w 0x21d45e287510e42 0x127c1c28b3c8d8b 0x73406e88670f72 0x2b344848855008e)) (q (w 0x27c43a86c508a2 0x1e6c4b9886b11d6 0x2f14376881d0522 0x7362c98854808f) (w 0x102362c0411212 0x247443649098b26 0xbdc4578763090e 0x7bc37e86290e3a))))))) (q (q (q (q (q (q (w 0xd5455585a50ade 0xf94062846906ba 0x12b4258890910aa 0x1f6c434809f093e) (w 0xa3414988eb108a 0x11c36286110e42 0x1e6c3288bc50dda 0x11e4b9881d0522)) (q (w 0x23ac02383410399 0x1ee45e286ed0082 0x21542968366808f 0x23943bc85930c1e) (w 0x1bb439086c5008e 0x25cc148879b178a 0x1554020881d0516 0x12cc3b44047903a))) (q (q (w 0x17720e6c7b910ea 0x2474438886d09de 0xbcc362898111ce 0x23940e6861105ee) (w 0x1bf43cd87790e7e 0xa4c14682790452 0xc3c14589730522 0x21a404f82d1061a)) (q (w 0x11c40e88eb0fb6 0x1d44376869d0a96 0xb720f7c18d0e66 0x24742c3886d0b92) (w 0x21c20b5c54b02d6 0x166c08f436797e2 0x18a413c849f17c6 0x154c4c0856f02d6)))) (q (q (q (w 0x23ac05481bd03a6 0x1c4c0238041103a 0x27c0c687330876 0x2e6a0b5c8710d8a) (w 0xd9c0b544b182e2 0x5ae2a584b10082 0x1b5c20b84910d31 0x13e42e087070556)) (q (w 0x684473892f0bbe 0x10443586c502d6 0x1ea2020c09f0a96 0x18ec3578b4707d6) (w 0x117c23182e502c6 0xd1418682270446 0x21a4439897304e2 0x207447588450fb6))) (q (q (w 0x6862b5895482d7 0xaae1f684650189 0xb9431d81a1168e 0x122c18682270446) (w 0x5ac020879b0522 0x23ac42287db10d2 0x7bc376869d103a 0xbbc12e84048083)) (q (w 0x122c18682270446 0x1ee4472879b0522 0x23ac3ed88690082 0x1a7404f82af103a) (w 0x278c08a40418c22 0x1043bc822907e2 0x7bc39086ed11d6 0x27e11489d48083))))) (q (q (q (q (w 0x88c0d082ab0dc1 0xa4424581a3044e 0x27c3bc88e50f36 0x10443a81cd0ae2) (w 0x23ac42287db10d2 0x1a742a58047103a 0x2f143a887210dda 0x11e16882b88083)) (q (w 0x106020890b10dd 0x10bc24880ab082d 0x5ae22886128157 0x209c1ff837704d1) (w 0x18720d0c81f1036 0xe7c1bf41a397f2 0x114c22a86b4839b 0x20ac4fe882483df))) (q (q (w 0xaae46e86d284d3 0xb961f183df0d69 0x9a21b3c4b30f51 0x8a415c42698b06) (w 0xcdc22e843887bf 0x68e16c81a287c7 0x147a22eca3d00dd 0x19a2b5c4f3030a)) (q (w 0x24142ab461d8b22 0x1a66149883e8ca3 0x1b161b281db16dd 0xc5418c85511099) (w 0x186421585d88da7 0x2f143a882d90346 0x18fe31f8ad48daf 0x20f445081c709c5)))) (q (q (q (w 0x18fe31f8bb88dc3 0x2f923b1c21d0b49 0x12c028476985f2 0x2a1a028c2cb0152) (w 0x76c34347b985f2 0x1a1e148827e83b7 0x1f6e24d89d90939 0x215240ec3e50989)) (q (w 0x218442f885d067e 0x17b41b4433f90ae 0x10b6216860a8bdb 0x8c2426cb270832) (w 0x6344b183c316aa 0x21ce10e8a2690df 0x3144ef852d0ec5 0x1fce19b87f291cb))) (q (q (w 0x7de04681f703c1 0x21f2482c0cf18e5 0x201a16ec87f05ba 0x2014407880d09aa) (w 0xf6c47244d59022 0xb44165804d07b2 0x24cc390821d0572 0x4c40998439178a)) (q (w 0x2fc142810900ee 0x34c48280050336 0x4c4099846c900b 0x201e1ed810900ee) (w 0xf6402688f100a1 0x4c40998249100e 0x183c096810900ee 0xa1c2c984d5100a)))))) (q (q (q (q (q (w 0x141428235049e 0x175a028c0d3120a 0x1d8a26ac48309b6 0xcac1c483d907b6) (w 0x312c3ef87070a8a 0x1c84228807709aa 0x4b42968c67178a 0x1144307850b000a)) (q (w 0x2fc14284511622 0x2bf402880d3120a 0x164c05f80d300a2 0x16a462540518b1e) (w 0xe2642389bf18ce 0x19dc1c487710ab1 0x1d2411981d50a5a 0x142ca834d0fbe))) (q (q (w 0x14427a80bf01a6 0x9241428287120a 0x1da40a74051849e 0x1d240d9822d0466) (w 0x84c2af81b383f6 0x1440ec80750cca 0xa1c1428249049e 0x241408480bf000a)) (q (w 0x142c23d860c80a3 0x144191850f0652 0x14605f80d3050a 0x8b62da83ff05b9) (w 0x167a119c60310ad 0xb760ed82d10d72 0xb742cf81331481 0x76c168810907aa)))) (q (q (q (w 0x241405f80510b1a 0x21342f689e680a3 0x26cc429834d0fbe 0xa1c1428249049a) (w 0x1a5c27a80bf000a 0x34c2f285430212 0xa1e4828051049e 0x26cc14381b30dbd)) (q (w 0x145c15e86e90262 0x34c05f810900a2 0xa14124824d049e 0x106a028c905000a) (w 0xfc30581b38862 0x140888668807f 0x1eac10e87268493 0xf944df424d8f4a))) (q (q (w 0xaf61ad86ee850f 0x4c216ec4590401 0x66a1a6c04d0d02 0xfdc037419b8896) (w 0x1d640fa88c280df 0x2404461815c8713 0xe241608a688897 0xb060058759014e)) (q (w 0x43406780d31801 0xbdc17a867d0212 0xbd6160824f02e2 0x6243888aa50339) (w 0xd320c4c16d04e6 0x291c1278365008a 0x26fc6138342808b 0x8744d188650eee))))) (q (q (q (q (w 0x76402283d50b1e 0x291c0ae836517c2 0xbd4160830101ee 0x33c0c480bf01a6) (w 0x4d42cf4273849e 0x163c1ea87b70f32 0xbe405f82d10b22 0x1140ae427384e6)) (q (w 0x4346004045948e 0x62413980450212 0xb0412780cf01a6 0x33c225404585ea) (w 0x2af2022c0450056 0x115c46a41898976 0xc842f387ee84e7 0xbd622b80dc8583))) (q (q (w 0x2aba144c0510511 0xcdc03742498492 0x644152828880df 0xd3663786ea8687) (w 0x2d9a1c4c5df0b81 0xac22544d5943e 0xb0619482c08897 0x43a1c6c6850719)) (q (w 0x3043ee410f8016 0x7761c581dc89eb 0x1bea1c5c1550cd9 0xc5c35545178212) (w 0x151600586c48a87 0x66a2acc1e90dc5 0x17c4033419b8046 0x151e15185468b6b)))) (q (q (q (w 0x16fa05dc5f10175 0x150427c45bf8be2 0xbdc1798b1a8bdb 0x122334c6270c07) (w 0xb8458940498b06 0x223c004862285c3 0x219a336c50f0a1a 0x19de34883a917e6)) (q (w 0x111233ec1790511 0x31aa222c3e50ae2 0x1a062368c4b06ce 0xe5a342cb7d0875) (w 0x8b44cf4397875a 0x1e72116c71f0e62 0x47c22c8c4b094a 0x20fa1d6c43d018a))) (q (q (w 0x220a348c795053e 0x12942eb4697937a 0x2b6c0ff87488d57 0x17e2362c993125e) (w 0x1a6440b46df8452 0x1b8e33188628d33 0x7fe49781ff15b5 0x1e644318c3f1399)) (q (w 0x129443246e990ba 0x206c24587988df7 0x1ecc17688408e23 0x1bec42b47279342) (w 0x1bf414d83108df7 0x11a435786b502c6 0x126c040849c8e93 0x1d660a0846c8103)))))))) (q (q (q (q (q (q (q (w 0x2c2c05181610b8d 0x103c56783950932 0xc54223439591e6 0x2a7a3b1c8b30742) (w 0x42c0b447dd828e 0xe2a3f7c131017a 0xadc15a803b03ca 0x45e1ac811683cb)) (q (w 0x1dda402c8c11409 0x1dde3b9878109ce 0x201e41389f91145 0x1eda0dbc5df036d) (w 0x71c42f480d85ae 0x211e0db8398901f 0x168a426c3e914dd 0x6428c4853843a))) (q (q (w 0x219e51280088033 0xa3c48b827b0c69 0xe9c2a8427b851a 0x69428d439f873e) (w 0x9bc1cc41a58356 0x24bc47381b7177e 0x1a7413c891484df 0x71c5e281d709c6)) (q (w 0x4f43c5488f85b2 0x20ec27788389183 0x1ffe3ff882691cb 0x23fa480c45708d9) (w 0x7fc1374905838e 0x1c2e2ef870a84df 0x2a7a3acc3e70eb1 0x1afc1bf4909803e)))) (q (q (q (w 0xdfe28283a303e2 0x1f020f9c1f303ed 0x21a20fbc89f05da 0x140443b888d161a) (w 0x164c1ea43a38a0e 0x8b611684348d7f 0xa22434c8b117c5 0x87431648778042)) (q (w 0x29a40538bfe8c5b 0x28c47148b1849e 0x166c0d1490b814e 0x1352486c6dd0f52) (w 0x126c3b844d58286 0x17e42364911893e 0x115c04145f9843a 0x102c2128616922f))) (q (q (w 0xc2c54486b50baa 0x14e45e287510d3a 0x14e65e287210b42 0x1756481893511f5) (w 0x185e06880cb0d81 0x2c3c59b86f70595 0x4237bc40f0932 0x32c06889910282)) (q (w 0x1bb44cb88b28283 0x170c20984789237 0x1e22209c5df0712 0x104c49744798452) (w 0x24a626489428827 0x16ac36bc73f0dad 0x3c42a9847d0dfa 0x190c21d87130ae2))))) (q (q (q (q (w 0x24c616c8bfb1806 0x168236bc6fd0dad 0x11f449885ab182e 0x1c4c4da80f10aa6) (w 0x10ac60186430876 0x68c1d282d917f6 0xd6c56f40f18ae2 0x168414783a501e2)) (q (w 0x10ec4da8915098a 0x2fec2158c030d4e 0x3c62b881a305b2 0x153c459858f10c5) (w 0x804203454f8d96 0x16dc4b384810132 0xd74298889d0a9e 0x224442886b506ae))) (q (q (w 0x10ec38984390db2 0x2fec21584350e62 0x20fc2b881a305b2 0x13bc53f43578da2) (w 0x16741ab831b16b6 0x1bf40d1843b0e26 0x88c41f85710dae 0xc6e44882270fea)) (q (w 0xc6c24182e50589 0x1b5c1ea823f141a 0x3c410e89310dfa 0x190c44888510fea) (w 0xb645fd842b1806 0x20fc45185710346 0xa3411b827c81e3 0x20fc601868b01e2)))) (q (q (q (w 0x4c408486b281e3 0x68e05c8715017a 0xa7c0a188db1021 0x5243d742c58f4e) (w 0x12fc59e42e58206 0x1f1441e88a90722 0xba416a82eb0d66 0x1d2443080cf019a)) (q (w 0x1af41f2882910e2 0x11844e384650d3a 0x2f143d4848b052e 0x87446d859f0786) (w 0x2044446884f0fe2 0x33616287a70286 0x5e445482050c4d 0x2e6441482d10516))) (q (q (w 0x122c18783110dc2 0x204460186a70286 0x2d441244205855e 0x218427180cf037a) (w 0x1c341448ad502f2 0x26d4168821d093e 0x2182124c8110876 0x18ec34a86630b16)) (q (w 0x92441e820505aa 0xa2c14d82971052 0x167c5e2848b0d7a 0x213c3f8821d11b6) (w 0x1e9c0a18811111a 0x33424f82c5114e 0x204414888da819b 0x2482102c7a70286)))))) (q (q (q (q (q (w 0xb540f3883d0cfa 0x229c35a863b0493 0x1284251894f07da 0xa2c14d829f052e) (w 0x167c1e1843b08da 0x223442787f111b6 0xb1643f81431022 0x1a7435e82490e91)) (q (w 0x2f141458297129e 0x87446d859f0876 0x2044446884f0fe2 0x229c23284610286) (w 0x1e9c16289c708ce 0x3361028829019a 0x11b425083e10d69 0x24cc36386950786))) (q (q (w 0xa6c5f142058872 0x1c9406642198432 0x2f4637872c8493 0x2f52162c0cd0296) (w 0xbb441e87c5028e 0xc6e06682d105b2 0x9241abc8e10f09 0xae2203c7291022)) (q (w 0x101a230c7290636 0xb141ab44078636 0xb1618d87291022 0xd9c6038659022d) (w 0x3ac25984390c26 0x1e140a581a3107a 0xb1443f84610436 0x1fc418d84070f8a)))) (q (q (q (w 0x1ca4408888d109e 0x1ca42cf40eb819a 0x284c45441179022 0x127c08b82d101d6) (w 0x115c060887081d7 0x9240d189a6858b 0x33608b80cd0296 0x1ea439080eb10a5)) (q (w 0x3343c283f1178a 0x1634066c8110e52 0x45e07a866481d7 0x68e06681470e6a) (w 0x271c2c9866310c1 0x1ca406680d110e2 0x164c06642498e6a 0x129c3ab8a0a8637))) (q (q (w 0xf0c3ac887f0f0a 0x271c18d8861021e 0x1acc08280cb10e2 0x1cd407587a70492) (w 0x19a087c729019a 0x16445b882cf00a2 0x764084800b000a 0x202a087c0cd021e)) (q (w 0xd9a124c6b30146 0x68c3d3435787ca 0x2a7c102887e880f 0x1bf43c2814900e2) (w 0x1fc41488be30452 0x269c066888d109e 0x21844d38407055e 0x9a203c2af0636))))) (q (q (q (q (w 0x36c06c887108b6 0x191c000809501a6 0x8a41138163048e 0x97444687f10606) (w 0x19e443840019052 0xa6c12380d30136 0x68c3d3800117c6 0xb544d3865512c6)) (q (w 0x9742038829031a 0xc6c1578861111a 0x6220855d1136 0x132a013c4811165) (w 0x29dc58f4095827a 0x16442c9870710c2 0x21c4453847f019a 0x68c3d389c708ce))) (q (q (w 0x22a43e280eb1142 0x10ec49c84a5094e 0x1ca423687a908a2 0x940de821281b3) (w 0x42c41e86b30002 0x39c39480cd15fe 0xdbc02d8a7d0936 0x24e419688b50752)) (q (w 0x1ca43d4849f0876 0x2aaa000c0d910fe 0x15cc2218b5b0a26 0x2bc11e809c804b) (w 0x924019862f01d2 0x12d406980d11052 0xd5419d84691306 0x1094446884f0fe2)))) (q (q (q (w 0x21c4430887f0c22 0x92204ec10f107a 0xdbc24d80d10216 0x113c1fb809d116a) (w 0x114460188710002 0x942f8849f08da 0x164444d859310c2 0x228406680d910fe)) (q (w 0x24e438987290f52 0x65e287210876 0x421e8ba30de9 0x164c44d870710c2) (w 0x10ec49c80cd0b22 0x1ea424f846d08a2 0x606c887f0e52 0x229c23382c50f4d))) (q (q (w 0x4012c72908da 0x2fec1328c068003 0x2f6404ec6fd1512 0x213c3d4846d06ba) (w 0x1c8451384830352 0x228400088a9178a 0x3ac3f8888d0e52 0x183c29685a48003)) (q (w 0x945f1828b042a 0x11b42288001042a 0x65e287210e52 0x3341f2859310c1) (w 0x23741e440018002 0x2be2fa8c06804b 0x23b4516859909c5 0x1cf412f40cd8876))))))) (q (q (q (q (q (q (w 0x13f459b800881b3 0x236426b40db8b26 0x13841b888b281d3 0xcdc1f1821108aa) (w 0x3ae21c86d90d96 0x272c03083390751 0x138422984dd0236 0x184075410f88aa)) (q (w 0x10e436584e106c2 0x9e01381b88347 0xebc1bb856b06e1 0x137c4c186610ece) (w 0x23b401383e107ba 0x10e421d86e51266 0x9e19b83f907fe 0x3cc3c7801301d5))) (q (q (w 0x1e7c3c681171416 0x4e09986b91182 0x1e4421c86cb004d 0x1e7c3cb878d0026) (w 0x3445f08952804f 0x9c0d4c79b01d7 0x1e6a013c6b91182 0x4cc08b80131322)) (q (w 0x68c0d440139182 0x1e3401380130f22 0x4e35c88c10f3e 0x9e35c80eb1181) (w 0x3bc31b83070ab9 0x6e2077c05f038a 0x266a0d1c4a307ba 0x3dc5db86e71226)))) (q (q (q (w 0x1e3410180ef1906 0x3be099879f0f2e 0x28f407785910f21 0xcbc19c843f0346) (w 0x10041fb879f0f1a 0x3fa077c3ff0002 0x22cc1d784df006a 0x281c22e41a386f2)) (q (w 0x22cc1f083dd09c2 0xddc2c487a48353 0x193c07781a30352 0x1bb436586d90dca) (w 0x1e4c6018bc50872 0x1e8c460879f0f1a 0x4e013879b0026 0x9e06780c90be5))) (q (q (w 0x1b64372810f0461 0x1e3c21c80930d96 0x3ac098879b00d6 0x282c3c8879f0f1a) (w 0x1e6a049cbe10266 0x1b6426e80eb0462 0x24c07384390376 0x1ae446080270026)) (q (w 0x24e15f80008027 0x1e443d1821d1209 0x162c2c9858f0f4a 0x25bc0e780f71906) (w 0x1e4c00987991806 0x4e35c88c1004e 0x4c3ce80f9039d 0x1e8a077c6b91182))))) (q (q (q (q (w 0x13844dd85890d0a 0x43e05387990f36 0x1e8a0d1c80b0f1d 0x43c0d1858907c6) (w 0x3bc3c787990f36 0x193c4848a9f00b6 0x3e409986b9004e 0x3ac009879d1182)) (q (w 0x2013c6b91182 0x171c00040ef965a 0x68e0ab82b4821f 0xfdc27685af021d) (w 0x8f649280008353 0x2972123c00915b5 0x42c33241dd83ba 0xa6e46b82808493))) (q (q (w 0x193c0a583df0f0d 0x3042c18404857f 0x8d4523882b057e 0x199416582d1059e) (w 0x1b445d42bf8cd6 0x63c15c82150426 0x7ec010821280db 0x263c036418f80f2)) (q (w 0x244c03c818f15e2 0x26dc16582d1057e 0x33c5b6406d859e 0x63e165800700da) (w 0x187450a41fb9616 0xb3c03681fb031e 0x6ec3a88af280db 0x30ba0c7cbc517fa)))) (q (q (q (w 0x50c01341fb86ea 0x20ec40e882e857f 0xa340f242c59082 0x2e320d3c1a7047e) (w 0x1fba0f2c57d00ba 0x103c00043078172 0x92e12580008637 0x2197c5c30001)) (q (w 0x171400043398b82 0xdc648980008677 0x106a12bc5a704ad 0x177c00043798b4e) (w 0xf762068000875f 0x10721f0c5a70831 0x105400043e38b4e 0x93e127800087f3))) (q (q (w 0x2200c5e10001 0x944000425384a6 0x101e512800084a3 0x13ea206c5a71421) (w 0x169c2f5440f8b4e 0x10662d38a3e882b 0x220dca610001 0x2ac4000441d8e96)) (q (w 0x113e56d8000887f 0x222dca4d0001 0x22b4000445d94be 0x1196583800088c3) (w 0x286a233c5a716c5 0x23c00044cb8b4e 0x3f607e8000811f 0x2270cb2f0001)))))) (q (q (q (q (q (w 0x169c50a44fb9532 0x10de2d384368a27 0x22a7ca850001 0x17bc000455d9326) (w 0x167659d80008ad7 0x19022d5cb370001 0x2a4c00045af8b4e 0x170e5c380008b83)) (q (w 0x22e2c7d10001 0x2dec00045c79722 0x17865ae80008bbf 0x22f5cb390001) (w 0x1f94000436386c6 0x17ce49780008bdf 0x230ec8e70001 0x2ffc00046418e56))) (q (q (w 0x195652c80008c8f 0x16fa054c5a70151 0x169c12c45bf8b4e 0x1966511800084b3) (w 0x20c5c5a70315 0x169c28b42db85b6 0x17962d385e48a2f 0x2004c0090001)) (q (w 0xac000466b91e6 0x19e660a80008057 0x233ec8870001 0x1b9c00040e381c6) (w 0x1ace40980008d2b 0x2592368c5a70e01 0x3c00046e18b4e 0xe261c48000801f)))) (q (q (q (w 0x2373c99d0001 0x49400046218c42 0x15162d38544824b 0x2380c5a71579) (w 0x169c01f4045808a 0xcfe2d3833e807f 0x622225c44b0001 0x169c5b841898b4e)) (q (w 0x1c564bf80008e1b 0x2020d9c5a70365 0x7fc00040818b4e 0xe661cc800083ff) (w 0x2392c8470001 0x219c0004395872a 0x1b1636280008e53 0x20dbc1b70001))) (q (q (w 0x1c2c00044138826 0x8b62d3822c8e17 0x21d1c5a70745 0x169c056426f84de) (w 0x169e4588000815b 0x237bc6f70001 0x91c00040db81b6 0x62f18000848f)) (q (w 0x58c29e81e911fd 0xeac1ae86af0e12 0x26d44a788530b4a 0x87444888510fea) (w 0xeae292860e83d3 0x14962a781950595 0x301a074c4a901d1 0x26445408291026a))))) (q (q (q (q (w 0x4241688af901a6 0x6540af82c701a2 0x4d608480d1020a 0xace06580d10566) (w 0x12a606580d312d1 0x4740cf861f01b5 0x1d4068831b13ce 0xb3c06985130cca)) (q (w 0x4d415981d90596 0x4cc10a82b881b7 0xa041ef87728a7b 0x84c0bc818d0c7a) (w 0x1d40cf8be10a7a 0xb3c11a86650266 0x34c0ec82cb05a2 0x84e06881350566))) (q (q (w 0x6b43108583180d 0x164c33684fd001a 0x144c33281330182 0x1d416880db136e) (w 0xb2c10982f701a6 0x3609a82b303b2 0x36e21d84ef17dd 0x220209ac85d10be)) (q (w 0x121c41c41ad88ae 0x99c38f42139076 0x300c321823b0cbe 0x168c15e85a08567) (w 0x14f60b68546857b 0x20ec41c8c3b102d 0x153e1f6895c8a8f 0x4a2f1c49f0785)))) (q (q (q (w 0x1cec2ee40138286 0x1996331882e8c3f 0x1ce2384c6631035 0x160c1e7472b847e) (w 0x1cc62c683d48e5b 0x1ec409e84510bc5 0x5ae0b587b08bc7 0x104412b85850c51)) (q (w 0x208c23584cb173a 0xf0a208c3d511e2 0x1144208881f094e 0x1e4c09b800d0bc6) (w 0x20b2265c7b108e6 0x1e4c09b84cb0c26 0x4de22887b108e6 0x198c265c58f1035))) (q (q (w 0x160c001458588a2 0x20ac2288823119e 0xc7c192875a8007 0x5ac41680030e6b) (w 0x1ec42f18137027a 0xa64256854e8007 0x301c17e83c308da 0x20643e788211056)) (q (w 0x4f440b82d708a2 0xa5c2a741378f62 0x208460382fd08da 0xb5c22888190f9e) (w 0x1ec440b84ad027a 0xc09b84730f26 0x1ec4228813d0786 0x114409e86128007))))))))) (q (q (q (q (q (q (q (q (w 0xc7c62d41378f62 0x166c023862882d7 0x1ffc1b785510ade 0x2b44190858f08ce) (w 0x1c4c41387011046 0xba415c42978876 0xa7414c854f0c76 0x162c14b882b068a)) (q (w 0x23ec1f6881b168e 0x20643e78821018a 0x12b424f800308a2 0x1c5c3d884a7103e) (w 0xf0a001c7b1027a 0xc22887b1027a 0xc09b882c8007 0x1144396882a8007))) (q (q (w 0xb545728be2826f 0x173c05785f50d6a 0x14c4fd40af8b9a 0x4844b440538116) (w 0x21c032806b03da 0x2f40f640878262 0x27ea029c053010e 0x27d2029c05300ca)) (q (w 0xb40f680550166 0xcea014c0530052 0x12943d44053846a 0x7b60d58c0c810f) (w 0x1f1a14bc21b09cd 0x4f43d94299827a 0x20fc482889c85d3 0x240463d87c685fb)))) (q (q (q (w 0x162c004433b8f52 0x281407d877a895b 0x1f0207dc6d91266 0x17242d5459b827a) (w 0x20943aa88d509da 0x208c230867d065a 0x162446782688b9b 0x208c25b84bb0b9a)) (q (w 0x1bc446286ed117a 0x20ac08c849f01ba 0x138405280ee81bb 0x11ac024882a84d3) (w 0x172408c8451119e 0x237c27c88230b56 0x12618d8499093e 0x4641f2891b023d))) (q (q (w 0x118407e832d1036 0xcac24f836f0092 0x106c24c840711be 0x12641184f90636) (w 0x3f6134831b13cd 0x19f44b48b3f0091 0xc6c46f846b0b3a 0x208c13480ef04a6)) (q (w 0x12de08682688837 0x114429580dd0091 0xd8c2ce80210046 0xc6c22d841b083a) (w 0x25a42f086f68093 0x3bc129841b0092 0x3f425b845b04d2 0x34408389688093))))) (q (q (q (q (w 0xc6c33584990096 0xadc2e4805281bb 0x46440b82e30c62 0x1ca4073810d105a) (w 0x12e44ba874f0f62 0x1be4321849f0636 0x206c41180dd11f6 0x2d0a029c11908a2)) (q (w 0x11c4237849f0232 0x1d92029c0dd00a6 0x14e02480530b1e 0x242c07ec10b12d1) (w 0xc6c1a484f911c6 0xb8e029859d0092 0x159439480a301f9 0x1184171852709f2))) (q (q (w 0x12406e80530b3a 0x1ff408c84c88093 0x12f459e8817105a 0x8c2029c3850006) (w 0xc500881f169a 0x114408c83c3093e 0x11ac020818d12c6 0x4642c240dd9046)) (q (w 0xf942c5881a81fb 0xb8e08c845108da 0xfee1fd842b0911 0x12d435783ff01b1) (w 0xfb417187ff07f6 0xc08988191042 0x46423683c3074a 0x17c40c6873308a2)))) (q (q (q (w 0x374411846b0082 0xd6c19940d981fa 0x14d4170824481bb 0x16cc2fd825b0806) (w 0x2cac1e7867f0912 0xfec06e84b50d5e 0x1f3c41088250ffe 0xe9400181131032)) (q (w 0x114408c846d0786 0x6343998a29118a 0x209c415843512f6 0x114408c866281bb) (w 0x189c1368414848b 0x127c00186bb0f72 0x233c402804084b7 0x114406c88230b06))) (q (q (w 0xd6c057426d903e 0x208413686050816 0x128c23688190f9e 0x20b412d88171056) (w 0x11441e180d91402 0x12d2057c81f0232 0x160c4e7860506b6 0x44c40c8821026e)) (q (w 0xe940c688c50006 0x46422883c308da 0x162c06e41379056 0x2bc23f83c10996) (w 0x1bc24c40dd81b2 0x37440d80fd104a 0x127c41188cf0082 0x258c08c84510786)))))) (q (q (q (q (q (w 0x2bc00180f9031a 0x2bc23f80d9026e 0x6ac13082ee80df 0x240c5dc862d03e2) (w 0x1be435383e515aa 0x2be47d86f3136a 0x207c0c482451035 0x20b42288041100a)) (q (w 0x3f43ff40d980de 0x3745d581dc81bb 0x10ac21085b109da 0x44c40c8821096a) (w 0x1bc00184c3073a 0x11441e1882d08fe 0xfb40c687330232 0x37608c845108da))) (q (q (w 0xc261814d0051 0x1dca014c06f02d6 0xa6236802907e2 0x249a09bc11908a2) (w 0xfbc25087330902 0x11b41e1818d0ca2 0x46440c88210ffe 0x2664246414d904e)) (q (w 0x206c1f3805d018a 0x4645cb814d0b1e 0x24cc1e6414d8ffa 0xb4410d830f0d4a) (w 0x130c08c857f0c52 0x20b43fe839d029a 0x1ffc328414d8be2 0xe1c4138b9701fa)))) (q (q (q (w 0x3f63fe806f06de 0x15fc4138b9701b5 0x163c1df88250ade 0xf6c1f2881b01fa) (w 0x11440a6877300ae 0x130c06e881f026e 0x1bc3fe882d0006 0x37608c845108da)) (q (w 0x4643e78821015d 0x12042a840af855e 0xf0c21a870f0912 0x172408c8411103e) (w 0x163c3ff88270ade 0x1ff457b80af1036 0x15fc06c84510226 0x130c06e82f90c52))) (q (q (w 0xa4037882d0006 0xa608c8451105a 0x184403780530e11 0x4640148a01103e) (w 0x1cd40f5402988a2 0x1dcc3ac86c880a7 0x11cc3c984510292 0xc037802900a6)) (q (w 0x14c08b84a880a7 0x14e014800301a2 0x11ec0a3811713dd 0xc9418f800300a6) (w 0x1c22001c02900de 0x42428940298232 0x1be0a2801080a7 0xc32057c2d517ed))))) (q (q (q (q (w 0x234c21c40d98526 0x319c2eb8c4a81bb 0x207c26c827e81fb 0x20b434387aa826f) (w 0x41c08587d4829b 0x5ae5fc8a20820f 0x2f320c4c57101b5 0xf5412c869d0516)) (q (w 0x5bc2c68589178a 0x1cc444541dd82ea 0x91625f82fe83d7 0x28c212dc28b1629) (w 0x9b60ba871504aa 0x50c41180bf0f41 0xf540eb82b9047e 0x12b40eb888a855f))) (q (q (w 0xb4417f84bf011e 0x5d41ea8623130a 0xca40b9850f0a12 0x1c5411a88370a1a) (w 0x12fc336808e85c3 0x164c311898505fe 0x5cc287850902ea 0x23e170850d0652)) (q (w 0xb8614984570689 0x5d44c2824512c1 0x3e4505424582e6 0x4f40a287bf175a) (w 0x5cc0ba816f0266 0xbe6060801285c7 0x30aa17fc49f0681 0x222c14581dd1366)))) (q (q (q (w 0xf5410e82af0e6e 0x20dc0b9817502de 0x23e4c282d1011e 0x1ea415582f910d5) (w 0x222c42d8bb307ca 0x23c2c685930b22 0x2584122849f10f2 0x23e0b9816f02ea)) (q (w 0x96a0eec1430695 0x208c0ee8b7701b2 0x23c3fd82d901a6 0x5cc41b8bc50d3a) (w 0x2f6206cc17502de 0x13fc2b8809d1536 0x91611388490fc6 0xf54122858d1115))) (q (q (w 0x20dc48684c91732 0x5cc0b7808f0ff6 0x2fac0c7424582ea 0x1c43ee8879094a) (w 0x4cc04787fb05b2 0x4f43df81430f42 0x1c841228145175a 0x2ecc41b8bc50d3a)) (q (w 0x63e0ba817302de 0x26cc58a85af04e5 0x63c1ea8bcd0516 0x1a743a180d91302) (w 0x1fec16c8bb3178a 0x5cc0ba816f011e 0x63e2c480d9906e 0xaba06cc59101b1))))))) (q (q (q (q (q (q (w 0x222c06c83d5043a 0x23c3fd82d9031e 0x20dc0b9817502de 0x4cc3a28a9e81b3) (w 0xf542c88bb3048a 0x1c5416d823503ae 0x1c8443c87bf04da 0x2f1425284b30d3a)) (q (w 0x1fec16c850902d6 0x5cc0ba816f011e 0x21aa0c7c0d9106e 0xf5437a84c903ba) (w 0x2ecc2c6885b06de 0x6f42c4858b0ada 0x8d421d847d1272 0x3640c7888b0e2a))) (q (q (w 0x23c3fd850d0a12 0x20dc0b9817502de 0x12942b88ae0811f 0x63e006808e81b3) (w 0x224c61580d50175 0x114442d860d0b1e 0x142c28783c30682 0x5d40b788db0516)) (q (w 0x2f1437681dd02e6 0x7b205dc18f07aa 0x185442985a107da 0x87442487e309fe) (w 0x1c840ee88db0b3e 0x2ec0c783d5178a 0x354315889681ab 0x167c16880bb093e)))) (q (q (q (w 0x143c0ee818f07aa 0x7bc23640bb8a1a 0xae4132854f0dfa 0x21243f184ff180e) (w 0x12bc25580bb1302 0x5d40b9816f0ff6 0x2fec171849f12c2 0x129443c858d1116)) (q (w 0x5bc24f89610ff6 0x1f9a06ac17502e6 0x2eb44848be10172 0x4cc0a181450f42) (w 0xc8c06a83d50b3e 0x129443c8329064e 0x25843fd84b30f7e 0x5d40b9816f093e))) (q (q (w 0x164050812681ab 0x279c57f8147009a 0x5d43f5867505ca 0x40c194832702e6) (w 0x21e43df80d505a2 0x25843fd84a50966 0x5d40b9808f093e 0x2efc63c405982de)) (q (w 0x5bc0ba80a188a2 0x1641e180bb02e6 0x50c05c87a081ab 0x2eb44848be10fce) (w 0x4cc09e81450f7e 0xca4193832301aa 0x3560b9817502de 0x2ec42d80a1142d))))) (q (q (q (q (w 0x1640b7817502e6 0x5ac2cf81ea8143 0x4f44b087fb05da 0xca419387bf098e) (w 0x1640b9817502de 0xfc43d440bb81aa 0x2ec54e877f028a 0x16604780590142)) (q (w 0x19c40a184590ce5 0x83c4fd89690f1e 0x1f403b801f00b6 0x23c2c78bb2811f) (w 0x19ec2c586eb038e 0x59c0b48165059e 0x1dc03e8b0b02ba 0x123c03ec0a7003e))) (q (q (w 0x1142f283e2811f 0xa142ae40a18782 0x2ee03384f90c3a 0x95a06ac28b11b5) (w 0x1c343d681e102e2 0x49e5c288aa8207 0x5be192842f03f9 0x21ba0b9c4571769)) (q (w 0x2bd408f417588a2 0x25dc0b98280831f 0x8d436c868b0462 0x13e422e84391806) (w 0x163c2c5835f07aa 0x5ce19080410b26 0x13bc0c6823f12a1 0x77637586b10faa)))) (q (q (q (w 0x28433841eb92d2 0x28606980a7012e 0x4c424f81330f51 0x7b61ed810b11fa) (w 0xc84218835f00cd 0x163c0f689f7082e 0x7b606980cf014e 0x2d9c22c814308d9)) (q (w 0x1dc0f640a18142 0xd7a050c3db0142 0x7f619081ed8862 0x83e05389f7082e) (w 0x181c2e480fd0785 0x66c09681330176 0x2041ec8131093e 0x83c1c8810b11fa))) (q (q (w 0x33c05f858f00ce 0x162c05380d300ee 0x35455740a18142 0xf540508b670286) (w 0x28606780a70b26 0x1b6a05dc3f701b9 0x232c1ea40fd891e 0x26442c989690d62)) (q (w 0x34405080a70b1e 0x29c01f8620825b 0x29cc0a6803f80b2 0x9fc09b828b0b06) (w 0x19143d1413787ee 0x20b209bc1370306 0x29cc1458583007e 0xfdc09b881f11b6)))))) (q (q (q (q (q (w 0x2f1434e818d0c7a 0x163c05084f90d7e 0xdbc09683910726 0x227c59087aa807f) (w 0x2143d2412d905a 0x932042c4c5104e 0x2f14437872108b2 0xcac137836d0a5a)) (q (w 0x7f402c804107c2 0x21ba09bc04102ea 0xf441ea81371372 0x8c07e80410b26) (w 0x163c05380d70036 0xfc327839b092a 0xe1420b401b8142 0x162c00d40fd864a))) (q (q (w 0x6e053803f01fa 0x207c3d884a70229 0x5a4007403f8ee6 0xe4c1f1816702ca) (w 0x30405e80a7071e 0xcea09bc0590036 0x1643b884db024a 0x46c3058880829b)) (q (w 0x1b941188457029a 0x1041b784390db2 0xfdc098814701be 0x10c41f189f70142) (w 0xe6c0258077082e 0x29c00d80c101fa 0x86c008411b826e 0x16c03987d5121e)))) (q (q (q (w 0x164c1ea81310d06 0x4410d8428829b 0x1a0c0a687d50296 0x25bc24a83d502ba) (w 0x2c2c2c986eb1806 0x2f408d8391026e 0x532008c01b014e 0x25bc00886b7028e)) (q (w 0x57458586eb1806 0x4dc08d8391092a 0x46053801b017a 0x44226880907b1) (w 0x1dbc3d4401b893e 0xfdc00d804101ba 0x4424d849f0142 0x6e008849b011e))) (q (q (w 0xcbc63c83af1285 0x1cac236836701de 0x59c0b281690dd6 0x2c2c4b481070d6e) (w 0xf5407c80e7014e 0xf6c086810b0b26 0x163c2c584f907b2 0x28400d812f0022)) (q (w 0x26e41378680811f 0x10e436c823108a2 0xd7a077c3db07ee 0x3bc1f0840d0642) (w 0x1b6411884511372 0x34405e80410872 0xfdc1ec858f011e 0x4bc00880a1014e))))) (q (q (q (q (w 0x6e00d80f90922 0xcb422680dd0081 0x2841fb801b011f 0x3be0a381168037) (w 0x1134020832d0175 0x1aac4a140bb8142 0x9fc30b828b0c3a 0x634462863d13a2)) (q (w 0xcbc37589910b92 0x1ac40c1858b0c8e 0x1f84585896902c2 0x6c4fb80a1014e) (w 0x45e2c7859307aa 0x51c10e80850259 0x1dc3d48771040e 0x29242cf408587aa))) (q (q (w 0xf5410e85a30ade 0x1ea424f8bc50e42 0xf641ed808507b6 0x164c2c780770b16) (w 0x28400d80110176 0x105c21881728237 0x46c08b80d1025b 0x27dc05080a707ee)) (q (w 0x21c4a141178036 0x3442c9808515ba 0x2c24050858f07c6 0x10bc19281b30b16) (w 0x29c00d811706f2 0x1dc08181ea810b 0x2141ed83d9025e 0x2841fb858f0b16)))) (q (q (q (w 0x34400880bb0b26 0x29c00d811707c6 0xf84219816e8023 0x1cc09781411752) (w 0x5940b380110266 0x6e02c80a702d2 0x27b2042c4950261 0x2ee03b80110266)) (q (w 0x3440a081651471 0xc7c1d980fd0182 0xf5c098804b0736 0x162c0088133014e) (w 0xd4419084168097 0x8e053844d0046 0x6c58581410c8d 0x162c2c784f90022))) (q (q (w 0x1dc053801f00e6 0x163c025802307b2 0x8e097807c8037 0xfdc011808f07b1) (w 0x212011c0a10036 0x4cc00d802307ae 0xfcc5d0401b8022 0xfdc58581dd08ba)) (q (w 0x2ec2c784f90232 0x4c42c5810d153e 0x44099801b07a6 0x8e02c80a70142) (w 0x1641fa81ed07e5 0x8c422889b90276 0x2f406883f70082 0x2a7c21c86d90046)))))))) (q (q (q (q (q (q (q (w 0x6c1e9858f0142 0x42011c0110266 0xf8c096404b85e2 0x4c56e407787ee) (w 0x1dc060804b01ea 0xf4c098802313ee 0x28400881330036 0x7945564011814e)) (q (w 0xcaa009c4e31806 0x1644ba401b80b2 0x12e02c88cc8047 0x119203bc05908d5) (w 0x164566407d80b2 0x23e02c8b28810b 0x2c92050c0590e9d 0x1642f540bb80b2))) (q (q (w 0x40e02c864081fb 0x19f208bc05912b1 0x164007411b80b2 0x39602c80e4801f) (w 0x492096c0590fbd 0x1641f9412580b2 0x4de02c8398825f 0x1b120a0c0590e49)) (q (w 0x164385414d80b2 0xae42158bda80b3 0x5be5fd816b180e 0x8d411883f70479) (w 0x5ce21c84050db2 0x5d6228849f04dd 0xd220cdc2a310ed 0x69c5cc41b38022)))) (q (q (q (w 0x147a0d3c2d916ee 0xc641898183068e 0x7460f381d083bb 0x163c42187cb0875) (w 0xc5418981dd1096 0x7962c981dd9002 0x7ae18b831301b9 0x22cc2cb858d0da5)) (q (w 0x28a449c87130a32 0xc54189818d0876 0x210c42581dd0632 0x16440ee41e583ca) (w 0x34c40c41dd83ca 0x7ac42241dd83ba 0xd0c08b41dd83ba 0x1bec29141178336))) (q (q (w 0x79611588c88337 0x7ae06880cb1285 0x1bb406288e90785 0x17b42e341ed978a) (w 0x97431d41fd8cb2 0x10146038219042e 0x50c148848b040a 0x129c548420783ba)) (q (w 0x236a10bc3c308da 0xf94333422b9852 0x91610e882b104a 0xf941a0842503d1) (w 0x9142bd828f0dc6 0x24cc21d88db04c2 0x7a6115859f0872 0x774030805f0c5d))))) (q (q (q (q (w 0x83e1078388848b 0x54c0ac8c250fd1 0x96e627886c849b 0x2c2a062c4590189) (w 0x7a4398425d8016 0xa8e0038b0a84db 0x702157c1491415 0x77431c41c183ba)) (q (w 0xb8e0ee8b4485b7 0x1aba172c1dd0639 0x7744c142f183ba 0xc360ee86b485f3) (w 0x18ca189c1dd0c5d 0x7743a3431583ba 0xc660ee8718862f 0x283a18ec1dd088d))) (q (q (w 0x7744a5432383ba 0xca60ee8bc8864f 0x55a195c1dd17b1 0x774076415783ba) (w 0xcce0ee85ba81db 0x18da09cc1dd0271 0x774234433b83ba 0x7be0ee81ee8687)) (q (w 0x8121a3c1dd0a9d 0x77429c420583ba 0xd2e0ee8c0c8693 0xf520d1c1dd0345) (w 0x145c01541dd801a 0x90e12187388057 0xe4408580110939 0x20b43b0877286a3)))) (q (q (q (w 0x1dca1adc827102e 0xc6c24c436d822a 0x86c02e820a86f3 0xe161458c068437) (w 0xe1e43a8c4b12f1 0x1a5a14bc05d052d 0x2e44a1858d0216 0xa5c1ea80bd0262)) (q (w 0xd84459805b07ce 0x21d419b83e711ba 0x254441410b870e 0xd861f381470f92) (w 0xeec4a18195009d 0x43457f80bd0fb6 0x30b40f7438f8172 0x301c2368221044a))) (q (q (w 0x2254452842906e6 0x88642083e70ff2 0x114c18e83a10f51 0xcdc459889508aa) (w 0x8842a5846d10ea 0xd8423f838f0e4e 0x1f2419b88b306de 0x42c14b83d5028e)) (q (w 0x237443a83e7070e 0x42c02d86848217 0xe1a085c87507ce 0x42e085882d017e) (w 0x1c840d582d30d25 0x2f1445c8be30572 0x17fc2d6827c8443 0x4543c442258526)))))) (q (q (q (q (q (w 0xad401d82b6822b 0x2d5c18282b4852f 0x634601863d0c86 0x33406d42b7847e) (w 0xc761458be2819b 0x9841b0c35d0ddd 0x1bb4187831111f6 0x14542d943738d3a)) (q (w 0x168c0f88372870f 0x5e4106438f8b4a 0xca619481628723 0x1e021c9c1450f11) (w 0x6f42b64399828a 0xe7639385b88737 0x4821d0c0c1057d 0x1f5464180f381e6))) (q (q (w 0x3c445541218266 0x16e418288c681e3 0xece239826e874b 0x6c409780b501c9) (w 0xb40458089072e 0x22610387e0805b 0x54434d800d07aa 0x2784341400d8196)) (q (w 0x30400680ea8117 0x2a743ec80d312d2 0x344065815d0116 0xa442aa400d97c2) (w 0xf5435889910306 0x3444b485930b1e 0x2a7c0448990816b 0x22606581510d36)))) (q (q (q (w 0x222072c8ef0d61 0x32c3ec80e500b6 0x2d404487d881cb 0x2f8406580d312d2) (w 0xea2044c14901a2 0xf94331822106aa 0x10e4365857b043a 0x394288808900b6)) (q (w 0x1f544b483a107aa 0x2f8405a87d902a2 0x34c0a480d10196 0x1a2c3ae827e8113) (w 0x3ac60182910916 0x57404480c100e2 0x3440658be112d2 0x1e62006c00d01a6))) (q (q (w 0x183c49184510cc6 0x113a044c28b0742 0x24241a640b58afe 0x2e45f086ea81cb) (w 0x9e415a40eb817a 0x91431a827b037e 0xa3c14683050676 0x1f0a0a8c96f0612)) (q (w 0x27744d8813d01d6 0x5400b848681d7 0xec01e8650802b 0xf60e983d48077) (w 0x8a0e9c33704b5 0x8e13786e70a7e 0x1cbc14082350351 0xb5410441a98306))))) (q (q (q (q (w 0x88616a830e840f 0x18f44b182250461 0x20141194225918a 0x3102119c18d12c6) (w 0x44403642458bd2 0x2172036c6c103b2 0xddc37a41118cc6 0x115c0d688631146)) (q (w 0xd361f6846c8677 0x24fc5e2869d034d 0xdde26481a7886a 0x3721cbc9770051) (w 0xccc41543bb8a86 0x5ba1dfc8251042 0xf9415543cf85b2 0x218c440889d1146))) (q (q (w 0xf4e50c886287a3 0x19445f189d3104d 0x1ec4222882687af 0x218a1f1c81b102e) (w 0x3f217ac34105ea 0x3f623b80850afe 0xb6e27982db0dfd 0x22421f3c21d0419)) (q (w 0xf1407f43ef97a2 0xfc415440ff8f52 0x1a641a242a98452 0xdcc2d24345907e) (w 0x2c741e4437387ca 0x140c28285a0878b 0xfce138883e8793 0x1a74110872106e5)))) (q (q (q (w 0x140c2828aaa8443 0x10360a9892087eb 0x3c2208c4c910c9 0x118c17144158526) (w 0xb8a20bc72108be 0x198c1a08ab308be 0x9f2171c3f507ca 0x18f4412823f0526)) (q (w 0x42c3c4441b831a 0x70c2bb85528217 0x31e06381268387 0x180414f80c30f55) (w 0x29e445585b5018e 0x8fc14984048187 0x1d0c45580c3105a 0xd5418640c3978a))) (q (q (w 0x1b9425380fe818f 0x1cfc51740ff8872 0xe340af41278c76 0x127c1ca429f821e) (w 0xd5647d834108a2 0xe3628385050c31 0x2f1433184170f51 0x22743f98880872b)) (q (w 0xc461138310882f 0xeca20ec3e5105d 0xa3c18843b38012 0x2ddc29682de8623) (w 0xb7e16c848317f6 0x1de05a807704dd 0x46a210c07d0045 0x46e18f832108de))))))) (q (q (q (q (w 0x1f320c5c2a50315 0x1f618d83af00fa 0xa2c16881031019 0x2292215c8db0b3e) (w 0x227a0d3c889034e 0xe3c15c442f88fa 0x2bea1c7cbc50e42 0xd3e1a7835f07ee)) (q (w 0x146c148852d0111 0x54c0ac87e909d6 0xd7e0c68a290c7a 0xfdc58483b10c45) (w 0xec62d985b70b92 0x5643f684c10ff1 0x1004483443182aa 0x111e48780ea888b))) (q (q (w 0x1b42226c5c90e3d 0x1304416445b865a 0x11763ff8827172e 0xb6a230c3eb062d) (w 0x118c1a642db82b2 0x33419e81c0869b 0x84c29982410472 0x20d40c185470502)) (q (w 0x18f441d88171072 0x192a066c18d1452 0x227a109c063062a 0x4fe0c1857d027e) (w 0x8ec15984850575 0x90a11ccc030c86 0x8e40b1832701da 0x36c2ab857506fa)))) (q (w 0x1c3c3e788210ffe 0x20940c2817d086a 0xcdc1fa876281b7 0x115422983e50682) (w 0x12841a680188473 0x218c277852f0946 0x28a442e885910ae 0x19831a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121515066619011186),(1,119309226369078),(4,995415378846400626),(6,14429692049),(7,8043744285425212391538),(8,1728719),(9,69520835506133846121111594),(10,517972787932028935),(12,41210733363345352995584553241390202912),(13,14228750536),(17,9335174024612539990130),(18,481935193277063238),(19,10200817688),(20,113261912195126),(21,8080520683831348519046),(22,318540521018631162396648571755512374345868),(23,235851418820640),(29,58830448975883),(30,102815948431406),(31,106393515726244408491163680),(32,14362787926),(34,102816619053134),(35,12683968544),(36,986406528108871734),(37,9335174027361318961352),(40,136901748514995),(41,842273197621600371),(42,76472675437228434505547921),(44,76473745564587181741637746),(51,136354878382214),(52,1116995522328051832),(54,74961481332280641000095864),(55,657604719695413281),(59,9335174026811630346354),(62,76473745605122327905419378),(64,8080637785666051260531),(65,66527366414392),(66,136903761952921),(67,68725584298016),(68,9187523502032231538712),(69,986406528444874890),(71,139103053611165),(73,9335174026812032729202),(74,6107562013),(75,14362820694),(78,1012672735015357640706493792288),(79,202318528995345),(80,121510599155912),(84,6936818044912748806259),(85,121510397894811),(86,950359589014364275),(87,33798608172834084806772845579677294219875745857570),(89,76472675473257231524511897),(90,9335174026811630264434),(91,856730678146176996341057290266),(93,842273747646120104),(97,9298276032309361532987),(98,1585314902959194137),(99,15052993573043636371527),(102,579425458483194323610227916847),(106,12415524896),(108,4612167953620597596192),(109,318542514434560524548827519485558183510055),(110,5839142982),(113,9187537010630480781426),(114,70730240842022353345060970),(116,4612167953620597448730),(117,15704342561),(118,14942272559708702466054),(119,96217804775563),(120,9298276034512545579063),(121,8117288054694513631372),(125,129665337582666690517983257),(126,76473745627640326176055410),(127,3357663223379833077775),(128,12765664863547799822362),(129,9335174000970690699378),(131,986390583378493498),(133,76170222490771708669714464),(135,124258908258418),(136,1035941170838700064),(138,12987642814170781155360),(139,9187320822454533054599),(140,12214255649),(141,9187519000632232583282),(143,193520221159456),(144,544749838129087620180164952097),(146,9335174009766783688818),(147,511805285337479959051515517612377982173218),(150,1139513522344231051),(151,116562259992721),(154,70730646877534465519370282),(155,9335173996571838972018),(156,450409994475814941),(157,85772108693537),(159,58491143551263848137853888474871291936),(160,9335174016363585175666),(166,76473745587108476802629746),(168,589421233734336549391709442841101262397458),(171,247605841542286926641138581510),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(181,68726658138172),(183,309521281802273096545536852000),(185,76473745082632744527659063),(186,1139547602573566041),(187,194621209362531),(196,563013182521401386),(197,9187316318855106994291),(198,420),(199,106394770266964405961097232),(202,842269349062525062),(203,828762948495360138),(204,1040432681274458250),(205,623987673857878952908486721583),(206,1035923583082487942),(207,5111635216467800335646038409986182),(208,7018293144695921571928420030791706),(209,52174227224088951577941800193437548550),(210,1612345298024603689),(211,623992506203507665308861448224),(212,886458763679773548575596142639),(214,1117012560395837527),(217,127008090284239),(219,1139547609419292786),(220,193520221225040),(221,50583642456090),(224,264949393471234821048244518918),(225,13356005718149585920045),(229,1139531116342124698),(230,12175256457150223441930),(231,113809990828177),(232,2150183024433192946639856491315210),(233,69521130518900802700566599),(235,481918149437308975),(237,129205234262155),(238,14429937710),(239,1053944579064430763),(240,1053937981860438154),(242,6457139642003507781767),(244,9150621001736144674848),(245,138552894636156),(246,1135026962529189920),(247,1837523629521952844),(249,579418808948415062281202778248),(251,1135033560404377661),(253,114857251076358494183194702),(254,626472924144713527747822157938),(255,1139547609687761010),(256,188022394642502),(258,15052993574142812094489),(259,3367551376800415157656411500290138221190660130),(260,411078048925822023393198867443441444667426),(263,76473745605126176397508722),(264,188022327492678),(265,23575307942155871548686342),(267,981897974370271261),(268,25841274978329),(269,1360130521329647633),(271,70726772624412777812230184),(272,1020098863909233393238244868128),(274,15532703508846179180599),(277,9150512902143968927776),(278,70730646931578211273465906),(280,188022394642514),(281,8486484171882576412759),(284,61151628041262602118852817595830755360),(286,1139547609016713330),(290,76473745533047689356681368),(291,76473745632143375913828466),(292,120408268603531),(293,102816485367922),(294,1612415116274950179),(295,102816619585650),(296,100617327632498),(297,102816350888050),(298,950361788171845811),(299,819754100241612915),(300,569508639911113083534869594227),(301,1035945572240769113),(302,12013691014),(303,921139219441970303187357958226),(305,15705333967),(308,8338914727845095194738),(310,9150643532930032779296),(311,1139547609688113266),(312,66524144861216),(313,1693419988130259031),(314,139102919409821),(317,7870322672225898957079418149060642),(321,465521978879489530049099808910),(323,963883580156223569),(324,1121499123901980838),(330,2213825487468602114080),(331,1414163272303001611),(332,136349911810081),(333,3691397158),(335,579424250811919991410277793906),(337,12013691018),(339,1121530463204868153),(340,226507515756561),(341,3948067152569081397327),(343,96217804783761),(347,517946396431958049),(348,4026925088),(350,7464223872398003729398358012690466),(351,1245217),(352,1139547609620979900),(354,9298212968724599095344),(365,4206335084793312657414),(366,188022327394329),(367,792356888744470835226753851424),(368,66526292402208),(369,911230258961503493809039335456),(370,1805998431794724936),(372,102265050841121),(375,2515266397298923014271456770277404),(376,1824012830304206920),(378,12987624833854984609824),(380,1747451636638908488),(381,1139514620849135674),(382,6125901788082387373775800200724527),(383,193528878194720),(387,986387834935124110),(390,1837523629186318408),(392,175925551767584),(393,1751918947952836614),(395,63140865398124028221031242144504447048),(396,36272091640008665385730100),(397,120410953375858),(398,12415533088),(401,37782953631507184999530530),(404,309515236398254119927551426594),(405,1837537374155546696),(407,134155586650226),(409,37481165033586331208056864),(412,134155586912370),(413,827018908277508255112894292055),(415,7505070978810781986970028349177906),(416,193520221151264),(417,297135835857889432578000748568),(418,9150422830152092696608),(419,3689727161644320432162),(420,2535600814590652685734022853492770),(421,37782621630646255477915682),(422,8120770592),(423,7505108117011886765905585816625250),(424,14698537099),(426,106394143082208534408585248),(427,68724778598429),(429,623992508823287644078219903008),(431,616563660731774974521533456419),(432,297137347494792792734781767714),(433,1049459124130234482),(434,129205167079563),(435,68724845707293),(436,9187577548526832779416),(437,128103306305670),(438,12987327562194717425696),(440,842271545871089778),(441,8357263916844940334589267069386784),(442,1135020366264647741),(443,37783175091530654948974624),(444,990912328974418034),(447,2211005499581924213504224828604426),(448,1504246261309063182),(449,414374600118755353),(450,12415631392),(451,111829918476949987696984103),(452,1139547610090717298),(453,262473513392659557448776220682),(454,208915598712892),(455,36271538084561316110155808),(456,1360178899908419598),(457,138548129792033),(458,307045703659991320076512518176),(459,1117010369157972022),(460,126453501706273),(461,1062978719843958827),(462,76169189527141825707958298),(463,1630361895557537869),(464,1761313),(465,1666451723256750181),(466,517946396431884314),(468,1504246261309030414),(469,1121523315305283751),(470,106394770266968804477763616),(471,139104933027954),(472,916152102263339167538985320498),(473,76473745551076932749303922),(477,2332724718724739980823960483872774),(479,614087779435349809389650755616),(481,6174736416),(482,827009236169475100496634708047),(484,24696889392),(485,414379548256632864),(486,193519952330769),(487,309521281802273096545469743136),(488,74962034928281279789989975),(489,74961001415156162498355282),(490,1425454),(491,614088988361052308435596820512),(494,120410819158130),(495,4026794001),(496,963886882650996851),(497,579418204928276658377718153248),(499,166029410222094),(503,206724829847640),(505,9150422761980157100064),(506,24696889423),(508,120410684416114),(509,517967839459205205),(512,136905641074802),(514,3758546994),(515,986406529451376754),(517,66528238829624),(518,166029410254883),(519,15436898419),(520,9298086797557765627936),(521,626472923849592661209804882034),(522,9298276034512545062967),(523,846825948758500339643409162319),(524,9298280537014675341427),(525,8486321995566747009083),(526,113262180573242),(527,138550747037720),(528,9335174024612539981938),(532,32438814507037),(533,626472923111245441375851110432),(534,1121530461929758904),(535,9298194897142962077738),(536,16913350691),(538,416),(539,76171514150199426809127027),(540,428),(541,424),(543,8670811988389457387634),(544,32438948806682),(545,1504253408134668358),(546,1121513417552896114),(547,91282532722869768208785422),(549,846779546564870258),(550,134697892593714),(551,1139547610761887858),(557,1044962118283976775),(558,623992510446619157856239665199),(560,63140865398124028221031242144504488008),(563,8117553798412569755763),(566,5906235424),(572,138548129792049),(574,68723436568618),(577,68726658236496),(580,63779392733266),(581,3691380761),(585,8154397743114857177230),(600,1139547610627408053),(610,68726658039856),(612,68723436544032),(615,68727262109756),(616,1585317652208025617),(617,517972787932512298),(618,100615716085788),(619,12765628834750780792858),(620,981868287690743863),(625,26391433527334),(626,463901001410535438),(627,255041945181199821217651351566),(628,50032946708506),(629,11437499272096421175334),(632,194620672491619),(633,194621209395299),(634,842257252689756246),(635,57181517660198),(636,15705358563),(637,1121520564580032626),(638,1859759),(649,6899902034917157068915),(658,6936818041062712983666),(667,963870386017157263),(670,1139547610358931637),(674,8670811987839701573747),(675,7261682063565781206096727329161263),(676,76473192009122789901680778),(682,3758546982),(684,7383589410300383433029353218596896),(685,1116992773615460380),(686,1139547610090455154),(687,6936818045462168944774),(689,130305953980587),(692,183623744045070),(693,9298276030114096889970),(701,66524144853024),(705,136351656902713),(707,1139544861848338604),(717,126454307012641),(719,4026916896),(723,8338910223695779127410),(724,1657393389530579023),(732,517946946456313882),(734,13825605713),(735,9298194907592080949304),(736,1099002566443196530),(737,842274297670320242),(738,1139547610761625714),(739,1139547610493157490),(744,968373983563685942),(746,396360201676382240),(747,68727262240860),(748,13724918087124272185396),(749,13724936101522781667380),(750,921139219441970303187357696050),(751,1121511768487010418),(759,9003065053099081228402),(761,1139547609687883890),(764,66525822574624),(769,1139535512979595432),(770,66527433523256),(772,1121530463137374361),(781,927827295346589784),(782,1139547609419415666),(783,990463861641951598581708652594),(790,468422745127247904),(794,14315123789751604543522),(797,15089887040847405711394),(798,3449143),(799,486432194492227616),(801,3547451),(802,1441182120482701337),(803,8338910223695174844530),(804,3186959),(806,3318031),(807,117659959230603),(808,58830449360938),(809,14647165183078376472610),(810,9335174026812368273522),(811,202317388120111),(813,14794739135668052885538),(814,614054529363309102598229131288),(815,11585037196439035723823),(816,3187043),(817,5906227232),(818,927843783725760544),(820,9335151504415446753448),(823,916177787583101432530488442964),(824,12282052694),(826,120409141239978),(827,827014676889565655717609332750),(828,9335174026808475754610),(829,837768498281513018),(833,120409074057386),(836,213862662881379),(837,3547447),(838,113810192179339),(839,3350841),(840,1116994972370288697),(842,70729060313450380912541810),(843,9298212975317508284491),(844,1116994974383554617),(845,80273610948709),(848,1892398),(851,3547457),(852,626468388938715869480406302854),(854,3318091),(856,1035908187906162790),(857,120960977100914),(859,702641815480746012),(860,10201727009),(862,226504563097632),(863,1695790),(865,102814740168737),(867,1585317101915709472),(869,3514703),(871,3187027),(874,10470228001),(875,2535598340524258100388636762972194),(876,3514711),(877,995415378779332754),(878,68723436552224),(879,544984488548237329),(880,579422134970316159343226077299),(881,1117005965339328544),(882,3514715),(883,1139547610493419634),(884,74961887246206006582435872),(885,1053922586415644778),(890,1504258906229694538),(893,1135026966689980494),(894,1842027226665984034),(897,138548934844507),(898,4612095889977903546400),(899,1139547610359202005),(902,6899902032168378056819),(903,3416427),(904,927841588997636144),(913,1116978479696125980),(915,138550948626493),(917,4243233054552609906714),(919,108202661326189092844003375),(920,1925166),(921,3449203),(923,4026990640),(924,481917599077490714),(928,11807033199947459985440),(930,96217066496033),(934,1441184320109936669),(937,1441220603389673501),(943,517964540790104090),(948,139100771664029),(952,138553096110173),(955,38219483505848382429570116017480400910),(961,128652524994609),(967,684627416971264024),(980,6174670880),(982,8633918497494601515146),(983,103366643679386),(986,1121514518809747513),(988,139100771729565),(998,75264635318065312367788238),(1002,837749804301860922),(1004,927821796849270862),(1005,9298145413631751454874),(1006,120407060586638),(1008,981864992377716826),(1017,12618090917005437362255),(1019,486432744248049696),(1023,8634112154473641828406),(1025,176477790928928),(1026,63228026224727),(1027,96723216208173269390852128),(1029,8634062628074497925258),(1030,927827290380279867),(1031,8634004010904221769771),(1034,128657558978707),(1038,68726658031664),(1048,1117010367815032890),(1062,202317387915281),(1076,95667175751712),(1079,986372986695770144),(1081,1657393389530382383),(1095,4612167936026800947247),(1111,13429788191944845393964),(1115,12483747926),(1116,6979977264),(1119,468418345470124064),(1121,12617998483),(1123,63225878478903),(1128,3383599),(1133,3758481440),(1135,120410617782426),(1138,8634112156672665083962),(1141,14362001441),(1144,12683960352),(1146,788223404620783751),(1147,1121530463070388391),(1148,12148154542),(1149,193519952715808),(1151,11142297321521979711530),(1152,66526292607008),(1153,175925618925600),(1154,91277847448039477437923375),(1158,68725651234848),(1159,11142315338119512449038),(1160,1135018167242014813),(1163,66527366406200),(1164,1585335794150318160),(1166,1121523315305160857),(1167,139104596893867),(1168,166029410254886),(1172,76167713706561581011558432),(1173,113811198836890),(1174,963850593868234838),(1177,3514721),(1179,1441184319908610073),(1180,3481935),(1185,1134987379708313724),(1186,837755852756664378),(1188,1139547610761617589),(1190,12282323082),(1191,3481903),(1195,986403780672577675),(1197,1139547609419391129),(1199,9335151499467107565724),(1201,3449175),(1203,1630371791766306890),(1204,819735405792378934),(1207,3547439),(1208,13355929156955920621615),(1211,1117010367546597430),(1213,3416445),(1214,113812004143243),(1222,102814740168794),(1224,14429536280),(1226,297137346941367964621597106216),(1227,3383631),(1233,113259361976353),(1234,1035930179346415677),(1237,1135035759427665981),(1238,136349643120727),(1242,3481969),(1243,102816485294234),(1244,136353804386393),(1245,8634062630277010899082),(1247,963883580156223566),(1248,8486484158686758821927),(1249,8597218685024632193230),(1250,1053925882802675799),(1252,108211921663782136115421222),(1263,1044952773643403353),(1267,120960977617083),(1268,113261912137782),(1269,1396172513092231215),(1272,13208332681418425950255),(1273,119311374590104),(1279,136903694680169),(1280,68725584363552),(1285,96218006110353),(1292,481935743771099215),(1294,120410617364573),(1299,1657393389530382384),(1300,3449191),(1301,981904030141407378),(1305,136903694032953),(1309,56826586155609843855182518111602556934),(1314,981870490338172944),(1317,139104060383445),(1320,8486186851289478258712),(1321,1103503417425625244),(1323,108202698242195238399959087),(1326,1139539913039519898),(1336,8633923006042299809964),(1338,9298194954321929101383),(1340,1135043460975263849),(1341,120409141239986),(1344,842273196279382070),(1345,139100771582109),(1348,15089999657227509891106),(1352,119860592590929),(1357,202317388111945),(1358,113812004118673),(1359,120407261945998),(1360,120407060521102),(1363,15906685155),(1373,15235211402),(1378,1116992772810154000),(1386,202317387915311),(1392,486439342592876576),(1393,1053937981860438159),(1396,1117021365884239977),(1402,1135026962529230864),(1404,102814740168732),(1407,120960977551547),(1408,842273747042099354),(1409,414374600185864224),(1410,13355924648408021327914),(1412,1139544861848600780),(1413,12013617286),(1434,1062978719843696715),(1439,1058466323049701515),(1449,1117010918913048608),(1451,1396179110363332663),(1453,1630361895557636173),(1460,6641602578040793268257),(1467,1441220604195176480),(1473,1666466566462398514),(1476,927840490828922958),(1478,8486430115490425069607),(1481,10738679823),(1483,8633913996085943459883),(1486,1139547609687875765),(1487,8043483057952845250653),(1488,5756041755717075517473),(1495,1121523865061089449),(1498,9150620988537844391975),(1500,175925887361056),(1501,1396148323769171987),(1506,413),(1510,175925887434799),(1514,103366643679389),(1519,6863017558368784269427),(1520,10537279627),(1521,3758489632),(1524,411078048925814595148352666896638757109794),(1531,4125806661722910743014263376384913609589063714),(1537,432),(1538,1396179110363324454),(1539,4026990624),(1540,32989040082969),(1544,9297978718315480530976),(1551,10470162465),(1553,1693419987324821559),(1560,1139540462795194525),(1563,1135035763588415581),(1566,9150639005135377129515),(1568,76473745668169972097417368),(1569,1116994972370542650),(1572,1135020366264770638),(1573,1135024764043100249),(1575,1035911484024758359),(1576,8043708236831480209423),(1577,1135035762783133774),(1583,9298212957725321977899),(1587,1053959970750283865),(1588,963872585039945786),(1591,120407261847691),(1593,842273747645841542),(1597,1117012562409136157),(1598,1504258906229694478),(1601,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc296848304bd 0x8ee2f887cd0c0e 0x172424483c50cdd 0xb94367873b0476) (w 0x2d6c1a7835305f2 0x10741a08451084a 0x1b2c41a88e50cca 0x63439984391266)) (q (w 0x8ee21e84350e1e 0x110c1bd80150775 0x1bd463e834108aa 0x20d441c8665066e) (w 0x93421c89330d96 0x198a121c18d1452 0x6a406e42b38472 0x28a4601868b066e))) (q (q (w 0x1dc41a042bb831a 0x1ea217cc4391266 0x16da0bac66302ea 0x9541c4431589e2) (w 0xe1c2fe42558aba 0xc9e11f85cb09d6 0xf521bdc56f1669 0x80c03f407980f2)) (q (w 0x77e10181de80ff 0xf520f0c20303c1 0x1d41ea41d983b2 0x1c603883d480eb) (w 0x8ba1bec2030b29 0x80c0ce422f8406 0xe1e27e83d4833b 0x15221ddc51307a9)))) (q (q (q (w 0x23d41ea43c58406 0x65e0cb83d48887 0x962229c2030bdd 0xa0c1ea42598406) (w 0x118e1018ae28507 0x1aa2232c55f07a9 0x80c3d644698406 0x11be101869488d7)) (q (w 0xf52238ca0b07a9 0x24ac1ea419f833e 0x12061018a7088f7 0x21a2242c20311f1) (w 0x80c0f944878406 0x6560ca83d483e7 0xf52077c0ef07a9 0x14c1ea42038a4a))) (q (q (w 0x12263a283d480a7 0xf520f2c1e507a9 0x1b41ea42af855e 0x62e0c583d480db) (w 0x23aa124c24907a9 0x2f435843d58742 0x123e637848d8172 0x4c43ca80bd020d)) (q (w 0x31f419b805b05ba 0x2e82083c839105e 0x4c209dc13b017a 0xb761d081330a6e) (w 0xe52248c9b90c35 0x20e21cac91707aa 0xe544174495922e 0xa4c41a8839083a))))) (q (q (q (q (w 0x9b613b826c872b 0x152c14988c70729 0x105a1cac58b0c22 0xa6437a836f04ea) (w 0x1b2c36c826d07aa 0xe54431889d0872 0x304621426d8b16 0x12540418041072b)) (q (w 0x9dc34c883f1072 0x88c16981268107 0x9c46038743044e 0x8c2093c293178a) (w 0x196c39d85db0846 0x1fa416a82d30463 0x115c48b853b179a 0x8e402044178a06))) (q (q (w 0x9dc0f4435586aa 0x1266398858b092b 0x102c36c869d082d 0x20c21c8bc50c0a) (w 0x1844251c4570526 0x9b4398849907aa 0x2eec16d872e8933 0x300c0c6868b1452)) (q (w 0xf54273806100be 0x2ed41f2821d092a 0x126441f8863113a 0x152c13b858b0e62) (w 0xb8c44f406184da 0xb64376872110ca 0xa4c0418c07178a 0x9b6030854b0b16)))) (q (q (q (w 0x1cc425182d91799 0xa4c1ea84570b7e 0x1a74041806104da 0x1324398426d978a) (w 0x2eec0a842db9156 0x218c3988183179a 0x1a2c32182db0b16 0x2f1460182d90d3a)) (q (w 0x1fd444888ab113a 0x186030826d107e 0x270a0a8c4f313e1 0x9b6307860b1706) (w 0xb6e33c80010281 0x1de03b807d0011 0xb6c04284c30169 0x12560c1828080fb))) (q (q (w 0x139447f803703a1 0x2fda0e8c7d31072 0x8fc16a84950fd2 0xc4446d826103a2) (w 0x2f1434e821d0b3e 0x1ccc601868b12de 0x40c4af4499831a 0x167c46d82d10516)) (q (w 0x1642f944a3875e 0x167c46d82d10516 0x141c28085b280b3 0x1c6c1af86528953) (w 0x7c41d388af03a2 0x14b445c85a10a0a 0x2f1439086110112 0x98410e8c0312de)))))) (q (q (q (q (q (w 0x221452b88588113 0x22402084990a06 0x19142cf831111b6 0x1a7430885f104ee) (w 0x2260c68a29178a 0x164168857f0b89 0x162c04480770b3e 0x16603087310a96)) (q (w 0x13ac169817b17ed 0x20e43f4823f05aa 0x2fda044cbcd13d6 0x5ca0f8c2b5037e) (w 0x1b9c2e384510516 0x60c27b417387aa 0x2b541bd86f486bf 0x23fc0de8c05105e))) (q (q (w 0xdee10e840f0306 0xc14147828d03e1 0x1fa4442823f0112 0x17c42a5837b1072) (w 0x1a741ea861100c2 0x1a2c4b78bc50e42 0x10e43658c030c86 0x164398818d0e66)) (q (w 0x51410941f18b16 0x1f5c19e80371776 0x27c427288ff105e 0x1a2c4b781830e5e) (w 0xf540c68a291806 0x113c23b808e806f 0x2b54013856f05b6 0xdc2cd885d0286)))) (q (q (q (w 0x13b45e28721043a 0x7c403082770126 0x16639880590b16 0x167c188828d03a1) (w 0x1a7441a88db043a 0x746601896f178a 0x5540df849517ed 0xc14147828d056a)) (q (w 0x22611f84a90112 0x227c0f8c1830535 0x1cc40e8823f0992 0x125a14dc0590a96) (w 0x251415742b587ee 0xba40a280bd0eea 0x2e424442db9906 0x11c4098833d8d72))) (q (q (w 0x2464298832286f7 0x20bc20e8a5715aa 0x27ac147828d0b16 0x1643e988391082) (w 0x1c84376829b07aa 0x28a4601868b178a 0x222207c731031a 0x190c3458bc50d3a)) (q (w 0x11c60c687331806 0xc4c37f84030629 0x60c0c0863b0c6a 0x1014140828f051a) (w 0x11f414b8155037e 0x8fc254847105b2 0x1a2c3218733081e 0xf543988c03031a))))) (q (q (q (q (w 0x1842f8854b0536 0x21941aa8662837f 0x1c84376854b113e 0x11fc21c86cb178a) (w 0x9dc02c858b0992 0x152c39881d1037e 0x1040068af48537 0xaec1a087c900ba)) (q (w 0x2194441813909ca 0x1fe444a889f043a 0x13245e286ed04ee 0x1cc40e8829b0b16) (w 0x41a0e8c0590a96 0x10e436c86cb0266 0x41e0e883d50b16 0xa6e44f82bb10c9))) (q (q (w 0xc2413d8689006d 0x60c15d85550fae 0xe34601896f0a96 0x162c083829b05b2) (w 0x6fc0e883d50e62 0xde5e2875100b2 0xc8c4ca835d0401 0x16942bc828f051a)) (q (w 0xf9456a8bcd1232 0xdc3f4885d043a 0x162c083829b05b2 0x7441ea80590be2) (w 0x2f1439086ed0d3a 0x1cc403084390db2 0x198400b8150806f 0x5540e2827b0426)))) (q (q (q (w 0x155418488ff09ca 0x1a2c4b781831776 0x41e0c68a291806 0x15bc1b784ed0735) (w 0x2b5437a872f1242 0x1c8441c882f0306 0x1b2c601896f178a 0x162c0c68a290872)) (q (w 0x54639881d107aa 0xf542a582bb020d 0xa3422a8318820f 0x133c48c81b90af2) (w 0xf9456a8bcd094a 0x514083887b10ba 0x1bb434e83d50be2 0x1d4416c838d0e42))) (q (q (w 0x162c0a8829b178a 0x1640308731006e 0xde0e883d5037e 0x13ac16a817f0c75) (w 0x8141488c09126e 0x300c3458bc50d3a 0x8fc0c687330952 0x1b7424587aa80b3)) (q (w 0x41e22b880480c3 0x250a01bc589006d 0x54607780bd0172 0x256a0bfc14b0c9d) (w 0x8741c741b9810a 0x6fe3e9882f083a 0x167c188828d015d 0x5e422d40af91b6))))))) (q (q (q (q (q (q (w 0x74654d8328838b 0x20bc121823b0081 0x1afc01b883b04ee 0xb8c44c42018106) (w 0x1c8437688a310be 0x8fc1d84205978a 0x2d4c17a80408477 0x634399823a8487)) (q (w 0x9ee20d889c8477 0x13bc11d849f0485 0x1bb413b820504f6 0x80435f8611178a) (w 0x524072429b806e 0x2f8c3a687830f86 0x104065826d0516 0x226447d84510472))) (q (q (w 0x1c84376869d10be 0x1ccc21c86cb178a 0x2d5a072c47f031a 0xbc439e85dd04ca) (w 0x1ea41e1839f06b2 0x16cc11d8423093e 0x1c3c601868b0b6e 0x1ccc11f84a9086a)) (q (w 0x8ee2f88611031a 0x1e8c3c0814b091d 0x217411082910452 0x8ec0ac84ef118e) (w 0xa6c07285f1178a 0x1afc01b823f04ee 0xcc401240e58402 0x17dc14888810686)))) (q (q (q (w 0x6447d83e5118e 0x108c2548bc50dda 0x63439985b30b6e 0x10d43878b5b047e) (w 0x6613b827b09de 0x90c00c82e107a1 0x81413b8bc50dda 0x2f405c86ea8033)) (q (w 0x4e43d287c301de 0x217c44c887d00b2 0x1ccc11f84a90fda 0x342de4159831a) (w 0x4e422887b708da 0xcfc3eb88570f9a 0x8160c687330952 0x177422a82f10e79))) (q (q (w 0x231c3e6828d0082 0x23ec1a0845116b6 0xfdc21185c9040a 0x9dc27785b70b66) (w 0x10d43878bc50dda 0x634399823f0952 0x128406342058be2 0xd0437e86c7004a)) (q (w 0x88443d828d07ca 0x1fa4463811110ba 0x12a45e286ed040a 0x17c40c68733047e) (w 0x1afc072801902b2 0x6610080370c22 0x31e07380f90739 0x30c13d832701e1))))) (q (q (q (q (w 0x2f143a18277082a 0x6343998c030d16 0x28741a040c3806e 0x16dc1fb8bc50dda) (w 0x8fc0c6873309de 0x24342e981d081cb 0x39443281c30ae2 0x1c3c39084ef0b66)) (q (w 0x1ccc11f84a9086a 0x2f1434e8311031a 0x16a4111836081cb 0x217444f8221051a) (w 0x10c407288c70222 0x17c40d38bc50e42 0x6406386bf0186 0x1eaa061c201006e))) (q (q (w 0x220c17c805902a2 0xaba02cc89f10ca 0x2bd42dc877101ce 0x16404f82d9121a) (w 0x69c5e287210862 0xdc00c80c30d7e 0x39c1d240198402 0x92440a86e100b3)) (q (w 0x4c2061c3a10266 0x19da02cc13300b2 0x16402d80710b7a 0x1ccc21c86cb067e) (w 0x30c11f83a1031a 0xdc00c82db0d7e 0x16614887a28033 0x70432d82410c3d)))) (q (q (q (w 0xf9c49081e7002a 0x14bc2998bb9051a 0x151c41d88db0306 0x1f4c41a883911ca) (w 0x25bc5e2869d04ee 0x6343998a291806 0x226200ac019006e 0x6400a823f03e2)) (q (w 0xc0c27540c3806e 0x8fc0eb8183120a 0x3b461889c0818f 0xaf40b181810ade) (w 0x87446d83111242 0xb54063841b134a 0x75c20682d105a6 0x12a406181c70e56))) (q (q (w 0x1a7413b8015047e 0x1a2c4b78bc50e42 0x640c687331806 0x9dc06640158c22) (w 0x27aa061c019006e 0x1a7444c80890526 0x300c321868b178a 0x6401b818d0e66)) (q (w 0x541ea80c30c22 0x3360e382b68113 0x541ea80c30112 0xf6441740158032) (w 0xdbc1e383db00b6 0x259c43983e7065a 0x20ec420818313e2 0x2f14390883911ca)))))) (q (q (q (q (q (w 0x6345148c0312de 0x6401b84350e1e 0x31c2174089802a 0x2262061c23f038e) (w 0x22411f80c3092a 0x25bc3458019002a 0x1a8400ac0371806 0x226038833c8033)) (q (w 0x6fa061c1550819 0xaf2063c5110b1e 0x31a072c57105d6 0x31e00c80150af6) (w 0x4c2088c21d100d 0x1d042ad805b028e 0x1a7410e8903121e 0xb5c601896f178a))) (q (q (w 0x1cac07382770b3e 0x2f1434e82770222 0x2f1434e80ae82ab 0x634399823f0952) (w 0x2be601896f0186 0xc4c04c844d0c49 0xaf40c080350ade 0x240c490890f0c6a)) (q (w 0x1c8434e821d0622 0x63439984a9178a 0x71c601896f0186 0xb5416982d10e56) (w 0x72a04cc23f03ae 0x2ba0acc2c107c2 0x14440aa85f10132 0xdc00c80150c22)))) (q (q (q (w 0xddc4524099818e 0x634399823f0952 0xdcc2c78864815f 0x5428881550be2) (w 0x75c16a8bc50e42 0x71c23e821d0186 0x31c04c80af047e 0x6401b8c0312de)) (q (w 0x10cc05883e08133 0x2be25f81cb0246 0x63441f88310449 0x13c0e5802c8163) (w 0x19ec0ef83e100ca 0x2cc02a80f30242 0xe8419284c300ae 0x4cc64180bd05d2))) (q (q (w 0x13e05e8944805b 0xffc50c858f105d 0x2bc02a8833093e 0x21448e82fb0cf6) (w 0x2c4027802d0372 0x320c17481450eea 0x20ec1ea83a10266 0x6404c8015006e)) (q (w 0xdc06680ea805b 0x26400c802d009f 0x1562c782c4805b 0x64016821d002a) (w 0x13c04c4015806e 0x20c200ac0150032 0x12c200cc345072a 0xb62ae825504d6))))) (q (q (q (q (w 0x13e00a803704ee 0x9dc00c8057870e 0xf0c21385d88133 0xd7424140af8bae) (w 0x2bc1a583ed08da 0x5bc1738a890e7e 0x20d43e980190be2 0x9dc5e2869d0622)) (q (w 0x20ec04c8841002a 0x8741f94019806e 0x12ec4af40998032 0x40c09285f3088a) (w 0x122c14582d10f2a 0xebc10e88db0b3e 0x24cc17f844e815f 0x2ee431f86a50ade))) (q (q (w 0x127c2b78ae08163 0x2c416885f30b8a 0x5405780988163 0xc5c1e140998032) (w 0xfac14787510696 0x236c2cf8bc507da 0x15c42bd821d098a 0x5404c8841015f)) (q (w 0xdc41d88350fa6 0x26616d80198032 0x137c0b5830504fd 0x138c0278c5f10e6) (w 0x13e441c81830106 0x2f143908099043a 0xdc41d8c030d16 0x78c2c340838032)))) (q (q (q (w 0x2ce168861105de 0x15c426283eb0691 0x172413380b31082 0x308c39b840b0a76) (w 0x9dc41f86991062 0x8741d088350fa6 0x2f143a1813d0132 0x641ea80371076)) (q (w 0x23c29f81728167 0xebc30482fb0be6 0xba404180b300aa 0x6401b80151906) (w 0xe0200cc099043a 0x213402e83e90a9a 0x73c3ba40558436 0x23e29781268107))) (q (q (w 0x1fb457481271145 0x1db404740999112 0x9c411487810efa 0x1c8c3de8332811f) (w 0x23c060800d0f82 0x2f1434e82930e9a 0xd0c114848a811f 0x9400683310f0e)) (q (w 0xf9436384a10f8e 0x22044318b530272 0x224444e87f50dc6 0x10413486bf011e) (w 0x13e404c8bc50dda 0x5400c861104ee 0xad406e4025806e 0xcdc37a849f06de)))))))) (q (q (q (q (q (q (q (w 0x1b8c431833b0486 0x9435f82e1113a 0x1b2c5e286ed04ee 0xbf2012c0370872) (w 0x542bd8099043a 0x300c4b786110032 0x166a012c025006e 0xcbc54f85c904e6)) (q (w 0xa4c20282350c8e 0x2f143a184f9002a 0x28c01b83d50742 0x23e09980890262) (w 0x23c14c8a9f07a1 0x4cc01b80890d7e 0x102a047c02507aa 0x308c22b8293082e))) (q (q (w 0x184400a821d05fa 0x25bc5e287430d3a 0xf5421c86d91806 0x940758019011e) (w 0x23e3508025806e 0xf5c01d80ed06fd 0x60413c81770e72 0x248415e81630dfe)) (q (w 0xa3416a863b0442 0x4441888891187a 0x8742bd88db0b3e 0x1a74390896f0186) (w 0x9dc0478bc51806 0x144400c8015006e 0x8c4205403b804a 0x2f143a1845707de)))) (q (q (q (w 0x5ec14984390db2 0x300c4b781c71242 0xa4c5e682d505a6 0x30c04ccbc50d3a) (w 0x300c4b783d50c22 0x2c1444040b381d6 0xdbc01c827500c6 0x1bfc32481770aae)) (q (w 0xb4c16a863b0c6a 0x197a063c7f51122 0x6040638bcd04f2 0x24840a2890f02f6) (w 0x71c0598299043a 0x25bc321870f011e 0x2f1460184350d3a 0x5401285110032))) (q (q (w 0x9601b803b01d6 0x11cc0d9403b80ae 0x94131804e80af 0x2c4215408f806e) (w 0x5400c808f0167 0x138a047c03b004a 0x197c10e830b04f2 0x25c42b785c505a2)) (q (w 0x10d434e86430e1e 0x3ac0e38bc51806 0x13c276803b011e 0x6400a8037004a) (w 0x225453c8126804b 0x5420a80f116ee 0xdc5e2869d0862 0xee35080250032))))) (q (q (q (q (w 0x9401d841511b5 0x3e436a403b806e 0x8d42b58647060e 0x22409880a304fa) (w 0x4cc00a84f9082a 0xec601868b0742 0x13e3508037004a 0x3c410e888f0131)) (q (w 0x300c4b780c307aa 0x9401b80eb009e 0xee01d80150032 0x22640c383350a39) (w 0xe2c0d1821f0b32 0x88c36b83cf0956 0x300c3218431121a 0xe3436e818d1452))) (q (q (w 0xa3c146875105b2 0x13e5e2869d16ee 0x544006847900c1 0x5413b826905f2) (w 0x219401b84f90032 0xa7a047c0250d7e 0x1a5c05e83f7102a 0x312c53a86f501ba)) (q (w 0xd0424f808f0082 0x227c35f88650cc6 0x1bb427c801504ee 0x9421c86cb178a) (w 0x9e44e4408f806e 0xa5c2cc86ff1132 0x13c36b86fd079e 0x28a460186430862)))) (q (q (q (w 0xb641c686dd031a 0x1a745bb828d0ea2 0x6400a808f178a 0xec2f88037004a) (w 0x241444f404f8d42 0x25bc10e84c9114a 0x13c01280191806 0x734236408f806e)) (q (w 0x7bc2ab803501da 0x9e402081770882 0x15c35686610302 0x58c31a863b1242) (w 0x225462f890f10ca 0xb4c16a828f114a 0x1af44b7870f0442 0x167c46d84c900c2))) (q (q (w 0x2f1460184350862 0x9400c801504ee 0x144401b803b0be2 0xd6027821d011e) (w 0x1012027c1510f91 0x131418486d7046e 0x10c42b8816b09be 0x2f143a882d9071a)) (q (w 0x4f4013804f00af 0x1012013c0eb0286 0x15d40d18157060a 0x163c4328ad500be) (w 0x24140bd8181113e 0x225410e8921088e 0x2f1439080eb038e 0x9c601896f0c86)))))) (q (q (q (q (q (w 0x64012803b0be2 0x15c01a8037002a 0x6401d85f101d6 0xd401b8025002a) (w 0x6626488a4802b 0x9645280550f11 0x1182013c0ef0919 0x12940438a011536)) (q (w 0x20e442088330ae2 0x1d4439088351076 0xfc41ad4035978a 0xefa01bc0150ee6) (w 0x18c22f803909a6 0x19341a682a9061a 0x18ec0b1890f0ae6 0xb54390896f0cae))) (q (q (w 0x14bc0c2817d05a6 0x8742718bc51806 0x2094413859f0992 0x208408c8b971056) (w 0xf0400a88170f9e 0x19c01cc58b0d7e 0x156201cc039019e 0x17d432b88b9074e)) (q (w 0x1bfc38e84f10b66 0x1ccc5f4863b0562 0xa7434e872112de 0x300c0c682d305aa) (w 0x8742cf88db178a 0x25bc16982068077 0x874601859f11b6 0xe62c78038809f)))) (q (q (q (w 0x20b202bc0bf0da9 0x57c323405f8992 0xa2c21684a280c3 0xd446d83af0712) (w 0x13e401c85f10d7e 0x18e13080e4806b 0x23e51586db04dd 0x26612883f90479)) (q (w 0x2640b0815f065d 0x83c1d780cf06a2 0xf3404d82128133 0x72400b85b10b66) (w 0xf9c28f85c908a2 0x6bc47b8baf1242 0x14f45ef825902f2 0x25bc21c89330782))) (q (q (w 0x6343998a291806 0x20a00bc6bf0072 0x2104393809f128a 0x162c41d88e5002e) (w 0xa2c5e282b90e42 0x20e446d80cf043a 0x1afc00a87d3102e 0xdbc13a881e802f)) (q (w 0x138c32887b101b6 0x2e5c413821d0852 0x1afc00a87ff08ba 0x71c06486ea8107) (w 0xa2c5ef81791242 0x14f4067835111b6 0x1afc601896f0106 0x8b445b409b8072))))) (q (q (q (q (w 0x23dc49085c90562 0x167c1458bdf02f2 0x25bc041853d11b6 0x26c01c86bf1806) (w 0x28ea04dc0170b16 0xfac4418c4b030a 0x1b642648921009e 0x24cc1d68c0312de)) (q (w 0xcc1a883a30872 0x25c06480bf1252 0x30c00c81c701a6 0x300c0c6896f0e66) (w 0x20c06786bf002a 0x5e04d80170b16 0x6600a805f102d 0x205c264802d1059))) (q (q (w 0x5c01c86bf002a 0x262016c58b09f2 0x1f52019c03901a6 0x5c067803506a2) (w 0x7b201ac58b005a 0x2f8406980bf1896 0xd449484c906a2 0x1afc2cf8727019e)) (q (w 0x162c27c802d0066 0x5e01680c9002e 0x5a016c0d50331 0x13540e740178b1e) (w 0x44c064868d00de 0x46409980cf00ae 0xea200bc017002a 0xa2019c20d038a)))) (q (q (q (w 0x5441583970ba2 0x33c0334035802e 0xd601a86a10073 0x15e4168087103d) (w 0x97c5f183f70f69 0xb9449b873b0dfa 0xd3c1a98343061a 0x1f3c2f887ff16b6)) (q (w 0x10f441380031042 0x205c5e2869d084a 0x10d4387818d0e66 0xb7c3508017002a) (w 0xa45e287a90d3a 0x209c0018817006a 0x5400b89e90e62 0xdc00683e280bf))) (q (q (w 0xde00b8015105a 0x207c041c36f08cd 0x209438382ab0dea 0xb7c41686a10006) (w 0x1ea434e86cb093e 0x17c04b8bc50872 0x206c4f48731104e 0x5c00a88170006)) (q (w 0x2fc4df405f806a 0x1f040138c4e8133 0x107c04383670472 0x1bb423680c50132) (w 0x10e43658bc50e42 0x1bec5508c48804f 0x16f4432890d00e2 0x1c600b83e5083a))))))) (q (q (q (q (q (q (w 0x11b204dc0d300bd 0x58a04cc0170132 0xd1c1788be3034a 0x1e641e1893707f6) (w 0x2e240f180bf137e 0xfb41f580710a7a 0x216442e84ef0132 0x62c417885f0fae)) (q (w 0x2f1434e805f0d42 0x26c04b818d1452 0x26601a80170e62 0xaac37a80830f39) (w 0x1c1c05f8c6704b6 0x25c21c86cb0d42 0x272041c45107ca 0x107c40e832b044e))) (q (q (w 0x115424f8083004e 0x198c1a083f5018a 0x28a404c83e5049a 0x2f140c686ed0e42) (w 0x1cc404d80970d42 0xd602f8035002e 0x87446d8a331171 0x17e4415800300bf)) (q (w 0x5400b803513d2 0x20ba041c0d30007 0x1ba204cc017101e 0x19c00b8035017a) (w 0xb5432e409b8006 0x6ac130883108b2 0x167c33185f91172 0x5404d83e511b6)))) (q (q (q (w 0xd410e8083012e 0x13c0e3803a8137 0x20bc43187d710b2 0xe3a01dc017002a) (w 0xf9410e85f90fea 0x26c288803b013b 0x56407d403b806a 0x3d45f089df0f32)) (q (w 0x6bc0c8815b017e 0x14f4064825917be 0x10e44178411101a 0xb4446d828b002e) (w 0x26e04b80350b3e 0x7bc299868f0541 0x198c45c80c5071e 0x167c13086bd07ca))) (q (q (w 0x2f1439083c911b6 0x264104409f843a 0x26c16a85110b12 0xf24061809f105e) (w 0x24cc390896f04c2 0x2f1460188db0b3e 0x87401d85f10872 0xd400a8083012e)) (q (w 0x1dca001c003002e 0x25436f87b1001a 0x207c00b89e90052 0x20ac00a80030092) (w 0x13e42094029802a 0x54024800900ee 0x1cc401b86a1002e 0xa606980030052))))) (q (q (q (q (w 0x1f3c1e781751059 0x209c480882b1042 0x205c40d89e90e62 0x25c0018017002a) (w 0x1a8401c80358052 0x7f41b4814c8077 0x13e419780bf050a 0x20e39883af0a7a)) (q (w 0x114463482df1895 0x1c434e846d004e 0x20c00b8097178a 0x2fc00180290076) (w 0x20b2013c6a1006a 0x207c0f487050162 0x206c4f48049043a 0x34c00b8015102e))) (q (q (w 0x25da014c0270006 0x27a423680190162 0xc00b80151036 0x6601c8029004e) (w 0x5c41780b30821 0x30c04f40358006 0x10e4601893312de 0xd62f88035002a)) (q (w 0x9c01480970032 0x27a42fc882a8033 0x34c014c017002a 0x2c401b403b804e) (w 0x5c00a881b0b12 0xc01380190076 0xa4013400381a6 0x5404c804e8053)))) (q (q (q (w 0x5c42c87d7105e 0x228a00bc5110b12 0x8240e385891202 0x2ee4061826105aa) (w 0x1be428186a712de 0x175447d862d0d22 0x5c1f280bf135a 0x6428880150052)) (q (w 0x9c10e8003012e 0x9c0018097006a 0x5e05f82be8007 0xe00180150232) (w 0x1e643ce87f30f45 0x66085889e802b 0x26ea013c08f0711 0x26dc16783bb015a))) (q (q (w 0x92c00140298006 0xde1798002806b 0xa01dc3710005 0x4240014049821a) (w 0x1c61618002809f 0xa041c0f70005 0xb1c001408f820a 0x2661658002812f)) (q (w 0xa04dc2cd0005 0xb3c001409f8592 0x2b612780028147 0xa01ec03d0005) (w 0x94c00140b183b2 0x31e0ea80028167 0xa066c2f70005 0x10fc00140db931a)))))) (q (q (q (q (q (w 0x3b65ce800281cb 0xa078ca810005 0x13ec00140f392ae 0x3de1e2800281eb) (w 0xa07cc6750005 0x252400140fb8f5e 0x2ee05d80028207 0xa082cb3f0005)) (q (w 0x170400141099186 0x4362e180028217 0xa088c5df0005 0xa0c001411388a6) (w 0x48e23280028243 0xa092c4690005 0x2be4001406980d2 0x4e65ea8002824f))) (q (q (w 0xa09ec46b0005 0x2a4001414388de 0x5161b280028153 0xa0a8c9e70005) (w 0x4b4001415595fe 0x55e3b48002825b 0xa0acc4810005 0x1514001415b89ea)) (q (w 0x58e0ed800282c3 0xa022c0450005 0xa24001416b8c06 0x146028800282e7) (w 0xa0bac44b0005 0x1ee400141778e1a 0x5ee53d800282f3 0xa0bec6690005)))) (q (q (q (w 0x2a0c00141818b4e 0x61e3418002830b 0xa015c02b0005 0x654001418b8d86) (w 0x65610180028323 0xa0d1ca9d0005 0x14c00141a583ba 0x69e4be800280a7)) (q (w 0xa0d5cc730005 0x2c040014117822e 0x1b60368002835f 0x217a001c08b0005) (w 0x22e45287c306ae 0x20b200cc01910c9 0x15a0c4c8250312 0x198c3db405793d2))) (q (q (w 0x15c418b41b3842e 0x6e6410882707d6 0x64209acc530269 0x1b820dfc03d022e) (w 0x12435f89bb014e 0x7060d2873100a6 0xe5a0e1c4a70ebd 0x1cc402083d105c2)) (q (w 0x70435f81a5038b 0x1afc1198040838f 0xffc1e941c9834a 0x7240d6845709ba) (w 0x71c35f80eb0082 0x6b60e081a50e62 0x115c4dc80bd00d9 0xb84371406d834a))))) (q (q (q (q (w 0xbd424f86b300da 0x1bb40d28041072e 0x1b60d686bf178a 0x4c40d6c8150911) (w 0x1cc4036813308f6 0x129c26b406d8092 0x1afc03681c48383 0x2f40c541c5834a)) (q (w 0x22436a8131038f 0xdea044c133030a 0x72e0e281c98266 0x49c06d80e90fb1) (w 0x3a6047804f01ce 0x2dc07480bd0921 0x39c0d284390dca 0x1cc407580830ee2))) (q (q (w 0x22403681cb0d7e 0x1eda01cc039038a 0x642036c8570386 0x12401480531016) (w 0x67a014c6bf0e62 0x61c0a380df0c3a 0x21bc0c880d708a2 0x6940208131102a)) (q (w 0x61a029c049032a 0x26ec01d83f90322 0xe4014805300ea 0xa635f87310092) (w 0x37443781d3137d 0x26ec1fb80538082 0x1cc40148005017a 0xa602481a50d7e)))) (q (q (q (w 0x5da044c4590465 0x22400a80b90322 0x69421c86d90082 0x67a05bc0290d7e) (w 0x191c01d807501de 0x1d60d280b90322 0x35c05980a7021d 0x2dc0ca820f00ea)) (q (w 0x1cc427c81a50072 0x22400a40758052 0xf0c1578702802b 0xeb414385bd1522) (w 0x1c05e8015004e 0x10e403a86ed0db2 0x1afc39884f9178a 0xa40d280410072))) (q (q (w 0x36c5cf810080eb 0x23c027808301ce 0x5605e8014816f 0x3b411480470151) (w 0x16f43d4849f148a 0x35e36c8014808f 0x1afc21c86e5016e 0x694020802900ea)) (q (w 0xf0c05e828681bb 0x191c3b8803b0f52 0x1cc427c80dd004e 0x20c01481a50072) (w 0x1afc03a808f009e 0x4c439881ac8053 0xa4099804908f6 0x72400a80b680eb))))))))) (q (q (q (q (q (q (q (w 0x10421c86d90dca 0xa206ec6bf034a 0x7945b440df8392 0xec22180bd0042) (w 0x13e407a864700e2 0x3740d2813b0e62 0x20c01c802900ea 0x8606f808f009e)) (q (w 0x61a014c0b11299 0x6ba014c02900a2 0xa2c0648173037e 0xf408b4071980e) (w 0x1c416880990246 0x65a01ec0210072 0x2dc49640718192 0xb4410a812100f2))) (q (q (w 0x10e46038be30dca 0xa2c047804f034a 0x1d41c3818080eb 0x13c0478071037e) (w 0x8401481a5007a 0x8601080170072 0x262014c189104d 0x3a01cc2d1037a)) (q (w 0x3e0b3816902ca 0xf61ba8c090f31 0x2702010c6a10041 0xe42714071827e) (w 0x1d60c184e28073 0x1e621d894f0415 0xca058c1a90421 0x1a7429688d1132e)))) (q (q (q (w 0xce10e8903117e 0x376152819302e5 0x114414583ab02e5 0x37e1f288fb0066) (w 0x236c2cf872100c5 0x5ca031c85f178a 0x1be4145896f0722 0xce10e80df0066)) (q (w 0x28a01bc0370961 0x37e4dd849d009a 0x3b628185050cad 0x5cc0ce816d086d) (w 0x3be01088db0516 0xb4404b810902b9 0x25e0d580210b3e 0x32c07ac15d02ed))) (q (q (w 0x1fa087c0d10203 0x49203fc131003e 0x45e010813100ca 0x49c3ec83e50129) (w 0x34408b804f01b6 0x2c2c07b41218196 0x27a09dc0210247 0x59612b813f91e2)) (q (w 0xdc010813b0016 0x4a4068813b8b12 0x4862c480410242 0x48406e812d0ce1) (w 0x4a60a481848243 0x1e3a087c161021d 0x23c02780f10c8a 0x30460186a701a2))))) (q (q (q (q (w 0x84020837d021e 0x114402f410f8242 0x21541f2805f8cc6 0x43e010810f01a6) (w 0x14003825701ed 0xdc010813b0243 0x254093413b8b12 0x49e068809581b6)) (q (w 0x43c2de80410276 0x1de402e80328277 0x4ec06985bd10aa 0x5da019c10f0042) (w 0x4c0de81270196 0x49e2de821d0082 0x49c069805f10a9 0x8408785bd0066))) (q (q (w 0x45c0bf81248067 0x2c091405f8042 0x84090802100be 0x27140e0878a821f) (w 0x6cc32284d9137e 0x68405b80bd11b6 0x4a408780e70092 0x10e4372843d0042)) (q (w 0x3da087cc030d4e 0x840b2800b0546 0x20c1c7806c8243 0x16f409080e70092) (w 0x25bc061810f043a 0x3da036c0211806 0x4b42c4802100a2 0xc740cc40f781ba)))) (q (q (q (w 0x4b410e80f7011e 0x162401b806d01ba 0xcc2f880210a22 0x1a940178b8c80db) (w 0xc3c14a849f005f 0x61c1688151037a 0x8745858109014e 0x58403680f50042)) (q (w 0x2ee40178294814f 0xb440a8849f043a 0x95c190809f07c2 0x6f42b181030096) (w 0x29c00381770102 0xcc21e802114ba 0x5407a402f80da 0x42200ac4390db2))) (q (q (w 0x545dc804b85a2 0x5840178c030d4e 0xbe03680330042 0x2060198037021d) (w 0x1e2a053c0d70871 0x2e344e0808901fe 0x300c4b7892100f2 0x9140544089843a)) (q (w 0xb441458089037a 0x2dc05e8bb911b6 0x10e460186e50d4e 0x20401780e70092) (w 0xcc21e80210252 0x2e40a7402f80da 0x1fc58580f502f2 0x6f400940338042)))))) (q (q (q (q (q (w 0xcc003807f82ee 0x482019c02102c2 0x8740368033006e 0x11a019c021005e) (w 0x1240418013037a 0x84017821d0066 0x1440a2402f80da 0xcc06780968067)) (q (w 0x84036802f06fa 0x250c3a986b6805f 0xdac117808c8067 0x10241da84190a82) (w 0x3cc24d87db0892 0x1ea41f2803c808f 0x10c023877100ae 0x2c0bb804d018e))) (q (q (w 0x84080806502b6 0x104068800d005e 0x4f405280f4807b 0x5fc09840478042) (w 0x1624023406d80ca 0x11e01e843d00da 0x95c040c17103c1 0x11c003813d02ee)) (q (w 0xf421e858900da 0x2c2c09e403d8042 0xe3c62940478042 0x138c39081530b46) (w 0x6f42de821d178a 0x2c28885f102ee 0xf4010802f008e 0x2040b2400b8b12)))) (q (q (q (w 0x2c002800702ee 0x167a005c0210b12 0xacc0fb403d8096 0x24cc365859f06ea) (w 0x11fc5e287210872 0x4c40208149002a 0xf407a806b01a2 0xbc010854b02c2)) (q (w 0x24441a040158016 0x2f840de804d026a 0xbc01e80f502ee 0x5421c89330042) (w 0x1b8405340478016 0x1400380d10082 0x560058015008e 0x6f40bb825d0145))) (q (q (w 0x5410e800b0026 0x87403f40138042 0x2c00a8013000e 0xd041ba400b8042) (w 0x1dc421c89330b3e 0x2c009c0490106 0x82005c02f0042 0x31c05d4015805a)) (q (w 0xc3c1688099013e 0x5460186a7043a 0x324010800b01ba 0xbc00580ef0016) (w 0xbc009800b019e 0x4e2c7800b8042 0x59200ac59f0041 0x2c010858b006e))))) (q (q (q (q (w 0x1eac3a9878a805b 0x138a017c9030522 0xbc0a4821d00e2 0xd440de80c10052) (w 0x3d40bb8161034e 0x1a9c21c89330042 0x57c04d40479806 0x11c005404b82ba)) (q (w 0xca023c02d0026 0xd7a019c1a300da 0x1dc4277836d13fe 0x3840a381f71356) (w 0x5840d383510c9e 0x121c168828b0096 0x24cc35380330b3e 0xb402384391806))) (q (q (w 0xb6009800b0042 0xb6016803d0041 0x162c09e803704ad 0xa62c580288067) (w 0x874243807500b1 0x6f4014802f0292 0xcc60186a702ee 0x1c03d80bd0262)) (q (w 0x84009802d000a 0x122c1a140138016 0xfb43af83c307fa 0x2e7c0dd84e9043a) (w 0x3c406d80950d36 0x23c041804f01ce 0x7424940298092 0x7e4097862903e6)))) (q (q (q (w 0x31040ac80a90bce 0x167c46d82d10516 0x1ec0278021017a 0x162c01b825701a2) (w 0x9e41b6401d811e 0x1724271849f045a 0x7e448f81bd0c52 0x121c16881590152)) (q (w 0x24cc00e821d0b3e 0xdc2c782570872 0x344020808f0b16 0x12401085f10052) (w 0x1eea005c00b0026 0x1d7c2cf888305da 0x344020800b0ee2 0xa4024808301ce))) (q (q (w 0x2e01085f10026 0x2c0108051027d 0x34c3af892c8027 0x20c04780db173e) (w 0x4c073804f0092 0x5da005c00b019e 0x16c10e8079037a 0xafa009c1330262)) (q (w 0x4e01080130172 0x1b9405b401d8016 0x20c36a8439017a 0x72014c3d50092) (w 0x2e0058029002e 0x7a4288809d0455 0xb6010800b003b 0x236a019c01d0041))))))) (q (q (q (q (q (q (w 0x14606080478b06 0x82025c1090095 0x3d2028c00b00a2 0xf60108351007a) (w 0x2b142bd8c7b09a1 0x51c5f1803f0ab6 0x69c036864f043a 0x12c21c89330082)) (q (w 0x14401e859f05a2 0xb6016800b0042 0xb401ec0bd008d 0x3c2016c00b0042) (w 0x31ea023c0690af6 0x236c2ad811f0bf2 0x11a025c4391266 0x2c010802d007a))) (q (q (w 0xb440158096805b 0xae01680210b3e 0x218c42b810710a9 0x34c0338511013a) (w 0xac016800b0042 0x2c2c780668057 0x3e2005c02d0056 0x2ee410582d1037a)) (q (w 0x2a015c6a712de 0x4a005c02d019e 0x2c00b800b0052 0x11640d487928017) (w 0x14c43789bf04b6 0x28a4601868b0082 0xcdc0584013831a 0x1ae405c806e8053)))) (q (q (q (w 0x69c098801f00e6 0x94432401f8266 0x1bac0748942804b 0x26a016c08f009e) (w 0xd408885610156 0x9bc0b582ad0c4a 0x24c1d7861d036e 0xa4401487a2806b)) (q (w 0x28a44b1863d0042 0xf60be814c8053 0x1461d781fd06d2 0x50a029c00b0841) (w 0x20c03682dd000e 0x2c01086d50d72 0x2b44a68186800f 0x127c0aa40598016))) (q (q (w 0x3440ae800280cf 0xe18d80cb020a 0x7ac4b484a50705 0x32c06887e11322) (w 0x1a4478816280d3 0x162403b80210742 0x874388800b0006 0x38c0c340038042)) (q (w 0x55c2638049093a 0x159c4f98a4b089e 0x24c01a8565154e 0xafc00a40358caa) (w 0x8200ac17b05a2 0x29416e80490026 0xc2c48049002a 0x1a9c01489028027))))) (q (q (q (q (w 0x15c1d68c030de2 0x5615f83e50042 0x162400a89bf0335 0xc02080350026) (w 0x82001c0210016 0xc2c482bf03d2 0x19403581428007 0x6c4048808d0256)) (q (w 0x15042de85c7036a 0x4dc1de83b70fee 0x189c0ff8b0905a2 0x14c12380090ade) (w 0x8741d083af006e 0x2c0a004c0210016 0x127c0508401054e 0xde41b188df0036))) (q (q (w 0x12418d84070236 0x4e1d0800b0042 0x24cc0068055031d 0x1dc44688997136a) (w 0x1a7435186a5186e 0xf941d089031606 0xe841488056802b 0x1e9406c879c8037)) (q (w 0x4c00a801b0f56 0xc00483a10042 0x3462481fa8027 0x25ec4da8a270b7a) (w 0x217c322869f0d46 0x4c3cc881b10ca 0x8741d080030012 0xc010837d0042)))) (q (q (q (w 0xdc06a80508013 0x24003800b0042 0x289c416400d8006 0x1bcc14889b5104e) (w 0x87422c80c50baa 0x1e341c7401387ca 0x4e10e83e50026 0x4c3eb806310c9)) (q (w 0x14441be4013843a 0x104003800d0026 0xc01085f10012 0x8741d08be28013) (w 0x3600485830042 0x160c006800711b5 0xe01080030012 0x64c003c3850219))) (q (q (w 0x232004c00b025a 0xed40b684850062 0x242668301063e 0x53c529810b09f2) (w 0x55409883dd023a 0x118c02182d101be 0x1407281f5009a 0x1640c3817b002e)) (q (w 0xc05680210092 0x14a400340058016 0x2aec168814509f2 0x34c0c080cf02ea) (w 0x140058003015a 0x163c001c003002e 0x1e2c58002800b 0x2c27c80110711)))))) (q (q (q (q (q (w 0xa4452882808013 0x20b42eb8826801b 0x300c46d868b001a 0xce40a885c9093e) (w 0xd4409e82350022 0x841e080450092 0x1c004800b09f2 0x167a006c003000a)) (q (w 0x73c038821d0072 0xf04022802f0106 0x2f14376869d0016 0x1c0018009001a) (w 0x6e2009c0050042 0x2a2460885310656 0x15c40b788730cae 0x207c41688270432))) (q (q (w 0x30c0098793104a 0x1c843a8896f01da 0xf040228bc51806 0x3400580210be2) (w 0x1c00180050012 0x160c46d8020800b 0xc1e08045000a 0x20c36a40058016)) (q (w 0xe0018005003e 0x5040b585810b89 0xc0058001036e 0x2c04980fd0003) (w 0x200c3a940058006 0x404940078966 0x2c03e40018016 0x12ec01e40098006)))) (q (q (q (w 0x8c1d780850c12 0x36001800b006e 0x2cc01380110765 0xc005855d0712) (w 0x47c1b780668023 0xac36686f90ad2 0x4e1f8805d043a 0x2f1417686ed0229)) (q (w 0x21437340158b3e 0x9c2e285210772 0x4dc1d981ff019a 0xdc30481130b1e) (w 0xc010800d075e 0x1314012400d8016 0x22c390894f1272 0x16f410e8bc50876))) (q (q (w 0xd4405e8142802f 0xb416880fa8037 0xc05e80210b3e 0x163c2c4800d0047) (w 0x52c00b8020804b 0x340018025028e 0x4e2006c58f0b12 0x163c00e4017828e)) (q (w 0x6a006c00d0042 0xc00580210092 0xb403681428037 0xc0058021017a) (w 0x16f4439401d8742 0x2f14390801d0726 0x7a00ec0eb0042 0x62c02f401f838e))))) (q (q (q (q (w 0xe840c28c1f017a 0xc00681330172 0x7c2c4801d0b12 0xf2a006c003001a) (w 0x257c24f82d1043a 0x11440428475016a 0x8400480050002 0x600583af0006)) (q (w 0x13e41be801b0021 0x600680210002 0x2c0278049001d 0xc0a38184800b) (w 0x3e00080328013 0xc05180b902b9 0x3a008c00b0076 0x11c08b401d8b16))) (q (q (w 0x840a580bd0172 0xfc456240258006 0x3c00d84870096 0x4004801d004a) (w 0x31bc00840018042 0xc05e814b0092 0x3e06080028013 0x3c002806d0021)) (q (w 0x1600180b9017a 0x463db80130ed5 0xb4402d83df0eed 0x440a381390fba) (w 0x1e01080070006 0x21ec62884e710ad 0x64043800700ae 0x8410e800f0082)))) (q (q (q (w 0x3400080050b7a 0x8a007c58b000f 0x182008c0030296 0x2400880c1034e) (w 0x2c0a580bd0172 0x3c27c80010006 0x2bc3e44009801a 0x1dc44d5803f002a)) (q (w 0x2f14376859f0016 0x8421d89b501da 0x2c00b80028017 0x167c4a782d10186) (w 0x2400780010876 0x6c00340018042 0x2e4a000c00f0002 0x268c2de84e70106))) (q (w 0x141cc821d183e 0x4cc1ea8119003e 0x3400180210002 0x3017e) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h31 h32 h48 h55 h56 h59 h61 h75 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4020,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),Z2077,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2281,Z3572⟩,⟨Z653,(R Z1552 u96 96),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨Z934,Z1875,Z2788,Z3912⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4042,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u32 Z1196 32),(R u34 Z2122 34),Z3223⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1418,(R u48 Z2330 48),Z3616⟩,⟨Z719,(R u98 Z1736 98),(R u119 Z2621 119),Z3826⟩,⟨Z970,(R u34 Z1910 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1251,(R Z2191 u59 59),Z3337⟩,⟨(R u79 (R u75 Z545 75) 79),Z1481,Z2374,Z3668⟩,⟨(R u48 Z795 48),Z1770,Z2682,Z3854⟩,⟨Z1027,Z1958,(R (R Z2959 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨Z319,Z4111,Z319,Z319⟩,(R u18 Z1299 18),(R u48 Z2236 48),Z3493⟩,⟨(R u75 Z598 75),Z1509,(R u48 Z2453 48),Z3735⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z2733,Z3883⟩,⟨Z1072,(R u48 Z2016 48),Z2994,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1151 u31 31) u55 55),Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3578⟩,⟨(R u79 Z658 79),(R u32 Z1623 32),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨Z938,Z1882,(R u127 (R u119 Z2843 119) 127),Z3917⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,(R u56 (R u32 Z1202 32) 56),(R u34 Z2132 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4166,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1436,Z2339,Z3620⟩,⟨(R u79 (R u75 Z751 75) 79),(R u98 Z1742 98),(R u119 Z2633 119),Z3830⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),Z2920,Z3938⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,(R u75 Z2200 75),Z3382⟩,⟨(R u79 (R u75 Z550 75) 79),(R (R Z1496 u95 95) u125 125),(R Z2378 u112 112),Z3684⟩,⟨(R u79 Z805 79),Z1789,(R Z2699 u120 120),Z3861⟩,⟨Z1039,(R Z1979 u55 55),Z2965,Z3960⟩⟩,⟨⟨⟨Z330,Z4116,Z330,Z330⟩,(R u82 Z1316 82),Z2247,Z3505⟩,⟨Z624,(R u32 Z1514 32),(R (R u48 Z2460 48) u64 64),Z3745⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),(R u119 Z2742 119),Z3895⟩,⟨(R u18 Z1083 18),(R u56 Z2021 56),Z3004,Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4031,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u119 Z1168 119),Z2103,Z3177⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,(R u32 Z1400 32),Z2309,Z3589⟩,⟨Z664,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2594,Z3805⟩,⟨Z951,Z1893,(R u127 (R u119 Z2850 119) 127),Z3922⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4054,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1232 u96 96) u120 120),(R u98 Z2151 98),Z3318⟩,⟨Z486,Z1452,(R u48 Z2344 48),Z3637⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1752,(R u56 Z2653 56),Z3835⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨Z247,Z4099,Z247,Z247⟩,Z1277,Z2223,Z3399⟩,⟨(R u79 (R u75 Z556 75) 79),Z1500,(R u63 (R u48 Z2388 48) 63),Z3706⟩,⟨Z830,(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨Z1048,(R u119 Z1987 119),Z2971,Z3984⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4121,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1329 82),Z2258,Z3536⟩,⟨(R Z640 u15 15),Z1532,Z2511,Z3760⟩,⟨(R u82 Z910 82),Z1854,(R u56 Z2755 56),Z3900⟩,⟨(R u18 Z1094 18),(R u56 (R u48 Z2031 48) 56),Z3071,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1187 32),(R Z2114 u97 97),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1407 32),(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨Z963,(R Z1901 u97 97),(R u56 Z2872 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1239,(R u98 Z2160 98),Z3327⟩,⟨(R u79 (R u75 Z539 75) 79),(R (R Z1471 u31 31) u61 61),Z2362,Z3644⟩,⟨(R u32 Z791 32),Z1764,(R u56 Z2664 56),Z3841⟩,⟨(R u82 Z1012 82),(R u98 Z1948 98),Z2946,Z3950⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4106,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1286,(R u48 Z2230 48),Z3456⟩,⟨(R Z586 u11 11),(R u32 Z1504 32),(R u63 Z2399 63),Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R u119 Z2727 119),Z3879⟩,⟨Z1063,(R Z2006 u111 111),Z2989,Z3994⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1343,(R Z2270 u112 112),Z3542⟩,⟨(R u79 Z648 79),Z1536,(R Z2537 u97 97),Z3764⟩,⟨Z917,Z1867,(R u56 Z2767 56),Z3907⟩,⟨(R u82 Z1109 82),Z2065,Z3091,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4022,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1129,Z2080,Z3111⟩,⟨⟨Z361,Z4132,Z361,Z361⟩,Z1369,Z2285,Z3574⟩,⟨Z654,(R u32 Z1617 32),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨Z935,Z1877,Z2789,Z3913⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4043,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u56 (R u32 Z1197 32) 56),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4160,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1424,(R u48 Z2331 48),Z3617⟩,⟨Z720,(R u98 Z1737 98),Z2623,Z3827⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4079,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1254,(R (R Z2193 u11 11) u59 59),Z3339⟩,⟨(R u75 Z546 75),Z1490,Z2375,Z3670⟩,⟨(R u48 (R u32 Z796 32) 48),Z1777,Z2683,Z3858⟩,⟨Z1032,Z1959,(R (R Z2960 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4112,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u18 Z1302 18),(R u48 Z2240 48),Z3495⟩,⟨(R u75 Z601 75),Z1510,(R (R u48 Z2456 48) u64 64),Z3738⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2736,Z3884⟩,⟨Z1076,(R u56 Z2017 56),Z2995,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4027,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,Z1394,(R Z2300 u61 61),Z3579⟩,⟨(R u79 Z659 79),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨Z941,Z1886,(R u127 (R u119 Z2846 119) 127),Z3918⟩⟩,⟨⟨⟨Z176,Z4048,Z176,Z176⟩,Z1211,(R u34 Z2134 34),(R Z3228 u125 125)⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1440,(R u48 Z2341 48),Z3632⟩,⟨(R u79 Z752 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123),Z3831⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z2921,Z3939⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1268,(R u75 Z2205 75),Z3384⟩,⟨(R u79 (R u75 Z551 75) 79),(R (R Z1497 u95 95) u125 125),(R Z2379 u112 112),Z3686⟩,⟨(R u79 Z808 79),Z1792,Z2700,Z3863⟩,⟨Z1043,(R Z1982 u55 55),Z2966,Z3981⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4117,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1319 82),Z2252,Z3517⟩,⟨Z628,(R u32 Z1515 32),(R (R u48 Z2461 48) u64 64),Z3756⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2745,Z3896⟩,⟨(R u18 Z1087 18),(R u56 (R u48 Z2025 48) 56),Z3015,Z4006⟩⟩⟩,⟨⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R Z1176 u95 95),Z2106,Z3194⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R u32 Z1401 32),Z2311,Z3591⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2597,Z3806⟩,⟨Z952,Z1894,(R u127 (R u119 Z2852 119) 127),Z3923⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,(R (R Z1233 u96 96) u120 120),(R u98 Z2152 98),Z3319⟩,⟨Z497,Z1464,(R u48 Z2345 48),Z3639⟩,⟨Z777,Z1754,(R u56 Z2654 56),Z3837⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z275,Z4101,Z275,Z275⟩,Z1280,(R u48 Z2224 48),Z3410⟩,⟨(R u79 (R u75 Z557 75) 79),(R u32 Z1501 32),(R u63 (R u48 Z2390 48) 63),Z3716⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨Z1051,(R u119 Z1994 119),Z2972,Z3985⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4122,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1332 82),Z2259,Z3538⟩,⟨(R u79 Z645 79),Z1533,Z2512,Z3761⟩,⟨(R u82 Z912 82),Z1855,(R u56 Z2756 56),Z3901⟩,⟨(R u82 Z1103 82),Z2041,Z3085,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4038,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u32 Z1190 32),(R Z2115 u97 97),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1411 32),(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z707,(R u34 Z1719 34),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨Z964,(R Z1903 u97 97),(R u56 Z2875 56),Z3929⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4060,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,(R u98 Z2161 98),Z3328⟩,⟨(R u75 Z541 75),(R (R Z1473 u31 31) u61 61),Z2363,Z3651⟩,⟨(R u48 Z792 48),Z1765,(R u56 Z2665 56),Z3847⟩,⟨Z1021,(R u98 Z1949 98),Z2947,Z3951⟩⟩,⟨⟨⟨Z300,Z4107,Z300,Z300⟩,(R u18 Z1290 18),Z2232,Z3488⟩,⟨(R Z588 u11 11),Z1506,(R u48 Z2446 48),Z3724⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),(R u119 Z2729 119),Z3880⟩,⟨Z1069,Z2011,Z2990,Z3995⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4127,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1363 u31 31) u59 59),(R Z2271 u112 112),Z3543⟩,⟨Z650,Z1545,(R Z2538 u97 97),Z3765⟩,⟨Z922,Z1868,(R u56 Z2768 56),Z3908⟩,⟨(R u82 Z1113 82),Z2067,(R (R Z3092 u59 59) u64 64),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4023,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,Z2083,Z3112⟩,⟨⟨Z377,Z4141,Z377,Z377⟩,(R u75 Z1370 75),Z2294,Z3575⟩,⟨(R u79 Z656 79),(R u32 Z1618 32),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨Z936,Z1880,Z2799,Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1199 32),(R u34 Z2128 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4161,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1429,(R u48 Z2332 48),Z3618⟩,⟨Z721,(R u98 Z1739 98),(R u119 Z2627 119),Z3828⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4081,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1256,(R (R Z2195 u11 11) u59 59),Z3341⟩,⟨(R u75 Z547 75),(R Z1494 u95 95),(R Z2376 u112 112),Z3680⟩,⟨(R u48 (R u32 Z797 32) 48),Z1779,Z2693,Z3859⟩,⟨Z1037,Z1962,(R (R Z2961 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4113,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1303 18),(R u48 Z2241 48),Z3496⟩,⟨Z617,(R u32 Z1512 32),(R (R u48 Z2458 48) u64 64),Z3739⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),(R u119 Z2738 119),Z3885⟩,⟨(R u18 Z1077 18),(R u56 (R u48 Z2019 48) 56),Z2997,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4028,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u31 31) u55 55),Z2096,(R Z3121 u123 123)⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,(R u32 Z1395 32),(R Z2302 u61 61),Z3582⟩,⟨(R u79 Z660 79),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨Z948,Z1887,(R u127 (R u119 Z2847 119) 127),Z3920⟩⟩,⟨⟨⟨Z184,Z4049,Z184,Z184⟩,Z1214,(R u98 Z2145 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z452 65),(R Z1441 u96 96),(R u48 Z2342 48),Z3633⟩,⟨(R u79 (R u75 Z755 75) 79),Z1746,Z2647,Z3832⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z2922,Z3942⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4093,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,(R u75 Z2211 75),Z3388⟩,⟨(R u75 Z554 75),(R Z1498 u125 125),(R Z2381 u112 112),Z3688⟩,⟨Z814,(R Z1794 u97 97),Z2710,Z3866⟩,⟨Z1044,(R Z1983 u55 55),Z2968,Z3982⟩⟩,⟨⟨⟨Z332,Z4118,Z332,Z332⟩,(R u82 Z1323 82),Z2253,Z3521⟩,⟨Z637,(R u32 Z1516 32),Z2488,Z3758⟩,⟨(R u82 Z907 82),Z1850,(R Z2751 u125 125),Z3898⟩,⟨(R u18 Z1088 18),(R u56 (R u48 Z2028 48) 56),Z3016,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4033,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,Z2109,Z3197⟩,⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1404,Z2320,Z3593⟩,⟨Z691,(R u34 (R u1 Z1666 1) 34),Z2598,Z3808⟩,⟨Z953,Z1898,(R (R u119 Z2855 119) u120 120),Z3924⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,(R u98 Z2154 98),Z3323⟩,⟨Z498,(R (R Z1469 u31 31) u61 61),Z2354,Z3641⟩,⟨(R u32 Z789 32),Z1756,Z2655,Z3839⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1282,(R u48 Z2228 48),Z3434⟩,⟨(R u75 Z558 75),(R u32 Z1502 32),(R u63 Z2394 63),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨Z1057,(R u119 Z1996 119),Z2977,Z3986⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4123,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1334 82),Z2265,Z3539⟩,⟨(R u79 Z646 79),Z1534,Z2513,Z3762⟩,⟨(R u82 Z914 82),Z1860,(R u56 Z2757 56),Z3902⟩,⟨(R u82 Z1107 82),Z2044,Z3086,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2116 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z429 u11 11),Z4156,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u32 Z1412 32),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z713,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨Z966,Z1905,(R u56 Z2878 56),Z3930⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1247,Z2170,Z3333⟩,⟨(R u79 (R u75 Z543 75) 79),Z1478,Z2364,Z3661⟩,⟨(R u48 (R u32 Z793 32) 48),Z1766,Z2671,Z3848⟩,⟨Z1023,(R u98 Z1950 98),Z2948,Z3953⟩⟩,⟨⟨⟨Z310,Z4108,Z310,Z310⟩,(R u18 Z1293 18),Z2233,Z3489⟩,⟨(R u75 Z594 75),Z1507,(R u48 Z2448 48),Z3726⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),(R u119 Z2730 119),Z3881⟩,⟨Z1070,(R u48 Z2013 48),Z2991,Z3996⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4128,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),(R Z2275 u112 112),Z3553⟩,⟨Z651,Z1546,(R Z2539 u97 97),Z3773⟩,⟨Z924,Z1872,Z2778,Z3910⟩,⟨(R u82 Z1119 82),Z2070,(R (R Z3093 u59 59) u64 64),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1141,Z2086,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z383,Z4142,Z383,Z383⟩,(R u75 Z1381 75),(R Z2297 u61 61),Z3577⟩,⟨(R u79 Z657 79),(R u32 Z1620 32),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨Z937,Z1881,(R Z2802 u120 120),Z3916⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4045,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u56 (R u32 Z1200 32) 56),(R u34 Z2131 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4165,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1430,(R u48 Z2333 48),Z3619⟩,⟨Z722,(R u98 Z1740 98),(R u119 Z2632 119),Z3829⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2912,Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,(R (R Z2196 u11 11) u59 59),Z3357⟩,⟨(R u75 Z548 75),(R (R Z1495 u95 95) u125 125),(R Z2377 u112 112),Z3683⟩,⟨(R u79 Z804 79),Z1780,(R Z2696 u120 120),Z3860⟩,⟨Z1038,Z1971,(R (R Z2964 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨Z329,Z4114,Z329,Z329⟩,(R u18 Z1306 18),(R u48 Z2242 48),Z3498⟩,⟨Z618,(R u32 Z1513 32),(R (R u48 Z2459 48) u64 64),Z3741⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),(R u119 Z2739 119),Z3886⟩,⟨(R u18 Z1081 18),(R u48 Z2020 48),Z3003,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1155 u31 31) u55 55),Z2102,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u32 Z1399 32),Z2307,Z3587⟩,⟨Z663,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨Z949,Z1892,(R u127 (R u119 Z2849 119) 127),Z3921⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4053,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1230 u96 96) u120 120),(R u98 Z2148 98),Z3317⟩,⟨Z460,Z1447,(R u48 Z2343 48),Z3635⟩,⟨(R u79 (R u75 Z761 75) 79),Z1751,(R u56 Z2652 56),Z3833⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z2932,Z3943⟩⟩,⟨⟨⟨Z244,Z4097,Z244,Z244⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3397⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3697⟩,⟨(R (R Z829 u96 96) u112 112),(R Z1795 u97 97),Z2719,Z3868⟩,⟨Z1046,(R Z1984 u55 55),Z2969,Z3983⟩⟩,⟨⟨⟨Z333,Z4119,Z333,Z333⟩,(R u82 Z1325 82),Z2257,Z3524⟩,⟨Z638,Z1525,Z2499,Z3759⟩,⟨(R u82 Z909 82),Z1852,Z2753,Z3899⟩,⟨(R u18 Z1089 18),(R u48 Z2029 48),Z3017,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1184 32),(R Z2112 u97 97),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4152,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1406 32),(R (R Z2323 u111 111) u125 125),Z3596⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z2610,Z3809⟩,⟨Z960,(R Z1899 u97 97),(R u56 Z2871 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4058,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1236,(R u98 Z2157 98),Z3325⟩,⟨(R Z509 u66 66),(R (R Z1470 u31 31) u61 61),Z2361,Z3642⟩,⟨(R u48 Z790 48),Z1763,Z2656,Z3840⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨Z288,Z4104,Z288,Z288⟩,Z1285,(R u48 Z2229 48),Z3446⟩,⟨(R u75 Z562 75),(R u32 Z1503 32),(R u63 Z2396 63),Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3878⟩,⟨Z1058,(R u119 Z2000 119),Z2978,Z3993⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4125,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1341,Z2269,Z3540⟩,⟨(R u79 Z647 79),Z1535,Z2525,Z3763⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,Z2762,Z3906⟩,⟨(R u82 Z1108 82),Z2064,Z3087,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4040,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u56 Z1192 56),(R u34 Z2119 34),Z3222⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4157,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u32 Z1413 32),Z2329,Z3615⟩,⟨Z718,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨Z967,(R u34 Z1906 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3932⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4063,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1248,Z2172,Z3335⟩,⟨(R u79 (R u75 Z544 75) 79),Z1479,Z2365,Z3665⟩,⟨(R u32 Z794 32),Z1768,Z2681,Z3849⟩,⟨Z1025,Z1955,Z2958,Z3954⟩⟩,⟨⟨⟨Z316,Z4109,Z316,Z316⟩,(R u18 Z1297 18),(R u48 Z2235 48),Z3491⟩,⟨(R u75 Z597 75),Z1508,(R u48 Z2450 48),Z3733⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),Z2732,Z3882⟩,⟨Z1071,(R u56 Z2014 56),Z2992,Z3997⟩⟩,⟨⟨⟨Z349,Z4130,Z349,Z349⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2276,Z3560⟩,⟨Z652,(R Z1547 u96 96),Z2541,Z3774⟩,⟨Z926,Z1874,Z2787,Z3911⟩,⟨(R u82 Z1120 82),Z2076,(R (R Z3094 u59 59) u64 64),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
