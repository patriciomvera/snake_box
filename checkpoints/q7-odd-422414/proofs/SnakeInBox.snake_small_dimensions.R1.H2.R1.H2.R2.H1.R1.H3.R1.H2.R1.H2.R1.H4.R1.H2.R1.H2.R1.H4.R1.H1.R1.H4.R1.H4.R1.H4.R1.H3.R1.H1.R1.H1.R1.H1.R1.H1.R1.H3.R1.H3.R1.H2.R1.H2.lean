import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2576951 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 639022) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 8707854109071898132620) (lf 2072701)) (node (node (lf 774704907479523466) (lf 16643981379) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685090997) (lf 12617996333166656798742) (lf 3424567)) (node (lf 48932092846089) (lf 103366643826842) (lf 139103053766813) (lf 3211625)) (node (lf 1400995) (lf 1745101) (lf 16980484301) (lf 105563317338136))) (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 14027432081) (lf 1139544861982818492)) (node (node (lf 10035389090457605750796) (lf 14362132566) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 101167352135846) (lf 5973385241) (lf 3506497)) (node (lf 50031738707979) (lf 35738221912093) (lf 12987084340327049003088) (lf 3391859)) (node (lf 30239724216359) (lf 5973286983) (lf 1666395641519816786) (lf 102265050841116))) (node (node (node (lf 92919001391241) (lf 12483084346) (lf 92919001391241) (lf 92919001391241)) (lf 63225878454323) (lf 133605092925651) (lf 3482023)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 66524816023593) (lf 51133398278219) (lf 3440975)) (node (lf 1286173) (lf 139101174472861) (lf 1908965) (lf 3416479)) (node (lf 7046832169) (lf 15638012041) (lf 112434676543674628493180980) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (lf 6863008549520194945170) (lf 7852499029) (lf 3260709)) (node (lf 118207768879251) (lf 136901614182553) (lf 1810525) (lf 3391835)) (node (lf 1286297) (lf 1597507) (lf 16712016073) (lf 13087408144)) (node (lf 58827831877675) (lf 6241755211) (lf 66528305946681) (lf 1335397)))) (node (node (node (node (lf 1597575) (lf 1876014) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 43435743043599) (lf 14020102025498824900700)) (node (node (lf 25839664226315) (lf 14362001486) (lf 25839664226315) (lf 25839664226315)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3359035)) (node (lf 14563877015) (lf 1548349) (lf 995415378645057692) (lf 3391851)) (node (lf 10773348927599370633250) (lf 1630279) (lf 1135037413527748780) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 12214681654) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 50033618231379) (lf 1056893)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 100617260679318) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 12550643867) (lf 106115557187765) (lf 1585337443887546448) (lf 3539315)) (node (lf 56628540203047) (lf 7047159881) (lf 134706483585203) (lf 10469621788))) (node (node (node (lf 900812294115631238) (lf 138550948364346) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225610002451) (lf 133605092909203) (lf 3293449)) (node (node (lf 954848893111279762) (lf 16912449637) (lf 954848893111279762) (lf 954848893111279762)) (lf 106115288719529) (lf 12765570287955625000986) (lf 3211601)) (node (lf 10478020865789331144716) (lf 9298010295745849426076) (lf 57731273482279) (lf 3441023)) (node (lf 11342766217) (lf 58829174317131) (lf 136905641320629) (lf 12885426211))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 1482805) (lf 14832836821) (lf 3260711)) (node (lf 118209782161559) (lf 1531963) (lf 6241869853) (lf 3318163)) (node (lf 1581209) (lf 811075) (lf 59930565173323) (lf 15369109520)) (node (lf 58827831861259) (lf 5436448781) (lf 13872528070710125068344) (lf 1335402)))) (node (node (node (node (lf 1335443) (lf 16643981358) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 12322848423038629232654) (lf 139104664527069)) (node (node (lf 43433863536651) (lf 835662) (lf 43433863536651) (lf 43433863536651)) (lf 31339772698647) (lf 118211594469526) (lf 3506491)) (node (lf 119309428007049) (lf 68723839311931) (lf 778331) (lf 3539307)) (node (lf 1417385) (lf 56630151012359) (lf 1908945) (lf 10201415704))) (node (node (node (lf 13355835527) (lf 105565599039546) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 63228026216531) (lf 1056833)) (node (node (lf 5570256915) (lf 14630600794) (lf 5570256915) (lf 5570256915)) (lf 35737953558553) (lf 119311441666201) (lf 3342661)) (node (lf 12550627475) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 100066833784994) (lf 14027399367) (lf 1099011914909499570) (lf 15369207836))) (node (node (node (lf 1812062219) (lf 117660629778496) (lf 1812062219) (lf 1812062219)) (lf 92487031319405306755432466) (lf 8929188018558074372242) (lf 3424537)) (node (node (lf 30238247673875) (lf 16643981414) (lf 30238247673875) (lf 30238247673875)) (lf 136901614297257) (lf 121510733439131) (lf 3342675)) (node (lf 14832345243) (lf 11806492703664571351088) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 15637815465) (lf 99739700883462732043010058) (lf 139104933028021) (lf 1597603))) (node (node (node (lf 15944059559947) (lf 1597541) (lf 15944059559947) (lf 15944059559947)) (lf 4094107701) (lf 14832803989) (lf 3457327)) (node (lf 12282159239) (lf 1414163272303001642) (lf 8389369933) (lf 3490145)) (node (lf 12953297041) (lf 1859779) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 102266058326154) (lf 14832738507) (lf 136905641107641) (lf 16644333688)))) (node (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417126) (lf 5436465169) (lf 139104597410012)) (node (node (lf 79174434898054) (lf 16912449614) (lf 79174434898054) (lf 79174434898054)) (lf 1396146124410372118) (lf 8120901719) (lf 3375425)) (node (lf 50029725442067) (lf 68723570860077) (lf 6376087631) (lf 3342701)) (node (lf 1876141) (lf 118210990497927) (lf 129757943038128) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 117660227125306) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 864788446778294416) (lf 102157552558725185994768402) (lf 3293443)) (node (node (lf 10403111059) (lf 835685) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 1117012018962530504) (lf 3162443)) (node (lf 14698373275) (lf 139100906021021) (lf 860261) (lf 3187075)) (node (lf 3288670247) (lf 14564335817) (lf 68727597867123) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 12885737536) (lf 5033385995) (lf 5033385995)) (lf 102816619585683) (lf 6241820755) (lf 3490077)) (node (node (lf 47832446984211) (lf 16912449642) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280857) (lf 120960977617050) (lf 3490135)) (node (lf 1269911) (lf 12953559225) (lf 66527500755017) (lf 100065222246416)) (node (lf 8560118009301034123400) (lf 112163810721930) (lf 9298262528114529304756) (lf 14362632278))) (node (node (node (lf 95118293049483) (lf 868419) (lf 95118293049483) (lf 95118293049483)) (lf 12416622771) (lf 48934106587159) (lf 3277107)) (node (lf 7896026202252887867526) (lf 103916399648939) (lf 139103053766869) (lf 3408231)) (node (lf 352291) (lf 1745091) (lf 68726792478797) (lf 10939990040)) (node (lf 4094042157) (lf 14027432077) (lf 136905573990584) (lf 12482723886))))) (node (node (node (node (node (lf 1138823) (lf 14362001454) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 44535523139655) (lf 68727329366109)) (node (node (lf 918820095555379338) (lf 16644595832) (lf 918820095555379338) (lf 918820095555379338)) (lf 16443187381) (lf 12617996332616565440534) (lf 3473719)) (node (lf 10330573028832560988180) (lf 103366643761306) (lf 139103053717661) (lf 3309929)) (node (lf 1466531) (lf 1876173) (lf 16980484269) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 35737416622125) (lf 14027399313) (lf 1056863)) (node (node (lf 10035389090457605750792) (lf 14362165334) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 101167352135830) (lf 8120901705) (lf 3522881)) (node (lf 10404368996933625331722) (lf 68723839311917) (lf 1585318752055656528) (lf 3424627)) (node (lf 56628003282983) (lf 7047028807) (lf 1666395641519816754) (lf 105563585773596))) (node (node (node (lf 110511187435657) (lf 12483117114) (lf 110511187435657) (lf 110511187435657)) (lf 63225475784723) (lf 133605361361107) (lf 3514795)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 66524816023577) (lf 51133398278171) (lf 3457359)) (node (lf 51129237069845) (lf 139100905971869) (lf 1941733) (lf 3359103)) (node (lf 7046897705) (lf 8560262142083443769480) (lf 112434676557187076642734132) (lf 12215148598))) (node (node (node (lf 11476787339) (lf 639043) (lf 11476787339) (lf 11476787339)) (lf 8929061901273753084066) (lf 14564368595) (lf 3309861)) (node (lf 12282175639) (lf 7084382990303170461848) (lf 6241869909) (lf 3490139)) (node (lf 1286289) (lf 581699) (lf 16712016041) (lf 9664315408)) (node (lf 32438747488267) (lf 7315497035) (lf 66527500640313) (lf 835619)))) (node (node (node (node (lf 1204363) (lf 835630) (lf 1204363) (lf 1204363)) (lf 11879686285) (lf 12322848423588720623686) (lf 14020102025498824900668)) (node (node (lf 25839664226311) (lf 14630469710) (lf 25839664226311) (lf 25839664226311)) (lf 1499191) (lf 118761685926038) (lf 3391803)) (node (lf 119307280507017) (lf 35738222026805) (lf 1135028616763703452) (lf 3441003)) (node (lf 1384611) (lf 56630151028807) (lf 1941737) (lf 119856968712216))) (node (node (node (lf 13355786375) (lf 133053121708086) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 63227757764691) (lf 8658067521)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 136903762043093) (lf 3227973)) (node (lf 14698127515) (lf 106115557187757) (lf 1585337443753328720) (lf 3277173)) (node (lf 56628003266567) (lf 5973286921) (lf 134156727894226) (lf 117658213859356))) (node (node (node (lf 900812294652502150) (lf 12885450816) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225878437907) (lf 133605361344659) (lf 3375377)) (node (node (lf 954862087250813074) (lf 16913309820) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719513) (lf 12765570287955624935450) (lf 3162451)) (node (lf 10478164980977407000588) (lf 9298023808193998979228) (lf 57731273252903) (lf 3473791)) (node (lf 15637749927) (lf 58829979639883) (lf 139104664576213) (lf 12886237248))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 3825639475) (lf 16443449557) (lf 3359023)) (node (lf 12282159251) (lf 33539064487979) (lf 68725718605853) (lf 3375457)) (node (lf 1581201) (lf 1630403) (lf 59930565173291) (lf 9664512016)) (node (lf 102815948431499) (lf 7315628109) (lf 13872528070709319761976) (lf 16241279011)))) (node (node (node (node (lf 1597587) (lf 16912449582) (lf 1597587) (lf 1597587)) (lf 8707709976289488486540) (lf 1712209) (lf 139104664527037)) (node (node (lf 43433863536647) (lf 868430) (lf 43433863536647) (lf 43433863536647)) (lf 1396146674501828646) (lf 1777753) (lf 3522875)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 778327) (lf 3178861)) (node (lf 1482921) (lf 56630687883271) (lf 1908913) (lf 133051108442136))) (node (node (node (lf 11208417415) (lf 12482797626) (lf 11208417415) (lf 11208417415)) (lf 12953460905) (lf 50033618214931) (lf 3162371)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 66524816023607) (lf 136903762043033) (lf 3162439)) (node (lf 14698111123) (lf 139100906021045) (lf 125359560868002) (lf 3375481)) (node (lf 92370185240710) (lf 14564270279) (lf 1099011914909499570) (lf 10469818396))) (node (node (node (lf 2885804043) (lf 119859653066816) (lf 2885804043) (lf 2885804043)) (lf 102816619602099) (lf 8929206032956583854226) (lf 3490073)) (node (node (lf 47830433718291) (lf 16912449638) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297241) (lf 121510733373595) (lf 3359063)) (node (lf 14832607389) (lf 1441222253865304120) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 12416524425) (lf 99740291233316286277107722) (lf 139104664330421) (lf 639011))) (node (node (node (lf 24740957921293) (lf 1876163) (lf 24740957921293) (lf 24740957921293)) (lf 3825639445) (lf 16443416725) (lf 3506479)) (node (lf 14429642887) (lf 1414163272303001626) (lf 6241755165) (lf 3514795)) (node (lf 105563586494608) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 1417261) (lf 15906480331) (lf 136904835801273) (lf 16912449571)))) (node (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (lf 1360113478899417102) (lf 5436448785) (lf 139104597409980)) (node (node (lf 26939175854093) (lf 119861129461846) (lf 26939175854093) (lf 26939175854093)) (lf 101717107957911) (lf 5973401625) (lf 3408193)) (node (lf 32437539397643) (lf 68723570860061) (lf 6376054863) (lf 3285391)) (node (lf 1876149) (lf 109964519030918) (lf 1990771) (lf 10940022812))) (node (node (node (lf 9740205152083657170950) (lf 119859250413626) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1466419) (lf 102158438002440724053245970) (lf 3326211)) (node (node (lf 12013723795) (lf 1876070) (lf 12013723795) (lf 12013723795)) (lf 35737953542169) (lf 977398781112287384) (lf 3244363)) (node (lf 120409073868947) (lf 139101174472885) (lf 893029) (lf 3219847)) (node (lf 2751782921) (lf 15638077641) (lf 66528306159701) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 12885770304) (lf 9597722763) (lf 9597722763)) (lf 133603213631667) (lf 7852433491) (lf 3522845)) (node (node (lf 47832446984199) (lf 136355683172466) (lf 47832446984199) (lf 47832446984199)) (lf 106115288604825) (lf 120960977551514) (lf 3539287)) (node (lf 1269903) (lf 12953559217) (lf 66527500754985) (lf 102264245534736)) (node (lf 1400875) (lf 119860392116362) (lf 9298276040562678857908) (lf 14630469667))) (node (node (node (lf 112710479126669) (lf 1597546) (lf 112710479126669) (lf 112710479126669)) (lf 12685058227) (lf 47834326425623) (lf 3326259)) (node (lf 1253401) (lf 103916399648923) (lf 121510733455517) (lf 3424615)) (node (lf 417827) (lf 1679561) (lf 68726792478765) (lf 10200924184)) (node (lf 3288702989) (lf 15906611405) (lf 1121530463204868280) (lf 12885426222))))) (node (node (node (node (node (lf 1204359) (lf 14630469678) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 44535523139599) (lf 68727329366077)) (node (node (lf 918828892453707914) (lf 16912449603) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685058197) (lf 119311441748119) (lf 3506487)) (node (lf 10330573028832560988168) (lf 846779546229620890) (lf 139103053652125) (lf 3342697)) (node (lf 1859747) (lf 1876181) (lf 15906480301) (lf 13087473688))) (node (node (node (lf 9597689991) (lf 15369420854) (lf 9597689991) (lf 9597689991)) (lf 26941189365777) (lf 114912656949392) (lf 25636634718)) (node (node (lf 10035389090457605734408) (lf 133055269191766) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 828762948696850582) (lf 5973286937) (lf 3547567)) (node (lf 10537361555) (lf 68723839311901) (lf 1585337443887579224) (lf 3473779)) (node (lf 56628540153895) (lf 5973352521) (lf 1666395641519685682) (lf 10469531676))) (node (node (node (lf 110512261243017) (lf 133053390143546) (lf 110512261243017) (lf 110512261243017)) (lf 32439284424723) (lf 133605361377491) (lf 3547567)) (node (node (lf 15944596496403) (lf 16643981413) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719541) (lf 51133398212635) (lf 3490127)) (node (lf 51131384569883) (lf 139100905906333) (lf 2007269) (lf 3383707)) (node (lf 11879653543) (lf 1663051) (lf 139104933028083) (lf 12482723875))) (node (node (node (lf 13624270987) (lf 1597518) (lf 13624270987) (lf 13624270987)) (lf 8929043885775664726162) (lf 14832804051) (lf 3326245)) (node (lf 14429659287) (lf 9150418326558640242840) (lf 6241869901) (lf 3539291)) (node (lf 1581213) (lf 614467) (lf 136904835670185) (lf 117657408552976)) (node (lf 58827831894059) (lf 6241787981) (lf 13872528070710125199448) (lf 1335398)))) (node (node (node (node (lf 1335435) (lf 868398) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 12322848423588720623630) (lf 14020102025498824769596)) (node (node (lf 43431850270727) (lf 827470) (lf 43431850270727) (lf 43431850270727)) (lf 31339772796967) (lf 972895731106496662) (lf 3440955)) (node (lf 14563877013) (lf 35738222026797) (lf 1135028616763637916) (lf 3457387)) (node (lf 1417379) (lf 56630687948871) (lf 1941713) (lf 10201374744))) (node (node (node (lf 10134610055) (lf 136351656640566) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 63228026200147) (lf 1056889)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 35737953558581) (lf 119311441764505) (lf 3260741)) (node (lf 120407060603019) (lf 106115557187741) (lf 1859683) (lf 3309941)) (node (lf 88858040197222780681601030) (lf 7047028745) (lf 134156727894194) (lf 119857237147676))) (node (node (node (lf 900812294652559497) (lf 13087801408) (lf 900812294652559497) (lf 900812294652559497)) (lf 92484965266054652776169490) (lf 8929206034056162730178) (lf 3490065)) (node (node (lf 954862087519248530) (lf 868454) (lf 954862087519248530) (lf 954862087519248530)) (lf 136902151184567) (lf 12765570287405265141786) (lf 3277139)) (node (lf 10478164998020038606868) (lf 1581121) (lf 56631493189671) (lf 3506559)) (node (lf 12416589993) (lf 50033081278475) (lf 139104664576181) (lf 1597475))) (node (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094074931) (lf 14564368533) (lf 3408175)) (node (lf 14429642899) (lf 33539064422427) (lf 8389369941) (lf 3408225)) (node (lf 10537345169) (lf 1663171) (lf 59930564976683) (lf 9664544784)) (node (lf 102266125508770) (lf 6241755149) (lf 136905641238745) (lf 16241680498)))) (node (node (node (node (lf 873787397950750854) (lf 102266795671606) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189349415) (lf 5436465229) (lf 139104664395965)) (node (node (lf 9731956875) (lf 16241279054) (lf 9731956875) (lf 9731956875)) (lf 1396146674501828630) (lf 5973401685) (lf 3277117)) (node (lf 1269787) (lf 68723570860085) (lf 778319) (lf 3244397)) (node (lf 1876137) (lf 98530627489893313900199942) (lf 1712305) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 63227757748243) (lf 3187075)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 136903762026649) (lf 3211591)) (node (lf 12550627467) (lf 103916399599773) (lf 1876069) (lf 3424633)) (node (lf 100066766635142) (lf 15638012103) (lf 133605831098546) (lf 10469851164))) (node (node (node (lf 5033287691) (lf 12885729344) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 1744981) (lf 3293467)) (node (node (lf 30238247673863) (lf 16241279082) (lf 30238247673863) (lf 30238247673863)) (lf 106115288703129) (lf 120960977617098) (lf 3424599)) (node (lf 121508719730837) (lf 1441222253865304112) (lf 1612345298024710182) (lf 10939924496)) (node (lf 15637881001) (lf 120410282221707) (lf 9298276040563618513076) (lf 1335374))) (node (node (node (lf 86321394720907) (lf 835651) (lf 86321394720907) (lf 86321394720907)) (lf 7852204085) (lf 1761367) (lf 3522863)) (node (lf 14429905047) (lf 1414163272302936090) (lf 8389369885) (lf 3539297)) (node (lf 1335331) (lf 1646787) (lf 1630361895557480490) (lf 85772107743256)) (node (lf 4094009387) (lf 14832771277) (lf 136905574121688) (lf 16912769148)))) (node (node (node (node (lf 1543626759) (lf 12214452278) (lf 1543626759) (lf 1543626759)) (lf 1360113478899384334) (lf 5436416017) (lf 139104597278908)) (node (node (lf 44533509398543) (lf 14362124374) (lf 44533509398543) (lf 44533509398543)) (lf 100617327796375) (lf 66526426882073) (lf 3440961)) (node (lf 50031738724379) (lf 35738221977629) (lf 6241853521) (lf 3482023)) (node (lf 1026919682631073954) (lf 1646665) (lf 64329148424243) (lf 10469359644))) (node (node (node (lf 92918464454791) (lf 12483076154) (lf 92918464454791) (lf 92918464454791)) (lf 32439284441139) (lf 102158438020455122562727954) (lf 3350935)) (node (node (lf 14161207443) (lf 868453) (lf 14161207443) (lf 14161207443)) (lf 66524816023605) (lf 1117012018828214424) (lf 3359055)) (node (lf 120409073868939) (lf 106115557073053) (lf 958565) (lf 3375485)) (node (lf 7046766631) (lf 15638143177) (lf 66528306159669) (lf 376867))) (node (node (node (lf 10403029131) (lf 133053792796736) (lf 10403029131) (lf 10403029131)) (lf 133602945163411) (lf 7852466261) (lf 3178789)) (node (node (lf 10256777027746147745798) (lf 138554706460786) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 136902151184553) (lf 990912328639266970) (lf 3211609)) (node (lf 1237135) (lf 12953526449) (lf 13282128667113555558440) (lf 105562780467216)) (node (lf 32438747504683) (lf 1679437) (lf 2039929) (lf 14631067738))) (node (node (node (lf 112711552868493) (lf 16241279043) (lf 112711552868493) (lf 112711552868493)) (lf 12148170901) (lf 12617996333166656897094) (lf 3359031)) (node (lf 31337759301653) (lf 102816351084699) (lf 139103053766861) (lf 3457383)) (node (lf 811043) (lf 1745097) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 7315267629) (lf 14832738445) (lf 136904768684216) (lf 548910))))) (node (node (node (node (node (lf 1335431) (lf 827438) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 44535523106831) (lf 68727329235005)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 118761685926086) (lf 3522871)) (node (lf 12416393367) (lf 102816283967642) (lf 1135028616763703500) (lf 3359083)) (node (lf 434221) (lf 1026937276964864194) (lf 139104127393965) (lf 10201186328))) (node (node (node (lf 10134560903) (lf 12214648886) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 1728595) (lf 8658067577)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352037526) (lf 8120901657) (lf 3178821)) (node (lf 10537361547) (lf 95509714816837451367415836) (lf 1585337443887579216) (lf 3506547)) (node (lf 30239724199943) (lf 7047094345) (lf 1666395090623021106) (lf 13087506460))) (node (node (node (lf 900803498022609030) (lf 136351925076026) (lf 900803498022609030) (lf 900803498022609030)) (lf 63225878470707) (lf 120410953375891) (lf 3383707)) (node (node (lf 29139004497941) (lf 16644874360) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297269) (lf 12765570287955625001034) (lf 3539279)) (node (lf 51131384569877) (lf 7084401006900703232156) (lf 57731273482311) (lf 3408255)) (node (lf 12416524455) (lf 50033081294923) (lf 136905641320661) (lf 12483584058))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 8929061900174174208146) (lf 16443416787) (lf 3211559)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 8389369947) (lf 3244381)) (node (lf 1253521) (lf 680003) (lf 1117020815994978472) (lf 119856431841296)) (node (lf 58827026554891) (lf 7315529805) (lf 13872528070710125199416) (lf 868387)))) (node (node (node (node (lf 1597579) (lf 16241279022) (lf 1597579) (lf 1597579)) (lf 12684992653) (lf 12322848423588720590862) (lf 14020102025498287898684)) (node (node (lf 43433863553039) (lf 1876046) (lf 43433863553039) (lf 43433863553039)) (lf 31339772796951) (lf 118761685827734) (lf 3473723)) (node (lf 14564139161) (lf 35738222026781) (lf 1135028616360984732) (lf 3506539)) (node (lf 1482915) (lf 47834057990151) (lf 1941681) (lf 10201382936))) (node (node (node (lf 11208351879) (lf 138550679928886) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 63227623530515) (lf 8658034753)) (node (node (lf 3422773267) (lf 14630568026) (lf 3422773267) (lf 3422773267)) (lf 35737953558569) (lf 136903762043081) (lf 3293509)) (node (lf 120409073885339) (lf 139101174472891) (lf 63229100089443) (lf 3342709)) (node (lf 100616656707719) (lf 99135754527527676485877768) (lf 134156727763122) (lf 10469810204))) (node (node (node (lf 1138699) (lf 12885540928) (lf 1138699) (lf 1138699)) (lf 92487031301390908245950482) (lf 8043744303020015894674) (lf 3162391)) (node (node (lf 1237015) (lf 16241279078) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 121510733439179) (lf 3293523)) (node (lf 10478164998020038606860) (lf 35738222010417) (lf 1612345848116297798) (lf 3539327)) (node (lf 11879653513) (lf 58829174300683) (lf 139104933028053) (lf 1335363))) (node (node (node (lf 1155085) (lf 1876035) (lf 1155085) (lf 1155085)) (lf 7852171315) (lf 16443482325) (lf 3440943)) (node (lf 118209782145171) (lf 32439015923739) (lf 6241820701) (lf 3440993)) (node (lf 12953297049) (lf 1728707) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 94569476931722) (lf 14027432139) (lf 136905641238713) (lf 16643981347)))) (node (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 26941189349391) (lf 5436465225) (lf 139104127525053)) (node (node (lf 9731956871) (lf 16643981390) (lf 9731956871) (lf 9731956871)) (lf 1396146674501730326) (lf 5973401673) (lf 3350935)) (node (lf 32437539397651) (lf 33539064438813) (lf 6376087639) (lf 3309933)) (node (lf 1482925) (lf 98531217785703672605851654) (lf 15906709713) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 12482887738) (lf 13356032135) (lf 13356032135)) (lf 12953460881) (lf 63228026183699) (lf 3285391)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (lf 66524279136297) (lf 136903761928345) (lf 3424585)) (node (lf 14698111115) (lf 139100906021037) (lf 827491) (lf 3449251)) (node (lf 1384489) (lf 13490512009) (lf 2007157) (lf 133051376877596))) (node (node (node (lf 2885902347) (lf 15369502784) (lf 2885902347) (lf 2885902347)) (lf 133603213615283) (lf 5973385299) (lf 3391773)) (node (node (lf 47832447000599) (lf 16643981418) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184565) (lf 990912328639266970) (lf 3473751)) (node (lf 8117414155484147122316) (lf 1441222253865271344) (lf 1908841) (lf 9664053264)) (node (lf 15637749897) (lf 119860459299010) (lf 9150688575524852891828) (lf 14362001443))) (node (node (node (lf 95117487743115) (lf 1597542) (lf 95117487743115) (lf 95117487743115)) (lf 7852236853) (lf 48934106587207) (lf 3162419)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 105181121517887267174711324) (lf 3162467)) (node (lf 319523) (lf 1679555) (lf 1941613) (lf 10200834072)) (node (lf 3020251149) (lf 15906513101) (lf 136905574121656) (lf 12214255662)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 1360112928808026126) (lf 12396576851988690042896) (lf 139104060407996)) (node (node (lf 10035244958226898321416) (lf 15369683030) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 828762948696850582) (lf 8120901717) (lf 3473729)) (node (lf 50031738707987) (lf 68723839311925) (lf 8657805393) (lf 3359091)) (node (lf 1368103) (lf 5436416071) (lf 63228563054643) (lf 100066027552796))) (node (node (node (lf 110510650499207) (lf 15369453626) (lf 110510650499207) (lf 110510650499207)) (lf 63225610018867) (lf 120410953392339) (lf 3449251)) (node (node (lf 12013756563) (lf 1876074) (lf 12013756563) (lf 12013756563)) (lf 35737953443865) (lf 1794139) (lf 3408207)) (node (lf 8043618171440365453450) (lf 139101174472877) (lf 1876195) (lf 3391869)) (node (lf 3825606697) (lf 14564270217) (lf 112434528969722038816768052) (lf 1335342))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 133603213598867) (lf 5973385237) (lf 3195173)) (node (node (lf 10268893331) (lf 138555109113976) (lf 10268893331) (lf 10268893331)) (lf 136902151184537) (lf 120410617757850) (lf 3359067)) (node (lf 10335993998) (lf 106115490054320) (lf 13282196222757233557544) (lf 9664225296)) (node (lf 58827026571307) (lf 5436448843) (lf 66528306077785) (lf 1876003))) (node (node (node (lf 112711552966797) (lf 16241942642) (lf 112711552966797) (lf 112711552966797)) (lf 16443154611) (lf 12617996333166656897046) (lf 3408183)) (node (lf 31337759301641) (lf 103366643826858) (lf 121510733389981) (lf 3506535)) (node (lf 1368227) (lf 1876169) (lf 13429788191944442740780) (lf 102264782405656)) (node (lf 7315365933) (lf 15906480269) (lf 1121530463204868280) (lf 1597486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102a470c445090d 0xda42a748e38a2a 0x5f42a848e586c6 0xee41c348e782ee) (w 0x23ae1c4854e91d3 0x1bec476c7370cdd 0x23c6253878e91df 0x1a8a479c7450d31)) (q (w 0x23c446846a38c8a 0x23d608a830091e3 0x1a7447bc7370e69 0x23ee1dc84bc91f3) (w 0x19aa47ec4b1070d 0x1cdc37748ff8e8a 0x189239ac7351203 0x1d0c31249038e9a))) (q (q (w 0x241639986478c8e 0x189437587450e85 0x1a22483c5290e87 0x1ba433146898e8a) (w 0xdcc484c1890d5e 0x243648285e89217 0x1554487c6410df9 0x244e0e382a29223)) (q (w 0xa8a335c8f30cd5 0x111426a48f38556 0x245e3758528922b 0x862326c6f30c99) (w 0x96c17f49198352 0x24760f2821a9237 0x5248fc1610f55 0x19da490c18304be)))) (q (q (q (w 0x93c32e86778e72 0x3d40af424f8312 0x249615982929247 0x176a493c31106a1) (w 0xa402549298506 0xec41dc848e9257 0x24be13c8260925b 0x24c610182070c35)) (q (w 0x872499c6890d31 0x17f249ac6410ce2 0xcb442449378966 0xb540ce493990c2) (w 0xd0419c883085ab 0x15842fa49399272 0x24f619c83009277 0x24fe43487d90029))) (q (q (w 0x1a84378c6f30de1 0x1b0a4a1c5271283 0x1bcc36246c38e3a 0x1a024a2c6730d8b) (w 0x1d0434d463f8c7e 0x1d1436f49478e7e 0x1a424a4c6eb0dbf 0x1d0434546438c86)) (q (w 0x190e32186e29297 0x214a4a6c6311061 0x1f7400a494f8c62 0x221c00a47dd90da) (w 0x1f2c00a49518fea 0x1f1c00a47cb909a 0x1d2431247c7906a 0xb5616d82d48e93))))) (q (q (q (q (w 0x19c2256c4ad11f9 0x24d434f48fd8c82 0x4cc09b80148d3f 0xdb41b784d4926b) (w 0x19f63a2867c92a7 0x1a6247cc8f90bd1 0x255e14b89558cfa 0x25662a185450c31)) (q (w 0x1b4a4adc7370da9 0x191c34c46d38e8a 0x524afc35512bb 0x1d2a3e1c81b0f86) (w 0x19c631286710e3a 0x191433a4961843a 0x258e4ad86c08ceb 0x214440f82b3114d))) (q (q (w 0x259e27e838692cb 0x25a640f84991059 0x12044b5c6d30dd5 0x25be3a0873e92db) (w 0xa8a4b8c1cb0339 0x18dc33c497385a6 0x67231bc66104a2 0xdca33cc89f0fb2)) (q (w 0x60c17f47d98d4e 0x151430d49758302 0x25d416a89778a86 0x232c3fa819c85ab) (w 0x62431e86648feb 0xdcc13989088c7b 0x19962e285f884e7 0xcac1af820105fd)))) (q (q (q (w 0x15142e489709213 0x25c60bf85f90bfa 0x14fc4bac5450b59 0xc0403382fe92f3) (w 0x25f63a1852692f7 0xd524bfc063060d 0x4e40af49819282 0x2616223848a9307)) (q (w 0x261e0bf81830551 0x4e409a81310fb9 0xdac1b784909313 0x26364a5867e9317) (w 0xc024c7c5c50b59 0x1d1435e49918476 0x1b824c9c6eb0d7b 0x189c42f46e18e82))) (q (q (w 0x17142fa49958c56 0x18c4316885e932f 0x266e316882c9333 0x332340c8ed0d01) (w 0x556142847102aa 0x233c142c431115d 0xc4418787ba88e3 0x2676192895e91db)) (q (w 0x267e420830f0f65 0x26863db830f1089 0x268e429843110b9 0x26963ce83251025) (w 0x269e3da832511b1 0x26a63df87ff0029 0x261e4c589870029 0x1f5643287d50029)))))) (q (q (q (q (q (w 0x23424d5c27d0199 0x15142d549ad8c5a 0x5fc0d949af8a7e 0x1d36379874c8367) (w 0x26c6194825305fd 0x26ce2a085450bed 0x26d640184991021 0xbd2383c7450e0d)) (q (w 0x26e618d89b783ca 0x26ee0c8819705c9 0x137a4dec22b06ad 0x1c8a4dfc3c5084e) (w 0x270e34689c18e6e 0x1ca238fc7450e3d 0x73411c47458c8a 0x6c60e381b08473))) (q (q (w 0x2716306894706a5 0x271e39087410cfd 0xc024e4c5430b11 0xd4a4e5c2790502) (w 0x1a0414949cd8d32 0x80c0f749cf843e 0x18ca4e8c301060e 0x432e89d38e72)) (q (w 0x77c0f389d58312 0x262404b876693af 0x129c2f449d98272 0x27763a0872093b7) (w 0x1be24efc1e5043d 0x1e1a4f0c7210e82 0x1e224f1c84f02d2 0xacc42d49e582d2)))) (q (q (q (w 0x19ac1aa49e791ae 0x18cc00049e98436 0x252c37c46338c6a 0x1be62db860a8c6b) (w 0x19b24f5c5b90b49 0x27be34589ed8e82 0x143a4f8c1530a1d 0x58c3b249f388ca)) (q (w 0xac4159879493eb 0x24ce49982f493ef 0xd241af49f986a6 0x64c4fdc2330693) (w 0x79440849fd8322 0x145444a49ff908e 0x280e28a881c9403 0x2262502c515112d))) (q (q (w 0x4e426c4a078a2a 0x144428a888a9413 0x28360d482969417 0x87a507c24705ed) (w 0x19143494a118352 0x1a4e2dc860c8c8b 0x57a4edc2b913b5 0x6a42aa4a13819e)) (q (w 0x285e344873c942b 0x2222320c6410d05 0xacc1ab4a198a26 0x287639a85ea9437) (w 0x187250fc5b70c31 0x1e2a510c5b70612 0xacc4414a2382d2 0x13e44b34a25909a))))) (q (q (q (q (w 0x2192513c4d512cf 0x145450c4a298a2a 0x28ae23585d69433 0x25561a989550529) (w 0x1c82516c27f0c39 0x15dc50f472193da 0x16dc30e4a1f8b42 0x1362518c4e1145f)) (q (w 0x1c743864a338276 0x15d438ec68f0e1b 0x187c1438618946b 0x190632086fc946f) (w 0x187c30c82870bad 0x155431a8a0e8dfb 0x18d629781a903ca 0x15ca51cc24705e5))) (q (q (w 0x1d043844a3b83ca 0x1f5251fc67f147b 0xae44f24a418a2a 0x290e145896513cb) (w 0x1c7617a871d0ae1 0xd7a522c46708a1 0x14bc2ba4a478592 0x292e2bb861e9493)) (q (w 0x1c8e39187370e15 0xbc2526c5a10ade 0x27b43844a4f8c8a 0x27b628a88368e13) (w 0xa4a528c139060d 0x11bc30f4a538352 0xdb41b784de94ab 0x296628a889094af)))) (q (q (q (w 0xacc15c851513c5 0x1ce436549e3940a 0x1ae252dc6a70d97 0x16e444c46b98e72) (w 0xc1c0c089d094bb 0x297e197861c93a3 0x217a530c5570be9 0x14544274a638572)) (q (w 0x299e22284de94cb 0x6ca37dc7370df5 0xc6c3d149139226 0xcc01b849094d3) (w 0x29b6234838694d7 0x29be1fa892d0916 0x14bc34387450b4d 0xecc24547458532))) (q (q (w 0x29ce1f884d894e3 0xe1a53ac13302bd 0xd1a53bc46b077e 0x11a426c4a798412) (w 0x1a06340821894f7 0xb9a53ec23b0551 0x7944184a7f8322 0x17f414185d89503)) (q (w 0x14bc42d4a838bea 0x1d0435f4a8590b2 0x287c2b74a878d16 0x2a263208296943f) (w 0x17f2545c5b70be9 0x9e41714a8d8aae 0x2a463868572951f 0xaa2549c1c70365))))))) (q (q (q (q (q (q (w 0x1de400a4a959226 0x274c35347798f0a 0x2752353c3730002 0x176a4e9c23d048a) (w 0x5254bc615050e 0x1514541418b8316 0x14b42d64a998bea 0x2a7612d82a89537)) (q (w 0xc1a54fc5570bed 0xcac1814aa184b6 0x2a9611085989547 0x1862553c3090c3d) (w 0x118c26a4aa988d6 0x2ab632282f29557 0x2abe3b1822b1001 0xd2a340c6810531))) (q (q (w 0x14ca558c615050e 0x145444945338a7e 0x2ad628a88009567 0x2ade314863110c1) (w 0x14324c0c9810a49 0x2602285c50b0702 0x1114245450d8c62 0x2ae623785aa9303)) (q (w 0x17d255dc44309b2 0x17e255ec565095e 0x124255fc5f503aa 0x18dc0c44a7194e2) (w 0xfd41fe80a68c6f 0x29ce53984de9583 0x2432561c25b0b69 0x1d0c2924ac58b72)))) (q (q (q (w 0x2b1e37087468e87 0x139c564c625098e 0x1a9a565c5110c52 0xf621e3c3c7079a) (w 0xf3626c84d500d2 0x2b36315832506a5 0x2b3e13f85a90bad 0x23e631788f906a5)) (q (w 0xc022c4c3fb0b11 0xbbc2d34ad18272 0x25ac2944ad38aea 0x10a4353496b8902) (w 0xa1c17f4ad58866 0x139c2654ad784fe 0x2b6e4a4852495b3 0x1bcc3934add8992))) (q (q (w 0x16b256fc6e30b42 0x264c2054ae184b6 0x59c3ab4ae38a52 0x8ec14a4ae58832) (w 0x1b54480852495cf 0x240618387f88dab 0x14a2574c4e90e85 0x129c2924aeb882e)) (q (w 0x2bbe270874295db 0x1d043a3c7470c49 0x1b62579c73f15e3 0x12043a6c6250e9a) (w 0x1bb42924af5871a 0x1822376c73f0e82 0x13d43a1473f95e6 0x204c19c879c95ef))))) (q (q (q (q (w 0xa9a57cc4e709d2 0x1d0a57dc1af059e 0x1ac41b94afd89ce 0x1d2e3a586248d63) (w 0x17da57fc4e712f9 0x1bcc36c4b018ac6 0x2c0e02381d88db3 0x189417b86450e9d)) (q (w 0x1efc3ff8934960b 0x1bd43518acc8f7f 0x1a1e3528686926b 0x2c1e31282950e9e) (w 0x2c2624380350915 0xd7a585c2d30bf1 0x18a44094b0d8466 0x2c241cd8486961f))) (q (q (w 0xdc01a82a69623 0x2c560b1879c9627 0xa8c58bc0330365 0x64c58b4b198542) (w 0x11f258bc2a10546 0x7341534b1b8e9a 0x2c7e16482a0963b 0x2c862e482550b59)) (q (w 0x131a355c6ab06e5 0x2bc43454adb95b6 0xc02578c2f50d17 0x5943fd4b23850e) (w 0x2c9e2e28618964b 0xa8a57ec51115f9 0x124c3a14b298be2 0x2cb64d287fa9657)))) (q (q (q (w 0x121c24880e90979 0x1abe3578372965f 0x16ac2da827f0bb5 0x15540de855e9663) (w 0x296c1b941bd8a9e 0x2cce25a85f894b7 0x137a371c6f30dc5 0x1a2c1794b35827a)) (q (w 0x2cde27c86188d17 0x204a49ac9350a49 0x2ce627084e70c32 0x132259dc4e112f9) (w 0xd7a563c625158e 0xe342054b3d83aa 0x2d0604c815e967f 0x17e25a1c2f50ff1))) (q (q (w 0x7244954b45859a 0x2d605a89aa8393 0x99a299c1850a65 0x5fc0da42678306) (w 0x113e1b7844e836b 0x17622ebc5450bad 0x60c13245d98a8a 0x114e1b7845284cb)) (q (w 0x7ba0f6c18103d9 0xdbc22641ef8302 0x11461b78450889b 0x17521cdc36b0735) (w 0x60c13145d58a8a 0x9860c1826084c7 0x176a494c5451251 0x6040f845db8a8a)))))) (q (q (q (q (q (w 0xf661b683d883e3 0xf6a1ebc36d07ad 0x15042b343db86da 0x24ae0c1892e8acf) (w 0x29da0d8c17f0361 0xdbc522492f8a8a 0x28ae2a28a2a9357 0x2a5a522c545159d)) (q (w 0x14e42ae4a7788de 0x170629e85c08abb 0xf421e9c36507a5 0x14e42af43d186ca) (w 0x170e29e85c28abf 0x9422dfc53d0b7d 0x5ec126425182f6 0x6b60bb81ac849b))) (q (q (w 0x15f22bfc53b0afd 0xd9c21e457d8a76 0x10e61b38438887b 0xe5a21dc3670875) (w 0xd8c1ca439786c6 0x14c60be8530872b 0x2bea4edc62d13b5 0x144456c40e781ce)) (q (w 0x290e52188a6952f 0x29ba127c17b049d 0x5e44eb4a6f9316 0x25ae289896a93af) (w 0x2b8a1e3c365078d 0xd9c56a4acf8a2a 0x2b662888adc95ab 0x24cec62b1339)))) (q (q (q (w 0x18ec00046398c72 0x18ee32e81888003 0x62232ec65f0311 0x198c0c4465f8cc2) (w 0x198635483728313 0xeba1b9c6ad06e5 0x1d3c31243af8d6e 0x195e3a086568c4b)) (q (w 0xeba328c7370ca1 0x1bcc32943af8e6e 0x196637986588ca7 0x1bda32dc6a50cb5) (w 0x1ce435946638e72 0x193e39c864e8d4b 0x198232ec73b0cb9 0x1cc435546618e76))) (q (q (w 0x19a638d86688d53 0xdca32fc71b0cbd 0x1ba432443738e36 0x195637486548c93) (w 0x18e2355c6e90d9d 0x1ba435746398dd2 0x19ee34b867a8d5b 0x52000c6970001)) (q (w 0x63c00a417f82fe 0x6160c28014831f 0x520bac1750029 0x60c00a41818302) (w 0x6360c680148307 0x5234bc7cf0029 0x1f9400a46af8fc2 0x1ade3f680148d67))))) (q (q (q (q (w 0x52367c79b0029 0x1fa400a46e98fe2 0x563aa80148de7 0x672003c0070339) (w 0x440ce400d801a 0x6763e8819c8023 0x14c629b83690a61 0x291237bc3710a65)) (q (w 0x151453b471b88ce 0x6161b881848e63 0x1a5a0bac7cd02e9 0x21c4357469786c2) (w 0x676439819c8d5f 0x1ada359c8770d65 0x1e9c36746b790fe 0x1ba644186e88d9f))) (q (q (w 0x52379c87b0de5 0x18ac49340158ec2 0xb5619782d48e6f 0x2cfa39cc62915f9) (w 0x1b8435f473b8796 0x1d3e14d892a8e83 0x60a3aac02f0551 0xd4a3b0c00d000e)) (q (w 0xf2c564479b861e 0x113c06185ac8f9f 0x15642ad890a8fa3 0x1f962f7835e8fc3) (w 0xaa23f4c06703dd 0x2f454a47ed9526 0x80c0f747f1800a 0x2c06089d090e7)))) (q (q (q (w 0x4e41ea84da924f 0x29de3438294948b 0x16d2549c4651571 0xc0255cc5ad08ce) (w 0xc8c31e4ac98252 0x2b8e4ae835695bb 0x7ba57dc0bd089d 0x1c4d44afd80c6)) (q (w 0x1fa259fc00d0022 0x161e18082ff0b0e 0x1409f4b478c3e 0x2a6e11d8a9a9693) (w 0x285e3078a1705e9 0x2d2e12e80eb0545 0x187a479c23b11e5 0x7141504b4d865e))) (q (q (w 0x16844e086c0969f 0x2341c8840e96a3 0x131c37186fe811b 0x1bfe1e5838d0a9e) (w 0x202416b82dd167d 0x2d564ae835296a7 0x131c2d085690c11 0x119c30e4b5792de)) (q (w 0x2d6e155835e96b3 0x16825aec0d708fd 0x1ab43814b5f8b6e 0x2d8e000870496c3) (w 0x15f45b2c6ad0e2d 0x1974380855c8afb 0x15bc38686d696cf 0xf2c1c6852f08fa)))))))) (q (q (q (q (q (q (q (w 0x4e426d4b698862 0x26a25b6c3c516d7 0x26a62458b090172 0x2dbe26a84d900d2) (w 0x45426d4b71887e 0x2dd62e7861896e7 0x17e25bbc4270915 0xc444af4b798b6e)) (q (w 0x1fc606187f096f7 0x26425bec2870bad 0x2b7c2634991822a 0x2dfe018849095bf) (w 0x2df630c8b7d0c3d 0x10ea59fc809167d 0x2be430f443b94b6 0x70c2ae4af989c2))) (q (q (w 0x15ba2aec90d0bca 0x15dc40683cb0a5e 0x2e0e1a987fa9703 0xe1a5c2c0e50915) (w 0x1c625c3c5030a0a 0x11a45544b898c7a 0x2e2e1188b3e9553 0x13325c6caa916f9)) (q (w 0x109c2434ad395a6 0x114a5c8c389171f 0x2e4e2478487017a 0x129c3bd8ae50a4d) (w 0x1d0c40889030de2 0x5840b48b2c95cb 0x13a40b0879c965b 0x2b9440884a70ef6)))) (q (q (q (w 0x2e065c0880a972b 0xdf455484671621 0x1ffc5c086fd0c32 0x2e06409859b1012) (w 0x11f45cbc38d1015 0x28f45c088030862 0x138448187470db2 0x2e065ca8ae509ce)) (q (w 0x1f3c5ccc4271709 0x124c253877b101a 0x123a5cdc811136a 0xd5c3fd4b9d81ca) (w 0x1d0a5cfc221046e 0x742084b9b9736 0x17021c7c38f0902 0x16aa5d0c5eb04ea))) (q (q (w 0x17925d1c5cb0882 0xd045c14ba19742 0x16dc2e0861d04ee 0x18943518813121a) (w 0xb0c0b6877a974b 0x1d5c5d281710ff6 0x2e842a3840b0832 0xe1c1ce83730e56)) (q (w 0x14cc1e5856f1746 0x1ffc2bb8581101a 0x203c3fe88071012 0x1e7427184e509c2) (w 0x23dc273881309d2 0x1b143a38a3d0e92 0x2a925d2c80b1206 0x14a41aa8ba78826))))) (q (q (q (q (w 0x16dc3fd85e50aae 0x187c59c83090682 0x1a8c47b86f1174a 0x204431287491206) (w 0x204c274879d09c2 0x2e545c08b9b09ce 0x15dc2b9880c9703 0x2be41848b42974b)) (q (w 0x2b540298ba50c3e 0xe3c2058411082e 0x1b1423e84c10986 0x240c322895b147a) (w 0xe3431287490e8e 0x201c5c088031016 0x204c27284e10f7a 0x2d0e5ca8b9b09ce))) (q (q (w 0x16b25c0c0e9091d 0x16041e64b958b9a 0xa440d64b9b8ffe 0x154c2f581bb0032) (w 0x105c2ac83af081e 0x1ff4403866906e6 0x2c9200cc8f70df6 0x9c435681890646)) (q (w 0x179430581c30ab2 0x1b3421e85b9158a 0x13d4278879d0032 0x201c2bb8b9b1026) (w 0x138440287bd0ffa 0x1b143a3896f11ee 0x2b422c84271206 0x1d244ad847d0902)))) (q (q (q (w 0xf8420541bb871a 0xe041e6429187ca 0x15521d7c7ff16fa 0x14bc159838f035a) (w 0x135440687fb078a 0x10642cc8757046e 0x11f421388110826 0x6b6401838d136a)) (q (w 0x102c02a801d0001 0x2b40d68669881e 0xe344da848108fa 0x199c3fe87bd1006) (w 0x155c2ac86610d62 0x16e456285e50386 0x10f42cd83af1026 0x6ec14880190d9a))) (q (q (w 0x12042138459015a 0x1bec47b86c508fa 0xe343a4890312b6 0x201440887fd100e) (w 0x26d440184e11686 0xc8416081888033 0x2cfc1aa835704d2 0x88411b82350ff6)) (q (w 0x10f20d6c7bd100e 0x6ee23e8481015a 0x2b421e86690da1 0xf62190c47d0902) (w 0x105c356443d87e6 0x1d2447b855c8ccf 0x18642338b7c8abb 0x1c042ae43af875e)))))) (q (q (q (q (q (w 0x64405455d8cc2 0x19a652d81ba8033 0x13620d6c2310359 0x5c43fd46d18256) (w 0x1aa437384f6936b 0x1b9e21385aa89ef 0x168c2d080b30871 0x182c0fe83548873)) (q (w 0x26d415e81890646 0x1ef440384190eae 0xf4a191c4f50f3a 0x14bc207840b00aa) (w 0x1b2c19184390a8e 0x1aa435687d90d76 0x16e42f2855b0ab2 0x1a8c3fe8807158a))) (q (q (w 0x1d2447b89c10c4a 0x240c362874712de 0x1b42191c4ed09e2 0x13d43ce84e1088a) (w 0x105c191855c87a7 0x13b427887fd100e 0xf4c40785290b72 0x11d45a188051022)) (q (w 0xc8e48186f10032 0x25c1cc803f0071 0x15540cf87bf01e6 0x14a420c84030eae) (w 0x14bc2b783c509b6 0xf3421f83871016 0xebc2bb8581101a 0x6427088090ffe)))) (q (q (q (w 0x1d1c51e87490df6 0xc8c40989030de2 0xfe2cd8b43100a 0xf342c081ad0b31) (w 0x1ab43968ba10aae 0x1ff440387ff09ee 0x6b6409880509c2 0xf341bd816d0979)) (q (w 0x6b422a84ef0f3a 0x105c20a84190eae 0x26a440887ff0826 0x138426c84d500d2) (w 0x14a4402880f088a 0x23dc3788323007e 0x18943a489030d46 0x203201fcb430032))) (q (q (w 0x270421c880b0a5e 0x16e43ec86cb0e92 0x11d43fe880709e2 0x123a0d6c49f0946) (w 0x177c072854f0712 0x16041e684270b42 0x20443ff8b7116fa 0x2034297859b0926)) (q (w 0xfac1f0856e8647 0x1bec1918804875f 0x204c40587491382 0x2d0c00c84e1035a) (w 0x204401f84a70ef6 0xc8e2228b6e835b 0x124c19181ad101d 0x20142708019007e))))) (q (q (q (q (w 0x18f438240199686 0xd4c4a08524807f 0x6600c8ae4835b 0x16b205ac0b50225) (w 0xcdc0f7455d8b6e 0xcbc18146bb860e 0x176c4948b169353 0x296e0978300936b)) (q (w 0x992572c4f50a49 0xc1c1818b1784f6 0x173412b85ac964b 0x136c06084509687) (w 0x2dc605f82a296df 0x11f25cdcaf30c19 0x109c23e4ba5871a 0x2eae2f0860c9753))) (q (q (w 0x1144493c0c3124d 0xdf41d88b92975b 0x8ec21385a4975f 0x2df62c08b7c9763) (w 0x3045d9c3d909b5 0x2ed61e684510016 0x15725dbc25b0541 0x28841a9455d8a5a)) (q (w 0x109c3684bb9921a 0x256c27a847d0f3a 0x1b461c687490e86 0xe1a5ddc2ab06a5) (w 0x123a27dc4ff09f6 0xb341af4bbd8732 0x2f06301856e977f 0x1b2c26d8439078a)))) (q (q (q (w 0x1e743ec86d10256 0x201c27a84ed0a3a 0x270429788050ffa 0x105c3a38a3d0e92) (w 0xaac5bc46d1882a 0x204c4d28acd0c1a 0x1894351874712de 0x5ac3fd49a58f3a)) (q (w 0x1d0c2498163134a 0x10643ab86d1134b 0x1682368c0191026 0x136c21383c51782) (w 0x13d43ce812b09b2 0x2de4368852696f3 0x240c4e08a3d0de2 0x202c29787490e8e))) (q (q (w 0x1b46409880d100a 0x10643ab84f51629 0x1d5c4098019134a 0x1b4440749a58832) (w 0x2c562c086188da3 0x168c21385b7079a 0xf1450f4b798b4e 0x287e26c84db084e)) (q (w 0x5ac155879b0ff5 0x91c3fb80f10546 0x287c09c87bf0ff2 0x2de411d81630f3a) (w 0x18944e08a3d0d46 0x202c29787490e8e 0x20343ff84190eae 0xa9c13c826696f3))))))) (q (q (q (q (q (q (w 0xe344014bc18552 0x67c01b8555091e 0x91c3fb80f10552 0x28842d14bc38476) (w 0x124c3fc8bc305e6 0x14a408a81390f7e 0x252c51e86f1143e 0x1d1c48186fb1382)) (q (w 0x2de4405852f0e92 0x1b44402880d101e 0x1bc44d285268da3 0x269627087bf9206) (w 0xaac510c4930bf1 0x2f0e1a9874316f3 0x18441558b9f0b31 0x1d5c2b085f50bfa))) (q (q (w 0x1d0c20984190926 0x1bc400c84e10a4e 0x259c31286a31206 0x20243ff86d1134a) (w 0x12ac1c346d1900a 0x125429049a5895e 0x12d41c34b9f89da 0xfd44744bc5896e)) (q (w 0x158454148e988d2 0x2dbc26a4bc786fa 0x2f261408b3e96df 0xd4a5e5c2df0bf9) (w 0xc441aa4bcd8622 0x174416385f6979f 0x1744199861c97a3 0xc0c05f826497a7)))) (q (q (q (w 0x27042d04bd585fe 0x2f662978bd78e92 0x154a5edc2590551 0xb1c2fc4bdd8aae) (w 0x2f8614385d897bf 0x17f25f1c2d10bf9 0x15e43534be5839a 0x15bc1c8838b00ae)) (q (w 0x202c297854f0aea 0x1b8c37d8a3d152e 0x1d243a3842d086e 0x1ff440387cf1206) (w 0x20341e5880f0f7a 0x2f9e2ab86d109ce 0x200c541837d1621 0x1ffc3e784270862))) (q (q (w 0x203440780191012 0x204c5f386d109ce 0x7a421b80009507 0x2be435887f915a6) (w 0x1ff440384e509c6 0x15bc2bb85750f7a 0x2b4c5c787ce95a7 0xe341c8838b1006)) (q (w 0x202c297854f0712 0x1b8c37d89c1147a 0x203c48187490e8e 0x2a0c368880d0796) (w 0xb345c14b8f8aae 0x168c17582470fee 0x17d42fe85b70556 0x15d42bb8af90ff2))))) (q (q (q (q (w 0x28f4405852f0ade 0x1d243a386991382 0x20341e5880f0c8e 0x2e3c00c8a830da2) (w 0x8ec17789009507 0x76c2fa85b70b46 0x28f42658575022a 0x1d243a386e31382)) (q (w 0x2a0c405852f1206 0xf2c4078019171e 0x1ce2177c6d1101a 0x1b4417789018926) (w 0x2be6188850c9507 0xbba5c1c4311749 0xe2c56942ef9656 0x2e3e29783cb0722))) (q (q (w 0x155420b801f15a5 0xbbc5c7840b0822 0xf2c2978a831026 0x1bec4e08a3d101a) (w 0x1d243a386c50dc6 0x203c368880b1206 0x1b463a68b8285df 0x2f7a3a6cb290b59)) (q (w 0x259c5934a838b92 0x2ca6118859895a7 0x84430e45858b0a 0x132c12d88f4971f) (w 0xc2418886df0ff2 0x126c29289c50dd6 0xb4c166877b0ff6 0x17d42fe85b70556)))) (q (q (q (w 0x23d6273801905de 0x2e961fd83f309a9 0x26925efc4fd164d 0xe1a5d2c445174a) (w 0x126c2944be787ea 0xc025f4c2d30ef6 0xf4c3a14beb84b6 0xbbc48088050926)) (q (w 0xe345d485aa87a7 0xc825d4c80b0a66 0x13b43344b9f973e 0x2e7c20b84150e86) (w 0x1b1436c880b071a 0x200c32389030dd6 0x201c409890107a6 0xbbc2cd87bd0ffa))) (q (q (w 0x160459c43d38926 0x14cc2d584270f9e 0x171440487ff134a 0x203417783d30032) (w 0x24045d488029203 0x124c3ff89030db2 0xbbc1e980190b8a 0x26945d28bde9203)) (q (w 0x2e7e09c83029673 0xe342d584271635 0x2ce4401880b0a66 0xf4c2e28901100a) (w 0xbbc40487ff0926 0x1b9c3e743d38032 0x1b9e3ff880d0a66 0x240640984e705de)))))) (q (q (q (q (q (w 0x2c421d841715fd 0xf2c3e78a9708ae 0x15841c383dd101a 0x20243ff89010b8e) (w 0xbbc2cd87fd100e 0x240c37184e70032 0x10ea480c8130e72 0x148420584570742)) (q (w 0x1d5c0e68b8a8743 0xe8420984190b32 0x1f3c2bc8a970162 0x18242bb880d0796) (w 0x17d42fe85b70b92 0x1cf436286e31202 0x201c32389030dd6 0x64177859b0ffa))) (q (q (w 0xe8640984e707a6 0x1054028801f0d4d 0x10442148433082e 0xf2c3e7873b152e) (w 0x240c37186c509ce 0x154c4068051871a 0x1d2440586fb071a 0x1ef43fe88070aae)) (q (w 0x16d411d82928853 0x1fdc405853300a2 0x109c2fe88f50556 0x18fc40683cb0f9e) (w 0x1ff440387ff0e92 0xf4c00c82ef0f7a 0x204c1d0842909ce 0xe8618f835280a3)))) (q (q (q (w 0x1fec3fb81a50c7a 0x1ac43bd82df05a6 0x125424d83dd03e6 0x11f41c38b3f092e) (w 0xaac213844304f2 0x1ffc2fc85ab0b5a 0x1ef43fe88071012 0x201440983d30032)) (q (w 0x6961c682ef00a2 0x15a43bd8b2d0c15 0x1ff4190840b0936 0x13b439e859b0f7a) (w 0x204c2db854f101a 0x155c1c68553034a 0x202c3a486fb0a66 0x138419188030ac6))) (q (q (w 0x240c36286d90f7e 0x14440286470d32 0x642b082ef07a6 0x147433441a58ffe) (w 0x202c1c681a5082e 0x1b642cd87fd100e 0x204c27884ed1206 0x1efc27083231006)) (q (w 0xf4c1778051100a 0xa5c06c8250834b 0xc7c31e81b90526 0x7cc1ab83530622) (w 0xb8416f8b3f0ff6 0x126c358877b0cf6 0x2fa43fb8529092e 0x166c3de87fd100e))))) (q (q (q (q (w 0x18fc32386eb0d32 0xaac2fa85c90e92 0xc8c40181a50bfa 0x204c27684f109c2) (w 0x641e988050f7e 0x6ea0d2c2ef00a2 0x14741b986cd172e 0xc8c40181a5082e)) (q (w 0x1b6427084ed09e2 0x1ff440389030f7e 0x14440288130b36 0x1422028c2ef07a6) (w 0x1714593861b0672 0xc862c1861a834b 0x14417785c50dcd 0x160459343238032))) (q (q (w 0x10a62218967070e 0x16ac21483231009 0x20243ff85610a66 0xf4c02885c50bea) (w 0x2f22191c01905de 0x1384593861d0422 0x171455f85f90646 0x6417783d300a2)) (q (w 0x1463e885aa8033 0x2c62177c32b06bd 0x64400432384b6 0xf4e23383868033) (w 0xe1a219c5630365 0x126c5ae45338b9e 0x259c5ba83868ad3 0x11f401183968af3)))) (q (q (q (w 0x1c6c310439788fe 0x1b9e39a85248c43 0x2cfa35ac6610d69 0x142239ac33f0676) (w 0xcbc17f47bd86fa 0x16762ce82948f7f 0x16fa135c26b049d 0x29b22dfc6ad0e5a)) (q (w 0x140430e43f187e2 0x240c37184ca8fa3 0x9dc22e85be900f 0x24062e385aa91eb) (w 0x23d43044aff8882 0x112424546098c1e 0xdec1c084b891eb 0x2c6e13d82608973))) (q (q (w 0x1362596c25f060d 0x110c30e85b305f6 0x1ab43964b5d8b96 0x2e2e24c852896eb) (w 0x114a5cbc1e90ae9 0x1b643934ba588c6 0x2df61c08b7c9753 0x2e725e4c43108fd)) (q (w 0x10c423e4b9d895a 0x190e32182f497bf 0x936126867b0d61 0x18442fa467b84de) (w 0x241648285ea97d3 0x186a5f6c5d10bf1 0x17b41c3873507f6 0x20243ff83bd0ac6))))))))) (q (q (q (q (q (q (q (q (w 0x16042994bef88d2 0x158c39a861f0c3a 0x14ce40487ff0ac2 0xfd430d846f070d) (w 0x165c2b185330e6a 0x2fc640487ff0776 0x186a5f9c61306bd 0x162c2c987350fca)) (q (w 0x17442fb47e58ac6 0x8bc1198b53167e 0x2d4c5f985f697eb 0x17d25f9cbf50b06) (w 0x148a5fbc61911d2 0x47427484cb1292 0xd04197879d0ff2 0x1ffc24988e90c3e))) (q (q (w 0x204c31887fb1012 0x200a3cec4130c52 0x2b7c1c38431175e 0x1cd430f84e107ea) (w 0x14bc3ce85fd05ba 0x16dc2e285cf101e 0x2fd45f9859917ee 0x202c40683cb0fca)) (q (w 0x18a43fd88111026 0x20243ff86310c5a 0x186a3cec801100a 0x165c30c49498b9a) (w 0x2ebe362870e8b2f 0x625fcc0f505c5 0x2fcc2cc479d8f3a 0x14ce2998bf397ea)))) (q (q (q (w 0x148c1c680d712d9 0x14cc5f78bf292db 0x18b440886310ff6 0xf32299c6291026) (w 0x2fbe2c0838708c6 0x1fdc39482471559 0x14bc13382a30b42 0x4542138447090a)) (q (w 0x1354405880d0ff2 0x16dc2f88b6f09b6 0x203c184833b065e 0x2c9c30f861907de) (w 0x23a45f785791552 0x204440985330772 0x18c431686290ff6 0x1e7400c88090ffe))) (q (q (w 0x204c3f28bf28a67 0x18b431487fb1022 0x623f2c0190c62 0xb742fe4b0f961e) (w 0x1cd630f873517df 0x1cd42c18b530bf9 0x91c53b473597e2 0xc042d087f90e52)) (q (w 0x3b40ac842704ca 0xec44968487019e 0x25b23fcc7f7101e 0x14bc3fc88030936) (w 0x202c406880f0fee 0x174430a82ab059a 0x17f43bd85b70b8a 0x104c4008bcb0bea))))) (q (q (q (q (w 0x1cd44b384e117e2 0x2c3c29986310ff6 0x1f943ce87ff1012 0x18b440847358032) (w 0x176200cc0190e6a 0x1dee2fb873588d6 0x13223cec1db0ae1 0x2f40bf47e5823a)) (q (w 0x3cc0af47f78066 0x1fee2738af88ff3 0x7ec1f4845f04e5 0x7ee0a7814d037e) (w 0x24d2139c30f12bd 0xb0c41643e989ea 0x1ffe072877c88bf 0x2f3a49ac30f06a9))) (q (q (w 0x1ffa4a1c4e71286 0x1ffe4168969094e 0x93a4b6c4a70e85 0xb0c0d6424f815e) (w 0xaf41d041ad894e 0xd4c13a860c8743 0x89c31d4275863e 0xf9c2bf4a778446)) (q (w 0xc2c15d835295f3 0x88c1138188961f 0x2f2e09c84de96a7 0x2fc6181827b060d) (w 0x2094008800d0f85 0x2fee097830297e7 0x16aa5f9c00717e5 0xc0a5fec46b08c6)))) (q (q (q (w 0x118c2274bff8672 0x300e1a1861c9803 0xbfa57dc46315f5 0x264c2064c0584ae) (w 0x2dd65ba8ba0980f 0xc025f9c82517e5 0x17242d64c0984be 0x4744dc4c0b84ae)) (q (w 0x4440e9804c981b 0x18744e08b5e809b 0x1362088c3090e16 0x277450f4b5f92ce) (w 0x27842d04c0f947a 0x30462db85fa93c3 0xa5a609c27f04c9 0x16dc15585a1138e))) (q (q (w 0x123a4e3c5f50bfa 0x122a3fbc4870fee 0x29ee05d80bf14f6 0x86a320c6410aa9) (w 0xfbc2124c158cea 0x29d60768a74982f 0x2552499c93306a9 0xd2a4aac6230562)) (q (w 0xa741834c1984f6 0x255e4ab83569837 0x60a60ecba5091d 0x11945f34c1f8176) (w 0x9825f3c4df09b6 0x30862da85ab04fe 0x308e169835d02e5 0xe6a612c57b0c15)))))) (q (q (q (q (q (w 0x12442458c278766 0x30ae22285b49853 0x11142d5827f0b69 0x30be0fa89d4985b) (w 0x111461682610b69 0xe6408784bc9863 0x1244245846b0be2 0xa9c13384450b56)) (q (w 0x2902619c0f30552 0x30d650581370266 0xa624abc2b112ad 0x1f72320c52f0c82) (w 0xbd261bc0f301da 0xaa45014c3993de 0x99261dc23b048e 0x30f618183070652))) (q (q (w 0x1de24f7c9ef05e1 0xa8a61fc78901da 0x64c0e38c4184ce 0x2752621cbc10366) (w 0x14220d5c1ab0346 0x311630e861b07f6 0x1682623c5ad05f6 0x20ac624c2f51386)) (q (w 0x14bc2d04c4b902a 0x313e17a8845189b 0xbcc4e1c9c30b49 0x20a442188d5048e) (w 0xc242db8c4898a3 0x231a624c61f0c32 0x1ad41ca4c539366 0x27742d2439586c6)))) (q (q (q (w 0x315633f82470d6b 0xa4a62bc6750431 0x9fc30d4c59848e 0x19ae335821898b7) (w 0x31761b4853713a9 0xbba51ac52f1469 0x14544474c5f845e 0x318e4968be698c3)) (q (w 0x31961de83b5091d 0x319e3c381610f51 0x30ca634cc311401 0x2f0415482550dee) (w 0x13d418d8a169867 0x44444c4a178c46 0x145450b85710e3a 0x104c05387628223))) (q (q (w 0x14ac110809b00de 0x1bc410c821f029e 0x1a3c34888fd0cb2 0x281c27a831b1372) (w 0x14bc08885771892 0x124c5008ab303ca 0x296421384d1088a 0xa401b8a6b0fee)) (q (w 0x28a43118c33033e 0x4dc61a8115156a 0x14543d48139106e 0x1be505815f0256) (w 0x169c088c52f14b1 0x794507868d1382 0x28045598247156a 0x14ae5058427088a))))) (q (q (q (q (w 0x2acc37b863518d1 0x14ac248838914b2 0x145441b8ab51416 0x45409c806f1406) (w 0x282c53a8a0b02be 0x3d437b8c3080df 0x282c03780ed05d2 0x18d628a87868a57)) (q (w 0xe2452c81a90c81 0x2ad451489a5090e 0x280412380cf18c2 0x190603780f51406) (w 0x1a0c38681110ae9 0x91c32089e3052a 0x2ad40f2852b1402 0x29cc07a8a03019e))) (q (q (w 0x56426f8ab3078a 0x2a4a088ca0b00de 0x2994197850f0dee 0xc240a9826512aa) (w 0xc1c181823b04f6 0x29cc035811113da 0x33c50584df09b2 0x290407a8a0302b2)) (q (w 0x39431a80ed01e6 0x6a43a2411180de 0x8ec295cab314b2 0x3d450180cf156a) (w 0x1114500806f084e 0x281a31aca0b0222 0xd4c532832f0d26 0x19fc33e896f0d32)))) (q (q (q (w 0xb8a320c3090c46 0x17e455f828106b2 0x1d1630a8be08e3b 0x278c3208a0d14b1) (w 0x1c742708ab5140a 0xc0403584db0e8a 0x3940678635060e 0x290407a8a0302b2)) (q (w 0x1bc24280ed01e6 0x4442228a01087e 0x14ac55a46359416 0x27b41238427019e) (w 0x4442228a010c6a 0x1bc07a8a031416 0x59428a87a880df 0x446188831b14ca))) (q (q (w 0x28142f98a6f0b31 0x16e415384d70916 0x67c1e28577084e 0x15c42d385a30442) (w 0x270410d821f0aea 0x1a3c34688fd0e1a 0x5740ad808705e2 0x7946308a0b00de)) (q (w 0x2a5226bc111156a 0x135c11d8c3b005e 0x2964297806f02ba 0x284412389ee89af) (w 0x79408884d71406 0x296455a806f010e 0x15d44df85a68223 0x28443368a3d13ba))))))) (q (q (q (q (q (q (w 0x29cc4f844d78a5e 0x9942238a3314f6 0x76c183830304f6 0x56c0438a0309ae) (w 0x282c5008ab500de 0x122c0188c268a57 0x2c0400646358922 0x12cc0b9832b06b2)) (q (w 0xdec502839b091e 0x13840a9850f0d26 0x290404a806509b6 0x10fc630815b0c46) (w 0x27b4037815d0c6a 0xc245058a070222 0xd641a98a648c83 0x190401782a70556))) (q (q (w 0x964129830917c2 0x56c31183070606 0x27b42958a0b087e 0x1ca43518a070222) (w 0x109c2d3871f0e7a 0x14bc037815d0c6a 0x2812320ca0114b2 0xd4c3498a65059a)) (q (w 0x166238ec2ab0c46 0x18142f48a050be6 0xaac27084930e3a 0xa9c26d8c63091e) (w 0x8040cf83c50062 0x15d42b88a41040e 0x76c03181ef043e 0x1c34399873d0c82)))) (q (q (q (w 0x1c9438f86a30cea 0x188c29585a70e52 0x2ad44c5815b010e 0x18d4223842718c2) (w 0x2964297806f02ba 0x281c500811113da 0x18c439452b9416 0x14ac11d83070602)) (q (w 0x56c500811113da 0x11145598a0700de 0x282c037815d0c6a 0x310c0178bc08223) (w 0x19064f7821e8a57 0x91c55981e509ad 0x21c4f6852b1406 0x111c52c8ab502b6))) (q (q (w 0x57431a84451402 0x2aba26bca0b00de 0x299404b83550a2a 0x1a6c184832f1482) (w 0x136c607861f00ca 0x56c31184fd0b02 0x1d1418146239416 0x2904032806309b6)) (q (w 0x319424785f50062 0x262c0ad8387134a 0x1114223843f18c2 0x282c037815d0c6a) (w 0x14bc311471d89ae 0x111c52c871d1566 0x57431a84451402 0x135c505811100de))))) (q (q (q (q (w 0x1c7627e8b7c8c47 0x1bc0ae8635088a 0x1c7e3118a0b0222 0x2e7426d850102e5) (w 0xc04b803107b2 0x1bc0ae898b02b6 0x1c7c505811118c2 0x8e40e7811290e7)) (q (w 0x5cc2cc800d095a 0x55430b827b066e 0x136c18383030a02 0x290404a806500c6) (w 0x135c223815b10e6 0x1c7c1c38c65125a 0x282c31a843f18c2 0x444037815d1316))) (q (q (w 0x7bc38d893082ab 0xcbc181830100c6 0x44426b862302aa 0x1bc0ae815b0c6a) (w 0x44603181f080df 0x16aa0aac22b179d 0x140426d41cf8b8a 0x3ac49f42398256)) (q (w 0x1aec18044d781e2 0x114423284da8c47 0x2c07c46bb966a 0x135c0af471f8006) (w 0x2556525857290e7 0xa9c15080f1183d 0x26fe23284509373 0x2d7a037c06f1431)))) (q (q (q (w 0x295c1be84f916b2 0x6440e2834893c7 0xa8407881b30326 0xc5417843498546) (w 0x14bc2b84315847a 0x27be45889ed83ca 0x22c24f8c19f14f9 0x84c0064a018a5e)) (q (w 0x1c403989d49407 0x1ce29785a280e3 0x136a502c5c515c1 0xe342074a0785f6) (w 0x19c6338821e9417 0x2582507c06f0031 0x1ce442949618352 0x14ce52985329423))) (q (q (w 0x17ea0e6c1cd0bed 0x18922fdc3b90776 0x28661888a17949e 0x230c00680070d6d) (w 0x3400387c69453 0x1d042064a41907e 0x293e2188ad88e83 0x114a520c0111481)) (q (w 0x175a529c4d108ca 0x296630f861b08de 0x1c00680110f95 0x2ae44944a6590ae) (w 0x4c40af49298b5a 0x43c5c240df81be 0x1b9e37385e894df 0x29d609881350f95)))))) (q (q (q (q (q (w 0x214253dc1610f45 0xbfa53ec859071a 0x3042d74ab38502 0x2cd619b8bd4956b) (w 0x175a5acc465089d 0x24c40f74a5594aa 0x2e3e5c786189263 0x2aca5f0c71b09a2)) (q (w 0x29542ea4ab384f2 0x139c27487ba8bab 0xdc08787f694ab 0x4c417e81810552) (w 0x303e071898b00ce 0x307e3dc84a70ee9 0x309e45a84a70f15 0x132619cc650acd))) (q (q (w 0xe62478039095e 0x13624585f10b55 0x103261ac4e90f41 0xf2c2054c3b8d7a) (w 0x31862248c289893 0x318e53580371839 0x31a626f8a7307b1 0x1a635c0f5130d)) (q (w 0x261a636c2d705ba 0x31be07a8095012e 0xc02638c03102bd 0x3cc6384c7384ca) (w 0x31ce4e58c7298e3 0x29543d684f5116d 0x297652e889494ab 0x186a63ac265060d)))) (q (q (q (w 0x1b545e44c778b8a 0x31e629788268dab 0xbfa63dc08f0eb1 0x2ad46044c7d8666) (w 0x30262688b58956b 0x2e1c1fa89670a11 0x6c01d4c7f88de 0x19240c4401b8756)) (q (w 0x28405181f70036 0xee1c084248037 0x102a050c38d0379 0x2fea051c47d12c6) (w 0xcbc1af41f78672 0x186c63f861e8757 0x19262b385988817 0x2fee2e883330c35))) (q (q (w 0x1bc63fc6310e85 0x11de23b81bc9903 0x31fa4aec06f12b9 0xf2c2654c8389d2) (w 0x321e577861c990b 0x1362644c423070d 0x27842a74c8b825e 0x2e4c002839a93c3)) (q (w 0x1bc3fd4c8d88a6 0x323e4d28c008ff7 0x872648c1e50ae1 0x19dc31d4c93928a) (w 0xbbe16682ee8cef 0x3256314862d11bd 0x325e31882b115c5 0x244629789110e95))))) (q (q (q (q (w 0x17f2403c11d100d 0x12646294c99859a 0x126424d87949937 0x327e2538788993b) (w 0x16a4650c0c304cd 0x4dc0bf4ca384fe 0x327c4534ca58266 0xf2c46c4c9d993a)) (q (w 0x1e1c24d8888993f 0x32a613f82a0994f 0x2c42655c987127d 0x1e4a656c487076a) (w 0x2ec1334caf8936 0x169a658c2a70542 0x2ea62188bc91752 0x248c09a81311955))) (q (q (w 0x443794cb381ea 0xb5c45f8c6d001a 0xed42fe4c6d85ba 0x31ec40e4cb5890e) (w 0xd1c30f4c7b8846 0x2bea03dc3ff00f6 0x11bc3a243ff890a 0x294e0608a528e8b)) (q (w 0x135a2c4c5430b11 0xdb41f844d781ea 0x2bee2e58b3687e3 0x161259bc62b179d) (w 0x443b045858842 0x1a4e31386928ec3 0x1cea5e4c5171791 0x14645c1473b8a32)))) (q (q (q (w 0x2f1e1bf8bc69707 0x21ca1d0c6270741 0x5f462e48739246 0x31761b78c8e979f) (w 0x32d2647c63106a5 0x254c1e64cb5895e 0x2cc64d78b30879b 0x16fa21dc3670875)) (q (w 0xdbc21445bf8a7a 0x1b4628c86d08853 0x278a5f3ca5717cd 0x189c56249e3870a) (w 0xe3e28d838e958b 0x250a4e2c62b1389 0x18b40d649438a22 0x9d63158274835b))) (q (q (w 0x6aa5aec4f916b9 0x14e43f041ab82ee 0x28e28d80a28fc3 0x2ed265bc10f02e5) (w 0x1f403d4bb592a6 0x1f628d86fe80f7 0x15a237fc19d0ec1 0x145c5ef45698a26)) (q (w 0x2ad612f8ab48ec3 0x1f3a0aac62b02a9 0x18c44a147cf8a32 0x2dee3158b7a9287) (w 0x2da250cc62b1431 0xff403d4b698a36 0x1064047840e80f7 0xd7a1fec513071a)))))))) (q (q (q (q (q (q (q (w 0x20fc5204bdf8506 0x2ae42ed85ac9483 0x2dfe0168b7e9973 0x284a4e2c3251389) (w 0x138426c4cbb810e 0x13a408e8a4e997b 0x33062978550997f 0x20025a4c0031691)) (q (w 0xd7a3abc7570832 0x1dca661c2c50676 0x1ea2662c8990832 0xd7a663c7530832) (w 0xe342a94cc9858a 0xb241628b3e9997 0x333e05f8266999b 0x334613380050365))) (q (q (w 0x334e44c838d11a5 0xa9a66ac39b091d 0x9fc6674cd7805a 0x602667c15f0546) (w 0x14ac4914cd981d6 0x164c2fb4cdb81ea 0x140788c4099bb 0x337e65881c50366)) (q (w 0x33862fb827f0545 0x1ba2671c3470c39 0x231c003800d0022 0x2dc60758b7099cb) (w 0x2449f84d71315 0x33a61e584cc99cf 0x33ae45285b91151 0x122a676c3cb0ae9)))) (q (q (q (w 0xf040254cef88ce 0xbbe11782ee8097 0x26c41e0c7e90601 0x291a3f4c329032e) (w 0x3a415149b18466 0x33c612d8928948f 0x1682679c5830c3d 0x17541904cf58862)) (q (w 0x7145db45d58b06 0x16e44654cf78646 0x84a465c8c71186 0x440c240838106) (w 0x33e629f8007001a 0x1bfa67dc1db05fd 0x440bf4cfd84a6 0x340623385d899ff))) (q (q (w 0x16d234ac65f0d29 0x31c0384d038182 0x5360a7814d018a 0x2c220a7c4450b55) (w 0x4bc26d4d05888a 0x33f419a83029a0f 0xcc1514d09860e 0xa8a5dbc25b176e)) (q (w 0xce01981af19fa 0x342e38d8a530c39 0x12444c583b314d9 0x13442274a6d8916) (w 0x335e0178cd69a1b 0xeee1dd83b90bf9 0x176612d82530bb1 0x1a4a65ec4271979))))) (q (q (q (q (w 0x3262579c62715e6 0x1d0a687c5630ef6 0x1cd42fe4d118932 0x91c14a47358bee) (w 0x344e1998300852b 0x299a591cb2315c1 0x30fa68ac06700d6 0x1de261fc47501e6)) (q (w 0x16ba68bc0eb01e2 0x270c17b4d19924e 0x136c26a8115084e 0x3400386f285ef) (w 0x6024e1c8bf0022 0x1f5268dc011000e 0x223c008800d000e 0x22440d4881c9a3b))) (q (q (w 0x240cf89b91a3f 0x31c06289d49a43 0x87c044809b0292 0x1a3c34888fd0cb2) (w 0x166204dc22505ea 0x3161ec858107de 0x259c30a85fb0b31 0x47444584db0c2e)) (q (w 0x1e1c690809b022a 0x1f4c447876302d2 0x1ea41848863111a 0x31416e81b70682) (w 0x20040f280170012 0x347411985631126 0xcbc41b833f0676 0x11ec22d83948137)))) (q (q (q (w 0x169c2d183a307c6 0x15442ba85710532 0x1c3431f89c10aaa 0xbc4347868d121e) (w 0x263c44a82470a5e 0x207413088910dee 0x224c446819f035e 0x30e2062c017106e)) (q (w 0x34840af8219022a 0xf401280270136 0x20dc0f280c503b2 0xc2419788931002) (w 0x1f542b182dd0466 0x9619f833b1a3a 0x23c1e58c070a45 0x31607a84ba8137))) (q (q (w 0x14bc64887230b45 0x8620a4c247018f 0x2472112c5a30e42 0x148c3e386f50cea) (w 0x54047841905fe 0x1c4e18d1d0302 0x1bfc0ce8011001a 0x13842e8849300de)) (q (w 0x314c2fb8bf50bfa 0x8bc2c9858f0c3e 0x2c341af8221046e 0x10242ba45fb8bba) (w 0x243c386821f0aaa 0x794178868f11fa 0x270c68e852f0352 0xc241238b3f0d66)))))) (q (q (q (q (q (w 0x263c514832f1482 0x340038cf90dfe 0xcfc2ee8c530022 0x2fca390c5fb0676) (w 0x1c0bf87210542 0x314c00686ff0022 0xcec19f819d0bba 0x333c0da47218bf6)) (q (w 0x12ec02380ed03b2 0x108404c8169000a 0x173c2cc83bb070e 0x17dc2fe86130b8a) (w 0xcbc00280130016 0x8cc2fd8563032a 0x17142fb47238e42 0x2fd65b0855e961b))) (q (q (w 0x1d6c41b84e90135 0x1bc42187a11076 0x22cc29788ae8137 0x1c1c17a8575023a) (w 0x301e37a86eb0c8a 0x301e60384e90a45 0xc036815d1851 0x3cc63884909873)) (q (w 0x2f9c2298c390316 0xc6144c39832a 0x313a690c453027e 0x312a627c94b13ba) (w 0x87c20781a90a9a 0x312e627866d0d7e 0x313e420875b011e 0x312c0478c4d0edd)))) (q (q (q (w 0x233c12382f69897 0x1a344e08c4b104e 0x13542138c4f05ea 0x13bc1c58bf485ef) (w 0x243c0a6840f0aa2 0x1ca4392865b0d86 0x14bc04781a90b42 0x21043ad877f102a)) (q (w 0x211441e88330f42 0x1bc17b817903ca 0x5c62884d5084e 0x4dc213818b004a) (w 0x56c6678d2109aa 0xfe461c811502b2 0x109425d837707ba 0x305c2fe81ed0032))) (q (q (w 0x173c2cc84130776 0x17dc2db86150c26 0xcbc18485dd02d2 0x17ec0db8341067e) (w 0x158c58687230466 0xe1a012c06f0e42 0x173c2cc83bb0842 0x8cc0ca85fb0c26)) (q (w 0x17dc0a6c7210ac6 0x1c842b1802510f6 0xfe6580872085ef 0xf2c24981e5180d) (w 0x1f1c36785fd0032 0x104c1e687d50fba 0x241b7800f06ee 0x1854309814d0b32))))) (q (q (q (q (w 0x1bc01282f707f2 0x17ec1a0832f0612 0x158c58687230466 0x28fc14940258e42) (w 0x2cfa0a6c1a91922 0x9416e82d70b06 0x91c297814c85ef 0x5343df8a40829b)) (q (w 0x1adc0c082f70d66 0x4400389c3131e 0x33e40ce800d0dfe 0x150c2bb858317e6) (w 0xb7416682d70556 0x116c5b042f7804a 0xe8c0e0855f07c6 0x15542ba85a70b46))) (q (q (w 0x7940a682190aa2 0x1c3448788fd0a5e 0xa4c33f89dd0d06 0x31b40a6c1a9048e) (w 0x28a43df8a4107f3 0x1abc34b86b3131e 0xaac2ee81830302 0x67467c82cd17e6)) (q (w 0x17ee01282d705ba 0x24ac4c783f91451 0xaac2ee82e907f3 0xb7467c82cd17e6) (w 0x186a32dc02505ae 0x196c41f8721865e 0x151429a886f1176 0xb7416b85fb000e)))) (q (q (q (w 0x29022fdc2f7004a 0x21bc45d872107f2 0x17ec00685450a6a 0x2fcc17b82ab0bba) (w 0xb5c16e8cf9059a 0x53c46143f9804a 0x270c30c814d0a12 0x2fcc15585dd0682)) (q (w 0x14d41c18cf9059a 0xe1425d88bb10de 0xb7c1bf85410bea 0x442a287211482) (w 0xb5c16e82f707f2 0x442a2861b004a 0xb7416b82f707f2 0xb7416b8b3f004a))) (q (q (w 0x17bc19043f9804a 0x173c0b285088bf7 0x186c2f7859907ea 0xfe41178025067e) (w 0x30c634465b85ee 0x4e40f5830118e6 0x94166865b173e 0xbdc1fc833f18ee)) (q (w 0x20e0f880828cb7 0x169429782471085 0x23c44a4721938e 0x1dbc0f2821f0e47) (w 0x277439088d5108a 0xa5c341867f11fa 0x315414a47218352 0x1c863908841119e))))))) (q (q (q (q (q (q (w 0xf242bf84a116c9 0x1bc420685710a46 0x1c9439386c30e1a 0x794393c52f0b42) (w 0x209c63d877d103a 0x20a441588191046 0x33c2138721102a 0x16c030815f09be)) (q (w 0x271e1ce841300de 0x31ec3be87271039 0x20ac40c8823104e 0x33c21387211052) (w 0x444035815f09be 0x1bc4e3821303b6 0xe742cc841303e6 0x10942848083026e))) (q (q (w 0xfd4270816b02ca 0x17c42e7822f0b32 0x180430d85b70bde 0x9416f82cd0556) (w 0xbdc1fc833f18ee 0x20a2012c65b141e 0x187a088c81503ca 0xbdc1fc833f004a)) (q (w 0xb7e316897c804b 0x1dfc17bc62d12d9 0xbdc3c943f980de 0x13a43ee42f780de) (w 0x18b4483465b8d9e 0x1b0631f86c08e43 0x3400880070d65 0x4451447279176)))) (q (q (q (w 0x86c4a2840c92db 0x271e62b8624928b 0x28a641681a911a1 0x1d6c41b84190135) (w 0x29cc53684d88137 0xef44704a3f888a 0xee44704b01876a 0xfc46564b3f8762)) (q (w 0x136452b8a671602 0x14c61743f1888a 0x2a6a029c21d0432 0x179c49285510b6e) (w 0x2a6e47b863f0df6 0xa825b0c2450531 0x17444cc4b65859a 0x1f443d54c07956e))) (q (q (w 0x28823e8c8a91136 0x15042fa4a218b6e 0x16c5014c2f8a8a 0xf2c466405b80c6) (w 0x280e207840d071a 0x247441481a91199 0xacc5714c39843a 0xb641708d1c95c7)) (q (w 0x29fe0cb8a7e9897 0x1bba321c6430995 0x1bc32346518ca2 0x313e3518c8e8ddf) (w 0x323a628c4ed0d59 0xc7c56e4c558586 0x315e0378b5495bb 0x1ac2636c16b0ec9))))) (q (q (q (q (w 0x16fa63dc4f109da 0x128c5754d2188ba 0x31462788c5095d7 0x1d92691c59b1961) (w 0x2c421d4d2582da 0x5c60b887aa9a4f 0x1eaa694c70d0ae1 0x2eac3a14d2b89ea)) (q (w 0x31ec5d5c6470e7a 0xe841a98aeb0c7a 0x2732696c6470dd6 0x34b24e6c6471756) (w 0x153a5d5c6470d32 0x2ae42274d2d8806 0x10644be4d2f8b6a 0x1d92698c7ab09ea))) (q (q (w 0x15b42654d338832 0xb5c2fc4d358c1e 0xd1433c4d378b92 0x13a43f24d398686) (w 0x116e22d85c29a77 0x1892516c27b1459 0x25741ab4d3d80de 0x350631882211a7f)) (q (w 0x187249ac95d1269 0x91c3454d438b8a 0x351e18b863a9a8b 0x1be26a4c4e912f9) (w 0x79429846f98aee 0x74011821f0aaa 0x29dc331864f01ba 0xa5c62c823d048a)))) (q (q (q (w 0x1e2206ec1a90526 0xd4c3b282b102ce 0x1894351831102aa 0x1a8c5e145318c56) (w 0x193e30685b70c4a 0x15442aa83a30abd 0x2f0e2bb8c908cc7 0x207c41c806f0a61)) (q (w 0x14c642888a91006 0xade15b81a10525 0x1576648855d0c15 0x14826a5c8fd043d) (w 0x106444445218946 0x1d943d584f512fa 0x18a4037816b02ca 0x1832298c5311152))) (q (q (w 0x79450b4d4d89ce 0x315406e8350942f 0x1a8c33a86870df6 0x259431886250e92) (w 0x1bc3eb889d114e 0x285a6a7c81f10a2 0x14b44c788a30476 0x17142fb85570aa2)) (q (w 0x207c3a486fb0352 0x91c50b88a29aa3 0x323c1558d51114a 0x18c403786250d46) (w 0x200c41c8d4f103e 0x315a6a7c8510a62 0x116c2d34d518c62 0x353c450445b8b46)))))) (q (q (q (q (q (w 0x31fc23085c09a9f 0x1cbc06e84a713b6 0xbac10c82270c7a 0x23dc37d892518b2) (w 0x18943a486750d0e 0xc2c18686310352 0x15c41f1857e81bb 0x3744504d538aea)) (q (w 0x21446a788a712ca 0x200c298860100de 0x22743eb8839103e 0x140437b805081bb) (w 0x35562e28d430a06 0x1f4422e846115b1 0x2b42d285b70b86 0x78c176801d0c72))) (q (q (w 0x18f410c821d0e5e 0xa64157834f0312 0x3554452824718b2 0x18944ee86750d0e) (w 0x227443381a90e8e 0x18c403786010fae 0x1eac185830d0612 0x292a176c5dd061e)) (q (w 0xbb445047d18a02 0x20e44288d4f01ba 0x3762988803103e 0x284a176c9e5052d) (w 0xbb44f2c087022a 0x228c0f282f5043e 0x18944a586750d0e 0x18b445081a90e8e)))) (q (q (q (w 0x1bc401881f1072 0x31b2176c8a701ba 0x744e94a4b8112 0x227443382971496) (w 0x259c30e4ad98fae 0x14c401282ec98db 0x77410c42ed81ba 0x17026aac1f91a9f)) (q (w 0x179c2f5872d093e 0x2b6452581c10c72 0x8845ad8297003a 0x914175821f0432) (w 0x18043eb8867047a 0x229c316859b0612 0x8f60d48d5511ee 0x79458289e5043d))) (q (q (w 0x1a1c11e82991146 0x18b431287490cea 0x8f60d4806f114e 0x8f22f5c0c304c1) (w 0x3742988839004a 0x8f6401881f05da 0x18943438a4318b1 0x229401288a70c5a)) (q (w 0x207c41c81a9047a 0x37403785311006 0x172c30e40dd9142 0xbb638c857e847b) (w 0x18c441c831118ad 0x58469545319152 0x290e6288b5293cb 0x18c403789e51399))))) (q (q (q (q (w 0x1e2445488390622 0x14c645385310586 0x273616382d10cf1 0x12a24f2c16d0f11) (w 0x3222254c6610dba 0x1be42cc46dd8842 0x79417846f98bee 0x61c137857d1497)) (q (w 0x18341f3845d0b7e 0xe94344896f0c1e 0x250c3fd86990d36 0x139c188863106aa) (w 0x8d41188678830f 0x27a404787650c1f 0x1bc5bd47fb8442 0x1614644859895b3))) (q (q (w 0x16b42ae85ef0aee 0x25bc178823b1572 0x1a6434d86890e0e 0x227c15589cd06a6) (w 0x79406e831110d2 0xee425d455d9072 0x38c2b18be30df2 0x8ec1518b191572)) (q (w 0x1a6c344896f05e2 0x2bc135469b8d32 0x3482135c2f505e2 0x9d43068417082a) (w 0x1be631885270a4a 0x13d4383c1630f55 0x1bc439e86f916b7 0xd4c13586910d12)))) (q (q (q (w 0x88c3b2855d0d36 0x1fec56c822b044e 0x200c44488a303ca 0x227443386f71642) (w 0xc44318806f0516 0x14c42ee88391152 0x193a2aec0dd0b36 0x3144381464f8c62)) (q (w 0x24442a886630746 0x1cf4327469b8a5e 0x193e18886310c8e 0x15d434d80590355) (w 0x88c51e86fb05ea 0x92c1208645044e 0x18945bd87470e92 0x14bc32781e5142e))) (w 0x227443388a11146 0x1774188863100de 0x22a441c8803114a 0x14c6428855d0a62))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,770094),(13,24846642993039092099235815724867576662424989868046),(18,16980582593),(25,68915671629080378624761991),(28,5050852365374812762992500056113287),(29,117112015749264),(31,13318999609771288756258),(37,1049431082355728518),(38,75264598406562216347639958),(40,9003105606939157643476),(41,3367548648892260790728930442054176270729756678),(45,584376614251204040031361687691),(55,95),(56,16616688715103144019930474951534026758),(57,13651113095330943262770),(61,76472122120488911333630093),(62,2170475350252355925755882562535503),(65,4787153802824199158615353953747082),(70,100949106390483070995275783),(77,65893320060433422587740207),(80,7302553858654304753029742290657352),(81,26599578134329822517215302),(90,534854176828931903333271257224),(98,8006841801074392891543),(99,287236849716500806075570077743),(110,117660227911766),(111,102814606057614),(115,100616656593031),(136,837769589873303595),(164,287236849716500806075570118703),(166,19940752678828459972228400124432670767),(167,1099011914909573335),(170,11806479192865622056977),(184,963876432860856348),(186,80273610948643),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,20771621605572304174734622122035249199),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(210,626472924476854018960980017339),(213,2089335797133173826439968242941962),(214,4464535454784581763097),(216,12416630951),(217,11275657350),(218,12215181446),(221,6937420966373282454330931436748870),(222,891425031574011810672575840326),(228,109962371203209),(230,1121530463204548777),(231,1139547611231699154),(246,12483657899),(247,11544125578),(248,12483649674),(251,1139531114798727325),(253,25942769225122153660684405521167855167062856146970),(274,287236849347309189185243791398),(284,139102919409821),(286,1139544311153205436),(294,16617053857906804222975521130776256530),(295,282280554095039643588122443803),(296,11289920815357093109778),(304,837769598330101906),(305,1089973376620331187),(306,1089971177462849682),(307,1089973376486105234),(309,52174511276858908223245567086349860904),(313,4722789856972705759261),(314,14020966716625669070901),(322,981847947531182163),(328,12322848430735546228806),(330,11437499272096421175318),(347,11437526291494759424041),(362,9334921798841869369497),(367,66526762467408),(374,1837536825003573292),(375,1121502422638190765),(379,1089954680828477532),(394,11585118260682304167978),(400,139104597016749),(401,1094477526137757864),(420,76169447916704787936460956),(441,14794739153262386675778),(455,103375480398456633684475911),(458,247614002861602096447494873094),(459,6937391252185562137352696987500616),(461,13423403142),(464,1441220608355999797),(469,1139516821147680944),(471,1630361895557636173),(477,136903225057464),(480,846779546229637291),(483,2028466290842674116885172300431366),(486,120960977617100),(488,12175256455500821782538),(489,9039931532844889342146),(491,14631403723),(492,13691871370),(493,14631395466),(500,38690238337073308825485341),(504,8966167083895043580058),(508,837753101695549498),(510,12322888959833657434129),(511,119861331779735),(517,76473265980763713637466300),(532,76473745663674071132037320),(537,136904835391622),(540,916177787583101432530488442964),(541,282280555275775397087943393298),(542,15906463882),(550,1089990970954121427),(551,981902380739747986),(552,1089988771796639890),(553,1089990970819895442),(557,921139219441970303187357696050),(559,9150404751430072582169),(568,1089990963436904531),(571,59822521210096064536819649945113616456),(596,2434136767347830231678982132613144),(598,8412692696941886718105),(604,136354006221005),(619,100615448510550),(635,2515266406971510306941989988876316),(637,8412710713539151020189),(645,138553297944732),(646,3468402265405987979312),(656,106390195037557475152363593),(661,8929061901821495361679),(664,1135024766727962710),(665,93699757370984193409343538),(687,1621361843598065704),(691,136355079848104),(692,1540278906819895321),(700,626472924218563573681246240962),(702,269902968788159846498022473772),(703,1639378441399271468),(706,127557107556497),(707,9335119967121279770802),(708,138554371711148),(715,1139544861781491921),(718,93696068076206599713513494),(735,297140974714950986839901093940),(736,13724936101522781667380),(737,13724936103172250435636),(746,9335169527058145902765),(747,1117027414004367540),(748,9298262511619103187123),(749,1135043461982617780),(757,950361788171845811),(765,9335174025709970989229),(772,4237315833064303522959802078134545244209348674),(775,963869288183242838),(784,76473708738656327737770163),(785,1139513522008572042),(786,28992077918),(793,14351864145614343323654),(794,118211594076303),(795,2312442300355490579888528234397714),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(799,3449143),(800,18136064235225958058344462),(801,232760536037143348928926007322),(802,3547451),(803,27717009502),(804,9150648024434629542056),(806,3514641),(808,2892057),(809,3514649),(810,3318043),(811,3416349),(812,3514653),(813,8043483057952845250653),(814,14499591230488700059682),(815,14794739135668052885538),(816,14499591248083033849922),(817,108816532174561988472799270),(818,1139547611231617208),(819,122407428963142850071593026),(820,3813582614325309221811945441273082303073534018),(821,1445681871819456550),(824,4722789847075960176654),(826,3547439),(827,11326751249810657181730),(828,963869287847886934),(829,19441987887311658655405553198144315410),(830,3383607),(832,16624574910307145563291670),(835,3547447),(836,3383611),(837,4722789854223926706202),(841,14020088512500852293692),(842,11695686131284848214050),(843,80273610948675),(847,1445681871819423758),(849,3547457),(850,3187015),(851,2028448957264014187361744988487686),(852,14647165200672710262850),(853,3318099),(854,14942313105852063088706),(855,80273610948709),(856,15052993570294320398402),(857,80273610948710),(858,1878064824006098994),(859,1089951383434608754),(860,3187019),(861,599229175598864247485581377675),(862,3383631),(864,2744631),(865,3481935),(866,3514703),(869,3187027),(871,702641815480746012),(872,38689869442725882091987023),(873,3383639),(874,316947410142773538019747749910),(876,3514711),(878,1026937277300359313),(879,3383643),(880,3416411),(881,3514715),(883,38690090862203211298308152),(884,1116972981198831736),(886,1715941833081323608),(887,3383424),(888,3514721),(889,80273610948714),(891,227),(893,3449191),(894,76473708765686722736128212),(895,1026919683100868776),(899,117657475661852),(900,2973999),(902,3481963),(909,136355885244595),(910,1139547061408719053),(911,963870386017198219),(912,66526762434640),(913,1089933785140699151),(915,98967590600806),(920,136355885326525),(922,9298280542513306992820),(923,11806479192865622130736),(924,8389353560),(925,100949254004974105169363023),(927,4722929496601989464156),(928,12802463769505168965646),(929,70375053164632),(930,134706416558269),(931,27918336094),(932,28186771550),(933,28455207006),(934,75264598406563314047271062),(935,837771247530205330),(938,824256598411174023),(939,9664340014),(944,12618090910408166268998),(956,684627416971264024),(957,76171514204269013099806900),(973,11806492703664504242205),(974,1630397080600928354),(990,995415378108162204),(991,1139516821147631786),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(999,4722848418613416312911),(1000,1139531114865729645),(1002,80273610948686),(1004,14315123807345938333762),(1006,981864992377716826),(1008,2454431560583041301546289728946210),(1010,104575551798932480008347677),(1012,869297544702107826),(1014,833266548324089990),(1016,14161469587),(1018,1135006073687965820),(1019,7969961822627082592394),(1020,118207835914375),(1023,1116992773280178230),(1027,38689094629935189449990173),(1081,824243403734728790),(1125,1135043461781430389),(1136,1094495120471548102),(1137,1504246261309063238),(1138,196819561537603),(1139,196819561537571),(1140,1026942225639678146),(1141,1612398074985767010),(1142,1134992872366907451),(1143,2941231),(1144,136349643227225),(1145,100615380738099),(1146,1094493471136465043),(1147,3449209),(1148,4464634531777360658488),(1149,1117012018828288152),(1150,3481903),(1151,3383599),(1152,1121529913046376658),(1153,28723642462),(1154,4722911475605470642232),(1155,70375053131856),(1156,869297544769192109),(1157,2028448957264014187371642338213922),(1158,4722911482202540408888),(1159,3481959),(1160,38689869460746878073749542),(1161,824256599552082054),(1162,1094495670428688586),(1163,1855553421529776208),(1164,11142297321521979711530),(1165,1094478076094898346),(1166,11142315338119512449038),(1167,117658012532764),(1168,8965991420966902775942),(1169,118209782169742),(1170,11437526296992653131814),(1171,14161502355),(1172,9298276039463032791218),(1173,837771247731761298),(1174,118211527385238),(1175,1103501219409182857),(1176,139104596877450),(1177,38688024574646132289126426),(1178,576496490391142429),(1179,1121523864993988761),(1180,851266649557827642),(1181,136905573990601),(1182,1139513522008596634),(1183,963850593868234838),(1184,2892097),(1185,4612095889978306289712),(1186,232756908816962640674497576974),(1187,3121473),(1188,1139544312226742453),(1189,3416379),(1190,105565599572026),(1191,119859653386330),(1192,1134987379708313724),(1193,14765744323),(1194,109417121718520516639801386),(1195,38688024552122086167093270),(1196,16980418780),(1197,3449175),(1198,2629760),(1199,576512433712496688),(1200,38689426680315922522431502),(1201,2810191),(1202,9150548936445525671993),(1203,9335079443522806939842),(1204,1117010367546597430),(1205,4722762847470978908182),(1206,8929251051358054056050),(1207,3416445),(1208,9187573042176412975271),(1209,1121496924475826326),(1210,133606032556210),(1211,16980418748),(1212,16309330098),(1213,103366643826827),(1214,70375053164624),(1215,842270997189091467),(1216,1094495120471548054),(1217,120409073827982),(1218,986407080079573139),(1219,7932924192900087103622),(1220,102814740168794),(1221,14430003350),(1222,2580791),(1223,1139547611231699122),(1224,103366642786331),(1225,2892111),(1226,136352327803005),(1227,1139547611231748312),(1228,16644571265),(1229,136351656714294),(1230,563001634830286877),(1231,837755299443515453),(1232,8929061886975671803965),(1233,8929206021953145167936),(1234,9187505488733838868674),(1235,1134992875118403645),(1236,1139516821147566234),(1237,1103514963975757970),(1238,16644055142),(1239,16309330130),(1240,106115490046121),(1241,16711983288),(1242,9298276040561604878514),(1243,11585037196439035699226),(1244,873799495061913738),(1245,1116994424628682904),(1246,11806492703664302841873),(1247,1089992620221554834),(1248,3449203),(1249,98967590600810),(1250,4612208486566060294173),(1251,4722789847626051567654),(1252,138554371571884),(1253,102816753819802),(1254,9187442420744721891414),(1255,16926990841658739207225358),(1256,102816283836554),(1257,16616688732438838669006218255830958086),(1258,2028404384168011861222355525255174),(1259,2170465435547780508135207559380998),(1260,842258352066740240),(1261,1693419988129865753),(1262,3416435),(1263,11142315338119445266446),(1264,35063091988392191936053318),(1265,1139531116543705242),(1266,963856641651556376),(1267,1116998267818156087),(1268,38688024574640084908064782),(1269,13651153631026661179442),(1270,109412029912708484048576559),(1271,896334479143021898660829421615),(1272,100615380688935),(1273,1135028616293875868),(1274,117658280968208),(1275,1116976274834137143),(1276,38688024574646132825997338),(1277,623980117333645621125818163356),(1278,9298028310144627318940),(1279,1116994970223206443),(1280,981847947598389338),(1281,100948774335582793699549198),(1282,9335174031210079281335),(1283,8117553791813956362419),(1284,120960977617083),(1285,100949106390486919353589774),(1286,11437445227251558113302),(1287,46),(1288,981890280272363584),(1289,10335928343),(1290,13208332681418425950255),(1291,38689574254271261716135983),(1292,4612109392530448465962),(1293,11806492734451232464944),(1294,13023977843318680387640),(1295,7505387898412236316570225952514146),(1296,136901546647641),(1297,119859720175640),(1298,1116999922856960055),(1299,76472970792326687528386754),(1300,1116992771199459367),(1301,1117027414004408500),(1302,139102986346675),(1303,139102986403957),(1304,139100838338653),(1305,990912328639144083),(1306,11621966739224950030378),(1307,139104060407989),(1308,11585073225236054728730),(1309,13355929156954310008879),(1310,3416427),(1311,8966144560948835467414),(1312,837768498281513018),(1313,20771215905378286088261154794421739554),(1314,990912328303599755),(1315,968375087236792473),(1316,13355960682153647882282),(1317,11585037196439035723823),(1318,35063092006408789468790858),(1319,38689869393186286190911514),(1320,120409074057386),(1321,133055739748507),(1322,138553096110173),(1323,14698438810),(1324,9335169527061367193780),(1325,986391685037965469),(1326,1135040155125456974),(1327,1139544860908855483),(1328,136905573990505),(1329,9150449786876590481433),(1330,864790096045736000),(1331,1094495120404332698),(1332,7084252354570109820987),(1333,118211594215559),(1334,8412710711340798935190),(1335,118211594363033),(1336,118211594494102),(1337,120410617782426),(1338,864793943195304000),(1339,117269494144196338226946082),(1340,7084401006900703273116),(1341,105563384447004),(1342,963875878675734592),(1343,1116998273120706712),(1344,7084387452663326171179),(1345,1121529912375042229),(1346,105560834596928),(1347,2744635),(1348,1616823056242884630),(1349,136904768684149),(1350,136903694680169),(1351,7084382990303103352984),(1352,1914089222441615402),(1353,133605831188693),(1354,100617260548230),(1355,1558314196654440474),(1356,9298280542513307254996),(1357,69955552220664109067963232467118645286),(1358,1094477526070509718),(1359,136905573728361),(1360,1094477526070542490),(1361,869297544030929050),(1362,129757943038001),(1363,139104060407869),(1364,139104060383445),(1365,990912329109119178),(1366,1950091627960090650),(1367,79170072223793),(1368,9039899997201130422428),(1369,102816753819818),(1370,1099011912359174291),(1371,16913006721),(1372,133605831123122),(1373,1094498968963555482),(1374,1121530462063894697),(1375,136905573990569),(1376,8154384215269987958920),(1377,1094498968359362743),(1378,4612231017210527285304),(1379,4722789871818260496410),(1380,103366643826845),(1381,68725584314442),(1382,1441220604597829661),(1383,4722762843622621134918),(1384,120409141239986),(1385,626472924476854024459007885506),(1386,2028466291749516060052333485178886),(1387,134702725243050),(1388,68723839295536),(1389,38689094629935190389702730),(1390,123617277192009961460531234),(1391,287236849347507371761057022026),(1392,1099011914909311159),(1393,4722911470105966075952),(1394,12987084357369613451293),(1395,1396214294534086678),(1396,576512435457556509),(1397,12987084355170590122057),(1398,12987084355170590228505),(1399,121504625573976),(1400,4722789854223926640666),(1401,4612231017210527318076),(1402,38689426680334067081797654),(1403,576529478089113629),(1404,1639378441399312428),(1405,1139544312226996437),(1406,11544125583),(1407,1121529913046393045),(1408,1094502817254269129),(1409,4706014259679983407852216439144582),(1410,4722789853673566847002),(1411,4722789852024635015190),(1412,118761685926023),(1413,1121530462130856089),(1414,1139547611231748280),(1415,11806492703664504217625),(1416,972895731106513090),(1417,109413756493959),(1418,139104597278925),(1419,1089975025887764626),(1420,101167352135848),(1421,851282596369686674),(1422,824256049930616982),(1423,869295345343209638),(1424,1121529913046130869),(1425,73450582312183786861117594),(1426,8929066404872709161106),(1427,1139547611231781084),(1428,1062977069368320145),(1429,119305602318428),(1430,1094477525197996179),(1431,74961333870937287085834423),(1432,9298276039463033012434),(1433,1121530461929537689),(1434,76473487157030168680571050),(1435,1441220604597854256),(1436,626472924476817990714052501698),(1437,121504625573968),(1438,1049444828667314345),(1439,1094495120404390089),(1440,693636815651946630),(1441,1139544311555645621),(1442,1121530462130938039),(1443,9335043405927614472370),(1444,981886983818403975),(1445,133603012305043),(1446,1139540462862344379),(1447,828762948696940713),(1448,1508769654561849426),(1449,122105197422654854925770786),(1450,576512433712496696),(1451,4650209049288385189583074884517069763633700946),(1452,995415378779332754),(1453,963850043239669846),(1454,9335147000265996673211),(1455,76472970792326687394119834),(1456,11437247068317056942099),(1457,13318846477486608433158),(1458,1121502422369714342),(1459,259998239548003133278107533346),(1460,284758853980834210783664201807),(1461,120960977551547),(1462,120960977428555),(1463,8929215044004330766538),(1464,101167351947411),(1465,120960977551387),(1466,4192714342501109059612010883309064809450373186),(1467,118761685434451),(1468,136905572950073),(1469,563001634830377008),(1470,1139547061408727245),(1471,118211594018951),(1472,972895730301067417),(1473,103367400792108542938767439),(1474,118761685926041),(1475,9335079443521531822237),(1476,13466573562360965169186),(1477,12987084355170590187600),(1478,9335169527061367455961),(1479,139104597278893),(1480,118761684885575),(1481,8929206035155875692742),(1482,1139544311555596466),(1483,13355924648406880313355),(1484,118761685459027),(1485,4722929496601049923644),(1486,8412683683694915371161),(1487,120409141239978),(1488,7627107077052457967525339046019156),(1489,1139544311555875029),(1490,1089990971155439762),(1491,129757941997617),(1492,284755831186615783449415794710),(1493,1427417853996022260253841507317552833334935586),(1494,1089988771796639931),(1495,2974031),(1496,1666447872617250931),(1497,990912328236220554),(1498,8929215044004330766540),(1499,1094477526137757831),(1500,6490997537324055928356931486883896),(1501,1441253594174595132),(1502,972895730502123655),(1503,1121502422705299632),(1504,8929061901822569136274),(1505,13356510121307851415599),(1506,9187505488733100589209),(1507,1135044011537137865),(1508,12618090910408166268950),(1509,120410617757883),(1510,11806492736650255753272),(1511,29922832695026112912244742),(1512,1139547610493149365),(1513,1139547609687875765),(1514,8929070911221921120426),(1515,4722888963654916227154),(1516,38689906390266022139248722),(1517,842273746773524627),(1518,1612416766616059942),(1519,1103488024195801264),(1520,76473708662090184122540187),(1521,1121523865061089449),(1522,1121523865061040297),(1523,8412701700842472407194),(1524,9335174027911947329752),(1525,1094478076094898330),(1526,1139547609419415733),(1527,1121523865061171369),(1528,102816485294234),(1529,819754099772031030),(1530,297137347420983308888509530152),(1531,626472924513747514806054297794),(1532,64986847187275520993853591),(1533,1139547610761617589),(1534,133605831155925),(1535,1139513521471725722),(1536,981904030141407378),(1537,1139544860908757149),(1538,1094478076094881962),(1539,134703060787329),(1540,995413179554291858),(1541,1121529913046163637),(1542,94905289007702009469853725),(1543,64986662719836433367130265),(1544,1121523865061097589),(1545,1103514961828012178),(1546,1950085030084952078),(1547,114912589840528),(1548,9298023808193931870364),(1549,6899906535768877908119),(1550,73148055835491134084399250),(1551,1116978479696125980),(1552,8966135548799832473746),(1553,9187311815255613735056),(1554,114852675792886373519163437),(1555,1117012564556595289),(1556,118211594076294),(1557,1094498968963571890),(1558,1094498968963571893),(1559,16711983320),(1560,73450582456316567458594962),(1561,1117020815122301078),(1562,837755298839748666),(1563,981902926401323098),(1564,11142653108091565236238),(1565,15237433987234829778958),(1566,73147133372170714242826386),(1567,968357492902936600),(1568,73146875104243433853862034),(1569,8929061901821495361670),(1570,9335151499467107565724),(1571,5132053817913626334644123978662043),(1572,100949253964441708053258310),(1573,1121498023584800846),(1574,13651113095330943262802),(1575,238048629981240),(1576,14942425704639981224002),(1577,15369437304),(1578,1441218405574606873),(1579,70373106745400),(1580,11437499272096421175334),(1581,1139540460714762419),(1582,75264044968212307621019794),(1583,106115422945453),(1584,1094492917018550406),(1585,73148055835466941607329927),(1586,128107534688406),(1587,5234720792),(1588,120410617364618),(1589,968374534997622918),(1590,76473561128674390548431036),(1591,968374534997680271),(1592,118210855911559),(1593,73146948904731627220058258),(1594,73146911988722732079726738),(1595,1139547611231781052),(1596,819718361281486902),(1597,15053106169082238533698),(1598,1139513522210095274),(1599,51683221241921),(1600,6174736449),(1601,423388398658002973),(1602,104576031423286146071388186),(1603,9335151482968795234392),(1605,990912328639144093),(1606,73148055839996933675049160),(1607,175926223011896),(1608,13355929156955920621615),(1609,1508732266602610702),(1610,16913465473),(1611,423374102792110105),(1612,1121523865061171383),(1613,125906430140503),(1614,136353804386393),(1615,1134975281925840971),(1616,1089987120784113843),(1617,134704335896755),(1618,986394982230483078),(1619,117657945448526),(1620,1103483076057931942),(1621,6752183951195412414550),(1622,1049457474863251650),(1623,1089954680358510679),(1624,8929061902373466046630),(1625,7932942225440269975638),(1626,1121514518809747640),(1627,977386684672082064),(1628,9298276039463032750258),(1629,10334953487),(1630,120406858768467),(1631,38689869388681037228761117),(1632,13208386729564038815782),(1633,1139516820879220912),(1634,138548129792081),(1635,85771571306524),(1636,869298094457921712),(1637,13208337187767973437478),(1638,869296445190406190),(1639,74055635513298410416554126),(1640,8929061900174174257319),(1641,138546787311687),(1642,972895730435014790),(1643,101167351849095),(1644,7158160953349493571718),(1645,8929192507862171205778),(1646,136905573728433),(1647,8929061902373466046641),(1648,9187523484988258820246),(1649,626471412470831097305934168220),(1650,1116991675178483832),(1651,878302542450212950),(1652,104576031423285595711594522),(1653,9298249001915302977622),(1654,13355924648408021327914),(1655,1103500670391722134),(1656,76171477315281164759933111),(1657,139102986404013),(1658,13651113095330339184727),(1659,1094477526137757873),(1660,124806650757288),(1661,103366643826731),(1662,8412557571359201657000),(1663,564559297457987292910505246854),(1664,1135041812513841332),(1665,1094498966211616915),(1666,1094495120471548039),(1667,990912328102273181),(1668,68915671624569631903293594),(1669,76473708765672976156090523),(1670,8154424767462272884882),(1671,623997044361196096786141708457),(1672,576527279065890903),(1673,1139513522210095258),(1674,1094495120404078731),(1675,824242304827080728),(1676,1099011912291991699),(1677,68915929865476964667949194),(1678,98967590600782),(1679,100060793004071),(1681,6863017558368784269427),(1682,963856642188427280),(1683,282280555275775397087943393307),(1684,1914089222441812010),(1686,108202698242201285848326219),(1687,8966135553199758000274),(1688,529885489644037212700523749393),(1689,963849490866511951),(1690,517286689427102108695301729244003095109658),(1691,1121529912375124149),(1692,9335016375532414804054),(1693,12765570287405265018909),(1694,3539072),(1695,70373106712624),(1696,11878801464),(1697,1139547611231649980),(1698,38689869402176441069002778),(1699,960671695881713977011655163933),(1700,576512435457490973),(1701,1914055682974597134),(1702,14020102025498824761404),(1703,11142099159290017587238),(1704,4362567736),(1705,110025605586145804856688682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576951,get4 s2576951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157614182810c35 0x2e1a327c52f0b4d 0x19945868d43077a 0x1be6047840c8d37) (w 0x18723fdc2551729 0x9ac1a94c8989c2 0x2e265c4857e9a43 0x171434d83211399)) (q (w 0x2e22695c869113e 0x15d410c83e30346 0x1d2c51e88fd1922 0x34ac452852f0e8e) (w 0xc34187830b0f56 0x1f5c44e895f0612 0x20e40f2860101ba 0xbb61f182ec9aab))) (q (q (w 0x355e64885750c7a 0x14bc3a38a3d0ae9 0x18f41768c909ab3 0x3484120852f1ab2) (w 0x88c34c894b147a 0x257c3238747044e 0x1f5c44e88a1142e 0x79431880dd0516)) (q (w 0x1e22176c8031072 0x2474161808f1a4a 0x27d2690c83906ae 0x23f44448d210456) (w 0x1bc323874b0d32 0xc3c3d588a70c62 0x180417688031072 0x352a176c06f1146)))) (q (q (q (w 0x1d2c0cf8907080a 0x229465884931ab2 0xb442b18b0d17c6 0x79406e8d390686) (w 0x124c33243439072 0x13841a985250556 0x1a2459386f10d32 0xd1c17885830d22)) (q (w 0x18c44c787fb0476 0x1c1433146898612 0x1bec0d589f58c7a 0x1d241e7824b0482) (w 0x22942978d59142e 0x88c44483430d12 0x228437b895f044e 0x3743eb889d10ce))) (q (q (w 0x79417685dd0c62 0x14c445188391006 0xd0e184885100de 0x28f444d87d11921) (w 0x14bc6ac87470796 0x79406e8d2b114a 0x273458646899072 0x171463b83210b16)) (q (w 0x9045c48c908fa3 0x1d1c50b83c9147a 0x1f44452852f1ab2 0x88c34487ab061e) (w 0x22846aa8889044e 0x180406e87d7113a 0xd0c451883903ca 0x18c403782ed1006))))) (q (q (q (q (w 0xa82176c53110a2 0x1e221a1c27b0502 0xf2c51d453182c2 0x1f462e88cb08d13) (w 0x2736115808f0435 0x218251dc2b306a5 0x106448b4a119422 0x286e1158a1a922f)) (q (w 0x225a690c20502ad 0x149429384990832 0xc1c101834a9a4b 0x18e45a94d2b8602) (w 0xd8c1b384829a73 0x8b611683569a97 0x1a541934d55855e 0x1a562188ac6864f))) (q (q (w 0x28526adc3250f51 0x12643b84d5d871a 0x349669285251abf 0x35863dc8cc71715) (w 0x13d446f8cc51715 0x1daa5c5cd251ac2 0x11bc2ec4d258832 0x191c34c89bc9ac3)) (q (w 0x359620c888a9ac7 0x359e292852909ce 0x25f43a18419194d 0x11a41de84ba9ad3) (w 0x2e6a6b5c5f90bee 0x117c3be4b9b89ce 0x298c3c0445f93ee 0x10643b349f793ee)))) (q (q (q (w 0x6740068d1a94c7 0x35b62a1861a9a37 0x35be2e882d90bf1 0x187a6b8c5c500a1) (w 0x2e1c1c38d738b02 0x35de06789729aeb 0x35e611882350dfd 0x230a574c49915d1)) (q (w 0xe344884d7b935e 0xf0417f4d7d8352 0x25b6461896c8783 0x27a6115808f13d1) (w 0x1d626bfc33719e5 0x8ac6c0c7710566 0x2a9a6c1c35506a6 0x1ac21e4aa789c2))) (q (q (w 0x36160bf82a0887b 0x361e427808f0eb9 0x20044078b831015 0x139c3b34d89900a) (w 0x1ab45a94d8b8ee6 0x13cc27786b09b1b 0x21ac3e788789b1f 0xc7431e4d9186ce)) (q (w 0x365631888509b27 0x324e0d48c931415 0x33ca6cbc6bd07f9 0x4743d44cf3868a) (w 0xe7c0dd4d999116 0x14f429c85e49b37 0x67c15582a69b3b 0x1db26cfc21d06ae)))))) (q (q (q (q (q (w 0x2c626d0c5770d12 0x33f46894da399fa 0x9fc37f4da5801a 0x36a618482129b4f) (w 0x36120e5c1cb1961 0x27fc46b4d858306 0x36ae001839a93ff 0x36b6193826d1249)) (q (w 0x1a526d7c3fd11a1 0x229c3dc88db09d2 0x148620b85208d2b 0x15526d8c1a91995) (w 0xcc433c4db3871a 0x207415988969b6b 0x2fcc1598ce49b6f 0x1c00886ce97e7))) (q (q (w 0x105c4834db9801a 0x8c43b14dbb892e 0x9ce31882729b7b 0x22ac3ed886b1215) (w 0x236427388b09b7f 0x16b4061892a9b83 0x48431c4dc38b56 0xcdc37f4dc5823e)) (q (w 0x37262e485f69b8f 0xbd26e5c4e90f45 0x346a6e6c1e5023a 0x6a46604dcf8402) (w 0x25dc11986fe9ba3 0xcfc2ea4dd3865e 0x1d9469888a89bab 0x236401288d69a63)))) (q (q (q (w 0x376624c890c9baf 0x376e46683fd0ed9 0x377642083fd0eb5 0x33e26efc22f19c9) (w 0x235a6f0c33f0676 0x1db26f1c84703ca 0xa1c2d64de583ca 0x1ee460688b4850f)) (q (w 0x379e42388d711be 0x241c6628af7198d 0x34c669888889bd3 0xa9a6f5c4930919) (w 0x2d45234ded81c6 0x79432040b581d2 0x37be4f687b28c83 0x18726f8c22f06bd))) (q (q (w 0x1f726f9c5d11ad6 0x37d6008800d000e 0x37de3c384a7112d 0x211a6fac8ad1be9) (w 0x129c3a84df9894e 0x149c6fb84190ee2 0xb1c5f64dfb8a4a 0x37fe68d87be9bfb)) (q (w 0x237a700c1630eb9 0x1dfa701c797094e 0x13d43dc4df99bf2 0x1ea427a88989c0b) (w 0x14942738cc49c0f 0x139c7014e098a52 0x126c4544e0b9bf6 0x381446f4e0d8f2e))))) (q (q (q (q (w 0x382e7058e089c0b 0x383e445808f0ecd 0x229a708c3431961 0x18326d7c7711b5e) (w 0x384e45488a719d6 0x1bdc58c8b210dfd 0x385e62986fe9c2b 0x14270cc6ff131d)) (q (w 0x159425d4e1b97fa 0x1596586866517fa 0x350c25d8de117f9 0x2c343328d6b077a) (w 0x65c6ea4de18b8a 0x38760168a9c9bab 0xa9c24880371851 0x2ff65fe8b309c3f))) (q (q (w 0x10040d9800307b5 0x31742c8850b054e 0xcf41078211090a 0x328c1af8b450bee) (w 0x26cc70a8b19045e 0x359a107c449059a 0x382c6c588b7184e 0xe0425e433d9bf6)) (q (w 0xb3437b8cf087b7 0x1dba200c25b0546 0x5c262ec8950832 0x79446c417189ea) (w 0xdc6214cf19092 0x368a6b3c7f11782 0x362e16689b305de 0x343a3f4c2530fd1)))) (q (q (q (w 0x30ea687c2c90326 0x37c261dc6eb0832 0x24b42054da3867e 0x37c62c1822f0b32) (w 0x382e37f80071529 0x1fec705833f1be1 0x94619898b0dee 0x6740038cfe9867)) (q (w 0xecc25e419d801a 0x20ea67fc48b0922 0x33bc2eb4c35986a 0x71467e4cef9456) (w 0x25dc1d582a3054e 0xb247054df1865e 0x72e0e585989c2b 0x6ca710cd0f1b15))) (q (q (w 0x33446584e23806e 0x285c3b64cd19632 0x285c4664e258eb6 0x14bc50f4e279082) (w 0x1bac5c58d309c53 0x1ec46dc4e2b8c8e 0x365e6cb86ea8f63 0x83a6dcc1511351)) (q (w 0x83e07a8e1f088a 0x35a436283fd1c0d 0x240c7138e251a62 0x2efc184823b041e) (w 0x9542ee8e17045e 0x21ca107c1650692 0x6cc0018cd7027e 0x3d470f82a7088a))))))) (q (q (q (q (q (q (w 0x38ac439cb4b08ea 0x27ea107c165041e 0xd2412a820f0322 0x13d4663420f82ca) (w 0x9fc66e49fb998a 0x334413d835f19bb 0xd260b2834913fa 0x37ec70184f5183d)) (q (w 0x34c632386eb1bd2 0x83e10781650692 0xd2641c8ddd106d 0x35a63bf849b1071) (w 0x37763ba849b0f55 0x83e0b4816b041d 0x211a6edcddb1125 0x5946984de987f2))) (q (q (w 0x83c16682cb1a63 0x27242cc420f82d6 0x12ec1bd83bb1c4b 0x2d9467b856312e2) (w 0x38c1668d8b05de 0x100465c8ab901ea 0x100612d87e90dee 0x25c63b8808f112d)) (q (w 0x12a391c7230edd 0x39461f404b83ae 0x33de0718d16987f 0x339a1f8c54107e1) (w 0x11d46594ce7801e 0x282e28d8a0a9967 0x34ea624c5191891 0x946ea4d178a22)))) (q (q (q (w 0x33861638ce09a77 0x2baa591c2531645 0x18b42904aeb8a2a 0x343e0128d0e8a43) (w 0x15f22eac1970ba9 0x97c68c457d8a76 0x2e2629d8b889a33 0x274a501c5171405)) (q (w 0x18a45cd49d382f6 0xfa631483e89737 0x35f236ac5110da9 0x144c5c5451b8a36) (w 0x2dd66ce8b748a27 0x339a00dc1790035 0x18b45754b8b8026 0x145628a852095d7))) (q (q (w 0x3212290c6291a99 0x18bc50d45198a32 0x145e28b8ba89437 0x2e6a571c62f15c5) (w 0x5ac69845118a22 0x5a410784011c42 0x10066d78896841f 0x282a5cdc4190819)) (q (w 0x19435d4ba98832 0xee1be803a990b 0x339e1fd83f50b31 0x2eca66cc0f119b1) (w 0x31a422884650702 0x21f43b088669767 0x318c6594d3186c6 0x318e07a815b0272))))) (q (q (q (q (w 0x30765bf80311839 0xc0410082531ba5 0x3536107832f1352 0x8340f78dd305fd) (w 0x4d419787e914b2 0x9410783ab1a9a 0x81c68d420d841e 0x24fc52786b6840f)) (q (w 0x4d408a89890cb6 0xbfc2c18cfc949f 0xb141668a59040e 0xcbc4bb820d0592) (w 0x1bfc6ff420d841e 0x1ec465f8a409a9b 0x1ec66fa867912da 0x290630d827f1631))) (q (q (w 0x32fe3db8def0f69 0x13a445789ef1165 0x1d1c51e89ef997e 0x29042bb8743186a) (w 0x175c6434cbf8f62 0x321c2c78a40990f 0x368c1198cbf13c6 0xd7c0b48c9d02ca)) (q (w 0x1872520c20d041e 0x1d0c4f184e10bae 0x72c2bb89ee93c7 0x241c61a8a3d0826) (w 0x72e64e87430e8e 0x11fc4518e291141 0x31740d78c43019e 0x13642138cb10fe2)))) (q (q (q (w 0x13844ad89c1147a 0x1d0c3a48747120e 0x290419d835b0396 0x5940b58169193a) (w 0x1aca4f7c20f041a 0x4400680070a5e 0x270451e8959143e 0x1d0c3a4874709c2)) (q (w 0x27bc3d8896d1386 0x5a464e8165041a 0x83c520833f0676 0x16ee2dd890a8023) (w 0xd642ea89e30f61 0x83c00882c9058a 0x5a464e8165041a 0x72c0998c408023))) (q (q (w 0x5a40b281930466 0x72e106801102b2 0x5943d8833b197d 0x368c1068169193a) (w 0x1a3d8c1cb041e 0x1d0c0d984e112b2 0x245a133c267053e 0x242e1a488370d7a)) (q (w 0x18745be85d31769 0x99c19d874309c2 0x5a464e87b10266 0x368c106801102b2) (w 0x3762008c1cb041e 0x17546728679145e 0xb141ac874309c2 0x327400882ab0592)))))) (q (q (q (q (q (w 0xa7a008c20f02d2 0x9400841cb833e 0x1bdc6974011841e 0x96c18081390262) (w 0x242c3ad420d865e 0x36ec1c6866884cf 0x1d943af876b0ec6 0x1b643a1890707ca)) (q (w 0x184c2d645d39206 0x224c50b823b0b32 0x187a334c30906b6 0x19a444985471786) (w 0xdcc2ab86cd0376 0x2224448886316ea 0x36742e98419083a 0x138427484ef0802))) (q (q (w 0x1ccc36286d9147a 0x1d0c20983e5198e 0x241c32389030e8e 0x1bdc133859b0c02) (w 0x44106816b02ca 0x8360b48c9d041e 0xb346f086f70ac9 0x83c0088169041a)) (q (w 0x83610081ee8023 0xcbc4bb8e151be1 0x64461985d484cf 0xcbc4bb87e904ce) (w 0xa8c6508e1e84cf 0xd646b68e0a8a8f 0x151e67785470592 0x3324151858f18b5)))) (q (q (q (w 0x34ec2a382c50676 0x4743da454784ce 0x19a650b868b0ba7 0x19a44588e0f0c81) (w 0x2ab4372409b8136 0x37e46138d17023a 0x3114184809b183e 0xa9c11d85a9033e)) (q (w 0x109c37b8ba30546 0x1514622409b888a 0x26c16483591866 0x151c5d18cff088a) (w 0x5a40b581650dee 0x83c00880f504ce 0x3212008c20f004a 0x27745ab409b8016))) (q (q (w 0x155c2cc420f8dc2 0x151e2cf857484cf 0x16aa2cfc38d112d 0x14bc28b466986de) (w 0x1d7e08e87ba8a2f 0x22ba3d8c4271915 0x12045e4890b871a 0x270e6a58866922f)) (q (w 0x278e3d9811d115d 0x20e24f7c2590305 0x4400c48398932 0x28be24c88a8943f) (w 0x29061b58379165d 0x2dda2a4c549138d 0x7945824aad8926 0x2d3e5a78b18965f))))) (q (q (q (q (w 0x22d241cc839108d 0x27c42aa4b5789d2 0x123c21383890b4e 0x5943dc49f18916) (w 0x2dde1e5894496eb 0x29061ba836f1481 0x26125e1c52f13e1 0x4a4527498581de)) (q (w 0x1bdc5918cb8949f 0x244c54e4b2384b6 0x3bc54a4c4184b6 0x2d4c4af4c8584b2) (w 0x1d0c63d8c5115ba 0x2a52645c559190f 0x16e4074848b1762 0x2ec6430885d10a2))) (q (q (w 0x2ec2650c0e91955 0x2f0a5d8c4990926 0xaac1524bc381d2 0x139c3768520854b) (w 0xd4c18888448ddb 0x2f6a655c5e10b72 0x136a489c2591226 0x1ac5708d2f0c2a)) (q (w 0x32fe18083070dee 0x332618183371b49 0x32fa36ac4e90da9 0x2540af4cbf84b6) (w 0x36926b6ca751a97 0x32fa664ccc903d6 0x2ffc0b94cbf8016 0x2ffe0af809500c6)))) (q (q (q (w 0xc0c18082590301 0xb3c02280b49afb 0x1b3a022ccc912ce 0xd526d2c1310252) (w 0x122c176466b8cd6 0x261a6d7c4930932 0xbb26e9c13309ae 0x32843bc4dd588fe)) (q (w 0x378612c83069943 0x62c0c780fb05cd 0x11d45208ca11b0a 0x32866e588529483) (w 0x35f26e5c50109b1 0x33a44274def8672 0x1f82674c85b10a6 0x31545878905061a))) (q (q (w 0x315632386990586 0x1dc25ddc3091775 0x2ab42644df182c6 0x2ab648186e30e86) (w 0x2ab26ffccbf1645 0xff46c44e0b81ea 0x1af4369875d109e 0x149406786eb1ada)) (q (w 0x217442c84e90daa 0xf2c05146d590a6 0x10c44278a7d0832 0x216c0b1875d10a2) (w 0x214424c86d50f46 0x34ca051c85d10a6 0x126464e888902ce 0x5ca16fc2df0e86)))))))) (q (q (q (q (q (q (q (w 0x1b443d446d581c6 0x1ecc3d587b70932 0x59c5ff4d3389d2 0x245c20c80cf0ece) (w 0x240c39086d91116 0x34cc44d88b30932 0x287c6ff82df14aa 0x11ce239815685bf)) (q (w 0xc0413f85d700be 0x138419c861d0606 0x191c37587431c12 0xb7c0b08c9d02c6) (w 0xe3444a45d79bfe 0xb0c6b188049adb 0x5842eb878b0ece 0x287c05182df02c6))) (q (q (w 0x118c66a40a39bfe 0x18d416fc45306fa 0x2c49180f51882 0x1e8a051c0a30baf) (w 0x169a574c85115d2 0x932620c17b02fa 0x1cfc2d1843707ce 0x28bc675831f041e)) (q (w 0x1d244e087471c26 0x227443386470e7a 0x2ec43c0420f914a 0x1040534bb1894e) (w 0x244e07589128083 0x2284451852f041d 0x25f424c849f0946 0x24fa66aca550e86)))) (q (q (q (w 0x2292688c65b1a22 0x295466a87430932 0x2ba468882590c46 0x290266ac2e90516) (w 0x2ec439c4d11990a 0x16f41264d8990c2 0x2a45eb85a7073e 0x2544297843108fa)) (q (w 0x370445488dd11a6 0x34c46ce84e309ca 0x1b643a187210e72 0x1d244e088f71206) (w 0x14bc107897c849b 0x228445288a309ce 0x126424f84a3145e 0x287c1458d89049a))) (q (q (w 0x193a107c7491382 0x8ec359824d8862 0x4c434887b10fe 0x33541078def0c46) (w 0x270450f8d1105d2 0x216a107c0a30e92 0x335642c885d1222 0x28c107825b13a1)) (q (w 0x17941608c8a841f 0x23dc2dc8ac50742 0x322e32386990e92 0x28c10789130fb9) (w 0x12046b688ce8147 0x83e62180cf1792 0x126448186d90016 0x244e0518a1f05da))))) (q (q (q (q (w 0x2c6b6c0f51885 0x30a2489c0a31226 0x5843c842df85be 0x8b6160822c9b13) (w 0x5e40bd8b050f89 0x2334115891c9b83 0x8420f88591082 0x370456a838f0726)) (q (w 0x130c26086610d92 0x270c240847f073e 0x5843cb441f85da 0x221452a8c550987) (w 0x218442486c98fe6 0x2b5627284e30932 0xd2661a81630691 0x37be42783fd0eb9))) (q (q (w 0x8ac5578da10c3d 0x376c50b891d0612 0x57c04380951bde 0x2b54697823b0692) (w 0x1d1c51e86f70016 0x107c06784e10e72 0x23dc6ce84e309ca 0x19d43a187210e92)) (q (w 0x240c36286d90c4a 0x13c00c82ed0932 0xe3c08f86a68693 0x22445828dbb0796) (w 0x23340f28d2f0476 0xd243f188751082 0x1b1437b804f0016 0x23dc6ce89030db2)))) (q (q (q (w 0x1d0c27284e30e92 0x47e00c82ed0932 0x2c1418484c512a9 0xd2627081e5142e) (w 0x2d4a08fca1f023d 0x107e5aa895f057a 0x2bac30e86ad0612 0x2a5461488370e36)) (q (w 0x20cc3e2884901ea 0x240c37880191062 0x1d2447b8d9d0e72 0x1d0c27284e309c2) (w 0x1b2443044c5943e 0x3622364c4e509c6 0x1f9c43c87b518aa 0x2a5411d834910b6))) (q (q (w 0x139426286c901ea 0x1ce43a184e309d2 0x28c00c8747147a 0x147462444c5943e) (w 0x1b1442188370f9e 0x58470146c99206 0x213c50c88ed12ab 0x287c0f28a170f9e)) (q (w 0x31266c487b495ab 0x240c3718d1715aa 0x139c4aa8a5495ab 0x1f3c624495595aa) (w 0x240c3718d1718ce 0x2b541a48c4895ab 0xe243648d1712aa 0x2a5424784270476)))))) (q (q (q (q (q (w 0x124c25380f51b5e 0x240c3718913023e 0x28c00c8747147a 0x8ec1a446c9943e) (w 0x233407a88d3152a 0x1ce43a184c51082 0x28f4489811f0d92 0x47e05180190e8e)) (q (w 0x169c5eb839f0cf5 0x240c36c84310ec2 0x30a21a4c7491382 0x19ee07784c58fe2) (w 0x138c272834905da 0x1bac14585250a52 0x20cc41e8a1f0c8e 0x2104421852f0152))) (q (q (w 0x20e407a89f08693 0x270437d83490926 0x210c29787c70e92 0x1dd21a4c8451082) (w 0x2ba43cc86c998aa 0x57c04c816302ce 0x13a4271820f01d6 0x191c375852509ca)) (q (w 0x240c36c8d3105da 0x287c051811f0692 0x4841e784cc841f 0x1f643528633072e) (w 0x2f243b08023073e 0x233c23888cd0152 0x34c410787e30d66 0x240c37186d905da)))) (q (q (q (w 0x3674294811f0692 0x149427284e30e66 0x28c50f86470dd6 0x48433d8a408243) (w 0x36ba090ca1f023e 0xbb407a848f1ace 0x287c09084930932 0x1fc42da41218146)) (q (w 0x1bdc3e3820f84ba 0x1f2c0ba8c548693 0x33c0758cf71386 0x1b221cbc9030db2) (w 0x59c57487990f4a 0xe5c0af809902c6 0x149427284e909c6 0x83c35986470dd6))) (q (q (w 0x47c09083490dee 0x29021a4ca1f0146 0x47c1a4820f841e 0xd2650f81210dee) (w 0xd2424c820f05d9 0x28c37b8a1f023e 0x1ab420f411f8242 0x222c22a83091b76)) (q (w 0x15c42bb86fd0c3e 0x13841f281e50a5e 0x1d0c48388b1147a 0x21ac64588b70e8e) (w 0x22bc45687db1156 0x6424c88b31076 0x48650f885305da 0x290a1a4c0a3023e))))) (q (q (q (q (w 0x2dec1d08af30946 0x191c34c83111916 0xd2433d8d6c883f 0x1aac6cd43498146) (w 0xe841138b53190e 0x241c3a18b7b09da 0x1b6432386990932 0xd3c2a4467b9206)) (q (w 0x15dc6ec85e51922 0xc2430e861f0b6e 0x28f432387330932 0x93a2a4c1e50e8e) (w 0xbd415e82c10446 0x15245aa895f142e 0x19ec45b88b103ca 0x18943a1864509c2))) (q (q (w 0x20ec3ed88ab10d6 0x154a127c4990b36 0x21ac3f08dbf073e 0x93c00c46a58fb6) (w 0x22bc429828b05da 0x9ac10a86a4849f 0x13b41a98223044e 0x22ac1888b7b0742)) (q (w 0x1d2437d86470d32 0x241c1f286250c8a 0x1a645dc46a58e86 0xd3c4e346ab8c8e) (w 0xa9c11d819f142e 0x3a415581e5148e 0x1aac161878b0d93 0x138435288b71162)))) (q (q (q (w 0x287c429828b0e86 0x1832352c8af0b36 0xd4c5a985e118a2 0x1a641888b7b0742) (w 0x1d8625186470e7a 0x358c62281630ecd 0x22c450b86c90612 0x214c54a823b0e36)) (q (w 0x1d8445b8441143e 0x1a9461380f51b5e 0x22ac43588530032 0x287c127883b0fb6) (w 0x28c08f83490d4b 0x1ac00586ba8147 0x47e52b8b9f1afa 0x2f5c3d184e10f61))) (q (q (w 0x216c2978af70e86 0x28c50f885d10b2 0xd2650f885d0b72 0x2164364cbd910b5) (w 0x1e04074848b084e 0x124c24c84a710a2 0x217443085b90692 0x322c4544349943e)) (q (w 0x270c45087d7114a 0x1fac5d547b188fe 0x244e2dc8a5d10fa 0xe9c43e87eb190d) (w 0x241c48985e50b4a 0x1ccc6ce87491382 0xaf44af82270446 0x1796323869906a6))))))) (q (q (q (q (q (q (w 0x17944548cd308f9 0xc0c18383090476 0x244e48186d900d6 0x1a5c35b8c8b12a1) (w 0x249c48986b302ea 0x136426d8d9d084e 0x1d0c32384e10e66 0x244e1a480a30032)) (q (w 0x5d434b8c8b0d6d 0x23620bac6af0d66 0x179446988dd0c9e 0xc0c18383090476) (w 0x136426d842700d6 0x1d0c3a484e11382 0x28c50f8d110032 0x257a2f2c9130692))) (q (q (w 0xe84184860d1486 0x1f5c433889d19d6 0x128c24c8a2f023e 0x193e323873d0d32) (w 0xc0c489c0631245 0xd242f2864f12ab 0x2eac44a49c38146 0x8ec2d2887d0fd6)) (q (w 0x136c213806b060e 0x182c270853b09b2 0x1d244e0873d0c1a 0x2f0c7014a2f8c8e) (w 0x28bc46988dd11b2 0xd4c11182270bc2 0x34444e1830912be 0x1a6437d89c10c9e)))) (q (q (q (w 0x287c00c86470e92 0x179424983490146 0x1bec4e089f08693 0x38a442d45e58a5e) (w 0x1d1c27089c1147a 0x216442e87430e92 0x38c23f87888c9f 0x1b64032815f019e)) (q (w 0x27c60c186229387 0x1e4a4e1c4271385 0x16ea020c76f0082 0x169c2d2817d06d2) (w 0x10fc1c3839d0082 0x884111822b1386 0xc1c184823b12be 0x19403580610606))) (q (q (w 0xb0416189f11992 0x36742138927057a 0x136c5be89590d56 0x104c39989c109b2) (w 0x240c3a484e107ca 0x295c3a189070c8e 0x28c1a480190c9e 0x17943a442c1943e)) (q (w 0x21443c0885b01d2 0x16ee249885910ba 0x1b2c21c852f1145 0xd4c2f082bd14ee) (w 0x191c3a486991382 0x229444e830912be 0x12fc08f88a10fae 0x1e422f2c49f0932))))) (q (q (q (q (w 0x1694297823b148e 0xd4c15585e117ae 0x191c34c89550612 0x2d24aac7491382) (w 0x33244b382cf0086 0x138446182f718ba 0x11447840438a02 0x25f402189551176)) (q (w 0x109c23284e10a02 0x124c52b84df09b6 0x16340204043894e 0x10fc66485a50dfa) (w 0x10626c8959084e 0x25f465684130b31 0x10427084cf0c2e 0xd4c110822b0bc2))) (q (q (w 0xc1c184823b12be 0x19403580610606 0x1d2434c89c10086 0x16ec2f28d110c8e) (w 0x124c24c84a70032 0x28c52b8a1f0582 0x109c36440418692 0x16e43a184e109b2)) (q (w 0x270442e88611762 0x310a021c8590e92 0x240c36c87b1019e 0x6432387331b3a) (w 0x2c0328923084e 0x287c02080a30086 0x27ac0bd8c8a808b 0x33c46ac88d8816b)))) (q (q (q (w 0xe8452140b5816a 0x1f8c42088d3166e 0x23743f5867a8583 0xe7c16080b5108a) (w 0x1d0c176847d06c6 0x240c36c8699120e 0x1ccc6ce87491382 0x5d44a840b58c8e)) (q (w 0xf1402280b5088e 0x138426c84db084e 0x10c00c84bf0e86 0x1160518a1f0082) (w 0x21044228c4d1085 0x2d6655860d0622 0x2f5c24785df11d5 0x23643cb852f01d2))) (q (q (w 0x138405a88d311ba 0x124c26f84db084e 0x1bec323873d0d32 0x210a0bac7491382) (w 0xda429b852f083e 0xd264f585a102f6 0x230443e87eb0ec1 0x14dc160441f908a)) (q (w 0x107c2d0834906d2 0x1a642518cab016a 0x1d244e086470e7a 0x33c452488d8816b) (w 0x37e21a4c8d311ba 0x13840748af30622 0x2d421384d91b5e 0x5d41e28349083e)))))) (q (q (q (q (q (w 0xbb42538747147a 0x640228a1f0932 0x287c05180410086 0x1e4c71487908087) (w 0x3a46ea40458f1e 0x1fc462140b5819e 0x109c1618045016a 0x1d0c27084d90d56)) (q (w 0x240c36c80a30c9e 0x1d1c51e87491382 0x10e50f80410086 0xbb424989851ad9) (w 0x10450f80430932 0xedc08940418146 0xb0453e40438766 0x1161b182ed071a))) (q (q (w 0x213c3e9867b106d 0xe7c022836319a6 0x1ccc36c8d9d08fa 0x240c3a189070d32) (w 0xbb424c84bf0c8e 0x29f442740458032 0x11145918044816b 0x166c50f84d9084e)) (q (w 0x122a022c0a30082 0xbb422280e981ea 0x5d63a184930932 0x138405180411646) (w 0x32fa022ca1f008a 0x96c55086231a2a 0x136c032815e8583 0x1b64176847f019e)))) (q (q (q (w 0x287c16084451206 0x1aaa1a4c4d9084e 0x1f2c0bf8183054a 0x1b6423f80cf0692) (w 0x111417689030932 0x295c26c84270896 0x28c02080450582 0x13840ba42a5943e)) (q (w 0x10402282c1054a 0x1e8a020ca1f0146 0x374a022c86109ea 0x126417680a3826e) (w 0x4d45208a4e82eb 0x1040988041143e 0xd26520893e854b 0x12640208a1f026a))) (q (q (w 0x4e40208131054a 0x34cc09042a58082 0x3d416f4121854a 0x4863a18121083f) (w 0x1acc1a486d10fa9 0x48409387dd0d6e 0xbb2090c041143e 0xa940908499083e)) (q (w 0x1fb45b84121943e 0x1d9a05cc0b9017e 0x2e409043499aca 0x329414f40b98082) (w 0xd4c4a9823b0556 0x138434c83970d16 0x191c27784f3061e 0x1f2c35986cf0e86))))) (q (q (q (q (w 0x45409b812b0f8e 0x7942a48af08243 0x1bcc3e387cb0d66 0x2e40908040853f) (w 0x10409982a5143e 0x11d405141218172 0x20c44f6885c8147 0x1021cbc85b10b2)) (q (w 0x5d405c81210146 0x2e41528041143e 0x113c09a8a408173 0x96c5618ab90182) (w 0x1bdc05c8041143e 0x25440938a548243 0x30d459787b482eb 0x34bc152c23b024e))) (q (q (w 0x1ce437b8175053e 0x1d0c27484e1022a 0xbb424c8019049e 0x93e05f8d0282eb) (w 0x10450f86f702ea 0x2a520bac1210172 0x287c07a820f054a 0x13a400c86f7022a)) (q (w 0x10408a80f5155a 0x48405c86a502ea 0x48409c80408243 0x1abc34b867a82eb) (w 0x37044a887c70f96 0x83e25f8115026e 0x2a5438d8be119c5 0x1354213847f019e)))) (q (q (q (w 0x138414f8069025a 0x4543a4874312b6 0x48410787fb0932 0x2e450f80410b36) (w 0x138426a40698dee 0x1a4176412d884e 0x28c50f81750032 0x2e437b8121049e)) (q (w 0x14bc67640418082 0x216c05cc84f00d3 0x336a090c85d10a6 0x1d2c36184010bae) (w 0x5d602088110dd2 0x2dda107c5d71bfd 0x27fc44b89710832 0x8ac0ba820f11ae))) (q (q (w 0x204437488b50ee2 0x5d650f804110be 0x248c3dc8c9d1905 0x5d404a816302ce) (w 0x1ba445a8a1f10be 0xaac0e541758082 0xc240ed8353043e 0x2c12c8d7d060e)) (q (w 0x8ac4ff821a8397 0x382c34a420f9022 0x58c3dc84e9023a 0x72c423820f0ee2) (w 0x191c31286990cea 0x57c04388b51106 0x287c42f817501d6 0x2d2a14fc0411022))))))))) (q (q (q (q (q (q (q (q (w 0x3ac14f825d0fda 0x244c5cf417582ea 0x167c240429f823e 0x248c64e80cf114e) (w 0x1dc404a816702be 0x240c4af86d90456 0x217c374829f0612 0x83a152c811143e)) (q (w 0x204420fc77112e2 0xe4c21a86328897 0x2c3c240847f14ee 0x327406788a704e6) (w 0x57c49187b90f2a 0x112c04a816302ce 0x189434c86d90cea 0xa9442386471206))) (q (q (w 0x231444087ef11b6 0x217c374804f02ea 0x1044688811143e 0xb061608b22854b) (w 0x1b146e584450801 0x9cc48188df0f72 0x1dc4115817516f6 0xe4e50f804110be)) (q (w 0x211a200c0f5147d 0x225a1c9c0410726 0x57c64e80cf15ea 0x229c1c9809502ce) (w 0x204415282c10802 0x1ba40ba88d1118e 0x19d40e542a58082 0x220c32386250d32)))) (q (q (q (w 0x217c075815f010e 0x1d0a0e5c811143e 0x229c64e8dbb1b1e 0x18d2160c8c51102) (w 0x89c31e82c1088e 0x225c1398b0f0446 0x58c0b387b90f2a 0x1a6433a820f0ee2)) (q (w 0x72c42386470c4a 0x21c0ba88c50fde 0x217c15280eb02be 0x5d60208811143e) (w 0x338a0d5c2410355 0x145e041cb971e 0xa960028c1c841f 0x97612e84490b69))) (q (q (w 0x1aea160c2590c45 0x13521c9c00b027a 0xdac24343d587aa 0xfcc5b7440186de) (w 0x1944c343f38702 0x30a40af84db088e 0xb9a225c0f50146 0x60c6c282a901c6)) (q (w 0x113e0c7818b02fe 0x28ca1dac3b50735 0xf541e644cf888e 0x96c09a897e87ab) (w 0x17404045499966 0x2060d4892480bb 0xf322cfc23f1249 0x12743c345bb88c6))))) (q (q (q (q (w 0x177e07688f48baf 0x16b22f2c71f02bd 0x193e2fc8abf151e 0x66c0ca82e31365) (w 0x1a5611f89d48cf7 0xdc41b780131841 0x1a9605b80ca8d2f 0x22da357c9f7102d)) (q (w 0x1aee46c88990a32 0x123a364c75f116d 0x250a367c031005a 0x1bf642d876d0832) (w 0x248c24786cf0735 0x1f3c37e439b81ea 0x1bc55b85268dfb 0x1d7e03789028e3f))) (q (q (w 0xc6c32147618de2 0x1ec61e5806f023a 0x1d6a3f6c06f0e85 0x8ac0c348eb82c6) (w 0x58c3c38763035a 0xc44431888d02c2 0xdf4283418780de 0x13840c348f586f6)) (q (w 0x64445850b0b36 0x1db20c3c84f00de 0x1bf637e822b0f9e 0x22c43b381e513d1) (w 0x58c58884270dfa 0x2adc47a850b09c2 0x1bc1888019030e 0x23c61d85268dfb)))) (q (q (q (w 0x1f3a489c06f0832 0x244c7004943884e 0x6455b850b09c2 0x1bc429885b0796) (w 0x1e020c3c1870dfa 0x61a37ec4a702c2 0x1c7a0c3c50b02ca 0x240c3788163198a)) (q (w 0x61c28584e1156e 0x1be43b9418780de 0x1be60378899198a 0x61e2858165030d) (w 0x19c603781a90ce1 0x105420b82750b7d 0x25f4351896f08ba 0x18943a385110e72))) (q (q (w 0xaac5e6471f80de 0x158c5f149538bf2 0x25fe0a8839a92ab 0x254a4c2c44904c1) (w 0x26124a9c60d0b6e 0x17e42d585ad05ae 0x1bc59d4985968a 0x270e037897c930f)) (q (w 0x12f24eac2b104d5 0x23c00a49e982de 0x27b631487ec93d7 0x61c517c49315dd) (w 0x1fb20c3c06f156e 0x61a519c49309c2 0x27e20c3c50b02ca 0x224c18782c303ca)))))) (q (q (q (q (q (w 0x225c6cc87a90f0e 0x1f943da49f9909e 0x30823f2c06f0f9e 0x290e2ef848b01ea) (w 0x1bc3a386e10fc9 0x166453c861a8fcb 0x1a443718d16948f 0x7945c282f5084e)) (q (w 0x1ea444989f9061e 0x2664445884f1b32 0x4fc6d5848e8d23 0x28ea09fc39b01ea) (w 0x214c3d68821061e 0x1bbc34c87e5116a 0x1424213837b027e 0x1a4437b8ba31486))) (q (q (w 0x642ef899909c2 0x1e421cdc06f05d2 0x1f3c37888d715da 0x31fa348c06f1206) (w 0x138442781611bee 0x138434849f980de 0x214c6138c7e9477 0x26642708a3b00de)) (q (w 0x290c21389f902c2 0xba40c3839b0dee 0x222c68b87a88737 0x308405d85b493f3) (w 0xdec3de4a3b8916 0x3de07b8bbc8f7b 0x1bdc09f892b0b59 0x1ef433285c50bbe)))) (q (q (q (w 0x290e17481870736 0x32b42d684490e9d 0x290c5c38c650dee 0x17d4617866505d2) (w 0xe6e0c3839b0b8a 0x311419d813f04c1 0x16ac22485ad1746 0x61c1cd82e90dee)) (q (w 0x5941cd413f8f7a 0x288a09fc13f0e9f 0x1f9445a882113b6 0x240c39986e313f2) (w 0x225a3f2c06f0c8e 0x2cf42cc49db8c5a 0x18b467249f98c92 0x27e4119822f1447))) (q (q (w 0x1ef4270840b0fca 0x16dc37b8a3b084e 0x173439886110a8a 0xba41cd8187027e) (w 0x26c407a8c328fcb 0x1cc42a2839b0fca 0x27fa09fc187027e 0x290e17487e58c5a)) (q (w 0x4fa524c62d1169 0x8bc2cc413f8e9e 0x171437b89848e9f 0x61c174839b027e) (w 0x4fc4cc8b2a827f 0x213a1cdc06f09c2 0x28cc09f49859902 0x1d3e2c1874e9467))))) (q (q (q (q (w 0x27e42e682331bbd 0xf2c3218309188a 0x276c3dc88d7023a 0x1384519862d1486) (w 0xfd43de81870736 0x4fc234850907f6 0xe6e1cd816500de 0xe6c45a862d145d)) (q (w 0x21ca1cdc06f027e 0x291c13085f30ac6 0x263c2d5827b0892 0x171462282e90dee) (w 0x14241fd83f5030e 0x21ce09f839b08d2 0x21ca517c06f0a49 0x21ce1cd8187004a))) (q (q (w 0x131c42b8c4f0dc9 0xaac1e583090682 0x26cc45f8977084e 0x2e1c456888f135e) (w 0x12bc0c384e110e6 0x4fe037813f0736 0x61e1bb83790a0d 0xba409f8b8b0d2d)) (q (w 0x1bc4af413f88ea 0x237c31788608737 0x96c4da46e5932a 0x356c44c487395c2) (w 0x22dc315885292bf 0x32642b18d8a932b 0x1dac0d48758935f 0x28ce1e58912936b)))) (q (q (q (w 0x20dc42180190eb6 0x37dc4c24a4780de 0x216c519875c930b 0x124c5cc4a33909e) (w 0x210c6f487430f9e 0x10ea527c06f106e 0x1a444c24a57893e 0x2cc421386e502c2)) (q (w 0x2a4c28584e10dee 0x58c52346918dee 0x20c4424862b09c2 0x2aba372c50b027e) (w 0x20743c38c9702c6 0x15f24c2c06f109e 0x182438f84a103fe 0xe9446c88bd0f22))) (q (q (w 0x25f46c887cf12de 0x166c03787470e86 0x2c422becab70bba 0x15f438fc4271656) (w 0x28ca2bec06f156e 0x644c2857d02c6 0xf7455b88f509c2 0x58437b8a930a0e)) (q (w 0x15f603786910a16 0x25fc12d80f50e99 0x1a4437288f50afa 0x1d322bec50b0dee) (w 0x7fc33b469187fe 0x1cfc30682510ab6 0x32e42db82690bce 0xa5c11d80ab0b5a))))))) (q (q (q (q (q (q (w 0x25bc399863f124a 0x191c3a482b30352 0x201443988210e8e 0x2a4c2cd84e1116a) (w 0x20ec45b87db1156 0x1bc4ca88af10a6 0x128413a8d8c83ff 0x1e2c64b8c7f094a)) (q (w 0x214c3ed88ab10d6 0x25bc34c816100de 0x94603787470c8e 0x17bc17f82010b31) (w 0x25546fa8323066a 0x96c5618ae10d22 0xfec40282511042 0x302c28383dd07ea))) (q (q (w 0x22dc41d899503fe 0x138437b8a930afa 0x142c0b2850b027e 0x946314889883ff) (w 0xb92191c1db0609 0x4a43fc416f82de 0x1f3c5c884108a0f 0x2a6a285c06f0796)) (q (w 0x11a4588455b8566 0x105452b457d88ca 0x146405885270a4a 0x240c37586e30a2a) (w 0x11d442387cf0c8e 0x20dc421883d09c2 0x16aa28ac06f129a 0x171442186f71286)))) (q (q (q (w 0x166c270894d0a2a 0x4fc41b883b03fe 0x18b4527883a8a2b 0x19de09f84e1108e) (w 0x145433b802503fd 0x1bc6b1876a8cef 0x1b9603787488d23 0x1f3c379873112f5)) (q (w 0x16d424784270732 0xa5c11d80cf0b5a 0x6a4372863f124a 0x177c37b84e10d22) (w 0x1d2c361850a8bbf 0x177c42d875d011e 0x286a285c06f09c2 0x1d9c0d4822b0d3e))) (q (q (w 0x142c4298e0f115e 0x1a1c0678ae68a17 0x109c3128a6d0b6a 0x177e03784e10f9e) (w 0x156a348c06f15c5 0x2b8c3a4822104ce 0x225c40e88911a3e 0x1a7e0378999109e)) (q (w 0x1c7e037871f0f9d 0x244055849f0d4d 0xa5c2ac85250126 0x156c378821d124a) (w 0x1a7435088ff0cfa 0xacc0d483570d32 0x2cb4379452580de 0x2bf40ad8097012a))))) (q (q (q (q (w 0x1db40eb81911582 0x88411585990c92 0xfd41ee84e10a4a 0x22f43f3801907f6) (w 0x233442d88d700de 0x1a764cc84e10e3e 0x25c04a8b2d13e1 0x64456089d915fa)) (q (w 0x1664324876703ae 0x22bc29282210456 0x22ac3ed88b510a6 0x36441ee86770d3a) (w 0xfec3de80190d3e 0x1bdc5d1850907ea 0x1bc4cc84e103fe 0x208438f882883af))) (q (q (w 0x266400c869f03ae 0xfec1fa84e10f7a 0x7fc37b8ba30a12 0x36b41a941d780de) (w 0x89c11186990d0e 0x347c57186470c4a 0x22343e988971b6e 0x14cc3b5452580de)) (q (w 0x1bd435186871436 0x58c11d8dfb0a16 0x138409481610602 0x640ff89990672) (w 0x25dc5c3806f0566 0x1662285c1ff0672 0x16d465686111af2 0x104c24987710b56)))) (q (q (q (w 0x25f43a18913084e 0x22d446b83cb0f9e 0x138400c85250a16 0x26640a08601027e) (w 0x2d0c0eb833912ee 0x1bc33b81ff0dee 0x1d0c3ff8a6c8033 0x207441487cf084e)) (q (w 0x141427080191042 0x19dc19c89771332 0x6603781ff03ae 0x216c2ef816113ed) (w 0x141442788570dee 0x6440b88531332 0x353200cc1ff03ae 0xfec4fc8233045e))) (q (q (w 0x15f45a1850907ea 0x7fc19789770dee 0x1ef433b801903af 0x142e0378ac687f7) (w 0x6600c816507f5 0x1bfc0c5809702e5 0xffc19b815f17fe 0x16ac623864f188a)) (q (w 0x1bdc2be898f1816 0x19dc33d87bd0b8a 0x171468c81ff0032 0xfee0ff80190cee) (w 0x15f44c78dc71889 0x642e286770dee 0x38621ffc7bd03fe 0xb641ff452599f2)))))) (q (q (q (q (q (w 0x12cc6178665157e 0x7fc00c85c507f6 0xb660ff8019004a 0x1bdc327810718c9) (w 0x25dc4d285f50d36 0x2e1c28285c50672 0x36e2083c33912ee 0x2af408382d7040e)) (q (w 0x6944bb8b870d36 0xb6428285030672 0x7fc33b80190b8a 0x211c317871e8033) (w 0x1ef42708831106e 0x41e09f88431076 0x69603780f70081 0x18bc0d284b107f1))) (q (q (w 0x41c5c388471062 0x7fc09f84e1107e 0x1d0426341078032 0x29fa0d2c06f0796) (w 0x29040f78bb7181e 0x1cc45f5891b00ce 0x81e37b825d15c2 0x19e5f580671235)) (q (w 0x41e00c8207020d 0x1bc423862d143d 0x81e09f8019020e 0x41c10387bd03ad) (w 0x6412d830102a2 0x7fc0838207065e 0x54637b8a04820f 0x41c0a880250a29)))) (q (q (q (w 0x37aa00cc1ff0032 0x1bc583890d019e 0xdac4268a250c5e 0x3c0098ac30f86) (w 0x16dc2da823b0012 0x220c1b8836f0b56 0x10044f48508820f 0x41c1bb837906ea)) (q (w 0x20d40c385ab0b8a 0x4fc00c837106de 0x41e52e88968033 0x11f20a8c06f0dcd) (w 0x1bc294418780de 0x7fe03784ca83af 0x131a103c06f0991 0x1bc293425d80de))) (q (q (w 0xdae037852285b3 0x120a1fcc06f0901 0x1bc23f43fb80de 0x11f603784cc87ff) (w 0x103a206c06f0819 0x1bc208440f80de 0x11fe037899c8823 0x2b12240c06f0a19)) (q (w 0x1bc583448380de 0x131e037890c8963 0x1d2a264c06f0e8d 0x1bc56f44cb80de) (w 0x14360378b04899b 0x2320ddc06f0375 0x1bc148408d80de 0x6b603781ac8523))))) (q (q (q (q (w 0x14ca28ac06f120d 0x1bc50c452380de 0x14a603788068a4f 0x2f5a299c06f1221) (w 0x1bc64b45df80de 0x191e03789448c4b 0x2bca33bc06f0e7d 0x1bc345467b80de)) (q (w 0x190e03786428d17 0x34d234dc06f0e41 0x1bc50b469d80de 0x1a860378d488d3f) (w 0x271a373c06f1ab1 0x1bc4b046f580de 0x1c860378c928e3f 0x2bc21f4c06f07d1))) (q (q (w 0x1bc6fd473f80de 0x9ce03782728e83 0x423a1c06f1a89 0x1bc48b401180de) (w 0x1d260378b9a8e8f 0xcf23a5c06f15c9 0x1bc482433d80de 0x1f6e0378af68e9b)) (q (w 0x1023fcc06f143d 0x1bc6b1404180de 0x21ce0378cd4900f 0x1bb247ac06f19d1) (w 0x1bc35546ed80de 0x23fe0378ada8d57 0x1d7a037c06f02e9 0x9446e41758dc6)))) (q (q (q (w 0x158c5f749038c52 0x158c16e877b120b 0x19a216ec0250326 0x16041c3866986e2) (w 0x1dee4ac8b270b8a 0x385a483c6d907f1 0x24ec3bd425584aa 0xc6c525490d8b8a)) (q (w 0x218442d87a31062 0x190e08e86429223 0x245e1e58a031145 0x1ac2016c02d0549) (w 0xb8a152c4a1094a 0x794323491b8506 0x25040eb46478796 0xb1c65485f89277))) (q (q (w 0x15841e949419962 0x25b21e9c5fd0bf2 0x139416c494383e6 0x4bc6844945882a) (w 0x131600284c492c3 0x367a49dc93b1379 0x9aa4bdc6a30cea 0x794286497d8446)) (q (w 0x261631786aa92ff 0x1cbc35883a71741 0x88c11382bd0c7a 0xe6c355873307ca) (w 0x180437785150fda 0x1fac43e88c10c62 0x187418484550926 0x15ca355c46b08d2)))))))) (q (q (q (q (q (q (w 0x6ec2a984c1042a 0x1ab41cf83a7030e 0x233c53b8b530d96 0x1b641f283530576) (w 0xe6c34c890f0e1a 0x132c3af85150fda 0x12d445287930dde 0x18c435588db134a)) (q (w 0x186430e85770612 0x230443f88c311aa 0xe0424987eb10fa 0x12d6234846b08aa) (w 0x1306316890311b5 0x318a355c7551529 0x2f244294755976e 0x2656020885e9207))) (q (q (w 0x2e0a2dcc5b910c1 0xa9a4b1ca0b12c6 0x1d5607981310eaa 0x15e24cec4310a15) (w 0x2f524e3c4230842 0x10c423e479d8f3a 0x1f6297807c93b3 0x205a4f4c63114c9)) (q (w 0x216442d885d029a 0x27e631888551096 0x66c0ca819913d1 0x285e318884c9407) (w 0x2fec30d833713d1 0x287e2b18a19956e 0x1e8a519c63110b1 0x216a321c6310c86)))) (q (q (q (w 0x2acc5ea4a418c62 0x293e2b08be8948f 0x205a1cbc631072d 0xcdc1814a578c62) (w 0x29e6318885c94bb 0x27e416882c713d1 0x22c452585d2951f 0x2a6e37185188ba7)) (q (w 0x213c090811d0e1e 0x4fc28286310f46 0x280c4cc8ab7134a 0x794270894f142e) (w 0x18c442741219482 0x2ab63188854827f 0x5dc1b3843516c5 0x61c0de8091003e))) (q (q (w 0x256c37d891d0432 0xe5c388870b0cea 0x2ab44cc85dd03ca 0x290453c852f05d2) (w 0x6f609f8a33071a 0x2da453c85c51c35 0x26642498ab7129e 0xe4a1cbcd95027e)) (q (w 0x2abe0f7839380d6 0x2b062e286111769 0x30c4f482d11255 0x2adc4c785ab04f2) (w 0xb444f4492b9332 0xaac4958a8e958b 0x1bdc4cc85dd0bee 0x24c2547c94d141e))))) (q (q (q (q (w 0x2b145ea43938726 0x2ed430b83931566 0x2adc4cc8ac10b06 0x1a1c2918a568727) (w 0x8ec21381870db6 0xe4c4c785ab15c2 0x2b042fb8a8f0556 0x26642498ab70b06)) (q (w 0x28cc6ca838d0dee 0x73450c4393827e 0x2abc5cf41cd9332 0x8045cf45238322) (w 0x2ed430a852313d2 0x2adc5fd81cd0b8a 0x2a3a291c3931332 0x171463b89318412))) (q (q (w 0x884291894d037a 0x36541cb83930b32 0xdf41ce83bd095e 0x26642498ab706f6) (w 0x283c5208a330dee 0x2e3c2c58a8e837b 0x280c55b89670c32 0x48458a4393942e)) (q (w 0x2adc1c98397134a 0x1bdc50b8a031332 0x25345078a411466 0x8ec5a78a568243) (w 0x16040a480c70b32 0x17b42f8838714f2 0x4842db85cf0b8a 0x280c4cc8ab7129a)))) (q (q (q (w 0x283c5208a33142e 0xe2c35340c7837a 0x8742aa81e70126 0x10b433a86fb0432) (w 0x15bc52687110e16 0x2742090c52f0796 0x214c4b38a450272 0x285c501884b0242)) (q (w 0x29045198aad027e 0x88455b83dd141e 0x6a40bd82490c62 0x15ba090ca0f1466) (w 0x1c3410e85550812 0x1ca43928675121e 0x295c0d481210b46 0x14bc507813f169e))) (q (q (w 0x4861108a411466 0x253c4b38a070c3d 0x1c342b783c50796 0x48411d85a30e4a) (w 0x29e42c0852f0b32 0x17142f685f1070e 0x266455b85b70b9e 0x28cc09f8a171406)) (q (w 0x48606381bd1482 0x7362c9858f0399 0xe2e4cc8a1f0b31 0xe1c1cb84690b75) (w 0x7341c58581134a 0x2adc0de80c70242 0x1bdc50b8a031332 0x190a063ca411466)))))) (q (q (q (q (q (w 0x25344a781e50796 0xc24270850509fa 0x186c30c838b070e 0x26642cc85ed077a) (w 0x290409f8a171406 0x31c2bb8aa9141e 0x24c430d4121956e 0x6f62c98ab7039a)) (q (w 0x7360d482470449 0x7940e68cdf14ad 0x14bc1108a0f129a 0x361a112ca3314f2) (w 0x19d410d838b8c62 0x8ec6bc85a30e52 0x289a1c9c2211406 0x253c2138d95095e))) (q (q (w 0x33b42d08d5d078a 0x28f44ee86fb0aea 0x6a410c866d0cde 0x280c1c98b4f14ae) (w 0x884507813f142e 0x14bc2f885d10b6e 0x4840de85c514f2 0x266455b80c70aee)) (q (w 0x36521c9ca411466 0xf9c04989a50e42 0x8fc5c489d707ba 0x16842d183670166) (w 0x4fc50b8a030c02 0x29e42978221155a 0x283c0ef81791466 0x2cd44f481b714ae)))) (q (q (q (w 0x17c4112839303b6 0x174452085b70b8a 0x31c2bb8121037a 0x872059cab71332) (w 0x2cc39486750716 0x2cd40d489e9046a 0x8845078a3314ae 0x17442e285f1044a)) (q (w 0x6f42db8ab71332 0x290409080c70aee 0x3652059c39303b6 0x67c1c682a701ea) (w 0x1b0c1c5821d0822 0x168c39487250cea 0x2cc5a7823b1af2 0x29e429783930ada))) (q (q (w 0x16dc2e885c50be2 0x15dc0908221037a 0x28cc5208a0f018e 0x4fc5018999156e) (w 0x29e44b1894e8167 0x2adc59389c71466 0x4fc50b8a031332 0x12ac6ca858d0826)) (q (w 0x285c47489990dba 0x31e05984931406 0x19145b589b71299 0x16dc29785a10e52) (w 0x290421381150612 0x13545f3840b0c32 0xfdc60b8a171406 0xec3bd8a79084a))))) (q (q (q (w 0x2902090c999156e 0x253418482f503ca 0x10345d78574837b 0x290429783cb03ca) (w 0x5ca112c13f129a 0x12cc30f82250672 0x4844a789631b2a 0x1dec1fb8a791466)) (q (w 0x2adc063803b084a 0x104c09f89990926 0xee45018a1711d2 0x1634059403b8166) (w 0x280c05986dd1552 0xec1c58ab7142e 0x35c40b403b941e 0x35c41640b38f02))) (q (q (w 0x117c35740c78f2a 0x1cec2978b50844b 0x1004434438b8862 0x15541558a888727) (w 0x2c440d4852f196a 0xe24507885b10b2 0xec24580cf090e 0x3d440b8999072f)) (w 0xe4c31888510916 0xe4e21884270076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,106115154051119),(10,657604719695413264),(12,133605495619799),(13,3033037474736217297269997036726999103628779534),(18,16980582593),(22,1089990971020664967),(25,68915671629080378624761991),(28,5050852365374812762992500056113287),(29,14564196481),(31,13318999609771288756258),(32,1116993321895460985),(33,7416487435122425118868),(34,1135012669683376192),(37,128103306305670),(38,75264598406562216347639958),(40,9003105606939157643476),(41,3367548648892260790728930442054176270729756678),(45,584376614251204040031361687691),(46,774704908217745549),(51,1094478076094898315),(52,109412029908202684592807978),(55,1116993323237687424),(56,16616688715103144019930474951534026758),(57,13651113095330943262770),(61,76472122120488911333630093),(62,2332742055024220923773504356761679),(64,93696215596106098189680687),(65,4787153802824199158615353953747082),(70,12322888955985366491143),(77,73148092724462484783751307),(80,7302553858654304753029742290657352),(81,986406528176316550),(89,7084369463005371957271),(90,117660629655616),(92,896326621125189899971633610794),(98,8006841801074392891543),(99,9150404799263056519191),(110,117660227911766),(111,102814606057614),(115,100616656593031),(116,118761685926071),(123,972895730502393991),(131,1135043461780512846),(136,837769589873303595),(143,599229175598801197092744413318),(144,4462672393714328127092961248600111),(150,120410079993939),(159,12885958734),(164,287236849716500806075570118703),(166,19940752678828459972228400124432670767),(167,1099011914909573335),(168,4722911482202406191160),(170,11806479192865622056977),(183,74960522092585459421347997),(184,7896075737998752981078),(186,2842752),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,1540279456911474758),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,1026919682631073959),(210,32342160285473544417697806),(213,156547004622481810268906287430199360503818),(214,544986136809275417),(216,12416630951),(217,11275657350),(218,12215181446),(221,846853145309220565352855535686),(222,94907761240755287494090778),(228,109962371203209),(229,76473561092630749182853276),(230,2353044271366085089298874074783786),(231,1139547611231699154),(235,193522637144144),(246,12483657899),(247,11544125578),(248,12483649674),(251,1139531114798727325),(253,25942769225122153660684405521167855167062856146970),(255,1558296054712582170),(259,1558296054712647706),(262,11879669898),(263,8929061901822569136263),(274,1116998272919207993),(278,11806492734451232350225),(284,139102919409821),(286,1139544311153205436),(294,111829881547431942942285874),(295,133605830647955),(296,16912490574),(298,73449032767664997121982584),(302,1558296054712647754),(304,837769598330101906),(305,1089973376620331187),(306,1089971177462849682),(307,129756332163177),(309,52174511276858908223245567086349860904),(313,35738087718941),(314,14020966716625669070901),(322,981847947531182163),(323,1094498966950027442),(328,1504253408134668358),(330,11437499272096421175318),(335,599229174639565999459250823302),(338,15052993573043099418649),(347,11437526291494759424041),(352,9334894775043001311370),(362,9334921798841869369497),(364,193522637176912),(366,136905439584425),(367,8929206034601757261958),(374,117660630597718),(375,1121502422638190765),(379,1089954680828477532),(394,11585118260682304167978),(400,139104597016749),(401,846779546229489707),(403,2515266397298923014271456770277404),(414,106394770402113081545195648),(417,103916131229862),(420,119856431841361),(437,193520221225040),(441,14794739153262386675778),(453,287236849679589296934451019855),(455,103375480398456633684475911),(457,864762054673391699),(458,247614002861602096447494873094),(459,5050852369001922380311757844906039),(461,70373106745392),(464,1441220608355999797),(469,1139516821147680944),(471,1630361895557636173),(474,15637995654),(477,136903225057464),(480,103366643826860),(483,2028466290842674116885172300431366),(486,120960977617100),(488,12175256455500821782538),(489,75264044959201809361551544),(490,120960977617035),(491,14631403723),(492,13691871370),(493,1117012018358452376),(500,562998336295469085),(504,1094502817254269082),(505,8929291605748087439565),(508,1540279456911376406),(509,1540278906820018198),(510,12322888959833657434129),(511,1540279456911474710),(512,14497276099),(517,76473265980763713637466300),(518,1504246261309063182),(519,1504246261309030414),(520,1504245711217672206),(527,91283049803713766209626159),(532,76473745663674071132037320),(537,136904835391622),(540,916177787583101432530488442964),(541,282280555275775397087943393298),(542,15906463915),(549,990912328974655622),(550,1089990970954121427),(551,74960559017599351705911430),(552,1089988771796639890),(553,1089990970819895442),(557,921139219441970303187357696050),(568,1089990963436904531),(569,74054823978158554413744268),(571,59822521210096064536819649945113616456),(574,1558295504352788506),(575,68723839205405),(576,414379548592275504),(577,563016481593032760),(596,2434136767347830231678982132613144),(598,8412692696941886718105),(600,576491542320398358),(602,76473487292155195501846575),(604,136354006221005),(608,133053860028530),(609,138549002207256),(610,118209782136979),(611,576527280542253112),(612,3408000),(613,3473536),(614,35063091961364546388115530),(615,990912328974688403),(619,100615448510550),(635,2515266406971510306941989988876316),(637,8412710713539151020189),(643,968376734759108743),(645,576511335945879578),(646,576493191252230170),(648,68727262109756),(649,106394770402078996147732567),(650,8590655568),(651,284758551601751309691830812694),(652,12765628834750780792858),(653,316947410622438421332469669935),(656,1711436585662898236),(658,76473745663674068514472104),(659,562985691509047338),(660,4722780864068108902429),(661,8929061901821495361679),(664,117658280968216),(665,4722884455657577693222),(675,109412029908191688335450154),(676,8966085996559346000006),(685,8539496120686536751460355525763110),(686,139104060121269),(687,1621361843598065704),(690,626472924476808980763803721880),(691,136355079848104),(692,1540278906819895321),(700,626472924218563573681246240962),(702,995413729444692162),(703,1639378441399271468),(706,127557107556497),(707,9335119967121279770802),(708,138554371711148),(715,1139544861781491921),(718,93696068076206599713513494),(719,93696215650149293718151206),(732,9298023770806375309376),(735,297140974714950986839901093940),(736,13724936101522781667380),(737,13724936103172250435636),(745,6369216404555770883881873751531547),(746,1139547061408465069),(747,684613669787197518),(748,9298262511619103187123),(749,1135043461982617780),(751,576524531696156754),(754,7896026203352466571403),(757,950361788171845811),(765,9335174025709970989229),(772,4237315833064303522959802078134545244209348674),(775,963869288183242838),(784,76473708738656327737770163),(785,1139513522008572042),(786,35737819283481),(793,14351864145614343323654),(794,118211594076303),(795,2312442300355490579888528234397714),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(799,3449143),(800,32340979549720044529565710),(802,3547451),(803,264946674421302480245042307086),(804,9150648024434629542056),(806,3514641),(807,616567893005251421378190950552),(808,2892057),(809,3514649),(810,3318043),(811,3416349),(812,3514653),(813,8043483057952845250653),(814,14499591230488700059682),(815,14794739135668052885538),(816,14499591248083033849922),(817,108816532174561988472799270),(818,1139547611231617208),(819,122407428963142850071593026),(820,16376553667),(821,38688024574640084908064806),(824,4722830383870988599310),(826,3547439),(827,576529479565672540),(828,963869287847886934),(829,563016481593065532),(830,3383607),(832,16624574910307145563291670),(835,3547447),(836,109411771653779054783848495),(837,576493741612089370),(840,66524816007216),(841,14020088512500852293692),(842,156546505472354227302322950545310788698118),(843,133603750527158),(845,8120893520),(846,63145347830456800377835441619514777626),(847,4722848401019082522671),(848,70374851739677),(849,3547457),(850,954879131560116373),(851,2028448957264014187361744988487686),(852,14647165200672710262850),(853,100617260548239),(854,14942313105852063088706),(856,15052993570294320398402),(857,80273610948710),(858,1878064824006098994),(859,1089951383434608754),(860,3187019),(861,12766281925968196763674),(862,3383631),(864,2744631),(865,3481935),(866,3514703),(868,9298140883638609731611),(869,3187027),(871,118761685377159),(872,38689869442725882091987023),(873,3383639),(874,864791744239296656),(876,3514711),(878,1026937277300359313),(879,3383643),(880,3416411),(881,3514715),(882,3440768),(883,4722884455657577725994),(884,1116972981198831736),(886,4722929496600848564284),(887,3383424),(888,3514721),(889,80273610948714),(890,576487143736950822),(891,227),(892,12323560027517237149743),(893,3449191),(894,864777448238817344),(895,1026919683100868776),(899,117657475661852),(900,2973999),(902,3481963),(909,136355885244595),(910,1139547061408719053),(911,4722830383871055749134),(912,255041945181199821217651351566),(913,1089950282311655439),(915,98967590600806),(920,136355885326525),(922,9298280542513306992820),(923,11806479192865622130736),(924,8389353560),(927,576493741612023834),(928,12987624804171660656732),(929,4722884429816101527578),(930,134706416558269),(931,103371200875429273300230166),(932,1504245711217238030),(933,1585337445967921181),(934,576527279736946744),(935,1139538263033782445),(938,7932942225992777425031),(939,9664340014),(943,3506304),(944,2891904),(956,684627416971264024),(973,11806492703664504242205),(974,7342831496327332241447190201720930),(984,309517351981630540618521722909),(990,121510666248348),(991,1139516821147631786),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(999,4722848418613416312911),(1000,626472924550667999259517182118),(1002,80273610948686),(1004,14315123807345938333762),(1005,70377133506589),(1006,981864992377716826),(1008,2454431560583041301546289728946210),(1010,136351925149739),(1012,106115422937269),(1014,8590688344),(1016,14161469587),(1018,1135006073687965820),(1019,7969961822627082592394),(1020,12953510016),(1021,1139544311555612853),(1023,1116992773280178230),(1027,576496490189807633),(1052,1117010367815032890),(1081,8929088893177320439846),(1125,1135043461781430389),(1136,1094495120471548102),(1137,1504246261309063238),(1138,196819561537603),(1139,196819561537571),(1141,102265117949968),(1142,1134992872366907451),(1143,2941231),(1144,136349643227225),(1145,100615380738099),(1146,12766128789284396204058),(1147,3449209),(1148,4464634531777360658488),(1149,1117012018828288152),(1150,3481903),(1151,4722780864069048614986),(1152,1121529913046376658),(1153,846816880412436791966988501014),(1154,136903694753961),(1155,1932092624492609558),(1156,869297544769192109),(1157,981834202629136455),(1158,9335174031209676865748),(1159,3481959),(1160,777502514082242013876017578031),(1161,4722780857471039037457),(1162,1094495670428688586),(1163,100953201554156635634098190),(1164,11142297321521979711530),(1165,9039769388963176186008),(1166,11142315338119512449038),(1167,117658012532764),(1168,8965991420966902775942),(1169,118209782169742),(1170,11437526296992653131814),(1171,14161502355),(1172,9298276039463032791218),(1173,604188189753600277585306419329),(1174,118211527385238),(1175,1103501219409182857),(1177,38688024574646132289126426),(1178,576496490391142429),(1179,1121523864993988761),(1180,851266649557827642),(1181,38688873214948814547705873),(1182,1139513522008596634),(1183,963850593868234838),(1184,75264561468022127991382182),(1185,1089970077145382957),(1186,1585337443686146125),(1187,3121473),(1188,1139544312226742453),(1189,3416379),(1190,105565599572026),(1191,119859653386330),(1192,1134987379708313724),(1193,63144820787416098778774548763889860667),(1194,136903694672041),(1195,38688024552122086167093270),(1196,16980418780),(1197,3449175),(1198,2629760),(1199,1134992873239355453),(1200,68916852234211894783967389),(1202,9150548936445525671993),(1203,9335079443522806939842),(1204,1117010367546597430),(1205,4722762847470978908182),(1206,1089970077414260850),(1207,3416445),(1208,1116971880478531599),(1209,1121496924475826326),(1210,133606032556210),(1211,16980418748),(1212,16309330098),(1213,1072111387911986405949902807054),(1214,3501372181545292233666771310758920959759302696),(1215,4722848400468722704410),(1216,1094495120471548054),(1217,120409073827982),(1218,9335043359741414219832),(1219,14832107600),(1220,102814740168794),(1221,14430003350),(1222,2580791),(1223,1139547611231699122),(1224,103366642786331),(1225,2892111),(1226,9150449852302700314688),(1227,1139547611231748312),(1228,16644571265),(1229,136351656714294),(1230,4722884447410435317786),(1231,837755299443515453),(1232,8929061886975671803965),(1233,8929206021953145167936),(1234,9187505488733838868674),(1235,1134992875118403645),(1236,1139516821147566234),(1237,1103514963975757970),(1238,16644055142),(1239,1121515067424596151),(1240,106115490046121),(1241,16711983288),(1242,819734300173066256),(1244,873799495061913738),(1245,1116994424628682904),(1246,11806492703664302841873),(1247,1089992620221554834),(1248,3449203),(1249,8590688336),(1250,4612208486566060294173),(1252,138554371571884),(1253,102816753819802),(1254,11142189240628413808657),(1255,16926990841658739207225358),(1256,102816283836554),(1257,2028404386284037923462673126735878),(1258,427413596380040555867525794764878065762329),(1259,2170465435547780508135207559380998),(1260,12765664862997775466522),(1261,16644055118),(1262,3416435),(1263,11142315338119445266446),(1264,35063091988392191936053318),(1265,981870487519322139),(1266,963856641651556376),(1267,1116998267818156087),(1268,864790096045736065),(1269,44131105699797614385815567),(1270,8389361752),(1271,7158178974346951868550),(1272,76471716269583697118838918),(1273,1135028616293875868),(1274,59485386955573298366970991795922845730),(1275,1116998270905163831),(1276,599221014168661428408427151407),(1277,1134992877668769873),(1278,9298028310144627318940),(1279,136351925076011),(1280,981847947598389338),(1281,15369502849),(1282,9335174031210079281335),(1284,120960977617083),(1285,12322888959833724805134),(1286,11437445227251558113302),(1287,46),(1288,1135026965750415424),(1289,10335928343),(1290,13208332681418425950255),(1291,13087801473),(1293,11806461178466844139537),(1294,13023977843318680387640),(1296,136901546647641),(1297,1116991675178483841),(1298,1116999922856960055),(1299,76472970792326687528386754),(1300,1116992771199459367),(1301,1117027414004408500),(1302,139102986346675),(1303,193522637176920),(1304,139100838338653),(1305,12885958758),(1306,11621966739224950030378),(1307,139104060407989),(1308,11585073225236054728730),(1309,73450582442805770187129014),(1310,3416427),(1311,8966144560948835467414),(1312,12885958762),(1313,136348099371051),(1315,8929070911222122463402),(1316,136354072633434),(1317,11585037196439035723823),(1318,35063092006408789468790858),(1319,9335174027911209091273),(1320,120409074057386),(1321,133055739748507),(1322,138553096110173),(1323,105565331136566),(1324,9335169527061367193780),(1325,986391685037965469),(1326,1139513521673158810),(1327,1139544860908855483),(1328,136905573990505),(1329,981863889644429391),(1330,864790096045736000),(1331,1094495120404332698),(1332,7084252354570109820987),(1333,118211594215559),(1334,8412710711340798935190),(1335,118211594363033),(1336,118211594494102),(1337,120410617782426),(1338,864793943195304000),(1339,117269494144196338226946082),(1340,133053792919666),(1341,105563384447004),(1342,963875878675734592),(1343,1116998273120706712),(1344,7084387452663326171179),(1345,1121529912375042229),(1346,105560834596928),(1347,2744635),(1349,136904768684149),(1350,136903694680169),(1352,1914089222441615402),(1353,133605831188693),(1354,100617260548230),(1355,1558314196654440474),(1356,9298280542513307254996),(1357,15827788350986566361114),(1358,1094477526070509718),(1359,136905573728361),(1360,1094477526070542490),(1361,869297544030929050),(1362,129757943038001),(1363,139104059367485),(1365,990912329109119178),(1366,12885958757),(1367,8929210537654112059563),(1368,9039899997201130422428),(1370,1099011912359174291),(1371,16913006721),(1372,133605831123122),(1373,1094498968963555482),(1374,1121530462063894697),(1375,136905573990569),(1377,1094498968359362743),(1380,103366643826845),(1381,68725584314442),(1382,1441220604597829661),(1383,4722762843622621134918),(1384,120409141239986),(1385,626472924476854024459007885506),(1387,134702725243050),(1388,68723839295536),(1390,123617277192009961460531234),(1392,1099011914909311159),(1397,193522167308361),(1404,1639378441399312428),(1405,1139544312226996437),(1406,11544125583),(1407,1121529913046393045),(1408,1094502817254269129),(1409,4706014259679983407852216439144582),(1412,118761685926023),(1413,1121530462130856089),(1414,1139547611231748280),(1415,11806492703664504217625),(1416,972895731106513090),(1417,109413756493959),(1418,139104597278925),(1419,1089975025887764626),(1420,101167352135848),(1421,851282596369686674),(1422,824256049930616982),(1423,869295345343209638),(1424,1121529913046130869),(1426,8929066404872709161106),(1427,1139547611231781084),(1428,1062977069368320145),(1432,9298276039463033012434),(1433,1121530461929537689),(1434,76473487157030168680571050),(1435,1441220604597854256),(1436,626472924476817990714052501698),(1439,1094495120404390089),(1440,693636815651946630),(1441,1139544311555645621),(1443,9335043405927614472370),(1444,981886983818403975),(1446,1139540462862344379),(1447,101167352135857),(1449,122105197422654854925770786),(1451,1117012562409136157),(1452,995415378779332754),(1453,963850043239669846),(1454,9335147000265996673211),(1455,76472970792326687394119834),(1456,11437247068317056942099),(1457,13318846477486608433158),(1458,1121502422369714342),(1459,259998239548003133278107533346),(1461,120960977551547),(1462,120960977428555),(1463,8929215044004330766538),(1465,120960977551387),(1466,136352394838044),(1468,136905572950073),(1470,1139547061408727245),(1471,118211594018951),(1472,972895730301067417),(1474,118761685926041),(1475,9335079443521531822237),(1476,37480722140563735033741346),(1478,9335169527061367455961),(1479,139104597278893),(1481,8929206035155875692742),(1482,1139544311555596466),(1483,13355924648406880313355),(1486,8412683683694915371161),(1487,120409141239978),(1489,1139544311555875029),(1490,1089990971155439762),(1491,129757941997617),(1492,12322888959833657188366),(1494,1089988771796639931),(1497,8929210537651897254026),(1498,8929215044004330766540),(1501,1441255797023572033),(1503,1121502422705299632),(1504,8929061901822569136274),(1506,9187505488733100589209),(1507,1135044011537137865),(1508,12618090910408166268950),(1509,120410617757883),(1510,11806492736650255753272),(1511,29922832695026112912244742),(1512,1139547610493149365),(1513,1139547609687875765),(1514,8929070911221921120426),(1517,842273746773524627),(1518,1612416766616059942),(1519,1103488024195801264),(1521,1121523865061089449),(1522,1121523865061040297),(1523,8412701700842472407194),(1524,9335174027911947329752),(1525,1094478076094898330),(1526,1139547609419415733),(1528,102816485294234),(1529,74960116241692341310070841),(1530,297137347420983308888509530152),(1531,626472924513747514806054297794),(1532,64986847187275520993853591),(1534,9298276039463033053394),(1536,981904030141407378),(1537,1139544860908757149),(1538,1094478076094881962),(1539,134703060787329),(1540,995413179554291858),(1541,1121529913046163637),(1542,94905289007702009469853725),(1544,1121523865061097589),(1545,1103514961828012178),(1546,1950085030084952078),(1547,114912589840528),(1548,9298023808193931870364),(1549,6899906535768877908119),(1551,1116978479696125980),(1552,8966135548799832473746),(1553,9187311815255613735056),(1554,114852675792886373519163437),(1555,1117012564556595289),(1556,118211594076294),(1557,1094498968963571890),(1558,1094498968963571893),(1559,16711983320),(1560,73450582456316567458594962),(1562,981886983817895994),(1563,981902926401323098),(1564,11142653108091565236238),(1566,73147133372170714242826386),(1567,118207634554904),(1568,203417369329699),(1569,8929061901821495361670),(1570,9335151499467107565724),(1573,1121498023584800846),(1576,14942425704639981224002),(1577,15369437304),(1579,70373106745400),(1580,11437499272096421175334),(1581,1139540460714762419),(1582,133050571571281),(1583,106115422945453),(1584,1094492917018550406),(1586,128107534688406),(1588,120410617364618),(1589,968374534997622918),(1590,76473561128674390548431036),(1591,968374534997680271),(1592,118210855911559),(1593,73146948904731627220058258),(1594,73146911988722732079726738),(1595,1139547611231781052),(1596,819718361281486902),(1597,15053106169082238533698),(1598,1139513522210095274),(1600,6174736449),(1602,968376736503980166),(1604,139104597016669),(1606,73148055839996933675049160),(1607,175926223011896),(1608,13355929156955920621615),(1610,16913465473),(1613,125906430140503),(1614,136353804386393),(1615,1134975281925840971),(1616,981890282352779328),(1617,134704335896755),(1619,117657945448526),(1622,1049457474863251650),(1623,1089954680358510679),(1624,8929061902373466046630),(1627,977386684672082064),(1628,9298276039463032750258),(1629,10334953487),(1630,120406858768467),(1632,13208386729564038815782),(1633,1139516820879220912),(1634,138548129792081),(1635,85771571306524),(1636,76472970648196653763477643),(1637,13208337187767973437478),(1638,869296445190406190),(1639,74055635513298410416554126),(1640,8929061902373466046632),(1641,138546787311687),(1643,101167351849095),(1644,873798944500670602),(1646,1121497474433179825),(1648,1121523862846480534),(1650,1116991675178483832),(1651,127558181560496),(1654,13355924648408021327914),(1655,9150688575523980214422),(1656,1135009369000632363),(1657,139102986281117),(1658,13651113095330339184727),(1660,124806650757288),(1661,103366643826731),(1662,8412557571359201657000),(1663,9150553451042148909206),(1664,1135041812513841332),(1666,1094495120471548039),(1667,990912328102273181),(1669,76473708765672976156090523),(1670,8154424767462272884882),(1671,1121529361075724457),(1673,1139513522210095258),(1674,1094495120404078731),(1675,1558295504352665629),(1676,134156727574675),(1677,1026919682631098536),(1678,98967590600782),(1679,100060793004071),(1680,66497856833793073716871316),(1681,6863017558368784269427),(1682,79171682967631),(1683,282280555275775397087943393307),(1684,1914089222441812010),(1685,76169411027718040785748122),(1686,108202698242201285848326219),(1687,8966135553199758000274),(1691,1121529912375124149),(1692,16616688747293212372292601787174699014),(1693,139104462839981),(1694,3539072),(1695,70373106712624),(1696,11878801464),(1697,1139547611231649980),(1699,960671695881713977011655163933),(1701,84672462856331),(1702,76472970675220451356410024),(1703,11142099159290017587238),(1704,4362567736),(1705,110025605586145804856688682),(1706,11806492703664235683857),(1707,4036603678768488501333539082732380446903304226),(1710,108202661326189092844003375),(1711,1116971878398484496),(1712,9298262516566905512115),(1714,119852807888913),(1716,963872585039945786),(1717,9187577548526832779416),(1719,1139547609419391129),(1720,76473745663672971553325268),(1721,139102986543292),(1722,76472970760795992041685149),(1723,1121496924475826199),(1724,1026919683100909713),(1725,15369650290),(1727,139102986395821),(1728,9150404794861318774800),(1729,792356585258722914493996171311),(1731,864770297587687439),(1733,1121502422638190760),(1735,15052993575241854238749),(1737,1012665177679282903948303024157),(1738,117660630130774),(1739,13023865234634620395537),(1742,1693423836756484184),(1745,139101174431917),(1746,842258351731556380),(1747,1103507265045233832),(1748,8707655931444491026493),(1752,108202698242195238399959087),(1753,13208332681419566997542),(1754,64684505060910222651138134),(1755,1116992768381034553),(1758,97318389530640),(1761,9003105606937009922230),(1762,122407096840672632358789126),(1764,1121529913448792245),(1765,1139531116342124698),(1766,94904624852840719457837085),(1767,1026919682966642856),(1768,108203104088588605979025455),(1771,106111194562666),(1774,963856092365529116),(1776,842273747041992851),(1777,1116994970222714923),(1778,648550785088839696),(1779,777502516148421481818412220463),(1782,101167352037529),(1784,136349978918928),(1785,76473745533047689356681368),(1786,981883686357368922),(1787,136349643120718),(1788,1116994972370542650),(1790,1139547609419407541),(1792,105563652882448),(1793,1135043455740772441),(1794,1135043456009175133),(1795,138548934844494),(1798,1135024764043100249),(1800,8929075414271926919334),(1803,6789212565475876470904),(1806,8965959893569615552647),(1807,968389380955103382),(1809,13356040359),(1810,9298203962626064908460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a1deccad0be9 0x3d42008a570c62 0x16aa1cbc03b0916 0x2adc53c85c50dee) (w 0x109c1c9899907ef 0x29e451a81bc8727 0x16040f2890d0c3e 0xf345208a330702)) (q (w 0x45426a83c50076 0x117e4a68ab709b2 0x283a243c5810799 0x308a22fca0908be) (w 0x1ac03082130462 0x108c0b9421387b2 0x83c01b80290786 0x4cc09b818d01e2))) (q (q (w 0xb4c4f4821309be 0x185415589f912aa 0x17d42fe8a0f0ba2 0x265c28084fd0bba) (w 0x280c22f89670ac2 0x253455b803b142e 0x301c2ae85fe8053 0x253a107c03b156e)) (q (w 0x109c1c989990052 0x2e7c0358c688427 0xf0e09c84df066e 0x1416005806b18e9) (w 0xf0c4f4895518d2 0x83c109813909be 0x117c4b38561132e 0xec4a78a171406)))) (q (q (q (w 0x2adc21383931332 0x117c4b3856117d2 0x26645018a17129e 0xec55b84270726) (w 0x266401d8a4e8427 0x117c4b38029156e 0x2adc4cc8a171406 0x27a21c9c4df0272)) (q (w 0x265c1e1850512aa 0x285c50189670ac2 0x117c2698ab70076 0x158410780291332) (w 0xf6450b8a0312ce 0x2adc4cc845f09fa 0x259c2b08be90726 0x266401d8ab708be))) (q (q (w 0x2932014ca171406 0x17d451985b70a5e 0x265c53c8a410aee 0x2adc1e289990076) (w 0x266401d85f48727 0x295c0a48a0e8787 0x2dac4aa894d1466 0x16dc2e8861113d2)) (q (w 0x265c53c83930786 0x160c2bb89990076 0x84c2c58ab71482 0x2bc02c81aa8293) (w 0x6f417885510aea 0x1c94322890f0e1a 0x16840f283630e52 0x7cc4a68a0f13c2))))) (q (q (q (q (w 0x27a418483370a5e 0x187c53c85b71482 0x10a45198b15146e 0x15842b1857912ce) (w 0x285c50189990aae 0x283a0d5cab7155a 0x82451985990242 0xdec27e85850c3e)) (q (w 0x2e745fc4121956e 0xec45da848f0bfa 0x265c30f82090b32 0xdf40c8820f0076) (w 0x266455b81210af2 0x17d20deca03142e 0x3d435543938c2a 0x27e43f884511246))) (q (q (w 0x17742fe8a0f0556 0x2adc4cc803b132e 0xe4c30d8ca30763 0x15e41be81bd14a6) (w 0x265c50b8a030242 0x253455b89990076 0x13e452983b08243 0x27a44aa8263129a)) (q (w 0x83c01d89970242 0xec21c9c999156e 0x187c2e783470256 0x255413183930c32) (w 0x83c4a6812113d2 0xa40a481ab132e 0x2adc4cc803b0426 0x249c60989d08243)))) (q (q (q (w 0x2dac4f489550a0a 0xec4cb8619037a 0x84c01481ab041e 0x4e44cc8ab70292) (w 0x3dc0c141bd8242 0x31cc18089551992 0x17f44938bad0c2a 0x259c27c89970bea)) (q (w 0x6ac0908139037a 0xec55b80290292 0x285c50189990426 0xec44e8894c8053) (w 0x294c229800b0186 0x266401d899708ca 0xec44a64121956e 0x114c06180c1124e))) (q (q (w 0xec4cb86190b9e 0xa40908ab71332 0x526646844c8243 0x2c9c30c81ab8b9e) (w 0x1584014803b156e 0x35c20dec9990242 0x11940a480190dee 0x2adc0908561037a)) (q (w 0x48601489990076 0xec55b892b0cc9 0xe446e241499332 0x153c47388e508fa) (w 0x170c37d86e30e5a 0x15bc526870b0e1e 0x25340a48a790a5e 0x173c232826917a6)))))) (q (q (q (q (q (w 0x27a451986f708aa 0x155c2b08563070e 0x285c5018ab70c02 0x29041e589990bba) (w 0x14bc5458a4c8293 0xec4cb8a790796 0x28cc0decab71332 0x160c2c08a410292)) (q (w 0x84c55b81210aee 0x2782090c029129e 0x27a41c6820904ce 0x186451b8d950b6e) (w 0x84c55b83970c3e 0xfdc5198a410a5e 0xe2a0a4c9990242 0xe5c30c8d950b6e))) (q (q (w 0x2adc0a48413041f 0xfdc5208a33129e 0x52601489990242 0x28cc4a7820f156d) (w 0x266409083f71482 0x2f942cc420f8052 0x5242b1820f0826 0x1f20a4c9990076)) (q (w 0x13346ca85b714c2 0x14bc0a484e1072e 0x84c01d8a410796 0x4841fb8a33129e) (w 0x365203ec0291332 0x1bec2a7838d077a 0x15bc2ab85b70e16 0xf2c29781bd149a)))) (q (q (q (w 0x28cc03e85771482 0xa44a7812107ee 0x84c01d8999142e 0x3c00980148053) (w 0x1f65f485988077 0x17fa090caaf03d9 0xa409f41498b2e 0x4fe09a8cc88053)) (q (w 0x30e4420871f1029 0x7b62188206837b 0x2f02107c43107f5 0x35c2109c00501e2) (w 0x2b4c00c86f71526 0x158468e8583164e 0x223c43289971506 0x373441b426392aa))) (q (q (w 0xc241a283370f52 0x10c4074888884cf 0x99c68e40e9884e 0x16dc2fc861b058e) (w 0x34f432280e90bbe 0x18642b0896681d3 0x201c6de42678bea 0x2c6415585ef0b32)) (q (w 0x17442d18d1d0476 0x3a444582670b6e 0x200429786e51382 0x224444788651126) (w 0x3a6131889512aa 0xc84131c30918ad 0x37f468e85f90556 0x68c37a426792aa))))) (q (q (q (q (w 0x15d41f18b89044e 0x132451e81e51922 0x168c12081a39002 0x1b944e088930a5e) (w 0xe2e0f987d30c02 0x1f411d85ef1631 0x270411886dd0b46 0x14bc40386e50ec6)) (q (w 0x160c30f888f1126 0xe2c41b83371002 0x16dc2e785c5112a 0x37f468e889104ce) (w 0x3a21c5c86512aa 0x37f468e85830816 0x1584447886512aa 0x213c1c582ab0bfa))) (q (q (w 0x68c41b40e98052 0x224c29780e9066e 0x1f4c300838b0576 0x171444a81f31122) (w 0x3474014884f04ce 0x1b92074c9551bfa 0x8ec0d1c5a31382 0xb4c449852f1632)) (q (w 0x255444880e90f0e 0x99c2e288950b6e 0x2222074c029109e 0xe24067847b091a) (w 0x155c155854f0962 0x1b9437d85f50bf2 0x121c30c4267884e 0x169c2db82668717)))) (q (q (q (w 0x270444882470b46 0xa4074881d0dca 0x15dc309879c84cf 0xfbc552839a8727) (w 0x347426a83cd0ac6 0xe4c30f8309066e 0x99c41b84c9147a 0x16dc2ef84270ba2)) (q (w 0x225442780e90052 0xe2468f85328727 0x22544488b931002 0xe4c44584311112) (w 0xa42db85df0b9e 0x34e21c9c0e9112a 0x864299802100aa 0x76c68f86710aea))) (q (q (w 0xe4c30a8bd51002 0x17442d18249047e 0x1f4c431888d0b6e 0x28f437289c11122) (w 0xa426588fd0992 0x20dc074884f103a 0x2002133c89504ce 0x17d42ab85511a3e)) (q (w 0x1b9437d889104ce 0x982133c02901d2 0x312c0618321066e 0x193c2d585ad1ade) (w 0x3a607486650b8a 0x3a444a852f04cd 0x3a644988910dee 0xfea130cdb7109d))))))) (q (q (q (q (q (q (w 0x1a1c69e42678db2 0xe5e48b840c8727 0x132a1d8c6b50991 0x2a4426543c38d86) (w 0xfde2738a2e87df 0x36d2226c3cb0e91 0xcb41814455866a 0x119616b8dc888bf)) (q (w 0x11ee194832b0cf1 0x12362fa891b0bf9 0x35aa266c70d0995 0x132a269c665178a) (w 0x14162a884f9921e 0x148e3c480cf12ad 0x15b63d582b113c9 0x11fe40f847f1a7e))) (q (q (w 0xe4e11d83930525 0x18da2c5c0ab0c6d 0x13a40ff459784da 0xccc56b861a8b77) (w 0x17460e08b668b87 0x131a2fac28d0cc5 0xc942b645ff8572 0x15b640f835506ae)) (q (w 0xa9431bcadd191d 0x1eac0b687890562 0x1f5c44e84f109ea 0x522321c81f10ce) (w 0x5262e7861d1776 0x5b43d58d931b1d 0x259464e8aeb06a6 0x190c4548149114e)))) (q (q (q (w 0x1f5c44e82270446 0x21a436e880310ce 0xd3424984e1113e 0x22a40a488a68c87) (w 0x207c321847f0d22 0x1b7437786eb0d32 0x270c270889f10d2 0x52620985150926)) (q (w 0x9469d82d51939 0x5c445442d58756 0x524428823705aa 0x104c06e89c30a2a) (w 0x5c6115839a8293 0xb563d582b10a61 0x1d94047871f1141 0x200c40f8221046e))) (q (q (w 0x228c27c8dd088ff 0x16241f944f9914a 0x8445ea43f39392 0xf2c44d83f3032e) (w 0x15dc2b8856f03b6 0x228c297888901ba 0x132c38688a51142 0x23c2b6876487e7)) (q (w 0x88423f871f10a2 0x222445483f30b32 0x200c45084f90aae 0xfce3778699103e) (w 0x76c3b285c30c1d 0x163c38f8219011e 0x22840d488890442 0x226c4c38b6a88ff))))) (q (q (q (q (w 0x15bc1e283cb0806 0xfcc23f85990aee 0x14cc297888901ba 0x155c45281a91146) (w 0x207c40188a109f2 0x132c3868d3d0cea 0x26a41be850e87e7 0x4e41fa8be708be)) (q (w 0xf2c428889b16d6 0x10340ed822b078a 0x1d940478671043a 0x1b141f984130292) (w 0x6a469e875f0cea 0x37445088a31112 0x526401889f103e 0x22a4012862d114d))) (q (q (w 0x5260a480290c52 0x18b43f68a31098d 0xd7c15582db193a 0x37419786790466) (w 0x26ea1f9c025114e 0x100e0128da302d2 0x297c2d78ab51811 0xfcc12b85cd1a26)) (q (w 0x3740a4832f0806 0xfbe1e583ee87e7 0x2c32201c96518ad 0x52415589650ac6) (w 0xe4c1e0445f87e6 0x98c01480dd103e 0x2d0c0d4867908be 0x207c40186f71142)))) (q (q (q (w 0x214401480dd0292 0x93c686426387e6 0x16621c9c3010b6a 0x1d942ab845f8dba) (w 0xd5c4de85e70442 0xa4c33e86990e66 0x22840d483930476 0x200c45389650dee)) (q (w 0x31dc30f85b70b96 0x98c19b85830642 0x52444f881f10d2 0xfcc428802901ba) (w 0x18a42b1840284c7 0xfce42882631152 0x22a4314895d1599 0x100e22a87ab10a2))) (q (q (w 0x25942fc84930fb5 0x11543d584030556 0x98c454862907e6 0x1d2a1f9c30901ba) (w 0x1bbc3758169193a 0x11ec19685630f56 0x98c454862907e6 0x124c3a5432d81ba)) (q (w 0x22a431489650bf2 0x2d6c3b243f384c6 0x15442b58671011e 0x1cf4487860b0c1a) (w 0x22240d486ef0996 0x207c201c8a11146 0x155c13188a90c52 0x283c19685b70612)))))) (q (q (q (q (q (w 0x1eac50e874a865b 0x229c0b48165193a 0x22a4314835f0556 0x1156196855704c6) (w 0x1d9434c8acd0e0d 0x22a431488070dde 0x11ee4b2885104c6 0x141222ac455141e)) (q (w 0x4340ab447f8a5a 0x1e2409784fb00fe 0x300415887ab070e 0x17e442883f308c6) (w 0x97c14982ab18be 0x21a42d685ab0476 0x1584196889f103e 0x52406e8c0b0cf2))) (q (q (w 0xd3c201407f8ac6 0xd54192891e821b 0x155c1588789021a 0x98c4548629103e) (w 0x8ec56487aa821b 0x21440868293159a 0x1fc2db85ef18be 0x1a6437586790d0e)) (q (w 0x1bdc3778c0b1a7a 0x18a40a4881f0352 0xcb406e82631152 0x283c22a88a10ac6) (w 0x43623f8c0a80ff 0xe6c403832505a9 0x183c117876510a2 0x200c0d4810d0cf2)))) (q (q (q (w 0x18a40a4881f1142 0x155c06e82631152 0x43603f81d10442 0x76c45081a90de9) (w 0x8bc33c825705fe 0x18a40a4881f08f6 0xcb406e82631152 0x43403f81d10442)) (q (w 0x148c0af407f941e 0x436043812902c2 0xe6c19287ab0e3e 0x98c45486290352) (w 0x1eaa0a4c81f01ba 0x1e24249816d0e96 0x229c15582b10bfa 0x1bac34389250526))) (q (q (w 0x22a431486ef1a7a 0x207c0d4807f04c6 0x8ec0a4822b0eca 0x1d245b6889a8293) (w 0x270c36284e109ce 0x222404784190ebe 0x7460b587650c52 0x98c454814910a2)) (q (w 0x18a469e414981ba 0x2b2216ac2631152 0x1e2415883530612 0x98c454862902da) (w 0x8720b6c81f01ba 0x5b43b2822b021a 0x37413188a90c52 0x19d4351881f0352))))) (q (q (q (q (w 0x5b624989ec821b 0x2b3415589650bfa 0x214408687ab09ea 0x1a8c03f82631152) (w 0x98c45481d105aa 0xf0203fc14901ba 0x95c0cb86f7050e 0x200c03f88a081bb)) (q (w 0x4364d188f480ff 0x52621883cb08f9 0x746410881d1052 0x1ac2131c3df07a1) (w 0x20ba143c495092e 0x13d44e142d5804a 0x4742dd432d8c52 0x474187873e87a3))) (q (q (w 0xe34483875e87e7 0x124c546854e8807 0x14bc37284030df6 0x13ac3da4455871a) (w 0x13342ba447b91b2 0x211c159883088ff 0x84430b8588899b 0x13ee123850c89f3)) (q (w 0x14163a882b90ee1 0x1bd2286c8070edd 0x148e42288d503ca 0x2c09d892718d1) (w 0x14c62808d068277 0x15ae19c81290605 0x137a2b6c2b1052d 0x168a2c4c4db13e6)))) (q (q (q (w 0x14bc0d145af9382 0x16ee6878d8a8347 0x1bcc2dd802908a9 0x135c14d80cf0d66) (w 0x219412d82590d6e 0x222222ac2590306 0x22544498891049a 0x35846b545cb9116)) (q (w 0xd544a385208bcf 0x114423185f88a43 0x126c3a844519a02 0x1fb465e83fe8bdf) (w 0x83a307c6e512b6 0x8140f7420f871a 0x240c4284643814e 0x115607884548c9f))) (q (q (w 0x11c2c084210b31 0x7641df810b125e 0x1ce03987b4808f 0x42e6b084730bb1) (w 0x12ec2f3846d02ad 0x38c07a833500f2 0x1bfc2b08455026a 0x26cc12d87350ac6)) (q (w 0x1b20ecc2530536 0x11a426c815d07ae 0x96422881350702 0x1bfc22a81eb01ea) (w 0x94c4d987350ac6 0x2012036c25b0536 0x200c406880b0a2e 0x100c3b2415d901e)))))))) (q (q (q (q (q (q (q (w 0x11c41ff43818ed6 0x1dc0b943bf8806 0x38c0ec84bb00da 0x115407a85bb0ac2) (w 0x26cc39a85630dfe 0x1b612d829b04a6 0x76612d85bb0da9 0x1e619a80790215)) (q (w 0x25403b8591014d 0xc071804b1af2 0x1e40ec82530dfe 0x158c37f806d0bf2) (w 0x26cc129825b0e6a 0x1b622a81350536 0x172c1df835510a1 0x1bbc4ad89c10d32))) (q (q (w 0x2ac450480290dca 0x33c181856b0612 0x1de249802501ea 0x86c2e5808f0701) (w 0x1b9469e89c10cea 0x76c17c811f02ba 0x26ac110823500ee 0xa42fb8493008e)) (q (w 0x940c8856312aa 0x3d409a806d027e 0x96412d823b1366 0xc14e829b019e) (w 0x1d7a023c455001e 0x1d1c445406d8052 0x17e4233845280ef 0xc943a94079974a)))) (q (q (q (w 0xb442b187348217 0x47e129825b0dfe 0x3394666862d0021 0x5420aec2c9058a) (w 0x365c1b541518c5a 0x276c012825083b3 0x71c4e58d1a8537 0xb2606b83f8858b)) (q (w 0x1dc21b5cc950ff1 0xa6c00843bf8c5a 0x11c15343d7941e 0xe4c268801888a3) (w 0xcdc2c1861f17d6 0xe4e12d8ab91586 0xd601b80351539 0x25d2229c02f1c39))) (q (q (w 0x2a8410182c519f2 0xb1614081c704b6 0x6040c2836f1585 0xaa41628bea88ab) (w 0x214a162c25b0546 0x2164428885d049a 0x68c42e446790b6 0x68e014885b10b2)) (q (w 0x1ac3118a2d04c9 0x4e45b58927164a 0x65c59a446d9412 0xdf42e78c6c88e3) (w 0x145e24c8a2e88e7 0x1db2228c4510541 0x117e43d822b08be 0x3de1c389a501ed))))) (q (q (q (q (w 0x16460d782d108a1 0xa22ddc33914b5 0x4d46d244c18982 0x3a601280e88bb3) (w 0x2f3214dc29b0051 0x18a41fb45e78c56 0x576166815c87ef 0x1fda239c38508e5)) (q (w 0x18b4020462b8802 0x1aae31486ec8083 0x1ec22a4c0030a91 0x2c16046af89d6) (w 0x8b6317822c8583 0x32b235ac4011621 0x25dc20546b78802 0x15f61be857c8817))) (q (q (w 0xf4a36ac0291329 0x14e42e843d386de 0x1bb631487da8ba3 0x148214fc135053d) (w 0x88422f45218c62 0x6ae2f681aa88bf 0xd522adc62f0ab5 0x11ca317c34d0052)) (q (w 0x1774020447386f2 0x18c601488728083 0x26a1bcc3790af9 0x3bc262409b827a) (w 0x117e45f845e81df 0x5420d5c5c50355 0xccc67c44c58932 0x1542199c61d066e)))) (q (q (q (w 0x16dc52f457d8a72 0x18c367818c8e0f 0xc64612470b95fa 0x1c96384821e8e1f) (w 0x18b43fc47298ae6 0x1b841e88b748e77 0x5ac3b843d18d7e 0x1d1e1e5862d0e92)) (q (w 0xf443a3816b12e1 0x32421e8c3cb0c5a 0x32c4297819f0e4a 0xbc2392c84711b6) (w 0x229c11d83fd150e 0xf3439284450b5a 0xd7c18484f90c26 0x15dc2c0858302ba))) (q (q (w 0x22d437b8a4311a2 0x1fe442388d707a2 0x1dc41eb881112e2 0x2c7a27cc36b1986) (w 0x87c525819f0476 0x53a309c6750c8a 0xf1445389150c2a 0x184c363840d07fa)) (q (w 0x574672835f0612 0x22d437b8a4311a2 0x1fe442388d707a2 0x1dc420c881112e2) (w 0x184e1b58cc307ae 0x248c4538c9d03b1 0x1404041805b026e 0x187c16584e109fa)))))) (q (q (q (q (q (w 0x23440c8833f1b46 0x204446b83d1116a 0x10643fc8847118e 0xdac66183d70ee2) (w 0x46c5b1405b89f2 0x1b1417a8663011a 0x19bc339894b0df6 0x190410f824b0cda)) (q (w 0xd04297819f0f72 0x6dc46d8cb10612 0x574672861306be 0x1fbc4408cc300b6) (w 0x1fe44238a4311a2 0x20444b8836b11ae 0x16e1eb87710832 0x32445a7857718b5))) (q (q (w 0x1fec51e88db0a5e 0x8cc10d8ce50cda 0x8841ad835d045e 0x2044468897100b6) (w 0x235c3fc88471486 0x16e0b5836b0dee 0xcbc2ea86f70725 0x20c3f48ce48107)) (q (w 0xdac02d832f1362 0x2474409405b8e76 0x242c44d40838442 0x3532046c397081e) (w 0x11420aec32f12ee 0x67415041b7833e 0xb342ee8c531c2e 0xcb46ee419d80b6)))) (q (q (q (w 0x16620ecc5151c1a 0xdec1dd89c9169e 0xb2e02d8025059a 0x17dc165846b0189) (w 0xa8c4d784330212 0x11441778033023e 0x9416685dd18a6 0x5ac3b940c580b6)) (q (w 0xb3458c411f811e 0x19046eb42cb80b6 0x5944fe82cb0476 0x21245df83090bba) (w 0x94166811f018a 0x42165c3d700b6 0x67c16582ef8c52 0x16c1668b4e8597))) (q (q (w 0x155c66088d28683 0xa7412a8ce10982 0xb342ee88d90682 0x47c10e866f0df6) (w 0x8bc119819d05de 0x67c110805b004a 0x4616583d70022 0x3d436283fd1151)) (q (w 0x20c46987730ce6 0x38441af811f046e 0x212416682a707ae 0x16c01282ef11b2) (w 0x8bc11982548107 0x67602d82cd0bba 0x33144548cd3081d 0x1a3c361816b01ea))))) (q (q (q (q (w 0x2efc184811f1496 0x212446c8083033a 0xf5c062802505de 0x441538b650476) (w 0x46507805b059a 0x1fb202dc1630ed5 0x1e2a041c51513f6 0xb6424d8e0d09ce)) (q (w 0x211a062c47503ae 0x16d20cec77f0586 0x2f8a12ac44904be 0x71458e429d934a) (w 0xb2e64f88b6838b 0x270a166c29b0c52 0x115c21d42ef8832 0x84437f43418162))) (q (q (w 0xdae4c78d43164e 0x2c9a1c9c4cd1029 0x179a108cd430422 0x139c44c43978566) (w 0x1e8419288488777 0x173460143d791da 0xeee1dd888a8893 0x61a266c7e10ba1)) (q (w 0xafc1ab44f9871a 0x136c4df84de8ba3 0x4dc09987ca8c27 0xbb4008807e8c2b) (w 0x209c06b878e85db 0x31ea347c4f907fe 0x1b1e51781d7082e 0xbb20fdc3a503f5)))) (q (q (q (w 0x1bfe24984991a0a 0x132c392c6c30821 0x1d1e1e5840c8e77 0x213a3a5c5c5157d) (w 0x224a3bdc7a9061e 0x5d4086478983ca 0x8ac139410d8052 0x1cfe0f2873e82eb)) (q (w 0x1e763c582b110a5 0x10c44ce89910761 0x1e7c00887a28f63 0x31823f4c2b90586) (w 0x13a41a447f7800a 0xd263f68515198e 0x2f1a3f4c7e90ee9 0x353c31d47f98b36))) (q (q (w 0x200615682af14ee 0x200e0f180910ce1 0x97206cc0d916c1 0xf9c2b74805884e) (w 0xa04292480b87be 0x350c332874b185e 0x217c4fb8c8e8503 0x8f6281823c8a4b)) (q (w 0x1bd434c828d0e6d 0xc440f286ef0d3e 0x19966e185f88a07 0xd1a33bc6290ced) (w 0x1fec1088d43140a 0x210c2978840868f 0x203663c88288ff7 0x30a2409c1e51231))))))) (q (q (q (q (q (q (w 0x12fc01683070186 0xb416f859b02be 0x30e0af84bf0b36 0x76c507867110b1) (w 0x21c01488170186 0x32140c040c382be 0x30c016884d00c6 0x30e0af84bf0b36)) (q (w 0x248c01781910365 0x259c55e86d4903f 0x54c3a28c1919fa 0x215c5b5829f060e) (w 0xbc07a82c5109a 0x207c16f892300ca 0xb140178de10f96 0xb7a36ac92301ea))) (q (q (w 0x5ca016c0f5005a 0x24e419b8cfd059e 0x1d16174885710c2 0x217c3c084a70905) (w 0xb3e15582d1059e 0x19ec42f82d302e5 0x1f2c0328b6b09c2 0xb3c4b08cb70d9e)) (q (w 0xb45cf83090e8a 0x2f6c15482a718de 0x217449188570daa 0x55a016c0f5058a) (w 0x29fc06580f709fe 0x335c0878cb708c6 0x31bc3e5870b16fe 0x96412982f9040a)))) (q (q (q (w 0x30c42989d115fa 0xb1442e802d00c6 0x213442b80f51246 0xa453e873a805b) (w 0x3de10882808187 0x214c42d83cb0185 0x15c1c886a6840b 0xe7c21b842d19da)) (q (w 0x14bc28c84111016 0x1b0c1e587470f9e 0x1d7c37184cb0e1a 0xa061948c0484b3) (w 0x1352167c5c509a5 0x11142128c1707ea 0x126434d442d967e 0x134e20c8514886f))) (q (q (w 0x1eca26ac20d0c85 0x2272321c8d3064a 0x14dc45588c119ea 0x126c64046a78a7a) (w 0xd4c1108da88dab 0x2f4162470b86ae 0x96c5618d2f0182 0x18b43148dd6817b)) (q (w 0x388c24740c18052 0x1d165fe8b088e77 0x49e09381250dd1 0x1ad2374c4b31709) (w 0xdf61be84ab0882 0x110637586bd11c5 0x315a35ecd170f69 0x1fac31e8add0576))))) (q (q (q (q (w 0x189c3ed481f9182 0x1a840b58c5c8c4f 0x22cc26081650f6e 0x22940ac848e8fb7) (w 0x32bc270838909b6 0x270c20783c50926 0x3174391874909a6 0x1b140b581690ede)) (q (w 0x1f6c260880f0ebe 0xa43b0440f912a 0xe9c26644c1881e 0x1d3413b81f908c2) (w 0xf9462b8d3f098e 0x1fac2608a2f03ae 0x2174161802910fa 0x1332260c4a7081e))) (q (q (w 0x7e423083a7082a 0x131c3a6851504ee 0x1fac62b82f71a7e 0x2174161802910fa) (w 0x1e4a17bc793094e 0x174431e44c18982 0x182413a857b16a6 0x203c460887d0fd6)) (q (w 0x1336207885d0052 0x2fb431e85631285 0xaac15f82bb0bfa 0x55a2e8c8c10fd6) (w 0xdec06583d900ea 0x14046ba84cf1a0e 0x9a418e87b7025e 0x34fc1848b5308e6)))) (q (q (q (w 0x133446e85d118ae 0x105415286ad11aa 0x1284252896f0d32 0x132437789c30926) (w 0x21f43f588950fda 0x203c43f88c31182 0x103c42e87930052 0x229203ac4c111b6)) (q (w 0x21743c980750daa 0x174446e4075881e 0x1ab45a984cd06ae 0x230443e87eb054a) (w 0x103c42e8029101e 0x1294250849311b6 0xf7c1f385728197 0x2c3c46a81e50196))) (q (q (w 0x270c386896f0d32 0x1fb426584c90dde 0xa44078075108a 0x1304207885d0f26) (w 0x7942b5884480eb 0x1edc46e857303b6 0xf8427984f107d6 0x1b145b6840c8197)) (q (w 0x55e20780290ebe 0x20ac06782b11419 0x21c09c892302be 0x217444a88cf02ae) (w 0x103c0148d3d0d0e 0x2cdc27b4157901e 0x21145878b53126a 0x229406586ad02ae)))))) (q (q (q (q (q (w 0x128465784a50a3a 0x1e4c460887d0fd6 0x1d427084bf10ba 0x132c3868d3d0d46) (w 0x103c014880f11aa 0xaac0cf89408197 0x18941ab85231056 0xa469e86a310ba)) (q (w 0x9aa0abc80f081e 0x33cc4b643df869e 0x179c4d088dd1bfa 0x20ac4aa83df18ae) (w 0xba442e80291182 0x2f3c02a857287cf 0x198c122801d1712 0xa4c33882970bce))) (q (q (w 0x1c041f382b10352 0x88c113865d119e 0x236c46087eb02ae 0x1b9437d86450d0e) (w 0x79417484cb0e1a 0x34f43518b0f11aa 0x103c014885d101e 0xc246b988dc803b)) (q (w 0x21740148c570bce 0x55c15883de82af 0x21744608223044e 0xa469e86450d46) (w 0x203c46a81e5081e 0x26846ba88dc82af 0x55c1aa8b370612 0x230c25589a5095e)))) (q (q (q (w 0x34f4351885d10fe 0xf7e174840f0052 0x67c46e87d10c39 0x2cdc41583090556) (w 0x18941aa83570a46 0xa469e86a310ba 0xf9e174880f081e 0x217440784b51769)) (q (w 0x27542f343eb881e 0x55c1f588dd0622 0xf7c1f38223044e 0x236c46081e5003a) (w 0x191435188d510ba 0x203c20780291a7a 0x21f440f86c6803b 0x225442e80291182))) (q (q (w 0x88c014875f0de2 0x103c42e880f044e 0x229414e846c82af 0x121c2c0842709f2) (w 0x35fc4b685630b32 0x55c46e8bd3112a 0x21fc4618221119e 0x21143af86d911b6)) (q (w 0x145420983e5003a 0x55e270840f0052 0x67c37a81db173d 0x20ac18482ab08a2) (w 0x55c312835506ae 0x14541f2801d108a 0x217403a84e10196 0x1a8c26088db0f26))))) (q (q (q (q (w 0x203c20780291a7a 0x225410a83ee80eb 0x89c193826d0526 0x1a1c3128c570446) (w 0x187c2bb88d51a7a 0x23043f582e90672 0x237427487b709c2 0x217440782b109ce)) (q (w 0x1452065c40f0052 0x18f435682a5082e 0x88c113830b16a6 0x2254158862518ae) (w 0x138c27280cb108a 0x203c460887d0fd6 0x32e207802910ba 0x18f40d4826d0525))) (q (q (w 0x88c11386b1119e 0x1284252863f082a 0x1b944e1862518ae 0x230443e87eb0fda) (w 0x21743c9880f0562 0x32c44a840f0052 0x32e03a87931166 0x55e1fb8add0549)) (q (w 0xd562c185fb0b31 0x1b744e185cf1911 0x55c46e83550826 0x25b411082270612) (w 0xb1c1688357191e 0x230443e87eb0556 0x2174407887f1186 0x1bbc34c875f0de2)))) (q (q (q (w 0x349a0abc40f0052 0x14642508caf094a 0x138446a8a2f0f9e 0x23044b685830c3e) (w 0x1d7c37889450dc6 0x22cc44a840f0052 0x332a1efc79300ea 0xfbc452855f042a)) (q (w 0x19842bb829d0e02 0x105c46785991ae6 0x145436e84e109c6 0x124c46a85cf0fda) (w 0x21f42b189550bee 0x1bec43f88c31182 0x1d7c37889450dca 0x89c11088db0052))) (q (q (w 0xa76207885d101e 0x23542748689064d 0x37f45c484930fda 0xc2414e83df04d2) (w 0x132c38688c10fd6 0x251417b88db02ae 0x2254014875f0de2 0x1d445980cb1056)) (q (w 0x89c11188dd0f26 0xa76207885d101e 0x1fb428a84e30ccd 0xaec5a9863d054a) (w 0x88c113829d06a6 0x1a64460887d0fd6 0x1d7c37889450dde 0x22cc42e8793101e))))))))) (q (q (q (q (q (q (q (q (w 0x103c014889500ea 0x21140db8218853b 0x2174407830d03ea 0x105c35841b7881e) (w 0xa943f6851509c6 0x7d63af86f1128a 0x203c11181b70735 0xa426588fd10ba)) (q (w 0x2b7414e41b7881e 0x18f415d8357191e 0x7d437786990fd6 0x55c0db887d1182) (w 0xa43af86f1128a 0x225417b88db1166 0x1e4c03a80cb1056 0x34fa03ac40f10ba))) (q (q (w 0x1d4065c227057e 0x21743c98029101e 0xfb40524075881e 0x270c28a8101054a) (w 0xc9a080c75f0c9a 0x13bc27088b3003a 0x1ab43f684e309da 0x40420d841d054a)) (q (w 0x236c0db863d0312 0xaac16182bb1056 0x1fac40386250736 0x8ac01488c110fa) (w 0x203c207885d0ede 0xb0c253893a803b 0x1d400e87928203 0x7415f850c803b)))) (q (q (q (w 0x2174407879300ea 0xfe200ec40f0052 0x1eda03ac38d0932 0x59c00e415782c2) (w 0x21741928156836f 0x1dba0abc01d081e 0xa440781b702e2 0x55c0b8c40f10ba)) (q (w 0x315c32c81fa82af 0x13d43af86ed065a 0xea42f18bf4853b 0xf4c1e642bf8386) (w 0x2e7217bc61f0b02 0x20ac45280411626 0xbdc46d86910932 0x1384249861f0b02))) (q (q (w 0x21fc46189c30a2a 0xaac1158309003a 0x6dc3b78171100e 0x203c207802910ba) (w 0x6dc62e815711ba 0x31743918746803b 0x1b140db88b3112a 0xa400e880f0ebe)) (q (w 0x187a00ec8d5081e 0xae414b4157887a 0x6de24e82c882e3 0xb26161849d1309) (w 0xb60088a750059 0x169a17bc11d0f45 0x18cc3548243085e 0x15fc5c487130e2a))))) (q (q (q (q (w 0x15401081fd0382 0x330410f86f50746 0x132c4878d3d0cea 0x11fc1f184c913ba) (w 0xc6c33d40558a5e 0xd4e36780988487 0xd5e014822518ad 0x1a221d4c31112a5)) (q (w 0x85417843df8aee 0x721f3c24718b2 0x943ca43eb9856 0x18a43cb83ed8c5a) (w 0xa2616b8288881f 0x9464e83ed0a29 0xfb420c878687db 0x20721f6c16b0ea2))) (q (q (w 0x1d6428a80110832 0x32741f680d71336 0x440b5807f004a 0xa5c1fe850487db) (w 0x1b6c36b86870d86 0x10be0d4838d07f2 0x1c1a236c2b9112d 0x225c51785e909c2)) (q (w 0x19f4378873313b6 0x10bc23682970d0a 0x9464e8a0f0352 0x5ac1f6801100fe) (w 0x1dac269889088db 0x32740b5846d135a 0x10bc3c3446d804a 0x11b43c783ed02d6)))) (q (q (q (w 0x1fc0128c9d141e 0x10644b5442f8022 0x5ac3ac881d071a 0xfb4217899b104e) (w 0x44012807f193a 0x10be31681d687db 0x5741e082fd0b85 0x57619782330b1e)) (q (w 0x1f921f6c16907d9 0x18a4678446d804a 0x1fd2236c02908da 0x18a446944738c52) (w 0x943148884893b 0x18a446444b58052 0x133631487728983 0xb52286c32908e5))) (q (q (w 0xa4008899b0c52 0x10c01580488a47 0x572021c4890226 0x76c64a89a9045e) (w 0x33fa024c02908da 0x645d18a5f0e36 0x1241d58a470dee 0x1efc4d48b9f02b2)) (q (w 0x32540b4832f07da 0xa423681db0022 0x1a0c1c487248093 0x6c40c182930072) (w 0x4d41af898b0556 0x4417d815b02b2 0xe611d802902d6 0x2c0a0acc63502bd)))))) (q (q (q (q (q (w 0x16a40ac80f3036a 0x158c48285f7095e 0x2a8c181847306b2 0x5ac0b480250022) (w 0xe20adc0290502 0x23c0ad8139059a 0x97c24e82510352 0x133423681db0a46)) (q (w 0x124014802502d6 0xbec523835e8073 0x11ca0aec0290022 0x6c60148bf11546) (w 0x76c01c82dd02ba 0xa4024802508da 0xdec1dc8e248073 0x24142fb846b0976))) (q (q (w 0x2a8c0d883590ac6 0x57601480250606 0xe3414986c10821 0x127412881a9011e) (w 0x4e41af82cd0556 0xe403f815d05f6 0x76c29180110476 0x5ac266816908da)) (q (w 0xe60148049004a 0x4e40d8c2cd0e91 0xe41838251011e 0x5ac266846d03b6) (w 0x6d60148049004a 0x1afc37086290d75 0x45409c8a55036a 0x59423681db060e)))) (q (q (q (w 0xe40148049004a 0xa4195850c836b 0xd6620780288503 0x11ca1dcccbb0531) (w 0xe41ae822f19ba 0x1260148049004a 0x1221aeccfb08d9 0xe601480390466)) (q (w 0x126014835b0369 0xe6024803906b9 0x12648c88ef1ba1 0xa40088629105d) (w 0xd7654f8048836b 0x103e06b816906b1 0xd7400e859308c9 0xb5c13f849d036a))) (q (q (w 0x8cc1108c9508e6 0x52a1aec029045e 0x21c28f8a13022a 0xad4038809f014a) (w 0x34406a80ff01fa 0x220446287ef0f72 0x5a431683590a0a 0x18fc326829302ca)) (q (w 0x19b433786730cae 0x266c11b82210432 0xa41348011004a 0x27e0d489ac80e3) (w 0x944cd823b00e2 0x4401c80c106ba 0x103c4cd40718052 0x288a052c0290022))))) (q (q (q (q (w 0x3041ae802500e2 0xa4119822f0072 0x1c404f868080e3 0x3041ae80251336) (w 0x88411d80390022 0x15146d340718052 0x5ac3168970813f 0xa4c34188fd043e)) (q (w 0x444cd89ad0352 0x8ec01c80250052 0x1c4014835f0556 0x3fe047825081fb) (w 0x3f4014816b099a 0x273c0d4849c8297 0xd7c15581b50296 0x1c411d80390052))) (q (q (w 0x18b4423407181fa 0x52e314884881fb 0x6a410cc3b90c81 0xbc4346863f135a) (w 0x2c6c4cd80fd017e 0x8ec008832f004a 0x86211bc0290612 0x52c05f82f1131a)) (q (w 0x8ec01480111636 0x57210cc1b50612 0x8cc0b482dd02b6 0x86417c82fb0502) (w 0x32540da849d0352 0xa403880c1046e 0x30ac0d840718072 0x256c362868f00fe)))) (q (q (q (w 0x109c10f866f0ce6 0x13342da8493011e 0x5ac16e890504a2 0x1c401c801102d2) (w 0x6d40d48029192a 0x69445b415b8dee 0x9440478629198a 0x13340608c2b14aa)) (q (w 0x57603885b5084e 0x87c337895b0ad1 0x57403f80ff0352 0xe400885b5084e) (w 0x59437b81b500e2 0xd64014816b099a 0x91c07f8640834b 0x5ac26681a5003a))) (q (q (w 0x6a418480c10052 0x56c140814b036a 0x69624e802902d2 0x16dc0e683c10295) (w 0x14bc0cb80710bee 0x12740608465003a 0x325416b835f0442 0xe40da8029034a)) (q (w 0x118c05b80c88363 0x172469b82890b62 0x6c42ab8049003a 0x8840b486f7093a) (w 0xe416b816506be 0x6d464a80c100e2 0x1a52024c1a50052 0x22c04480d102f6))))))) (q (q (q (q (q (q (w 0x30416685748113 0xa4c1148088816f 0x1a1c48c821f052e 0x2b4405b87110cea) (w 0xaac1ac814d0296 0xd7c26684b502d2 0x8bc0b581a90a5e 0xb74239849d03e6)) (q (w 0x30403880390b36 0x32542ee81b50982 0x22602481a50052 0x4406b815d00fd) (w 0x87a05bc1b50052 0xa5c34188fd01fe 0x5a41558359016e 0x5ac0b2835f099a))) (q (q (w 0x56c37b8473045e 0xa40da80390352 0x22400e8049034a 0x33b46fa4049893a) (w 0x16d400e40899a3a 0x6440b78da2816f 0x3260128011032e 0x288a07fc62d1105)) (q (w 0x5a4014414b8676 0xa419f814a829b 0x56e69d83c08297 0x940aec59b14b1) (w 0x282a0b7c1930052 0x10b4339807f0d8a 0x5940478509043e 0x339c20986dd077e)))) (q (q (q (w 0x11bc1af81d50b32 0x5bc00e861f0c36 0x6a4119819501fe 0x44012899b135a) (w 0x299c524416f8052 0x1d1c08a807f078a 0x1b1417a8a0b081a 0x87c33686731296)) (q (w 0x104c36e83bf011e 0x444cd81a901fe 0xf4452440ff8052 0x36c408a807f07e2) (w 0x19bc4a586fb05ea 0xa4008899b0cda 0x5ac1df41a58aae 0x69410f81b1811e))) (q (q (w 0x1c455c80ff0b32 0x6a437b8233032a 0xc24008899b135a 0x3040b7832f01fa) (w 0x12401280390536 0x6c432040ff8052 0x444cd81a9048e 0x3fc00e41a58052)) (q (w 0x3f418489ad034a 0xa6c060816f065e 0xa402480250072 0x29245b982f481ff) (w 0x19b41e283cb1296 0xefc047821f0e52 0xe42d6861102d6 0x15dc060829b00e2))))) (q (q (q (q (w 0x944cd81a901fe 0x1bdc01480110092 0x6960d8802882df 0x109c16d8c9d09f1) (w 0x30ac03f85b506be 0x19bc1e5895b1492 0xe40d2821f0e52 0x8cc060829b00e2)) (q (w 0x266c0d480ff0aee 0xa40088049004a 0x5bc07e41b18dee 0x940d88309065e) (w 0x944d680290092 0x15c20b7c0290092 0x6a4297821f0e12 0x740d289ad0363))) (q (q (w 0xe407f857702de 0x944cd80c10536 0x3fe01480110092 0x15740b7c16905c9) (w 0x442ca858d06be 0xa401280ff0296 0x2941fd41b58092 0x288c2e685b3084e)) (q (w 0xe346d885570e9e 0x1bec5248c2b00fe 0x7433783cb12b6 0x6a40d8821f0e52) (w 0x1c401c86f7135a 0x444cd80c10536 0x124014802501fe 0x73407e40a5836a)))) (q (q (q (w 0x14bc30d85b70782 0x266c0608071135a 0x7401c82210022 0x15dc1178a231292) (w 0x52c14d81a5014a 0x124014802501fe 0x186c5ef8a228073 0xa4012814b1a76)) (q (w 0x5344dd40718b36 0x744a48a231b46 0x2942bb803900e2 0x4407f814b034a) (w 0xa6c0148049004a 0xe613c835e8053 0x72024ccb90039 0xa450740718b5a))) (q (q (w 0x296332801c8053 0x1a1c060c0291a79 0x1f3c30185de81fb 0xf2c265870d0ade) (w 0x1fdc00e40ff8052 0x5364f587d48297 0x6964da808f1a3d 0x22440d8cbdd0bf9)) (q (w 0x1bec20d8395034a 0x124c25084a50936 0x223437686e5065a 0xa43b1808b0f0e) (w 0xb5c00887a91132 0x22e0b4802502ca 0x101c0d281b10ed5 0x1b9419684930df6)))))) (q (q (q (q (q (w 0x23c08f87530dda 0x59416b80110116 0x22e0b58029004a 0x129c2ff8a310fd9) (w 0x120c3b9811f8052 0x1d642828751094e 0x6c600e8011011e 0x47c0838e0702a1)) (q (w 0x20746fb87870572 0xd6c0b281690362 0x5ac045801112e2 0x6c6222801c820f) (w 0x720dac2570039 0x16cc00e41cd8b56 0x866490801c83ab 0x992114c02906a1))) (q (q (w 0xa40eb42338b36 0x8de0148a2e83af 0x17a2128c5c50039 0x110c00e42578052) (w 0x9a62d4801c84cb 0xb62140c0290c15 0xa430642898052 0x96e12d801c8537)) (q (w 0x7215ac5c70039 0x299c00e425f84be 0xb662cd8a2a859b 0x1fb216dc59b1531) (w 0x2aec00e42e58052 0xcee598801c85f3 0x12c21a8c029159d 0x2a7400e43598052)))) (q (q (q (w 0xd765d1801c86b7 0x131a1cac0290ddd 0xa437243bf8052 0xfc601484c887a3) (w 0x132a1fdc0290ebd 0xa43e744078052 0x106e549801c881f 0x72216cafb0039)) (q (w 0x238400e444395fe 0x11962cd8bb4888b 0x2dba235cb390039 0x10a400e446d8b36) (w 0x146028801c8853 0x2e32239c0290da1 0x166c5be44838b36 0x12760148b0e8913))) (q (q (w 0x72258cb5d0039 0x166c62144b59862 0x1306616801c8977 0x72263c59b1781) (w 0xa428a44c9940a 0x1336605801c8997 0x14aa282c59b1879 0x13400e450d8b36)) (q (w 0x14560148528809b 0x177a28fc0290a65 0x24a400e45238052 0x14ae4c7801c8a53) (w 0x72299cd050039 0xa44e1414f829e 0x15ce2cd88ca8abb 0x722bfc59b0ba9))))) (q (q (q (q (w 0x31dc00e458d95c2 0x16a62cd8cce8b2b 0x342a2d5cb950039 0x308400e45ad8b36) (w 0x16ce68a801c8b63 0x722dac0290d15 0x28fc00e45c5967e 0x172668c801c8b8f)) (q (w 0x1a722e6cb010039 0xa434f45d18052 0xe6e014839a8bab 0x722efcb210039) (w 0x34bc00e45e39a86 0x17de01486a08bd3 0x1bd22fdc0290dcd 0xa46ce46038052))) (q (q (w 0x182e01489bc8c13 0x3552306c0290e3d 0xa428946118052 0x146e014851a8a27) (w 0x2f52314c0290e81 0xa43a1462d8b36 0x19062cd8cd08c6b 0x384232bc59b19dd)) (q (w 0x166c69d465d8b36 0xcf6014833c8cc7 0x1d322b2c5650039 0x166c04d46658052) (w 0x199e01488068137 0x19aa318c59b0c61 0x166c38e466b8052 0xb7e2cd82de8cdb)))) (q (q (q (w 0x1ba337c02911fd 0x166c14f406f8052 0x15262a4801c853f 0x244a127c24f0039) (w 0x6400e46738052 0x19c601486708033 0x7233eca3b0039 0x166c58b406780ce)) (q (w 0x156e2ad801c8d03 0x72285c0290a15 0x166c16e46838d2e 0x84e2cd821285bb) (w 0x482344c0291339 0x166c5d941218b36 0x1a362cd8a468d17 0x25ea34ac0291a7d))) (q (q (w 0xa40de46978052 0x1a766b8801c837b 0x720e7c1cf0039 0x265c00e46698cd2) (w 0x1a862cd8c128d3f 0x1e6a27dc02909f5 0xa46c146a98052 0x100e01484028d7f)) (q (w 0xfba23fc02908fd 0x37400e43ef8052 0x145e014851681bb 0xe02307c0290c1d) (w 0xa406243818052 0x119e2cd8466818b 0x1e2360c59b0e69 0x166c2e540798b36)))))))) (q (q (q (q (q (q (w 0x68e2cd81a28b97 0x720ecc02903b1 0xb1400e445588aa 0x1b462cd8b24858b) (w 0x20a36ac59b1749 0xa41d840838052 0x114e229801c8763 0x1c3a36bc9790039)) (q (w 0xd400e46e58052 0x11c62cd8470806b 0x184a373c9010039 0x84400e46138b36) (w 0xd2601483488423 0x72086c59b0219 0xdac00e44498892 0xfce01483f286d7))) (q (q (w 0x17fa377c02912fd 0x1d2c00e45ff8052 0x1b1e01486c68deb 0x7237fc6ff0039) (w 0xa43d8425584aa 0x1c2601488028e0f 0x32a11ec23d0039 0xb3c00e40cb8052)) (q (w 0x1c3e014873e859f 0x962080c0290201 0xa417742598052 0x1a9e2cd86a685df) (w 0x720fac02903e9 0x260400e40f781ee 0x1c2e014870a8e23 0x140a389c7450039)))) (q (q (q (w 0xd1c00e45038052 0x134e01484d2868f 0x7214ec0290539 0x2f400e437d86fa) (w 0x2f60148932803b 0xea202ac02900a9 0xa41e143a98052 0x56e2cd815a8053)) (q (w 0x1d72083c59b020d 0xc3c6a843c39b02 0x1c5637883fa8b37 0x2e642c80b910a5) (w 0xfea38dcca10a31 0x354238ec4eb1536 0x6c4634471f8562 0xb2c3a487728e47))) (q (q (w 0xacc6a847259132 0x1cd663587c28e53 0x13ac18d85d105e9 0xbbc42744eb823a) (w 0x1cfe1f7881c8ba3 0x1d06203852f1a51 0x216c42786af0f45 0x1cfe39f88288d5f)) (q (w 0x1eca3a1c6f70bbd 0x21023a2c7b50a3e 0x1ee23a5c8430a3e 0x374440a474d9a2e) (w 0xb923a7c8431082 0x91c0d1475f89c2 0x30d41724761902e 0x1e4e395845a8edf))))) (q (q (q (q (w 0x20ba3cdc2470ddd 0x124c3af47b18dda 0x1e7c24986ec8f6f 0xcbc2c38b4c8f9f) (w 0x133c1198b468b0f 0x209440d89a517a6 0x132c5d3839a8fa3 0xc242c086190bda)) (q (w 0x8cc2c388170fa2 0x26945e98493099e 0xb92267c8251036 0x124c267882109d2) (w 0x124c3d8879f0f6e 0x124c17244cf8f3e 0x1e7c24986268b0f 0x65c1e04627905a))) (q (q (w 0xcbc52f82d904fe 0x2612313c627105e 0x206c41284ad044a 0x122440b882d0926) (w 0x133c31387cf105e 0x19b441044cf8f6e 0x1ec640a83f30c4f 0x1d0415d82231711)) (q (w 0x209c6a882730196 0xf7440a830f0f82 0x1df450781111052 0x20bc3cf87b10966) (w 0x1ec650784cf0222 0xd5a313c4e90c4d 0x206c41289a5095a 0x20543cf830f069a)))) (q (q (q (w 0x1f3c3d8434d899e 0xdec1ed434d869a 0x98c3f08d2c86af 0x15bc0f481e10b7a) (w 0x209c40687410872 0xf444e086fb0f82 0xdcc36684070e1a 0x206441187d90d72)) (q (w 0xe7424984cb08ea 0x20342b741e99052 0x10fc51383c51052 0x15dc1ab81e9070e) (w 0x13cc27788210906 0x1c3441784e109d2 0x20b420386ed05ca 0x2054249881b104a))) (q (q (w 0x7a63cf80fb099e 0x205c24986ed05a9 0x7a60f4879f069a 0x8da121c4f50485) (w 0x1bac121882f0c4e 0x12b4259882d072a 0x133c40a81e90efa 0x1e7c249881b104a)) (q (w 0x90e555846c83d3 0x12e41e6846308c9 0x13a441084e103d2 0x203405042638f3e) (w 0x208c1e886fb104e 0x20742ee81e900fe 0x207420b86ad0e06 0x13bc27988191046)))))) (q (q (q (q (w 0x1e7c24981d704c6 0xf42050c5870e2a 0x98e5e481e992b6 0xb5604a80970f85) (w 0x191a0e6c4270399 0x139c2ae434d811e 0x18bc3088d92873b 0x1ee442f8771050e)) (q (w 0x126444088c50fde 0xf6e1ca82e50d32 0x211a231c49905c9 0x1ee442f8273173e) (w 0x8bc6e7820908c6 0x6640c881970442 0x1c82232c50109c2 0x1dc44b884190456))) (q (q (w 0x243c203446d912e 0x16642ab8db10907 0x225c42f846d0846 0x11b40b78da288db) (w 0x6440cb881111a2 0x118c2c1828b00fe 0x1384145807f08ca 0x2e7a0b7c19912ce)) (q (w 0x166439885b11b9e 0x17140a783eb0176 0x5bc0d88a6d0b9a 0x65c14589670dee) (w 0x13f42c181990322 0x100408484bc82df 0x160c216819914da 0x5bc1b7837509fa)))) (q (q (q (w 0x75419b8b1a8213 0x4c1b783710642 0xfb451284c483ab 0x1fc0ea85b70d06) (w 0x13840b788830212 0x93c26c41098516 0x2d40c3416f8b62 0xa2c03f83bf0566)) (q (w 0x1fc24c83d112b6 0x24c31941d58516 0x1c2406c8c8f1002 0x28a442f884713be) (w 0x1fbc46b889711a2 0x1a8c1458881118a 0x75406086870cea 0x6c41458a0f00fe))) (q (q (w 0xc2437b816f084e 0x35fc5c785b7067e 0x160c084861f0516 0x15845fb85988213) (w 0x19a4104857902df 0x844128859509fa 0x4262c181990212 0x160c0cc816f12cd)) (w 0xb7c3210412 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1581239),(10,657604719695413264),(12,121510666362994),(13,3033037474736217297269997036726999103628779534),(14,8338910223695779127410),(18,16980582593),(20,335),(22,968376736503873600),(25,68915671629080378624761991),(26,896319142465953906),(28,869298094323687600),(29,107212048482320),(31,13318999609771288756258),(32,12282019961),(33,4381532852081048213366829793575056),(34,1135012669683376192),(35,1121499123834839191),(36,9298276030114096889970),(37,128103306305670),(38,75263971167721363864731762),(40,9003029041347177382002),(41,3367548648892260790728930442054176270729756678),(42,1382802750310584181911351040286974821047517218),(45,10536927248),(46,774704908217745549),(51,846779546564911218),(52,109412029908202684592807978),(54,3506368),(55,136351724028038),(56,134155586650226),(57,111831394220984981646622748),(58,12618117938602933084182),(59,103371200875430372879032342),(60,9187460449436949430387),(61,76472122120488911333630093),(62,76473745614130626738913456),(63,14362787926),(64,93696215596106098189680687),(65,138548935262296),(68,896334481541386894354491916330),(69,1121502422234423311),(70,12323406943609860775950),(77,8080637777418975797363),(79,134702188298408),(80,977381185167450166),(81,986406528176316550),(82,75264635300050911911919730),(89,7084369463005371957271),(90,117660629655616),(91,124258908258418),(92,109415830320294435230318634),(94,2398346977998698528794),(96,432),(97,7896071198111819104270),(98,12987642854854590390352),(99,9150404799263056519191),(100,139101174341789),(101,35737282355225),(108,11437373171306787553299),(110,12550840434),(111,102814606057614),(115,100616656593031),(116,139104932790350),(119,14429905043),(123,1139547609688113266),(126,311),(127,37783175096033157212422223),(128,4464472389545183354897),(131,7121258461298937946127),(132,1139531113858744375),(133,5756032738067560767504),(134,8043645170493577232410),(136,837769589873303595),(143,1139514067938369561),(144,986405977682436211),(147,1116979029653635192),(150,120410079993939),(157,14698373267),(159,9335079424828693086347),(164,104576326629737570555781146),(165,118207567519858),(166,5387097863744825712655),(167,1099002568590942322),(168,544999332760977464),(170,11806479192865622056977),(171,1139531665628430507),(172,118211594109078),(173,9334921799391759450227),(174,9335169523759611019379),(182,14563647580),(183,76473745668173822468571309),(184,11437526291493953937430),(186,292766414526455825),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,1540279456911474758),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,9150422813657874776121),(209,864754907847589938),(210,819734300173066255),(213,76473745672684019098738888),(214,544986136809275417),(216,120410953375858),(217,11275657350),(218,102816485367922),(219,12618117929805699014681),(221,846853145309220565352855535686),(222,11142671190110039826446),(226,100617193595030),(228,109962371203209),(229,76473561092630749182853276),(230,134155586125907),(231,1139547610090717298),(232,104580126996799920915529754),(235,23623041104),(236,1135024764311765072),(244,343),(246,12765664863547799822362),(247,11544125578),(248,12483649674),(250,15052993574142812373017),(251,1139531114798727325),(253,3166841946426044148030950735741819418986127386),(255,1558296054712582170),(258,8043744292016040181774),(259,1558296054712647706),(262,11879669898),(263,103367400792108542871592982),(264,1139547609687761010),(265,837770147146031219),(268,7158178972145177116786),(274,1116998272919207993),(276,1441187618913452080),(278,1441218405574451217),(281,819754100241612915),(283,23623073880),(284,139102919409821),(286,1139527816330846322),(289,8117553800061971415155),(294,111829881547431942942285874),(295,124255217016946),(296,139104933027954),(298,1017931725836279922),(299,1693419988130136120),(300,19109822912281631034617071769791774734),(301,102816619585650),(302,1558296054712647754),(303,102816350888050),(304,1116998272918601785),(305,517963990832963606),(306,120410819158130),(307,1932092074401251350),(308,134704335839346),(309,52174511276858908223245567086349860904),(313,35738087718941),(314,14020966716625669070901),(320,1711436585663037500),(322,981847947531182163),(323,15052993573043837698114),(324,23623073872),(328,1504253408134668358),(330,11437499272096421175318),(333,1711436585662906428),(334,2535548808413990249662267819008026),(335,66195625441946407068024947),(338,15052993573043099418649),(346,136905641074802),(347,11437526291494759424041),(351,31737992514565309171515449),(352,1139513522344116371),(354,842273745968218226),(356,9335043359741347110937),(357,1135026961186938955),(358,986406529451376754),(359,5132066192780362879432480383238258),(362,819735406262214710),(364,1117027412326383731),(365,9298280537014675341427),(366,136902151053427),(367,8043748772530420236403),(370,753752),(374,14362820694),(375,6174662673),(379,7084252335878412132379),(380,1017933926604423282),(394,11585118260682304167978),(400,139104597016749),(401,846779546229489707),(403,2515266397298923014271456770277404),(406,8389263389),(409,9335151504415446753448),(413,9298276030116244635762),(414,12987642871351694524560),(416,282280555386464868729455443995),(417,103916131229862),(419,626472923849592648565219623026),(420,119857237590104),(422,264946674421302480245042307089),(424,396360752975921222),(425,972895726676861066),(426,76473745506026091659526317),(427,136354006147224),(428,30790016974870),(429,842273746773524594),(430,1139534964968824946),(437,626472923923406661850783613042),(441,14794739153262386675778),(444,14832820437),(446,136903627808882),(448,7895855030277842845712),(453,1139544860909068498),(455,103375480398456633684475911),(457,9150449853955188408377),(458,413),(459,11806479223652350386231),(461,4362567728),(462,8389353552),(464,1441220608355999797),(468,940931153109909574209830920251),(469,1139516821147680944),(471,1630361895557636173),(472,63779392602162),(474,15637995654),(476,11437674910282462576655),(477,138553095594062),(478,9187577545778121031874),(479,66528238829624),(480,103366643826860),(481,9150449851753615007760),(483,2028466290842674116885172300431366),(486,120960977617100),(488,420),(489,9187505488183814619320),(490,120960977617035),(491,1135009371148263485),(492,13691871370),(493,41209962478257110161876953675025743916),(495,109416530913750071848165423),(499,6369444173129812637842476311650351),(500,562998336295469085),(501,1017933926738837618),(502,139102583791803),(503,486447589735653418),(504,416),(505,409863304178384925),(507,193522435842136),(508,1540279456911376406),(509,428),(510,12322888959833657434129),(511,1540279456911474710),(513,463919145969901590),(515,424),(517,9335115465721481019580),(518,1504246261309063182),(519,481935743771099215),(520,1504245711217672206),(525,124259646742642),(527,91283049803713766209626159),(532,76473745596115128382193778),(535,193522167382096),(537,136904835391622),(539,8120885328),(540,916177787583101432530488442964),(541,282280555275775397087943393298),(542,15906463915),(544,1589814654229102662),(545,1121520566459342962),(546,986407080079966322),(548,1139531664151781490),(549,990912328974655622),(550,12322906976431189925902),(551,74960559017599351705911430),(552,1121499123901980838),(553,842273745229897842),(554,56524034345510701504708722),(557,921139219441970303187357696050),(559,71335183601334722020909103),(563,111833682058645217116422194),(565,626472923923375135006473601138),(568,9334894774494520754291),(569,4243215057748501389391),(571,59822521210096064536819649945113616456),(573,1134992875118633051),(574,1558295504352788506),(575,58830449360938),(576,414379548592275504),(577,359),(579,1139541012618371282),(580,1139547059932209267),(582,75264192533143952200892568),(590,1441187618846318617),(596,2434136767347830231678982132613144),(598,8412692696941886718105),(600,9335070435223637811314),(602,68312389450507019835555954),(605,6863013036624933077107),(608,1017933926738862194),(609,138549002207256),(611,6863013045421294633075),(612,9335174021861613166706),(613,720976),(614,1121520564580032626),(617,5906227217),(618,7674615729923577430152),(619,100615448510550),(629,940939013525403961419945697309),(635,2515266406971510306941989988876316),(636,12618036865563303231567),(637,517946396431958042),(641,37782879758955350617096239),(642,58337570698438026057629811),(643,968376734759108743),(645,50583642456090),(646,6863013036624933150835),(648,68727262109756),(649,12987642871347533709399),(650,414381198463688733),(651,193522167414871),(652,12765628834750780792858),(653,34760565381070958293868591),(655,517972787932479526),(656,4612208486016304513072),(657,63779392733266),(658,96723216019005593306497079),(659,562985691509047338),(660,9298276030114432434290),(661,1139547610090455154),(664,1139531115805499549),(665,986407080079450226),(675,109412029908191688335450154),(676,968376736503914610),(685,1042382087290659613793833115686),(686,753744),(687,1621361843598065704),(690,626472923849565622568469332082),(691,136355079848104),(692,1540278906819895321),(693,139100771664029),(694,11437274089914821189654),(697,1135043460908097651),(702,1612345298226266150),(703,1139547057784463475),(706,127557107556497),(707,1777756),(708,9298145413631751454874),(709,2312442300355490579888528234397719),(710,1099002566443196530),(712,1121499123834757255),(714,1139547610761625714),(715,2312442301262406305528384630046738),(717,35738087784477),(718,93696068076206599713513494),(719,93696215650149293718151206),(724,74053569468954403721560179),(725,1139534962686836850),(726,76473708626048742719709299),(727,1896079222515712050),(729,986406527370879090),(730,32989308665882),(732,9298023770806375309376),(733,1139531114798792861),(735,297140974714950986839901093940),(736,13724936101522781667380),(737,1139540460647653546),(738,986406529921523826),(739,8412701704137785655410),(740,134152969150578),(741,13651572516919297294386),(744,105559290806289),(745,6369216404555770883881873751531547),(746,481918149437308975),(747,684613669787197518),(748,102814740168732),(749,1135043461982617780),(751,1121520564311597170),(753,1139547609687883890),(754,7896026203352466571403),(755,1441220604597854264),(756,8338910223695174844530),(757,950361788171845811),(759,684626314170916880),(762,7302553858654304744000000899833896),(763,6107562013),(765,517972787932512298),(767,544999332492271641),(769,26391433527334),(772,206716307021912),(773,1441187618644942865),(774,463901001410535438),(775,986372986695770134),(776,1441187618577784849),(777,8080637785666051260531),(778,986393881913376832),(784,76473708738656327737770163),(785,1139513522008572042),(786,35737819283481),(788,1585403418477985884),(789,972895730300936330),(790,6936818044912748806259),(791,175926223011888),(792,864754355071877158),(793,14351864145614343323654),(794,517946946456313882),(795,1012731670813146649329471389730),(796,14942159955973048975366),(797,14315123789751604543522),(798,15089887040847405711394),(799,3449143),(800,6863017558368784285811),(801,1134992874849968189),(802,3547451),(804,9150648024434629542056),(806,3514641),(807,846816881224440323224990384150),(808,2892057),(809,3514649),(810,3318043),(811,9150688560678224183411),(812,3514653),(813,8043483057952845250653),(814,6973707030560253460595),(815,14794739135668052885538),(816,14499591248083033849922),(817,139101174341747),(818,66527433523256),(819,35737886384145),(821,2398346971951317467174),(822,1139547059865100403),(823,414381199403401290),(824,463901001343385614),(825,414374601393823761),(826,3547439),(827,68727262249052),(828,963869287847886934),(829,563016481593065532),(830,68312278770055771986509938),(832,851280397144834163),(835,3547447),(836,517964540790104090),(837,8080637759277235257459),(838,6936818046562150465651),(839,103369872876489152425246799),(840,66524816007216),(841,14020088512500852293692),(842,4362534960),(843,130872972157190267312922638),(845,8120893520),(846,76473745587107379573063794),(847,1139547610493419634),(848,1103481976277581939),(849,3547457),(850,954879131560116373),(851,1666451723256750181),(852,1441187618846343197),(853,563013731203350588),(854,14942313105852063088706),(855,58034195288653183261827114),(856,15052993570294320398402),(857,80273610948710),(858,118761685926088),(859,128107601912018),(861,12766281925968196763674),(862,12765849518829103366203),(863,96723215973965195295293487),(864,9298280537012527595635),(865,3481935),(866,3514703),(867,123323420671525002253295682),(868,9298140883638609731611),(869,3187027),(871,118761685377159),(872,6899902032168378056819),(873,3383639),(874,981904029939548275),(875,15369388146),(876,3514711),(878,1026937277300359313),(879,3383643),(880,3416411),(881,3514715),(882,14020088509751536082989),(883,1121520566325100658),(884,136903627784345),(886,8389328925),(887,481917599077490714),(888,3514721),(889,80273610948714),(890,1139547609419292786),(891,227),(892,12323560027517237149743),(893,3449191),(894,864777448238817344),(895,8080511648040630501465),(899,56826413126651923451830359),(900,3800385095994014294027),(901,96722773211589328304087096),(902,3481963),(903,481918149437284378),(904,986407080079573106),(905,76171477238713925323776114),(909,7018253522754801600073995938955290),(910,4612167953620597448730),(911,35738154885145),(913,986406526230020210),(914,12323560068200509964302),(915,98967590600806),(916,66524816048183),(920,136355885326525),(922,968354193495605302),(923,11806479192865622130736),(924,8389353560),(925,972895728287670422),(927,819714511916679210),(928,517973337956999210),(929,136901480063090),(930,702624768486326300),(931,12322906976431257542670),(932,1504245711217238030),(933,837732757307605030),(934,104581233684353502224728123),(935,108205723864023092169228335),(938,7932942225992777425031),(939,9664340014),(943,1810520),(944,7084369443216041705531),(951,981886983817855034),(956,684627416971264024),(957,864776895597092923),(964,42884913291307),(969,990463861641951598581708652594),(973,4243233054552609906714),(974,8043645190834743615543),(987,1810649),(990,121510666248348),(991,1139516821147631786),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(1002,80273610948686),(1004,14315123807345938333762),(1006,981864992377716826),(1008,2454431560583041301546289728946210),(1012,702645112874147868),(1016,14161469587),(1018,1135006073687965820),(1020,1135044009792184435),(1021,102262299713594),(1023,1116992773280178230),(1024,64473683330876377718920003313610309666),(1026,1558361475721683018),(1029,1630361895557537869),(1030,100063276458038),(1033,91277847448039477437923375),(1052,1117010367815032890),(1141,102265117949968),(1144,136349643227225),(1145,100615380738099),(1147,3449209),(1148,4464634531777360658488),(1149,1117012018828288152),(1150,3481903),(1154,136903694753961),(1156,869297544769192109),(1159,3481959),(1160,777502514082242013876017578031),(1164,11142297321521979711530),(1169,118209782169742),(1170,11437526296992653131814),(1171,14161502355),(1174,118211527385238),(1179,1121523864993988761),(1182,1139513522008596634),(1183,963850593868234838),(1189,3416379),(1192,1134987379708313724),(1194,136903694672041),(1196,16980418780),(1197,3449175),(1199,1134992873239355453),(1200,68916852234211894783967389),(1203,9335079443522806939842),(1204,1117010367546597430),(1207,3416445),(1209,1121496924475826326),(1211,16980418748),(1214,3501372181545292233666771310758920959759302696),(1217,120409073827982),(1218,9335043359741414219832),(1220,102814740168794),(1221,14430003350),(1225,2892111),(1231,837755299443515453),(1234,9187505488733838868674),(1235,1134992875118403645),(1236,1139516821147566234),(1241,16711983288),(1242,819734300173066256),(1244,873799495061913738),(1248,3449203),(1250,4612208486566060294173),(1254,11142189240628413808657),(1256,102816283836554),(1257,2028404386284037923462673126735878),(1259,2170465435547780508135207559380998),(1260,12765664862997775466522),(1263,11142315338119445266446),(1265,981870487519322139),(1267,1116998267818156087),(1270,8389361752),(1271,7158178974346951868550),(1272,76471716269583697118838918),(1274,59485386955573298366970991795922845730),(1279,136351925076011),(1280,981847947598389338),(1286,11437445227251558113302),(1287,46),(1288,1135026965750415424),(1289,10335928343),(1290,13208332681418425950255),(1293,11806461178466844139537),(1296,136901546647641),(1299,76472970792326687528386754),(1300,1116992771199459367),(1302,139102986346675),(1308,11585073225236054728730),(1310,3416427),(1320,120409074057386),(1322,138553096110173),(1326,1139513521673158810),(1327,1139544860908855483),(1329,981863889644429391),(1330,864790096045736000),(1332,7084252354570109820987),(1333,118211594215559),(1335,118211594363033),(1336,118211594494102),(1337,120410617782426),(1339,117269494144196338226946082),(1341,105563384447004),(1343,1116998273120706712),(1344,7084387452663326171179),(1346,105560834596928),(1354,100617260548230),(1355,1558314196654440474),(1361,869297544030929050),(1363,139104059367485),(1381,68725584314442),(1382,1441220604597829661),(1384,120409141239986),(1388,68723839295536),(1397,193522167308361),(1404,1639378441399312428),(1406,11544125583),(1412,118761685926023),(1413,1121530462130856089),(1417,109413756493959),(1418,139104597278925),(1420,101167352135848),(1428,1062977069368320145),(1433,1121530461929537689),(1440,693636815651946630),(1444,981886983818403975),(1446,1139540462862344379),(1449,122105197422654854925770786),(1451,1117012562409136157),(1452,995415378779332754),(1455,76472970792326687394119834),(1461,120960977551547),(1468,136905572950073),(1472,972895730301067417),(1475,9335079443521531822237),(1476,37480722140563735033741346),(1479,139104597278893),(1483,13355924648406880313355),(1487,120409141239978),(1491,129757941997617),(1492,12322888959833657188366),(1506,9187505488733100589209),(1508,12618090910408166268950),(1509,120410617757883),(1511,29922832695026112912244742),(1512,1139547610493149365),(1529,74960116241692341310070841),(1536,981904030141407378),(1542,94905289007702009469853725),(1544,1121523865061097589),(1546,1950085030084952078),(1549,6899906535768877908119),(1551,1116978479696125980),(1555,1117012564556595289),(1563,981902926401323098),(1567,118207634554904),(1568,203417369329699),(1570,9335151499467107565724),(1576,14942425704639981224002),(1577,15369437304),(1580,11437499272096421175334),(1586,128107534688406),(1588,120410617364618),(1589,968374534997622918),(1592,118210855911559),(1597,15053106169082238533698),(1598,1139513522210095274),(1600,6174736449),(1607,175926223011896),(1608,13355929156955920621615),(1613,125906430140503),(1614,136353804386393),(1616,981890282352779328),(1619,117657945448526),(1630,120406858768467),(1632,13208386729564038815782),(1634,138548129792081),(1635,85771571306524),(1636,76472970648196653763477643),(1641,138546787311687),(1643,101167351849095),(1644,873798944500670602),(1651,127558181560496),(1654,13355924648408021327914),(1656,1135009369000632363),(1657,139102986281117),(1662,8412557571359201657000),(1663,9150553451042148909206),(1675,1558295504352665629),(1677,1026919682631098536),(1678,98967590600782),(1679,100060793004071),(1680,66497856833793073716871316),(1681,6863017558368784269427),(1682,79171682967631),(1685,76169411027718040785748122),(1696,11878801464),(1699,960671695881713977011655163933),(1701,84672462856331),(1704,4362567736),(1705,110025605586145804856688682),(1707,4036603678768488501333539082732380446903304226),(1710,108202661326189092844003375),(1711,1116971878398484496),(1714,119852807888913),(1716,963872585039945786),(1717,9187577548526832779416),(1719,1139547609419391129),(1722,76472970760795992041685149),(1723,1121496924475826199),(1724,1026919683100909713),(1725,15369650290),(1727,139102986395821),(1731,864770297587687439),(1735,15052993575241854238749),(1752,108202698242195238399959087),(1753,13208332681419566997542),(1765,1139531116342124698),(1767,1026919682966642856),(1768,108203104088588605979025455),(1771,106111194562666),(1774,963856092365529116),(1777,1116994970222714923),(1778,648550785088839696),(1779,777502516148421481818412220463),(1782,101167352037529),(1784,136349978918928),(1785,76473745533047689356681368),(1788,1116994972370542650),(1792,105563652882448),(1793,1135043455740772441),(1794,1135043456009175133),(1807,968389380955103382),(1810,9298203962626064908460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d431a811509bd 0xcdc0b7836f06da 0x5be08483210612 0x1b3438084770871) (w 0x202c22b83730cc2 0x1bec4e0870d0a46 0x101c29782e5074a 0x21ec43b855d07a2)) (q (w 0x7562ee836110e2 0x17f43ae82ab0e15 0x16641188dcf0416 0x65c2ae84130832) (w 0x1a8c2b081990322 0x259c074820b8182 0x13840b785b703aa 0x198c2c18199097e))) (q (q (w 0x124c11b416f8212 0xe5437584e102de 0x7562118b2882df 0x20d426e81150c69) (w 0x2d7a190c36f06da 0x18d42d28115084e 0x1584507874f048e 0x16dc0cc828b0aae)) (q (w 0xc841e889c10df6 0x160c30f8309171e 0xdce084816f1afe 0x1d8431785d508bd) (w 0xe6a1bac28b048e 0xdd4418875b0456 0xdcc2cc86dd141e 0x173c06086a30642)))) (q (q (q (w 0x2e3c18482090b6e 0x6640b7861f1afe 0x5be08486630b06 0x20c4104c3931aa1) (w 0x216c04088cc8643 0x91c17885d513fe 0x30434386450642 0xc24331828b141e)) (q (w 0x4240b7857f066e 0x4261598c8e8103 0x5720b7c3450afd 0x19220aec197066e) (w 0xc8628487bd0842 0x7521b9c5d50ba5 0x91c2d743758ac2 0x21dc41a852f07a2))) (q (q (w 0x160c105440190f6 0x11fa105c0e9004a 0x146429781150646 0x21dc20082330796) (w 0x2e1c009886d10f6 0x1b8430d85b70416 0x6640cb828b07e2 0x2041a285830b2a)) (q (w 0x161c0748cf309c2 0x2342074ccf309c2 0x5ba105c8471026 0x6403f416f81d2) (w 0x13841ca86eb0a2e 0xd142c1816f0c3e 0x1fa191c28b0102 0x225c00c85571b62))))) (q (q (q (q (w 0xc9a0eac28b03aa 0x8ac30882ad1026 0x75435f87710c16 0xf4435186750df6) (w 0x235c4688d750182 0x23143f7888310be 0xa2c3008a0f0646 0x50404081f30332)) (q (w 0x5bc30f823d01d2 0x1d72074c3450b06 0x324074416f8ba2 0x3a61bb85088193) (w 0x3a43de840b0c91 0x64430f861b08de 0xcfc11780250b06 0x22d2074c0c90102))) (q (q (w 0x2d5c3dc41d58e9a 0x20da117c55d086e 0x8f642787a90b36 0x1cac38285f508b5) (w 0xab4157865f0c7a 0x33b410b82588647 0x187c2708837141e 0xc8c34a8d510612)) (q (w 0x20cc3e288431076 0x160c0f98601107a 0x1c341e889c10df6 0x27d219fc081080e) (w 0x15f40d48345844e 0x7cc34a8a0f0352 0x15f21bbc3d10df6 0x8fc1bb8323051a)))) (q (q (q (w 0x186c2db85a302f6 0x7cc300833f066e 0xf444e086fb0b06 0x17b40d586b6867f) (w 0x180c22f85610357 0x11c438381db00fe 0x16dc2e78a0f0352 0xcdc30f861b09c2)) (q (w 0xcfc29787fb1162 0x2042ee85830516 0x33b40ed862c867f 0xcdc297884f10b6) (w 0xcfc429883110b6 0x101c38681970516 0x20c219fc08101d2 0x5741c983091aa2))) (q (q (w 0x1fa0aec5830afe 0x1b7438385990356 0x3504333876b06ea 0x138445788770332) (w 0x186c2e785b70c3e 0x1fa0d5c3370b06 0x103c21382850dd2 0xac43c78891115e)) (q (w 0x187c2708a0f0356 0x21044668859066e 0x160c145815d067e 0x18d20aec08101d2) (w 0x278c3d98859061e 0x22ac50083228357 0xbc4159811d02f2 0x180418786a91472)))))) (q (q (q (q (q (w 0x1914351824703e6 0xf444e086fb0182 0x324074815d0356 0x16dc3b042858102) (w 0x47431a83090c36 0x160c145828510a6 0xa160ae808101d2 0x1ca19fc52f0f69)) (q (w 0x1ce2c1861b0b6e 0x3544159833f0645 0x1e8c3d780730612 0x27040d582850f32) (w 0x57412383d10df6 0x3a406481f30c02 0xbdc42940738102 0x1ee408e88b482bb))) (q (q (w 0xb9424980a48357 0x138412882858dee 0x1ca40d542f78422 0x204145815d05ee) (w 0xba403980e90192 0x216c4f38d508357 0x6ac0748a0f0e1e 0x94417482848357)) (q (w 0xa2c0d5821109c2 0x8c419041ab80e6 0xcdc30f875d0836 0x6444188ca10ba2) (w 0xe6a108c6f70b06 0x159c2848ce70442 0x822142c7bd0836 0x1bdc10882851afe)))) (q (q (q (w 0x32404081910516 0x6ae0d5807301d2 0xbda104c3db00fd 0xa2c0d58595066e) (w 0x8120d5c0730b06 0x822108c84f1b0e 0xf7427081f30032 0x3a4118828b0442)) (q (w 0x11bc28483f50c92 0x2043de81910c36 0xc242ca80c90c3e 0x1ce03985830356) (w 0xc2415782270451 0x8fc12482ff13ae 0x171a040c1db0476 0x12d41f5824f0176))) (q (q (w 0xc0c2d9820c8177 0x54415582250756 0x269441687310676 0x16dc40d8493095a) (w 0xbe441280bb029e 0x13642708a730dee 0x35e405340c98362 0x3a641284190eb2)) (q (w 0x18407484410511 0xe241db881d00ca 0x32429984450f86 0xe1c27083c50b8a) (w 0xbe426c82cd14e6 0x97c26081b11036 0x209437b80bb07d6 0x209409c80ba80c3))))) (q (q (q (q (w 0x282030c6f700c2 0x132c20c875902c6 0xb62050c81d0926 0x27041e840c98be2) (w 0x5463af898481d3 0xfea0c8c2c30ccd 0x1a8c11441ab84ce 0x4dc3e341f38182)) (q (w 0x29a443041338266 0x3fc447420987ae 0x10c43fa87270a5e 0x66c0cc8679115a) (w 0x14fc2a2858d032a 0x7ce15581f281ff 0x13e414982ab1935 0x223c31f895b0352))) (q (q (w 0x19e41e88a0f0e4e 0x53c11d8427104a 0x66c36b8d7b0b1a 0x6642a281950a7e) (w 0x15d42048670841b 0xd2c09786d103b6 0x6a4119851f0782 0x283c0cc819b0516)) (q (w 0xfc451e88bf0a5e 0xc241558d508453 0x65453283c11632 0x3202127c1990336) (w 0xf3416d84e10926 0x169c2d184270ae6 0x8a4412824f0476 0x4ec29783d11382)))) (q (q (q (w 0xe0c45f8727111e 0x8345328541070a 0x8360cd8199032a 0x146404381151245) (w 0x14d407f888f04b2 0x22b4273886f0fbe 0x6640ca87f5041a 0x22fc1f886e10336)) (q (w 0x8c040808881ff 0xa5c45f852f0a3e 0x3fc41281a90526 0x654532886f0a6a) (w 0x283c106819b0332 0xfc451e83d10c7e 0x20645d83950d32 0x26cc5f980ff1175))) (q (q (w 0x65453280810556 0x314a040c19b0332 0x18fc14989250556 0x283c39381a907a2) (w 0x6640cd819514ca 0x1b5c2c6823b104a 0x2062a2853f0102 0x66453281f30c81)) (q (w 0x149a07fc19b032a 0x3fc0f9c6d70476 0x29941888503104a 0x7940cc819b032a) (w 0x299207fca0f107e 0x6640cd819503e6 0x48a0f9c83f03ca 0x2d4c2c486550282))))))) (q (q (q (q (q (q (w 0xf1402c83cb0112 0x28f40578241022a 0xfc42ea870f08fe 0x79407f81f30a5e) (w 0x283c45f8727111e 0x1fd4040883f0622 0x29943ef85350706 0x1660cc819b032a)) (q (w 0x15041cd8ba70ab9 0x256427083090a86 0x654532805912ee 0x183202cc1990336) (w 0x109404785990442 0x15041c1837f0ed2 0x16400888250a86 0x66c0cc81950e4e))) (q (q (w 0x223c02c816b1012 0x20621b885e80b3 0x22610483d71061 0x24da057c1d5108d) (w 0x69460a40ff8ac6 0xe1a091c6030182 0x1644b3419580b2 0x3602c800c8333)) (q (w 0x2692003c059000d 0x164235419b80b2 0x75602c8428834b 0x289a0f9c0591789) (w 0x1645af420980b2 0x8a602c8cfc841b 0x171a019c0590065 0x16468d424f80b2)))) (q (q (q (w 0x99e02c8cc884bf 0x1b72142c0591af1 0x1644b042d980b2 0x4fe02c813e85b7) (w 0xdaa17bc05907a5 0x16416742f980b2 0x16602c80ba859f 0x175431983131a8d)) (q (w 0x1e6c123811b022e 0x5c205dc1a1034e 0xcc228417181ae 0x11fa019c197058e) (w 0xda41b28a0f03ca 0x7a40c341a19066 0x7a60148410834f 0x6a4190c4830aa9))) (q (q (w 0x21d41b483630ffa 0xd9c1b28aca8677 0x3a607485a6867f 0x69e1b38363034d) (w 0x6ac3c18d771101 0xd8c0d3849b0932 0xcec40c825b06ce 0x66403d83cc8357)) (q (w 0xa144428413014e 0x43c0b983e906a2 0x218c15482ab04f2 0xac0188b130f4a) (w 0x4ac24983b3006e 0x1c4424880a30272 0xd8c0d880f5049e 0x44425836106ca))))) (q (q (q (q (w 0x68203dc33b1032 0x1ec43388790356 0x28e0d0887880f7 0x1e94051825b1279) (w 0x97423e84e9022a 0xd9c1b2806d0dc6 0x206403d886b0022 0x2c540cd40a38676)) (q (w 0xea20d0c25101ee 0xcfc44241ab8926 0x1ee03d886b0146 0x1ec1b3836901d1) (w 0x38c4b9807b8476 0x126424d88810f06 0x28e19d8819034e 0x21d41b483630641))) (q (q (w 0x3d403d82a9033e 0xcec40c80a310ce 0x28e28783cc80f7 0x11fa074c5b716f1) (w 0x2a9c38741a7950a 0x12fc3d1815d0a2a 0x10442a689de82bb 0x57413cc1631b0e)) (q (w 0xfbc36286750aee 0x216403680c108fe 0x6820aec3cb03ca 0x19d413c41a18032) (w 0x1b4060847f0d8a 0x21640ae88610d5e 0x2f3a0aec3cb03ca 0x164400342798382)))) (q (q (q (w 0x43608688508643 0x57a19dc4150511 0x28b4119433f812e 0xd4625382e48697) (w 0xd86245846919fd 0x1eea1b1c6f70ac9 0x89c5c4436582c6 0x58c5a041fd83fa)) (q (w 0x3ac092800b000a 0x88c136863c824b 0x7d41ac8d510196 0xd9e03d82b10c4a) (w 0x1ec04980910c65 0xdae1698dec86d3 0x144a019c0330641 0x16dc038432182c2))) (q (q (w 0x36cc3f143758476 0x17ba0bec17702fa 0xdde0ec80830832 0x75a1bfc499085d) (w 0xe1620c83838936 0x8a6003822918f9 0x18bc64781bf04d5 0xb9a135c6a30c8a)) (q (w 0x5c21c3c52b0b56 0x1ec4eb43938352 0xede03d86388767 0x13da000c07b0001) (w 0x1ec35643d380f6 0xf6e03d87d887af 0x18ca1f7c07b0d61 0x1ec2df440180f6)))))) (q (q (q (q (q (w 0x108603d87e08823 0x14a211c07b18a1 0x1ec63d405380f6 0x10a603d89d2884b) (w 0xa92216c07b1b1d 0x1ec25442a580f6 0xa1e03d8286885f 0x1b1a0fdc07b03f5)) (q (w 0x1ec12c443980f6 0x7d603d81f484b3 0xa7215fc07b057d 0x1ec02a429d80f6) (w 0x1ee03d80ba80ab 0xafa05dc2830191 0x4428240c98a72 0xafe00883468507))) (q (q (w 0x113a033c29f00cd 0xcbc0ad429f8022 0x210c1cb88d682b7 0xd1e46c882910b6) (w 0x1db44da851f0ed5 0x11160d884d88883 0x162227c40107b5 0xfcc1b2445784aa)) (q (w 0xfce2418cc086cb 0x283a1f0c3e10ab9 0xa6454802907fa 0x95e159859d04ad) (w 0x73222fc5e70ee5 0xf3c5cb41cd8b6e 0xbc402b82f2879f 0xbce540885a80af)))) (q (q (q (w 0xa62231cbcb10d9 0x6a41dc4465819e 0x283c1e8863f0ce2 0x2dc3e1823b05fa) (w 0xdbc0c281db08aa 0x1d0205bc6b30302 0xf2c23143b980aa 0x1bcc29785750faa)) (q (w 0x101c386836d06de 0x76c0c080b70d66 0x12541e340b783e2 0xc9414e839a83e3) (w 0x7a61c681e8853b 0x10321e3c3a5085d 0xfec362841507c2 0x10360cf863087c3))) (q (q (w 0x122217c4b31add 0x1242024c1850306 0x6520c2c48f0daa 0x52a22ac98b14e2) (w 0x63c02440e181c2 0x33c2b68c3e8297 0x11a61b4863a88c7 0x12c2fe81d30919)) (q (w 0xfe41cf81d68097 0x74e2788425050e 0x1db21cfc1650f69 0x375c196841902d6) (w 0x224c2ee81650f6a 0x46c0f182f487f3 0x297c08f88430612 0x10b446c894b0002))))) (q (q (q (q (w 0xfc41d385b709c2 0x17fc33282e50dda 0x283c45e87e70d36 0xfe446b84a70572) (w 0x20a406880d5073e 0x3560b487910022 0x1cb42e0826f06b1 0x1944082411b87ae)) (q (w 0x46c1d383ad03ae 0x35425382b90cca 0x5a43c883f911ae 0x13bc45e80111052) (w 0x17fc1cf84f509e6 0x1e441fc88d7094e 0xb94008882902d2 0x1e441fc88d7094e))) (q (q (w 0xd4446b410582d2 0x46e0b4879107f2 0x40c0a181471471 0x1a1433f86531296) (w 0xcbc08f4103852a 0x13d446c81031086 0xe7c06a81050236 0xfe446b82b9094e)) (q (w 0x4441481690f22 0x7c010851e81ab 0x8609e8266803f 0x22d2081c3110e3d) (w 0x11cc41341059792 0x354208dc81d1042 0xb0c17283bf0c0e 0x50e2018858827b)))) (q (q (q (w 0x18fc4ad825707fd 0x994373414791ee 0x6ec36583da83af 0x1b0c14884ed082e) (w 0x101c17284cb12b6 0x98c03b41e387a2 0xf4406b895b00ef 0x51c082411b8236)) (q (w 0x4164ad864f12b6 0x87a0a3c47314c5 0x9aa0bbc17902ee 0x794060821f8446) (w 0x231212bc31115b2 0x10140ff42638c12 0xb0c35442678aba 0xa5641c83f68523))) (q (q (w 0xae6060821f15b1 0xb0e0c484e307ad 0xa221cfc63d050d 0x10e21d3c41509e2) (w 0xaec31e82a5854a 0x13d433d43ad874e 0xfe642487a10112 0x10e2202c2870871)) (q (w 0xe9c57583ef093e 0xf142a386ee87df 0x7941068209022a 0xc243874209884e) (w 0x11ae2968070884b 0x1b942bd85b70ae2 0x79413541e183c2 0x1af4458446d8446)))))))) (q (q (q (q (q (q (q (w 0x22d40a4889688df 0x5260378041022a 0x18f41eb842d0675 0x1dca0c4c31d0312) (w 0xbac6a940298052 0x18f438c872f08b6 0xf444e0830b061a 0x7040dc83f28677)) (q (w 0x14bc6a886950676 0x14bc0f28d568373 0x1ed43d987990f5e 0x127c1eb871687e7) (w 0xb9440583a515f2 0x92c000445b8aba 0x11de37b805888e3 0xfec37184e904cd))) (q (q (w 0x145c09684f884cf 0xa02096c0410dfe 0x7a2140c53d0a76 0x774161447d8796) (w 0x1f205ec0bd0902 0x12ac35a407d8ac2 0x12bc3fc41dd887e 0xa1c1d488c88587)) (q (w 0x1cf434c82e50926 0x6941de43a9872a 0x1ada0d2c1b104a2 0x234a17bc5fd05ee) (w 0x13ac3d444818a4e 0xad459944839126 0x12462eb8896856b 0x25bc370894b0905)))) (q (q (q (w 0x14e429b85508907 0x222c24188988953 0x15602a8a148907 0x794409809d0ce1) (w 0x20ec14a8848813b 0x15602a8c90852b 0xc5c08b846913bd 0x17543cd807b0626)) (q (w 0x1ee0608675048e 0x45e44b83bb0a2d 0x1dba189c2210245 0x120c41b43179bf2) (w 0x78e39c81e28777 0x283c3cd81450ba9 0x1bb4510829a88d3 0xe5439e84f50636))) (q (q (w 0x309c2138d168907 0x124c64e80590cfa 0x14ac2f581ce8957 0x20c1bb8ca6895b) (w 0x1bb2257c2ed06ef 0x12d642487a11bf2 0x1dcc3a984eb0ecd 0x20dc6fc84d28973)) (q (w 0x134c3d444bf8eb6 0x11a2262c753183e 0x1bc431480d5048e 0x9426284bf07f6) (w 0x11a60b4816b02ca 0x133e2b4868f0f0d 0x187c08a84250ead 0x133c213848709b2))))) (q (q (q (q (w 0x132c1a4805905da 0x12fc26284690956 0x1b8c378862909c2 0x35400883fb0db2) (w 0x5940b581690dee 0x10641964425804a 0x21243ad87a1106e 0x380c27a862888d3)) (q (w 0x1ad2243c083098a 0x14bc16185a7084e 0x12ae24987b31bba 0xc6c0a28cc50ab9) (w 0x30432284fb05e2 0x7945074145848e 0x91c0a284aa8637 0x5161e889c10106))) (q (q (w 0x295425c82ef0775 0x1cf4060864507e2 0x12ba1ddc469072a 0xc6c0a283bb00b2) (w 0x1b8c3788469090e 0x5ac0b2842507f6 0x35400886f702d2 0xfec3788486828b)) (q (w 0x5c42a586648637 0x109c3474171836e 0xeee2b08194836f 0xc640f0823b0ba9) (w 0x129c012882c83c3 0x20740b4877d09a6 0x440a2816b0eb2 0x94196882e804b)))) (q (q (q (w 0x207420c81650f3e 0x440a2816b0eb2 0x5160b18088804b 0xa4a0ddc6cb0375) (w 0x12440b8431986ea 0x1b6406086870f0e 0xc242f1417187f6 0x36c029432d89c2)) (q (w 0x246414c80d902f2 0x168a0bcc2eb0352 0x3042175c53d0a6e 0x109c2a983b10aae) (w 0x33c247848b0712 0x1bec06086870532 0x38043d1437587a2 0xdd62598374884b))) (q (q (w 0x1a6427381ab0e71 0x5e20d5c3950e7a 0x1a5448c8271055e 0x30434386750736) (w 0xad41dd85fc82f3 0x7740ca41f383e6 0x5ba0cac19b0ff2 0x420241dd808a)) (q (w 0x9c61d380d901b6 0x1e521ddc66708bd 0xf9c39b440581ae 0xc4435186870c8a) (w 0xefc343831887cf 0x9243c943198182 0x316222fc3b30cbe 0x17540d48813069e)))))) (q (q (q (q (q (w 0x7942408469848e 0x59c2924481848e 0x213c03d8a7a8923 0x1a1c15b88550f92) (w 0x20c4123885f0182 0x1ee012885b141e 0x89462c81a910b1 0x1a1c418828b00f6)) (q (w 0x1ee0128a0f0182 0x214c42d815d109d 0x283c418828b08ee 0x1d7215bc02500f6) (w 0x10dc42c809d02ce 0x20c414582b700fe 0x283c060867510be 0xc6215bc02510b6))) (q (q (w 0x129c37b88590352 0xadc11287810633 0x283c42f828b00f6 0x6a42cf407b804a) (w 0x1f1441e8841064e 0x31640b189b4856f 0x199c300828b056e 0x30434382b31aa2)) (q (w 0x283c34882270446 0x1d0215bc14100f6 0x8c21683b308b6 0x2ac11f863d0ab2) (w 0x1fec3d0874f0e96 0x24943e2883d1086 0x267c0d48c59052e 0x1a1c1598d510516)))) (q (q (q (w 0x28f41e886fb0182 0x1a44113822307e2 0x20f40c487a08767 0xadc1d941898f8a) (w 0xade03d8a0f0c02 0x1d8c3b383df0c3d 0x58c02c80190eda 0x5421d9ca0f0516)) (q (w 0xecc03f83df8932 0xfc451e828b0dee 0x199c15b88eb0612 0x1ec1598d51141e) (w 0x116e1b489de8767 0x2ac0bd826d14ee 0x249429c818908de 0x156c11e8427052e))) (q (q (w 0x267c23b867d0352 0x1b8c6a883d10dee 0x1a1c33a806d0de2 0x1a4411382230182) (w 0x128c24f8493141e 0xecc1ef807f02a2 0xa2c03d82b3004a 0x8ac6f840ab856e)) (q (w 0x1ee418784908313 0x82c11587710312 0x235c423807b004a 0x19d41ca8699141e) (w 0x116a03dc0ab0182 0x175453b8245051a 0xab406086750736 0x324411d846a8157))))) (q (q (q (q (w 0x186418485770baa 0x8fc19341898c3a 0xfe01f855e8417 0xa4c0fc82270415) (w 0x3043438d510d2a 0x77c111891883f3 0x7e418e83448417 0x1fec1918d510d2a)) (q (w 0x20f43e285dd0c02 0xf444e086fb0352 0x1ec06086750416 0x210c01288311082) (w 0x2943db8a2c83f3 0x296128852b095a 0x1ec14586f703f2 0x6860d281a083f3))) (q (q (w 0x1520d2c1f9141d 0x216454281e50352 0x28f437d87c910b6 0x270412382eb07e2) (w 0x58c3d9405587a2 0x199c35481a90ed6 0x1a1c1ca869918b2 0x69450780550182)) (q (w 0x15a0fcc0250c02 0x3640bc8401069e 0x20041ba807f01b6 0x11a414c87e70f22) (w 0x1a1c33a828b0352 0x91c17580c10c8a 0xac415583d11382 0x17540b0899e80af)))) (q (q (q (w 0xac402b88cd0f1e 0x94123805503f2 0x283c03d81a50c02 0x1ec14586f7014a) (w 0x216c3af818880f7 0x68a052c3f1147a 0xfe20bcc85f0b72 0x20c44238a1b11d6)) (q (w 0x5e20d2c07b004a 0x283c0d282470902 0x1a641458025068e 0x3043438675072a) (w 0xc7c1a241a580f6 0xe5434c8c8f0d2a 0x27d20fcc3d10df6 0x82c0fc82ad055e))) (q (q (w 0x1fec42088490352 0x1f1441e88431062 0x1bec0608675004a 0x32420fcc07b07a2) (w 0x2a1402a85d50c0a 0xfc451e885b0346 0x15c1f34055848e 0x15424088d9119a)) (q (w 0x6942ee8a0f03f2 0x9406086750d0e 0x5143ad405580f6 0x20c44238a1b0212) (w 0x162a02bc07b004a 0xa4c14b831f044e 0xe5434c8c8f0d2a 0x20ea0d1c0c10d0e))))))) (q (q (q (q (q (q (w 0x1fc2db80590a22 0x10e424982870bf2 0x1bac37b828b106e 0xf7415682af0c7a) (w 0x20d4158877f03e6 0x19d410581a30556 0x21040d488430182 0x20f401288311092)) (q (w 0x283c02b80550f8a 0x15e03d83950d32 0x6f441b808f11d5 0xa2c02b8089069e) (w 0x20f442481a90346 0x19d4507820b00aa 0x20c4420807b0182 0x15e3e28843004a))) (q (q (w 0x10920d2c38d03c5 0x214c1ce8c0d013a 0x35740498278813b 0x36442787091b62) (w 0xa2c02c81e100fe 0x1a1c1ca873d0dee 0xfc451e83d10df6 0xc540d486751026)) (q (w 0x19c443080c10c8a 0x216402b885b03ca 0x154507807b004a 0x21644308645013a) (w 0x283c02b802510b6 0x27603d80c10cea 0x4241c984c30111 0x30434388d311be)))) (q (q (q (w 0x941ca8699013a 0x16403f8a0f00f6 0x6f614580550dee 0x40c35f81670f29) (w 0x2740de8311072e 0x15c14583950d32 0x5143b94103941e 0x27446f8a1b0212)) (q (w 0x1ec01283950d32 0x58c6f34109941e 0x42418883970d7e 0xe5434c828b0206) (w 0x15c03d80c10c8a 0xa4a081c09d141e 0x24c1b484291002 0x1fc06c88990e12))) (q (q (w 0x15437b828b00b2 0x6a446487f30d0e 0x236440982270416 0x274060867500ae) (w 0x1ec67888d30ce2 0xd9445b40d9941e 0x204c115877301b2 0x19d446c8cf111a6)) (q (w 0x283c02b807b0182 0x74c1d440d9813a 0x6a41d3870904e2 0x1f9c46688930c7a) (w 0x1b6406086870dd6 0x1cf4188828107f6 0xab456c82270446 0x4261ca86990bce))))) (q (q (q (q (w 0x1c42db81d30535 0x5ec11d828f0c7a 0x16403f81090baa 0x1b6437586f70516) (w 0xa0402a810307f6 0x89c111873d0622 0x179c1568a0f15b2 0x1ec1ca869901b2)) (q (w 0x22c202ac09d00ae 0x6ac44540598356 0x17540bd80ab00e3 0xa042f3805500b2) (w 0x1a6408180d90622 0x283c02b83950e7a 0x2c428c4055813a 0x2d2202bc40f0876))) (q (q (w 0x1ee078833f02c6 0x84a04ec02505e5 0x38c34b40ab833e 0x17dc0fd82368163) (w 0x9cc35484e9023a 0xfec3788659061e 0x1ee406cc3950d32 0x23143f788b5024e)) (q (w 0x1a5a081c04100de 0x2d6407b41098456 0x16446c40f79802 0x47618882b880b3) (w 0x136c22380650e69 0x20da093c199041a 0xda41ed41458f12 0x4de09b8d4a837b)))) (q (q (q (w 0x74e44b82c90f0d 0x7863ee820f0fa9 0x61416f8037098d 0x2d4a0fcc0f501de) (w 0xe8418886930846 0x18f421641fb95b2 0x3fc39d82a6841b 0xeb211ec2d30966)) (q (w 0x91656c85e70446 0xcf2123c3a70549 0x106421b426d8dd6 0x235c449876d04e3) (w 0x9cc15e81fc84f3 0x208411c879f0d52 0x15d403483e3078a 0x203441481111922))) (q (q (w 0x1c3457581fb105e 0x101c34c86eb0e7a 0x2074413882d072a 0x205c40a87c11046) (w 0x9120fdc055004a 0x225c3ca88df0196 0x211c462885f0fde 0xa36286815e850f)) (q (w 0xebc277824b089d 0x1bbc5758351079e 0x1e0454287a310b6 0x20c43e48855109e) (w 0x1c34012806d0de2 0xa443c8424b880e 0x542147c8430f6a 0xfca148c19d1bf2)))))) (q (q (q (q (q (w 0xc3418787750196 0xa44377870f0482 0xcfc08a824b051e 0x10400b80f102c6) (w 0x101c38683950d32 0x7f431742a58c02 0x12742ba833b0792 0x378c29787410196)) (q (w 0x225c468879511ae 0x211c462885f0fde 0x1a640128601054a 0x59c203870d072a) (w 0x92c387828e854b 0xcfc04484b5022a 0x10400b80f102c6 0xa1c1ca8699004a))) (q (q (w 0x1b43788167054a 0x92e1ca8699004a 0x361c42d80ab13bd 0x6a055c0251062) (w 0x273410e869b057a 0x8ac20c8667045a 0x20f441b875b011e 0x1a64012806d0c9a)) (q (w 0xa1e0608675072a 0xa3e3b681750f69 0x5d63b181750f51 0xc3c35488f305e1) (w 0x7940ba89cd0ea6 0x19d41ca8699051e 0xa1a0bac0c10c8a 0x2ac0ba84bf01f6)))) (q (q (q (w 0xc07883d90472 0x92c06086750082 0x217a055c66d03f6 0x11c2143c025083e) (w 0x5e442d83ef079e 0x21544278861150a 0x1c3401288310f92 0x58425f4179880e)) (q (w 0xa32147c02507f2 0x5e414781750256 0x2ac002801701e2 0x19d412582870082) (w 0x9403680c10de2 0x235a055ca0f03f6 0x7e417680410292 0x1ec012806d0dc6))) (q (q (w 0x94108406d83f6 0x1e1c0c887628293 0x51e0a38d2482eb 0x5240a3816102e9) (w 0xa1c24c84370692 0xbb4060867500da 0x283c0fd80ab03f2 0x2ae1eb8b5280db)) (q (w 0x216a0a3c167062d 0x3d4263819f13be 0x182a0a4c0251062 0xeea0bac75b033a) (w 0x11f20bcc3950d32 0x20ec4208843011e 0x2c20c8c8370eb6 0x1d6c0ba808f0456))))) (q (q (q (q (w 0xe143ae40b1906e 0x5d6012884f0f02 0x1e1c3a88ba90f1d 0x1e2c107878e83f7) (w 0x1b6403b420f8f0e 0x7f41cd407787f6 0x324419d857507c6 0x91440688290222)) (q (w 0x5843be80cb093a 0x101c34c86eb0e1a 0x9440b85dd072a 0x1b441187c1102a) (w 0x9165078055103a 0x92e09280f50975 0x1de4359849b0805 0x10ac1e9428d8faa))) (q (q (w 0xffc20e815507ca 0x1d8c17284cb1792 0x1a6441b888d194e 0x1bac0ba83fb0db2) (w 0xe02147c2ed072a 0xe0c0fd42a58bde 0xa3c152808f0832 0xe54375814102c6)) (q (w 0x33c17684070d86 0x58412581250976 0x2f20fdca0f048a 0x107406984e500a6) (w 0x132c065849d0456 0x1d8c147888b05ca 0x20dc3e98ca70f0e 0x5d406086750d32)))) (q (q (q (w 0x1a9c17683950dd6 0x1d9a029c3d11382 0x2f63b585ef08e6 0x34e05e808f0211) (w 0xbb4375817500a6 0x4ac0fc83950182 0x67c0af8161022a 0x3c40b182130a1a)) (q (w 0x91409281fb002e 0x1ed200bc141141e 0x8242d040538372 0x1584417880d1052) (w 0x17e42fe84830b6e 0x208c3e080d91042 0x2704203870d0142 0xc3c6a882ab07a2))) (q (q (w 0x1b440a80170f3e 0x1540128817141e 0x1ea406c888a8143 0x1902084c8370fa6) (w 0x25542fc8b1904fe 0x131c204840c8283 0x213c07a80ef0292 0x1fc43094149804a)) (q (w 0x84c30a81b989be 0x52405a8631033e 0x216c0d380b9078a 0x30433a8025013a) (w 0x16a204ec4070e1a 0x1fec2d340bb8176 0xaac151823b0b6a 0x2ec58a80891aa2))))))))) (q (q (q (q (q (q (q (q (w 0x123c21384d10336 0x248c01b8a6b022a 0x3bc28684bb098e 0x28400b802501ea) (w 0x2ee03683d11382 0x17ec1f1824103f9 0x9cc2978c910baa 0x1ea43bd8893028a)) (q (w 0x9441b87d31122 0x17ea0a4c4070e1a 0xaac1e28695042a 0x2f440998d230372) (w 0x153c0cf85570426 0x1fec421838d0e96 0xbb4203890f1082 0x19740718df28267))) (q (q (w 0x1eca0d3c2a71a46 0x1a6435487af00a6 0x14e203870d072a 0x116404888bd089d) (w 0x13e40f4851f086a 0x90431e41b9871a 0xe6c2ea82270446 0x267c3d988cd085a)) (q (w 0xf141c781b91172 0x13841f284170486 0x1b6436182e50996 0x101c487817d07f6) (w 0x69c0cf849305da 0x4cc02982ab0282 0x1774300814902fa 0xbb404e8407121e)))) (q (q (q (w 0x1ea437688988267 0xbac1d688d28293 0x38c11d84030f1e 0xaac15382a1019e) (w 0x2364669851e834f 0xe343a241b991a6 0x6e437681fb8f66 0x5240be81a7033e)) (q (w 0x88c15581410926 0x2241cd8d51044e 0x9405d82ed0266 0x101c48783950dd6) (w 0x28404e83d11382 0x2ee0368017141e 0xa9c24980cf00ed 0x35a43b741338282))) (q (q (w 0x177415582d300a6 0x2704353810902fa 0xbb4203890f07a2 0x8ec1b985b480a7) (w 0x7ec067830f0546 0x124c0cf876f00ee 0x30432281410266 0x354430080888267)) (q (w 0x42409982ab00a6 0x2ec0fc86a705da 0x941e889c1013a 0x2840368a0f002e) (w 0x40400d869a802f 0x10644e6830b043a 0x1afc047822b045a 0x1a6441688230eb2))))) (q (q (q (q (w 0x30433a83950c96 0x2054012881702c6 0x6e5078055103a 0x89c11182bd0419) (w 0xc3c1398d5105ca 0x25a4265841700a7 0x207441187c100c2 0x6c3cf882d141e)) (q (w 0x15440a8025102e 0x364410406d802e 0x1f0440a8025102e 0x1e7c03680551046) (w 0x1daa00dc0550036 0x58c04384f90e92 0x33c05a815f03a6 0x1b0c36c83ff030e))) (q (q (w 0xbb4012840707f6 0xf142228427193a 0x5c11c85011b96 0x93a036c12b02c2) (w 0x58c0ba408f81ea 0x52c1558cd6813b 0x58c03284bf02f2 0x138406784db02be)) (q (w 0xbb40b082e50c1e 0x49400b812b011e 0xe543758a0f013a 0x5c0478c9d05da) (w 0x1b400d812b02c2 0xd841ab83cc80db 0x1c440d88e1f14de 0x27600b801b01ea)))) (q (q (q (w 0x13bc05681bd0185 0x1d40c38415078a 0x2bac09684990a2e 0x1e8c42c80b50102) (w 0x1f2442a884f10be 0xe5437582ed004a 0xa1a03ac3fb0db2 0xbb424c8c9d02ce)) (q (w 0xc3c23682728103 0x15466380b104f2 0xe5434c80c1002e 0x14e02987e88143) (w 0x1ccc131829102a2 0xc3c4be40ad872a 0x1ee435480cb04e6 0x2b442387951bc6))) (q (q (w 0x59c0e9817d082e 0xb9426584e10142 0xbb402a808104c6 0x19d41ca87330d32) (w 0x101c48780c10c8a 0x1b404e8a0f00ea 0x3812040c0170036 0xb9420b817d00a6)) (q (w 0x6740ec814904c6 0xbb42898167193a 0x243c1ca87330dd6 0x940448d51080e) (w 0x6c0408a0f00ea 0x14e04e806d002e 0x174434d86fd1941 0x10403d875d0832)))))) (q (q (q (q (q (w 0x14c012884f10be 0x182c3b6406d8036 0xaa413482ab0312 0x39c0d78cff054e) (w 0x2c41ae8041000e 0x283c67986f7050e 0x19d41ca86990892 0x64203870d0182)) (q (w 0x3d4036801700a6 0x9b203ac1630036 0x58c1ca808182c2 0x51a03ac05300ea) (w 0x31c204ec07b0206 0x109c05780411692 0xd24249848b091e 0x3d41fd86e3013a))) (q (q (w 0x6c029806d00ea 0x6240d7809e80eb 0x9e40c88cf31372 0xc03d84e10556) (w 0x1bac020851707be 0xbb4203870d072a 0x49437b85e900da 0x5c00d8053141e)) (q (w 0x1ec081409f80ea 0x283c04f8847050e 0x6c060867500a6 0x1ec040409f80da) (w 0x14c04f82950206 0x1d400d83950dd6 0xa1c507407b80da 0x1ec04e83490932)))) (q (q (q (w 0x6c060867500a6 0x6e036807505da 0x19ca029c22b0699 0x21243ad83cb09ce) (w 0x14a036c83b1086 0x22dc46c8773198a 0x1b2467882f480a7 0x62203ac0250112)) (q (w 0x1c3441782510a02 0x4444118407023a 0x5c00d8a0f1052 0x15440a8025102e) (w 0x165413d84ac80f7 0x20bc2bb852d0a56 0x6c0d5873f08fe 0x20540128817002e))) (q (q (w 0x15440e88290796 0x323c19682368103 0x283c0888080813b 0x1ee02a807b1042) (w 0xc3c060821f04e5 0x205c00b8a0f0222 0x1e7c4118815004a 0xbb203dc05500f6)) (q (w 0x4ac3ae808f07fa 0x5c42c884f02c6 0x387a040c02500f6 0x13607a81b1009a) (w 0x664142849300f9 0x94415f852b014a 0xb6404085df1062 0x13417683fd0eba))))) (q (q (q (q (w 0x101c361884f141e 0x1bdc0eb802510b2 0x1f600d801700f6 0x125c24a826f0821) (w 0x244437683a70536 0x1f443080450112 0x191436180810f46 0x30420386eb0e7a)) (q (w 0x283c42785dd072a 0x1bdc02682ed004a 0x11600b801b00f6 0x283c022815d10a5) (w 0x94418884f10b6 0x320465e84f8808b 0xbb441b8d691082 0x159203ec3fb0db2))) (q (q (w 0x177c28082f905a2 0x22640a2811c8103 0x1f45078055111a 0x4ac0b08081008a) (w 0x6c03d86f7009a 0xa4469408f802e 0xa046f2811c8053 0x58c014831102aa)) (q (w 0x1cf434c8a0f00aa 0x204022807d072a 0x1bdc026812b02c2 0x23c00b801b00f6) (w 0xb3c169807c8103 0xafc0e784fd09a2 0x1ec37b804d008a 0x1f604080170036)))) (q (q (q (w 0x6fc1118275073d 0xe6c27a86ed074e 0x1f404488491aa2 0x1f1441e88370f42) (w 0xbb45078045004a 0x1bac34c86f7009a 0x5c03d83950e7a 0xb9203ec0810036)) (q (w 0xaac16986a91bba 0xafc27084fd059e 0x1a6437b804d008a 0x6c00b807b072a) (w 0x9aa026c07d0102 0x5c02a88c919e2 0x120c3da408f808a 0x23c140811d03ca))) (q (q (w 0x35441cd82ab0446 0x20403e804d0112 0x941ca80c10e7a 0x5c507804500aa) (w 0x1c444c404d8036 0x6840b1806c80e3 0x20dc00b801b009a 0xbb40b1819080db)) (q (w 0x1dca036c04d00da 0x7944e687670356 0x6840b1805900e2 0x30433a804d008a) (w 0x1f600d8017141e 0x14a040c0f7039d 0x14e026804502c6 0x1cf418882810239))))))) (q (q (q (q (q (q (w 0x1c40f28053072a 0x1b403e808100b2 0x13402280550dee 0x283c09280170036) (w 0x3a4288405380f6 0x20ec3b788491aa2 0x22402680450036 0x35a2036c02500a6)) (q (w 0x124c0d082511616 0x14c026876f00da 0x1b600b801b00f6 0x72c37b841b0d39) (w 0x1d0c01281a104a2 0x1c603d801b002e 0x1d402c828104ad 0x191403680710112))) (q (q (w 0x283c1ca80c10e7a 0x5c02a802500a6 0x5e02680450036 0xbb406780e30519) (w 0x24007801318d6 0x6e00b80551036 0x21ec44381e50a4d 0x12ec54a81cf0476)) (q (w 0x10400d8883141e 0x94426836f06e2 0x206c0098009106a 0xba400bc055002e) (w 0x372c21e86208037 0xce429885bb0a02 0x5a012c017025e 0x6d400b404584a6)))) (q (q (q (w 0x14e1948016809b 0x5a02ac331002d 0x4e400b40598432 0x1c609a801680db) (w 0x5a03ac2fd002d 0x4a400b407b85f6 0x226098801680fb 0x5a047c2ff002d)) (q (w 0xc1400b409f8606 0x29618080168143 0x5a056c339002d 0x96c00b40af860e) (w 0x2ee19780168163 0x5a061c32b002d 0xcdc00b40d983d6 0x3a619a801681cf))) (q (q (w 0x5a07bc989002d 0xd6c00b41019212 0x42649380168207 0x5a088c4b1002d) (w 0x2d3400b411d8992 0x4a62668016824b 0x5a095c283002d 0x188c00b412d9352)) (q (w 0x4c65cf8016825f 0x5a099c3ab002d 0x2a8c00b40df81be 0x4e60fb8016826b) (w 0x5a0a0c58d002d 0x172400b41458f7e 0x26e04d8016828f 0x5a0a4c9f1002d))))) (q (q (q (q (w 0x141c00b414b8bb2 0x556695801682a3 0x5a0aec9d1002d 0x18b400b41758d1a) (w 0x61e16d801682f3 0x5a0c4cb6b002d 0xb0400b41918eaa 0x4fe09f80168333)) (q (w 0x5a0cec5c3002d 0xf0400b41a78ad6 0x4ee09d80168357 0x5a06ec0dd002d) (w 0x164400b41b59796 0x6f622880168373 0x5a023c047002d 0x1b4400b41bf858a))) (q (q (w 0x74e56880168397 0x5a0ebc453002d 0xccc00b4035806a 0x79612a801683b3) (w 0x5a0f5cd7f002d 0xfb400b401d803a 0x56e0ad801683ef 0x5a0fcc549002d)) (q (w 0x294400b402d805a 0x19e033801683f7 0x5a0fec9ef002d 0x306c00b40338066) (w 0x8364c180168413 0x5a109ca5d002d 0x8400b42158452 0x8600d8596802f)))) (q (q (q (w 0x55a00dc01b0345 0x2b605682390a02 0x115c26087130091 0x106c1ea40498362) (w 0x53c0d880490bb6 0xa444c40498982 0x2084034881c8053 0xacc1ef4157904e)) (q (w 0x19da0d1c8b510a6 0x210cc53d0a76 0x9e4451421f8492 0x1d9c138889a8453) (w 0x13a4344422d9116 0x213c13083de8473 0x13a428c4241912e 0x3dc38e87d48487))) (q (q (w 0x22403881150296 0x222412187aa8297 0x1ea2122c8a31136 0x4e211cc88b0472) (w 0x126c08d40ad815a 0x816102884e8237 0x83a0f0c1e10d65 0x196c0f6420f8236)) (q (w 0x1c403e811501ee 0x59c3b341ed8112 0x97a125c4190f16 0x1560c3805501d2) (w 0x216a074c1ed127d 0xe411940b98172 0x55c41440398d02 0x27641e5847a82af)))))) (q (q (q (q (q (w 0x1c7443041ed8d12 0x216c42788530f46 0x3c40f084d684a7 0xb5c1af41e1819e) (w 0x8fc156829284ab 0x3fe17080fe847f 0x19c40e081df007d 0x30c052403f8c1a)) (q (w 0x101c47e821a814b 0x14e02982548383 0x8cc01c858f0339 0x1d60ad80bf00ea) (w 0x117a05fc3b90a3d 0x85c34886950386 0x1bec6e889c1003e 0x8fc05f81df07a2))) (q (q (w 0x7e06086870352 0xa5c1248023076d 0x2d4c01f82b3124a 0x19d411f801f043a) (w 0x2fc0f380c10d0e 0xf4437d8dd10746 0x97a00fc1a90a3e 0x8840298039014a)) (q (w 0x4ec09581db0382 0x9601281388047 0x88c11383ad0c6d 0x1ac057403f848e) (w 0x1b02052cc6909be 0x6f421981b30326 0x22d41fb88de8273 0x6ce06c8120833b)))) (q (q (q (w 0x17920e0c1810395 0x5240e1c167012a 0x8cc0cb81ee83bf 0x2820cbc15d0396) (w 0x37a050c0b70306 0x2de00581670132 0x29c11a85930919 0x2b427f819481bf)) (q (w 0x5cc16c80de832b 0x10fc072804b032a 0x137c0c4815f090a 0x1ac02f80630c26) (w 0x118a025c1cb0382 0xb7c06081a90d0e 0x37e39a87cb0d66 0xa641c8821f03e9))) (q (q (w 0x2a140d48a150f02 0xf4434386fb10b2 0x205c42788530182 0x1e3a0f3c7c910aa) (w 0x22e43f188af06ce 0x347c2b687868437 0xac40348790843b 0x86c0d482970f3a)) (q (w 0x3043438157043a 0x72a034c3f1147a 0x79c034821b83b6 0xb7c06780e5009e) (w 0x13e0258a0f01be 0x1d8c3b5851b0ed9 0x37e0ab81230456 0x1e1c3a884190189))))) (q (q (q (q (w 0x84410d80de82af 0xfc451e81c10386 0x283c025804f00fe 0x3b408481588097) (w 0x42609d804a809f 0x10c427381f104b9 0x1e5c06d841708e6 0x1df43c3878f0f16)) (q (w 0x46c10780c50eee 0xfec37886e30db2 0x1e3c28d8790818b 0x172c08d80db8efa) (w 0x56603f83d11382 0x56411d812f0189 0x4241e889c10d4e 0x2a405b804f00fe))) (q (q (w 0x12e507804b0016 0xb943ff8a0d11e1 0x8940608687019e 0x6240af84e101ca) (w 0x70403580630c26 0x1a2084ca0f0396 0x2e40af80cf01ca 0x72c0e081db00c6)) (q (w 0x4241f88a3d141e 0x10646af40698096 0x144c11783490482 0x70c0af80f902c2) (w 0x1bc40e581c100c6 0x1fc025810907f6 0x36c3c3404b80d2 0x13c03f813b0236)))) (q (q (q (w 0x12e507804b016e 0x13e0028003032d 0xc8419e404b8096 0x24b4632859880d3) (w 0x112c09381c50c2e 0x2e614580f51246 0x3274020860f114d 0x7ec06780e3008e)) (q (w 0x26c090804182be 0x19c00b80e70172 0x335a00bc13b0292 0x57c1a98173021e) (w 0xc078833f0d16 0x4ec02580ad002e 0x11742f083c6802f 0x3544041855d0a7a))) (q (q (w 0x5cc1ee80fb0762 0x13840a9823b0a1e 0x7ec1848427087e 0x18c03384df0312) (w 0xb439a813700ca 0xa2c23a80f51246 0x1ac02040658276 0x19434586130136)) (q (w 0x34840c340418276 0x6e4019819500aa 0x31940e28e2480ab 0x23ec25e82e714fe) (w 0x5cc352805506ae 0x10fc0228cd7021e 0x1a2c0ae815f06a6 0xc078833f18d2)))))))) (q (q (q (q (q (q (w 0x12c09d80170082 0x10607a82de802f 0x1f5c45180bf1141 0x33c104807703b6) (w 0x67c1e889c10d4e 0x18c0d3834880ab 0x6f402a815f012a 0x18044aa82d10926)) (q (w 0x524020806f027e 0xd5202aca0f0332 0x6f407382130402 0x9343b240638066) (w 0x8a420c876b0ece 0x18c1e889c10b96 0x27042e5808d0826 0x6141fd83d10d8a))) (q (q (w 0x8ec0438031005e 0x3c419f815d02be 0xe0cc80550006 0x12c00b80ef0081) (w 0x3406c80ae8083 0x1b64075804703c2 0x199c3b2404787f6 0x25423385cb01a6)) (q (w 0xb4c0af823b03fa 0xf444e08047152a 0xaac16382d10182 0x5c0018a0f0272) (w 0x12c03780410096 0x1d8c05e87648083 0x81415586950456 0x962023c1bd06d6)))) (q (q (q (w 0x222444d88a114aa 0xcf4034822902c2 0x19d40bb83fb0de2 0xf444e086a70182) (w 0xc40178185008e 0x3c419f815f010e 0x5c0018041000a 0x1bca001ca0f0096)) (q (w 0x196c1fd86e30a32 0x1c408a80f70faa 0x16036808900fa 0x101200bc29d0f59) (w 0x3274112810507be 0x22d2017c07f07a2 0xd2c2708689045a 0x59c35f83090356))) (q (q (w 0x3043518073005e 0x1b8c03f81d1021a 0x1c6c42d402f87f6 0x7a018c84f10a6) (w 0x1e443c787770a5e 0xde4622401f8f1a 0xc240d586a10696 0x1804039801f0e3e)) (q (w 0x208412188288083 0x1a023c81d0f3e 0x1cc02080ff085e 0x8ec51482928083) (w 0x354418481ab023e 0x3043438225003e 0x9f4021401f8c02 0x5e40ba85ad0326))))) (q (q (q (q (w 0xd2418484930356 0x1f400f81670d7e 0x3cc03680c10d46 0x104039807103de) (w 0x11c01880050112 0x1b403e83fb0dc6 0x142c00b401f822a 0x8641e889c11882)) (q (w 0x1042138b088083 0x295435d82e50926 0x1b8c0188005003e 0x454036807d07f6) (w 0x85c1f083d6800b 0x354431782ad16a6 0x22ba00fc0c10d46 0x155c2708db10d12))) (q (q (w 0x6ac0ba85fd0696 0x125c24a801f0612 0x59c06f83490926 0x8e408d817d01b6) (w 0xfc451e83d10df6 0x1a9c023802f00e6 0x37c0ed83d11382 0x8e408d80db02ce)) (q (w 0xc41f88a3d00fe 0x5a00fc3fb0dc6 0x7c52a86bb03da 0x1fc353823902fa) (w 0x1bec4e08031000a 0x283c1fd83d10dc6 0x1b4044807d022a 0x102c1aa40058006)))) (q (q (q (w 0xd8200bc0330b06 0x195c2d6861d14de 0xaa4022807b0322 0x1cd40368185006e) (w 0x3d4044828b00e2 0x5c1188172803f 0x1f400f8033047a 0xaa403d83990322)) (q (w 0x1cd40368185006e 0x3d4044828b00e2 0x146456687ac802f 0x1a8c4af89a70d76) (w 0xfec0608d510dc6 0xaac00b8a5504a6 0x1c408a87350322 0xc036808900fa))) (q (q (w 0x3a200bc0050516 0x7e036808900e2 0x1a2411c849b0495 0x1b8c1448237048a) (w 0x29a017c3fb0de2 0xd2404b803d046a 0x91411784130a3a 0x214018c3fb0dc6)) (q (w 0xcc0f782150912 0xbc2708a5503d6 0x5c1fd86e3003e 0x1f40388115000a) (w 0xdda001c00300da 0x1fc0fb816502d6 0xc4a00bc011000b 0x4b401c81db02d6)))))) (q (q (w 0x7e0088a0f02b6 0x70406c808b04bd 0x44507812b0046 0x542268c368047) (w 0x14a00ac7d5029a 0x36412f81230442 0x1ad2017c01103b6 0x41c03c872502da)) (q (w 0x4d400682d700a6 0x540b28a55005e 0xb0c16e802305be 0x7c1fd86c501aa) (w 0x36507800302d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1841990940500246534),(1,13020692595),(2,117660697673880),(3,98967590600839),(6,75263565244745361136861299),(8,1581239),(11,14362878104),(12,121510666362994),(13,20771499876441781772478168083892322338),(14,1017933376915955826),(15,1139516818932777075),(16,282280554353289553171869614098),(18,139104865706141),(20,138552827576444),(22,118209782005824),(24,5030577388246509742456865756520474),(25,136901479989383),(26,109413688991858),(29,107212048482320),(31,58492522495124702824016932789972910105),(35,12766128783791804039194),(36,623996741539562493403622457458),(38,12148170866),(39,100065893998707),(40,9003029041347177382002),(43,470969739487984211891736693267150813102152),(44,873796743262683250),(45,10536927248),(46,774704908217745549),(48,986406528108871734),(54,1794203),(56,1269899),(57,16979959863),(58,1139516820811898995),(62,1286299),(63,14362787926),(64,76473745587107379572523122),(65,138548935262296),(68,1269907),(71,12617924778),(78,871606511057650844145277214776),(79,12617859226),(80,7158183462001446043782),(81,9298145418030335230108),(82,120410617561242),(85,2028448957264014182868043046445090),(88,12282388594),(89,7084369463005371957271),(90,117660629655616),(91,10268860550),(93,16980123837),(96,432),(97,12953559213),(98,623987672972300109041447395346),(99,9150404799263056519191),(100,472926894779105337),(101,35737282355225),(106,1581162),(108,11611234443),(110,1482866),(112,118207768846450),(126,311),(128,106115221569709),(129,100616455241842),(133,5756032738067560767504),(136,1139534965237260402),(139,12987642871351693992014),(141,981884782043127833),(142,1139547610090496114),(145,819734300240240682),(146,139104060408001),(148,136904365744242),(149,869288196906827891),(152,14698381482),(153,139101174431920),(154,106114483306650),(157,1794195),(158,563016479780904985),(160,134155586691186),(161,7083946088905734357014),(162,139101174382762),(163,16375767154),(165,85221144764523),(166,5387097863744825712655),(167,1099002568590942322),(168,118208037240967),(170,9298023803246062305434),(171,106394770266968808303026200),(174,11946639498),(183,105562780696640),(184,614064203131269956691925860407),(190,196818420490275),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,8043748798918967836787),(196,14765744330),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(205,1121515618656944322),(206,12987642871351694262360),(208,1139547609352388722),(209,76473708657576133161312311),(210,37783138184531710594179151),(213,12617924780),(214,544986136809275417),(216,120410953375858),(217,986405977615065203),(218,14698561738),(219,103370942922788600839594063),(221,963220717927865925822547918918),(223,100615649935474),(224,58639617559786961476042867),(225,963870386151366795),(228,109962371203209),(230,124252666609747),(231,1139547610090717298),(233,14698381490),(234,9335174018014933221490),(235,100614911615090),(236,1139544861378838696),(238,1135012669683793984),(239,626462344567908242163485515910),(241,37783138171014314575126598),(242,124259243548786),(244,463918595677175822),(245,16980345005),(247,11544125578),(249,9187397389696317464690),(250,1837523629656104985),(251,16980295873),(252,118209782046834),(253,14698299562),(255,1558296054712582170),(259,1558296054712647706),(261,91277847448042775972798509),(262,14698070158),(268,8389435484),(270,767577836089889750981364015126),(274,1116998272919207993),(276,136353804320874),(288,9335169499569951793230),(295,986406526230118514),(296,139104933027954),(300,2332742054721878788405404268511246),(304,1116998272918601785),(306,120410819158130),(307,409870998746382351),(308,134704335839346),(333,1711436585662906428),(335,9150458859502760444038),(346,1121513417552896114),(357,1135026961186938955),(358,986406529451376754),(362,819735406262214710),(364,116562259886225),(370,753752),(375,6174662673),(379,1121515068901130424),(380,76473745587108476802629746),(396,475405549297775278065744994329),(397,1135043456009437328),(416,282280555386464868729455443995),(417,103916131229862),(420,119857237590104),(428,30790016974870),(430,1139534964968824946),(433,76473745533045489326555250),(446,136903627808882),(447,193522167373904),(451,626465971271593633750669525106),(453,1139544860909068498),(458,413),(462,8389353552),(467,193522435743821),(474,15637995654),(478,9187577545778121031874),(479,66528238829624),(481,9150449851753615007760),(488,420),(493,1747451636638908488),(495,1139477232017219640),(500,562998336295469085),(501,1017933926738837618),(504,416),(507,193522435842136),(509,428),(510,12322888959833657434129),(513,463919145969901590),(515,424),(519,481935743771099215),(528,299613227610234533879222730786),(539,8120885328),(541,282280555275775397087943393298),(544,6715263424403234742288),(545,1121520566459342962),(546,990912328974418034),(554,968390482211733654),(562,1396198901304148006),(579,12987642871347533774992),(596,196819494412326),(617,5906227217),(618,7674615729923577430152),(645,50583642456090),(649,12987642871347533709399),(651,193522167414871),(656,4612208486016304513072),(660,9298276030114432434290),(686,753744),(706,127557107556497),(729,986406527370879090),(786,35737819283481),(789,972895730300936330),(799,3449143),(801,1134992874849968189),(813,8043483057952845250653),(818,66527433523256),(819,35737886384145),(821,2398346971951317467174),(823,414381199403401290),(825,414374601393823761),(826,3547439),(835,3547447),(836,517964540790104090),(839,103369872876489152425246799),(842,4362534960),(847,1139547610493419634),(849,3547457),(851,1666451723256750181),(853,563013731203350588),(861,12766281925968196763674),(863,96723215973965195295293487),(865,3481935),(866,3514703),(871,118761685377159),(873,3383639),(876,3514711),(879,3383643),(880,3416411),(881,3514715),(886,8389328925),(888,3514721),(889,80273610948714),(890,1139547609419292786),(891,227),(892,12323560027517237149743),(893,3449191),(904,986407080079573106),(910,4612167953620597448730),(911,35738154885145),(913,986406526230020210),(920,136355885326525),(931,12322906976431257542670),(932,1504245711217238030),(1018,1135006073687965820),(1026,1558361475721683018),(1148,4464634531777360658488),(1150,3481903),(1154,136903694753961),(1192,1134987379708313724),(1199,1134992873239355453),(1207,3416445),(1209,1121496924475826326),(1218,9335043359741414219832),(1225,2892111),(1248,3449203),(1250,4612208486566060294173),(1254,11142189240628413808657),(1270,8389361752),(1287,46),(1288,1135026965750415424),(1289,10335928343),(1300,1116992771199459367),(1322,138553096110173),(1337,120410617782426),(1355,1558314196654440474),(1381,68725584314442),(1382,1441220604597829661),(1397,193522167308361),(1406,11544125583),(1412,118761685926023),(1472,972895730301067417),(1570,9335151499467107565724),(1607,175926223011896),(1614,136353804386393),(1616,981890282352779328),(1635,85771571306524),(1644,873798944500670602),(1678,98967590600782),(1679,100060793004071),(1704,4362567736),(1714,119852807888913),(1717,9187577548526832779416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576951 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xfec3788165090d 0x7c0b5800d0006 0x262006c00302d2 0x2c076815f02d6) (w 0x702005c003001a 0x36008812b0366 0x5ac08d816902ad 0xe5437581f7001a)) (q (w 0xc008800b00fe 0x4ec35380c4801b 0x270400680a9016e 0x2c0fb807f07a2) (w 0x4402780030022 0x52c06a400b8006 0x63c0c681450fea 0xc0c181810316))) (q (q (w 0x36005808900e2 0x359200ac01100e9 0xe2421384410a16 0x157424981850916) (w 0x5452a86bb13da 0x3cc1fd86e302d6 0x4540018011141e 0x2c036808900fa)) (q (w 0x46c3c5400d801a 0x1fc52a81690d12 0x1b403e800d03ee 0xc008800b022a) (w 0x354408587728007 0x36155800b8cce 0x1c4379814b12a1 0xfc46940158112)))) (q (q (q (w 0xfc417401f9172 0xbe2011c8230efa 0x9441b18d6b03b2 0x93c11d8464805f) (w 0x15a01bc06d07d6 0x284427384a1094a 0x1a1c1d3803710a6 0xfec06086e30de2)) (q (w 0x218437b88590352 0x2154001885b0342 0xe623a8a0f109e 0xe4112831910bd) (w 0x205c3c08a0f0006 0x2cc0a1884e8073 0x1e0401c807f0936 0x66c2c281728073))) (q (q (w 0xcc0a8862b0be6 0x40c15181d7006a 0x2c40fc80f5005a 0x6fa019c0030072) (w 0x2c403681fb19b2 0x1b40df403d8006 0x1bdc201801d019e 0xcc428849b10b2)) (q (w 0xe43c0884f0006 0x1bdc1c385288067 0xb408182a3035e 0x6ea016c0b101ea) (w 0x13a427783db016a 0x10dc1728aeb082a 0x1bc43ae81630f46 0x21441fd84d30db2))))) (q (q (q (q (w 0xcc42f84a7005a 0xe43c0884f10aa 0x54c098402d8006 0x1c8c539806b0146) (w 0x1b40d882cd088a 0xe602d86428067 0x3440bd84a90041 0xe40d482970526)) (q (w 0x199c065871f0446 0xc50782b10c4a 0xf4437d80c10d0e 0x2a5c20b83408043) (w 0xf2c1ce83f71596 0x1e5c3c8878b074e 0x1bac37180210f1a 0x11d4001839507f6))) (q (q (w 0x1b7c40283bc8073 0x271434c84930b6e 0xfe2738acd07d2 0x16dc1ee80ab0a41) (w 0x128425285f905ee 0x73435540418926 0xaac15d80410cde 0x58c3cf8325007e)) (q (w 0xf2c27386730eb2 0x20a43be882f1042 0x283c01c87c11046 0x6841be80330dee) (w 0x8440e403f8006 0xc0d0803f0f0e 0x1a8c375809c807f 0x124c34786db0da6)))) (q (q (q (w 0xaac17184270dea 0xbe03f802f039e 0x1a64375817b003d 0xe5431283590806) (w 0x7e24d80d70562 0x82c24a80c90035 0x1bec0f18553074e 0xe340d486f10cea)) (q (w 0x1e3c1fd80c107a2 0x1e343bb87970f22 0x6e5078003003e 0x209c417849b0349) (w 0xbc00d88230efa 0xfc03f80dd0dee 0x87200fc003005a 0x1e1c40e80d701fa))) (q (q (w 0xfc03f8a0f003e 0x16cc391401f805a 0x1152017c06d0262 0x8ec1348359019e) (w 0x187c30e81ab0b02 0xfe001807306ba 0xfc01c80210f0d 0xc2401780190dee)) (q (w 0x2612010c0031aa2 0x1df44168023094e 0x1a5401087c1103a 0x641ca86eb0d32) (w 0x283c6a88309005e 0x7c112802d0006 0x5f421088d28043 0xf94230860704ee)))))) (q (q (q (q (q (w 0x199428b8223022e 0x354434a8437077e 0x1bec1ca86eb033a 0x7ba011ca0f07a2) (w 0xc2409881730386 0x1b401280731aa2 0xb400f82250042 0x22440b888968073)) (q (w 0x89401680390036 0x6e010801f00fe 0x138436981b70715 0x23e40d686990b6e) (w 0x9c26a4039991e 0x70c0ef82d9041a 0xc24098817305aa 0x20bc01281110072))) (q (q (w 0x1df4416813d0dee 0x1b409d801b103a 0x1fc112802d0006 0x6e010801f193a) (w 0x8ec1ac83df018d 0x1cc6a883090356 0xf7c01140258046 0x327400d8025105a)) (q (w 0x7c112802100fe 0x71c1c3401b805a 0x3d408182a30dee 0x7e001801b0162) (w 0x74c035873109b5 0x474036803d03f6 0x7c37b8141003a 0x7e001801b0162)))) (q (q (q (w 0x50429485f10c55 0x2240bf86f7006a 0x3d40ae81030546 0x8600180b103f2) (w 0x29c0cf82210cd5 0xdec1fa83430392 0x54c287817302aa 0x17c18482650312)) (q (w 0x76c101806b15fa 0xf40fd81d3014a 0x283c00180b100da 0x8e016801b003e) (w 0x8c00ec6f70039 0xc00d801f0042 0xaac08081aa8037 0x7e14c82970476))) (q (q (w 0x1be200bc0170035 0x3112010c8990596 0x110c05d8251029e 0x9600180328047) (w 0x1c7425081190875 0x10543b38751081e 0x284a013c3a50832 0x36400f80a10d9e)) (q (w 0x347c68e80c3026a 0x846638219004e 0x1b0c249890502d6 0x101c2ae82e50c7e) (w 0x4a406a801107a2 0x9452a81e508ea 0x59437b80230886 0x7e50780030036))))) (q (q (q (q (w 0x86401382071115 0x2c2435d8cc7084e 0x54370849302d6 0x11d41f8855d05ca) (w 0x295406a801f022a 0x1bdc0118443004a 0x14001801b02ca 0x122002c01b0022)) (q (w 0x44001802f0176 0x163c1558132802b 0x7e05d8125007e 0x6400f816b0635) (w 0x1bdc00d8165002a 0x1600b8003000a 0x1d6440e83cb0ce5 0x20842748a0f02d6))) (q (q (w 0xc0b2879f00c2 0x1400d80d50022 0x20bc24d86ec802b 0x1df400a81f700fe) (w 0x440b280050f3e 0x158434f40058036 0xc0e781d5096e 0xacc42c4011800a)) (q (w 0xd6414c81a91452 0x1200ac3d10c7e 0x584002401782ce 0xc00880808037) (w 0x7e1e1800a8023 0x68412881470021 0xac1da40118006 0x5bc00685fd0226)))) (q (q (q (w 0x1c4452a848f019a 0x584259837d01c2 0x283c00b800501ca 0x1bdc00880030252) (w 0x17e42498082801b 0x1b40aa8a7304d2 0xc941fe87528043 0x16dc14d895f0c86)) (q (w 0x8415a8a5500a2 0xaac4b786c303e6 0x77400583f1080e 0xc0948a0f000a) (w 0x44006802900fe 0x140b080170dee 0x6a401b8ca0801b 0x5c40b885902de))) (q (q (w 0xc37b83d10c7e 0x9a422a4011941e 0x7ac30f81ab0b02 0xc240178c450032) (w 0x30435180110d7e 0x1400180e506ba 0x3437b8a0f002e 0x264c1bf40198036)) (q (w 0x213c42f841907fa 0x1dc2010c8590eba 0x48c4e6834f07be 0x1a8c35f840711fa) (w 0x103a011ca0f0182 0xd240d1803108f2 0x54003805d0452 0x134023805900e6))))))) (q (q (q (q (w 0x23c08a80710476 0x8c0ed8131013e 0x1b8435186bf0612 0x8412083f10182) (w 0xc00d801900fe 0x1e0068a0f002e 0x295400f82ef04c1 0x58402480110016)) (q (w 0x1c37b8a0f000a 0x2e0018017001a 0x2c03f801b0a25 0x3400383950dd6) (w 0x2e0400e4007802e 0x22414f8035021e 0xa8c4b9807100da 0x1c05880e3037e))) (q (q (w 0x12001c0050006 0x24001c00302d2 0x1e1b78002800b 0xa004c00f0005) (w 0xdb4001400b8026 0x3e3e68002801b 0xb92008c8710005 0x96420781ff0682)) (q (w 0x1b8c0b188770cb6 0xec3a38415082e 0xf2c1fd86c50e92 0x219443d81b510da) (w 0x14004800f0022 0x3400380030016 0x4c0f488768027 0x21940da886d0796)))) (q (q (w 0x34001800710f6 0x99c08c80008027 0x58c3c287a703ea 0x6d4436886502ce) (w 0x1c0018011001e 0x5340488093001a 0x1400488650026 0x50780030016)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  intro h31 h48 h55 h56 h59 h61 h79 h80 h95 h112 h119 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2576951 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4022 u87 87) u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),Z1955,Z3177⟩,⟨⟨(R Z294 u66 66),Z4099,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1325 82),(R Z2195 u59 59),Z3575⟩,⟨Z585,(R (R Z1496 u95 95) u125 125),Z2365,Z3794⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R u120 Z2793 120),Z3925⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R u120 Z2053 120),(R Z3228 u125 125)⟩,⟨⟨(R Z377 u16 16),(R Z4118 u115 115),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2236 48),Z3618⟩,⟨Z638,Z1514,(R u48 Z2456 48),Z3835⟩,⟨Z922,(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z184,(R Z4059 u115 115),Z184,Z184⟩,Z1242,Z2093,Z3335⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1412,Z2281,Z3683⟩,⟨Z671,Z1542,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u18 Z983 18),(R u98 Z1841 98),Z2990,Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1282,(R u34 Z2134 34),Z3493⟩,⟨Z542,Z1440,Z2329,Z3735⟩,⟨(R u80 (R u79 Z804 79) 80),Z1659,(R u120 Z2690 120),Z3905⟩,⟨Z1032,(R u34 Z1910 34),Z3087,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4027 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1113 82),Z1971,(R Z3198 u61 61)⟩,⟨⟨Z303,(R Z4103 u103 103),Z303,Z303⟩,Z1337,(R Z2218 u111 111),Z3589⟩,⟨(R u80 Z598 80),Z1500,(R Z2377 u112 112),Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,(R Z2804 u117 117),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4045 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,Z2065,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,(R (R Z1393 u95 95) u123 123),Z2247,Z3633⟩,⟨(R u79 Z647 79),Z1527,(R u48 (R Z2460 u16 16) 48),Z3841⟩,⟨Z935,(R u34 Z1813 34),Z2948,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4064,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1251,Z2106,Z3357⟩,⟨⟨(R Z507 u66 66),Z4151,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1425,(R Z2299 u61 61),Z3690⟩,⟨(R Z692 u16 16),Z1551,Z2598,Z3883⟩,⟨(R u82 Z999 82),Z1855,Z2995,Z3987⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1288,(R u98 Z2154 98),Z3503⟩,⟨Z548,Z1447,(R u48 Z2333 48),Z3756⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 (R u1 Z1669 1) 34),Z2706,Z3911⟩,⟨Z1043,(R u34 Z1918 34),(R Z3094 u59 59),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1120 82),(R Z1984 u55 55),Z3220⟩,⟨⟨Z316,(R (R Z4108 u103 103) u115 115),Z316,Z316⟩,Z1349,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z611,Z1504,(R u63 (R u48 Z2385 48) 63),Z3809⟩,⟨(R u82 Z906 82),Z1765,(R u120 (R u119 Z2891 119) 120),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1224 120),Z2076,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u1 Z424 1),(R Z4128 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1400,Z2258,Z3641⟩,⟨(R u79 Z656 79),Z1532,Z2513,Z3854⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z1826 98),(R Z2962 u123 123),Z3954⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4068,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1260,Z2114,Z3434⟩,⟨⟨Z515,(R Z4156 u115 115),Z515,Z515⟩,Z1429,Z2309,Z3706⟩,⟨(R u80 Z701 80),(R Z1628 u31 31),(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨(R u82 Z1009 82),Z1874,Z3004,Z3992⟩⟩,⟨⟨⟨Z249,Z4089,Z249,Z249⟩,(R u18 Z1299 18),(R u98 Z2161 98),Z3540⟩,⟨(R u79 Z555 79),(R (R Z1469 u31 31) u61 61),(R u48 Z2343 48),Z3762⟩,⟨(R u80 Z817 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨(R (R Z1075 u87 87) u117 117),(R u98 Z1936 98),Z3113,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2020 48),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z4113 u103 103),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2229 48),Z3614⟩,⟨Z625,Z1509,(R u63 Z2396 63),Z3817⟩,⟨(R u82 Z912 82),Z1781,(R (R u120 Z2911 120) u128 128),Z3941⟩⟩,⟨⟨⟨Z139,Z4054,Z139,Z139⟩,(R Z1229 u87 87),Z2086,Z3325⟩,⟨⟨(R u65 Z443 65),(R Z4141 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1404,(R Z2270 u112 112),Z3661⟩,⟨(R u79 Z660 79),Z1536,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z2966,Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4073 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1273,(R u34 Z2122 34),Z3456⟩,⟨⟨Z528,(R Z4161 u117 117),Z528,Z528⟩,Z1436,(R (R Z2325 u111 111) u125 125),Z3722⟩,⟨(R u80 (R u79 Z751 79) 80),(R u80 Z1644 80),Z2655,Z3901⟩,⟨Z1021,(R (R Z1901 u103 103) u117 117),Z3016,Z3996⟩⟩,⟨⟨⟨Z281,(R Z4093 u117 117),Z281,Z281⟩,(R u82 Z1316 82),Z2174,Z3559⟩,⟨Z562,Z1478,Z2361,Z3786⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),Z2761,Z3921⟩,⟨(R u18 Z1087 18),(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128),(R Z4018 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4023 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z1959,Z3194⟩,⟨⟨(R Z295 u66 66),Z4100,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1329 82),(R Z2196 u59 59),Z3577⟩,⟨(R Z588 u16 16),(R (R Z1497 u95 95) u125 125),Z2374,Z3799⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),(R u120 Z2794 120),Z3926⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1184,(R u120 Z2056 120),(R u63 Z3235 63)⟩,⟨⟨(R Z378 u16 16),(R Z4119 u117 117),(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2240 48),Z3619⟩,⟨(R Z640 u15 15),Z1515,(R u48 (R Z2457 u16 16) 48),Z3837⟩,⟨Z924,(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨Z185,(R Z4060 u117 117),Z185,Z185⟩,Z1245,Z2096,Z3337⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1413,Z2283,Z3684⟩,⟨Z678,Z1545,(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u18 Z985 18),Z1850,Z2991,Z3984⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4079 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1283,(R u98 Z2145 98),Z3495⟩,⟨(R u79 Z544 79),Z1441,(R u48 Z2330 48),Z3739⟩,⟨(R u80 (R u79 Z805 79) 80),(R u34 (R u1 Z1663 1) 34),(R u120 Z2691 120),(R Z3906 u103 103)⟩,⟨Z1037,(R u34 Z1911 34),Z3091,(R Z4005 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4028 u87 87) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1114 82),(R Z1979 u55 55),(R Z3199 u61 61)⟩,⟨⟨Z306,(R Z4104 u103 103),Z306,Z306⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3591⟩,⟨Z600,Z1501,(R Z2378 u112 112),Z3805⟩,⟨(R u82 Z901 82),Z1752,(R u120 (R u119 Z2886 119) 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4047,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,Z2067,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1394,Z2252,Z3635⟩,⟨(R u79 Z648 79),Z1528,(R u48 (R Z2461 u16 16) 48),Z3847⟩,⟨Z936,(R u34 Z1814 34),(R (R Z2959 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4065,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1254,Z2109,Z3392⟩,⟨⟨(R Z509 u66 66),Z4152,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1426,(R Z2300 u61 61),Z3697⟩,⟨(R Z693 u16 16),Z1552,Z2604,Z3884⟩,⟨(R u82 Z1000 82),Z1866,Z2997,Z3988⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1290 18),(R u98 Z2157 98),Z3536⟩,⟨(R u79 Z550 79),Z1452,Z2339,Z3758⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 (R u65 Z1689 65) 98),Z2707,(R Z3912 u115 115)⟩,⟨Z1057,(R u34 Z1922 34),(R Z3096 u59 59),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4033 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1126,Z2011,Z3221⟩,⟨⟨Z319,(R (R Z4109 u103 103) u117 117),Z319,Z319⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3596⟩,⟨Z615,Z1506,(R u63 (R u48 Z2388 48) 63),Z3810⟩,⟨(R u82 Z907 82),Z1766,(R u120 (R u119 Z2892 119) 120),Z3937⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1226 120),Z2077,Z3317⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1401,Z2259,Z3642⟩,⟨(R u79 Z657 79),Z1533,(R (R Z2537 u115 115) u117 117),Z3858⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z1827 98),(R Z2963 u125 125),(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4069,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1262,Z2115,Z3437⟩,⟨⟨Z516,(R Z4157 u115 115),Z516,Z516⟩,Z1430,Z2311,Z3716⟩,⟨(R u80 Z713 80),(R (R Z1629 u16 16) u31 31),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R u82 Z1010 82),Z1877,Z3010,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z261,Z4090,Z261,Z261⟩,(R u18 Z1302 18),(R u98 Z2163 98),Z3542⟩,⟨(R u79 Z556 79),(R (R Z1470 u31 31) u61 61),(R u48 Z2344 48),Z3763⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨Z1076,(R u98 Z1937 98),Z3117,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1153 u31 31) u55 55),(R u48 Z2026 48),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z356,Z4114,Z356,Z356⟩,Z1370,(R u48 Z2230 48),Z3615⟩,⟨Z626,Z1510,(R u63 Z2399 63),Z3823⟩,⟨(R u82 Z914 82),(R (R Z1795 u103 103) u115 115),Z2912,Z3942⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4055,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1235,Z2088,Z3327⟩,⟨⟨(R u65 Z446 65),(R Z4142 u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1406,(R Z2271 u112 112),Z3665⟩,⟨Z663,Z1539,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u18 Z973 18),(R u98 Z1837 98),Z2968,Z3960⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4074 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1274,(R u34 Z2125 34),Z3458⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,Z1437,(R (R Z2326 u111 111) u125 125),Z3724⟩,⟨(R u80 (R u79 Z752 79) 80),(R u80 Z1646 80),Z2656,Z3902⟩,⟨Z1023,(R (R Z1904 u103 103) u117 117),Z3017,Z3997⟩⟩,⟨⟨⟨Z288,(R Z4094 u117 117),Z288,Z288⟩,(R u82 Z1319 82),Z2185,Z3561⟩,⟨Z565,Z1479,Z2362,Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2762,(R Z3922 u87 87)⟩,⟨(R u18 Z1088 18),(R u98 Z1948 98),(R Z3121 u123 123),(R Z4019 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4024 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),Z1962,Z3195⟩,⟨⟨(R Z298 u66 66),Z4101,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1331 82),Z2200,Z3578⟩,⟨(R Z590 u16 16),(R Z1498 u125 125),Z2375,Z3800⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),(R u120 Z2795 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1185,(R (R Z2059 u103 103) u112 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z379 u16 16),Z4121,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1391 u123 123),(R u48 Z2241 48),Z3620⟩,⟨(R u79 Z645 79),Z1516,(R u48 (R Z2458 u16 16) 48),Z3839⟩,⟨Z926,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z187,Z4062,Z187,Z187⟩,Z1247,Z2102,Z3339⟩,⟨⟨Z460,Z4149,Z460,Z460⟩,Z1421,Z2285,Z3686⟩,⟨Z681,Z1546,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u82 Z997 82),Z1852,Z2992,Z3985⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4080 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1285,(R u98 Z2148 98),Z3496⟩,⟨(R u79 Z545 79),Z1444,(R u48 Z2331 48),Z3741⟩,⟨(R u80 (R u79 Z806 79) 80),(R u34 (R u1 Z1666 1) 34),Z2693,Z3907⟩,⟨Z1038,(R u34 Z1916 34),(R Z3092 u59 59),(R Z4006 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4029 u87 87) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),(R Z1982 u55 55),(R Z3200 u61 61)⟩,⟨⟨Z307,(R Z4106 u103 103),Z307,Z307⟩,Z1343,(R Z2220 u123 123),Z3593⟩,⟨(R u80 Z604 80),Z1502,(R Z2379 u112 112),Z3806⟩,⟨(R u82 Z902 82),Z1763,(R u120 (R u119 Z2888 119) 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,Z2070,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1395,Z2253,Z3637⟩,⟨Z653,Z1529,Z2488,Z3848⟩,⟨Z938,(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4066,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1256,Z2111,Z3397⟩,⟨⟨(R Z510 u66 66),(R (R Z4153 u115 115) u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1427,(R Z2302 u61 61),Z3703⟩,⟨(R Z694 u16 16),Z1606,Z2610,Z3885⟩,⟨(R u82 Z1007 82),Z1867,Z2998,Z3990⟩⟩,⟨⟨⟨Z244,Z4084,Z244,Z244⟩,(R u18 Z1293 18),(R u98 Z2158 98),Z3538⟩,⟨(R u79 Z551 79),Z1455,(R u48 Z2341 48),Z3759⟩,⟨(R u80 Z814 80),(R u98 (R u65 Z1692 65) 98),Z2710,(R Z3913 u117 117)⟩,⟨(R (R Z1071 u87 87) u117 117),(R u34 Z1923 34),Z3111,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4034,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1130,(R u48 Z2013 48),Z3222⟩,⟨⟨(R u79 Z328 79),(R Z4111 u103 103),(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2224 48),Z3602⟩,⟨Z618,Z1507,(R u63 (R u48 Z2390 48) 63),Z3813⟩,⟨(R u82 Z909 82),Z1768,(R u120 (R u119 Z2895 119) 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1227 120),Z2080,Z3318⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1402,Z2265,Z3644⟩,⟨(R u79 Z658 79),Z1534,Z2541,Z3860⟩,⟨(R (R Z969 u87 87) u115 115),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4071,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,Z2117,Z3447⟩,⟨⟨Z520,(R Z4159 u117 117),Z520,Z520⟩,Z1432,(R (R Z2323 u111 111) u125 125),Z3719⟩,⟨Z716,(R (R Z1630 u16 16) u31 31),(R (R Z2620 u55 55) u59 59),Z3899⟩,⟨(R u82 Z1011 82),Z1887,Z3013,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z275,(R Z4091 u115 115),Z275,Z275⟩,(R u18 Z1303 18),Z2170,Z3543⟩,⟨(R u79 Z557 79),(R (R Z1471 u31 31) u61 61),(R u48 Z2345 48),Z3764⟩,⟨Z830,(R u98 Z1730 98),(R (R Z2726 u55 55) u61 61),Z3918⟩,⟨(R u18 Z1081 18),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4038 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1154 u31 31) u55 55),(R u48 Z2029 48),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z363,Z4116,Z363,Z363⟩,Z1381,Z2233,Z3616⟩,⟨Z628,Z1512,(R u48 Z2446 48),Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2922,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z173,Z4057,Z173,Z173⟩,Z1236,Z2089,Z3328⟩,⟨⟨(R u65 Z447 65),(R Z4143 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1407,(R Z2275 u112 112),Z3680⟩,⟨Z664,Z1540,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),Z2969,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4076,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1277,(R u34 Z2131 34),Z3488⟩,⟨⟨(R Z534 u15 15),Z4166,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1438,(R Z2327 u125 125),Z3726⟩,⟨(R u80 (R u79 Z755 79) 80),(R u80 Z1649 80),(R Z2670 u56 56),Z3903⟩,⟨Z1025,Z1905,Z3071,Z3998⟩⟩,⟨⟨⟨Z289,Z4097,Z289,Z289⟩,(R u82 Z1322 82),(R Z2191 u59 59),Z3572⟩,⟨Z568,Z1490,Z2363,Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R Z2776 u56 56),Z3923⟩,⟨(R u18 Z1089 18),(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),(R Z4020 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z1965,Z3196⟩,⟨⟨Z300,Z4102,Z300,Z300⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨(R u80 Z597 80),(R (R Z1499 u95 95) u125 125),(R Z2376 u112 112),Z3801⟩,⟨(R u18 Z894 18),(R u98 (R Z1745 u66 66) 98),Z2799,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4044 u115 115),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,Z2064,(R u63 Z3265 63)⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2242 48),Z3632⟩,⟨(R u79 Z646 79),Z1525,(R u48 (R Z2459 u16 16) 48),Z3840⟩,⟨Z934,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3948⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4063,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1248,Z2103,Z3341⟩,⟨⟨Z471,Z4150,Z471,Z471⟩,Z1424,(R Z2297 u61 61),Z3688⟩,⟨Z690,Z1547,Z2597,Z3882⟩,⟨(R u82 Z998 82),Z1854,Z2994,Z3986⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1286,(R u98 Z2151 98),Z3500⟩,⟨Z546,Z1446,(R u48 Z2332 48),Z3745⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 (R u1 Z1668 1) 34),(R Z2697 u115 115),Z3908⟩,⟨Z1039,(R u34 Z1917 34),(R Z3093 u59 59),(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4031 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1119 82),(R Z1983 u55 55),(R Z3201 u61 61)⟩,⟨⟨Z310,(R Z4107 u103 103),Z310,Z310⟩,Z1344,(R (R Z2221 u111 111) u123 123),Z3594⟩,⟨(R u80 Z610 80),Z1503,(R Z2381 u112 112),Z3808⟩,⟨(R u82 Z903 82),Z1764,(R u120 (R u119 Z2889 119) 120),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4049,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1223 120),Z2074,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z423 1),(R Z4127 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1399,Z2257,Z3639⟩,⟨Z654,Z1530,Z2499,Z3849⟩,⟨Z951,Z1824,(R (R Z2961 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z194,(R Z4067 u103 103),Z194,Z194⟩,Z1259,Z2112,Z3422⟩,⟨⟨Z512,(R Z4155 u115 115),Z512,Z512⟩,Z1428,Z2307,Z3704⟩,⟨(R Z695 u16 16),Z1617,(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨(R u82 Z1008 82),Z1868,Z3003,Z3991⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,(R u18 Z1297 18),(R u98 Z2160 98),Z3539⟩,⟨Z554,Z1464,(R u48 Z2342 48),Z3760⟩,⟨(R u80 Z815 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 Z1932 98),Z3112,Z4013⟩⟩⟩,⟨⟨⟨⟨Z88,Z4035,Z88,Z88⟩,Z1132,(R u48 Z2016 48),Z3223⟩,⟨⟨(R u79 Z331 79),(R Z4112 u103 103),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2228 48),Z3613⟩,⟨Z624,Z1508,(R u63 Z2394 63),Z3816⟩,⟨(R u82 Z910 82),Z1769,(R u120 Z2897 120),Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4053 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1228 120),Z2083,Z3324⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1403,Z2269,Z3654⟩,⟨(R u79 Z659 79),Z1535,(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z970,(R u98 Z1829 98),Z2965,Z3958⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4072,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1268,(R u34 Z2119 34),Z3452⟩,⟨⟨Z522,(R Z4160 u117 117),Z522,Z522⟩,Z1433,(R Z2324 u111 111),Z3721⟩,⟨Z722,(R (R Z1631 u16 16) u31 31),Z2647,(R Z3900 u87 87)⟩,⟨(R u82 Z1012 82),(R (R Z1899 u103 103) u117 117),Z3015,Z3995⟩⟩,⟨⟨⟨Z276,(R Z4092 u115 115),Z276,Z276⟩,(R u18 Z1306 18),Z2172,Z3553⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),Z2354,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),Z2753,Z3920⟩,⟨(R u18 Z1082 18),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),(R Z4017 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2034 u56 56),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z374 u16 16),Z4117,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1388 u95 95),(R u48 Z2235 48),Z3617⟩,⟨Z637,Z1513,(R u48 Z2449 48),Z3833⟩,⟨Z917,(R u34 Z1800 34),Z2932,Z3944⟩⟩,⟨⟨⟨Z174,Z4058,Z174,Z174⟩,Z1239,Z2091,Z3333⟩,⟨⟨(R u65 Z449 65),(R Z4144 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1411,Z2276,Z3682⟩,⟨Z669,Z1541,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),Z2989,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1280,(R u34 Z2132 34),Z3489⟩,⟨⟨(R u79 Z539 79),Z4167,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1439,(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z1654 u95 95) u128 128),(R Z2673 u56 56),Z3904⟩,⟨Z1027,(R u34 Z1906 34),Z3085,Z4002⟩⟩,⟨⟨⟨Z293,Z4098,Z293,Z293⟩,(R u82 Z1323 82),(R Z2193 u59 59),Z3574⟩,⟨Z573,(R (R Z1495 u95 95) u125 125),Z2364,Z3791⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),(R Z2779 u56 56),Z3924⟩,⟨(R u18 Z1094 18),(R u98 Z1950 98),(R Z3123 u128 128),(R Z4021 u87 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
