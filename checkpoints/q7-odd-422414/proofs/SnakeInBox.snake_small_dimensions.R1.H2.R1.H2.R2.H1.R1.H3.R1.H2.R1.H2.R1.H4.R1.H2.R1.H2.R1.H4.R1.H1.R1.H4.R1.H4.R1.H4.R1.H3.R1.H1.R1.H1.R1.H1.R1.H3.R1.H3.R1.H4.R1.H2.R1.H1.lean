import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s2578003 : Store4 := (node (node (node (node (node (lf 90119) (lf 132503030849709) (lf 53332555702301) (lf 3539291)) (node (lf 783713206245908614) (lf 103916399599773) (lf 7584161865) (lf 133050571571216)) (node (lf 14832345243) (lf 99740291179273090748661770) (lf 1666395641519685682) (lf 13825064995)) (node (lf 32438747504683) (lf 132506252353737) (lf 3473695) (lf 1876163))) (node (node (lf 4765048839) (lf 100617462112403) (lf 6510338127) (lf 3244397)) (node (lf 3422773267) (lf 1859779) (lf 130307900137643) (lf 15436284006)) (node (lf 10537345169) (lf 15906480331) (lf 1990839) (lf 16912449571)) (node (lf 1417261) (lf 1744981) (lf 3457327) (lf 128656685744206))) (node (node (lf 2885787659) (lf 12282290327) (lf 123709823844560) (lf 3375481)) (node (lf 87421443301523) (lf 6912860231) (lf 139104396091627) (lf 10469810204)) (node (lf 160535408902178) (lf 114912858300559) (lf 139104127525053) (lf 12483739706)) (node (lf 15906250925) (lf 1777753) (lf 3473729) (lf 131956428636256))) (node (node (lf 25840603750411) (lf 103366643826842) (lf 1892455) (lf 3539327)) (node (lf 50031738740763) (lf 5973286921) (lf 1657386792527921200) (lf 123155906297886)) (node (lf 96218610196615) (lf 53331750395921) (lf 3547567) (lf 12482986042)) (node (lf 96218744414351) (lf 12765570287955625001034) (lf 3457359) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 132503030833297) (lf 105181121517887267174711324) (lf 3408225)) (node (lf 44533509398543) (lf 139100905906333) (lf 1080992019110461640) (lf 1245219)) (node (lf 1288081172555055118) (lf 128656552321218) (lf 16309313715) (lf 15033172003)) (node (lf 58827026554891) (lf 8855378520966094717072) (lf 3195173) (lf 15705071722))) (node (node (lf 10134610055) (lf 133603213631667) (lf 6376087583) (lf 3375473)) (node (lf 12013707411) (lf 1679555) (lf 129207784521898) (lf 16912679036)) (node (lf 86871888822416) (lf 15906611405) (lf 958569) (lf 11677491246)) (node (lf 7315234859) (lf 5973385237) (lf 3277107) (lf 15033172058))) (node (node (lf 2885902347) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 100615582834823) (lf 98531217785703672605851654) (lf 139104127639725) (lf 131951865233436)) (node (lf 1417385) (lf 114363102478478) (lf 139104060407996) (lf 1491034)) (node (lf 1433647) (lf 794713) (lf 3178821) (lf 15436914790))) (node (node (lf 43433863667727) (lf 1548349) (lf 1612345848116068390) (lf 10939924496)) (node (lf 87421711769747) (lf 13490512009) (lf 132507057660081) (lf 128653464518686)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 3375377) (lf 126456320278586)) (node (lf 96768768655502) (lf 1810525) (lf 3244369) (lf 133057014022256)))) (node (node (node (lf 106663500726406) (lf 1080961229026328720) (lf 123709890863261) (lf 3539297)) (node (lf 11879456911) (lf 1597507) (lf 1925227) (lf 12483493946)) (node (lf 87421577519247) (lf 7315497035) (lf 13724936101522781798484) (lf 15435874339)) (node (lf 90068884532266470469812234) (lf 7718215763) (lf 3326245) (lf 16241942642))) (node (node (lf 13355901063) (lf 12685058227) (lf 1843297) (lf 3506545)) (node (lf 7748434236364146507923) (lf 1876169) (lf 62129722712109) (lf 95667980976156)) (node (lf 319523) (lf 44535523139599) (lf 2072701) (lf 123156980039726)) (node (lf 4094009357) (lf 16443449557) (lf 3391803) (lf 15704342618))) (node (node (lf 1171471) (lf 1414163272302936090) (lf 827491) (lf 3441021)) (node (lf 1269787) (lf 127007486173319) (lf 8855504637150434525356) (lf 10940039198)) (node (lf 1876141) (lf 53331750412365) (lf 3187075) (lf 15436529766)) (node (lf 25841409253391) (lf 123709622493337) (lf 3293509) (lf 16108003440))) (node (node (lf 113809185431687) (lf 68723570860077) (lf 15638257831) (lf 13087408144)) (node (lf 86871888846994) (lf 1663051) (lf 132506990543024) (lf 11677319203)) (node (lf 11879653543) (lf 132505178595533) (lf 3244315) (lf 138550948364346)) (node (lf 3288719377) (lf 53332555816989) (lf 3359063) (lf 3288719377)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 1008927826794610844) (lf 3457383)) (node (lf 3422724115) (lf 811075) (lf 1630362445917470794) (lf 1245274)) (node (lf 15100797085) (lf 7315628109) (lf 1135041812513980628) (lf 16107044899)) (node (lf 129205167055019) (lf 7718199315) (lf 3244331) (lf 123159127523406))) (node (node (lf 84122371432583) (lf 1098981675319574676) (lf 1585320401457348688) (lf 3539315)) (node (lf 1237015) (lf 1630279) (lf 68727060930605) (lf 13087506460)) (node (lf 1368227) (lf 12322848423588720623630) (lf 1711436585663037500) (lf 128654538260526)) (node (lf 12684992683) (lf 1540282755513466950) (lf 3350935) (lf 15033213024))) (node (node (lf 43431850270727) (lf 103916399583387) (lf 1876195) (lf 3408255)) (node (lf 32437673615379) (lf 5436416071) (lf 62129722695761) (lf 10603749406)) (node (lf 56628003266567) (lf 62128917192783) (lf 3326211) (lf 16912924796)) (node (lf 1360112928808026126) (lf 51133398278219) (lf 3244363) (lf 16913309820))) (node (node (lf 96217938911367) (lf 8389107741) (lf 1044962122311188646) (lf 15369109520)) (node (lf 33537051025421) (lf 50033081278475) (lf 64329148555347) (lf 12483584058)) (node (lf 15637815465) (lf 132506252353743) (lf 3522845) (lf 15033172035)) (node (lf 7583703085) (lf 68725718605853) (lf 3359067) (lf 7583703085))))) (node (node (node (node (lf 548875) (lf 97318524493969) (lf 68725987057693) (lf 3244381)) (node (lf 927828394321764486) (lf 139100906021037) (lf 132506789404873) (lf 138548129792016)) (node (lf 1302559) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 13825761358)) (node (lf 58827026571307) (lf 123709085524113) (lf 3490079) (lf 15435874371))) (node (node (lf 9597689991) (lf 102816485367955) (lf 6510338079) (lf 3309933)) (node (lf 5570256915) (lf 696393) (lf 129758144512202) (lf 15704719466)) (node (lf 15100780697) (lf 13758980237) (lf 1892535) (lf 16912769148)) (node (lf 3288703019) (lf 5973385299) (lf 3522863) (lf 131955220676686))) (node (node (lf 1812062219) (lf 100617260679318) (lf 1859683) (lf 3424633)) (node (lf 100615582834835) (lf 5302181895) (lf 132507057873101) (lf 15369207836)) (node (lf 1384611) (lf 114912858267791) (lf 139104597410012) (lf 1491011)) (node (lf 12684992653) (lf 6510288981) (lf 3506497) (lf 133055940280416))) (node (node (lf 43432789794827) (lf 103366643761306) (lf 57731273482279) (lf 10201726992)) (node (lf 50031738707987) (lf 14027399367) (lf 1657386792527724592) (lf 10604027934)) (node (lf 127005338443943) (lf 62128917192777) (lf 3383707) (lf 123157785346106)) (node (lf 792729753094504590) (lf 12765570287955625000986) (lf 3490127) (lf 131957099724906)))) (node (node (node (lf 1597575) (lf 132503030800529) (lf 139103322218709) (lf 3440993)) (node (lf 10035244958226898321416) (lf 1135011022027194524) (lf 1080992019110461608) (lf 1335448)) (node (lf 1288081172555022350) (lf 128656686538946) (lf 2007157) (lf 15033720928)) (node (lf 58827831861259) (lf 8855446076609772716176) (lf 3227941) (lf 16107044931))) (node (node (lf 11208351879) (lf 133603213598867) (lf 778319) (lf 3408241)) (node (lf 10403111059) (lf 1745091) (lf 1941613) (lf 86871887822876)) (node (lf 123155906789520) (lf 15906480269) (lf 958553) (lf 13087653934)) (node (lf 4094042157) (lf 7852499029) (lf 3309875) (lf 827482))) (node (node (lf 5033385995) (lf 32439015923739) (lf 8929260084949279064226) (lf 3375485)) (node (lf 100615985488019) (lf 127007486189767) (lf 139104396091597) (lf 133051376877596)) (node (lf 1482921) (lf 114363102445710) (lf 1139544861982818492) (lf 15033876576)) (node (lf 26941189349415) (lf 729161) (lf 3195205) (lf 15704342629))) (node (node (lf 81605370723237347941498886) (lf 4094124077) (lf 1612345298024710182) (lf 95667175669776)) (node (lf 102815008792731) (lf 14564335817) (lf 132506789224625) (lf 131951999451166)) (node (lf 127005338427527) (lf 101553901283135817486237712) (lf 3457297) (lf 128655343566906)) (node (lf 96218677297294) (lf 53332555817045) (lf 3260753) (lf 138554572243056)))) (node (node (node (lf 1105927) (lf 1080961229026295952) (lf 139103322218653) (lf 3309923)) (node (lf 14027202705) (lf 581699) (lf 59930565173323) (lf 1245251)) (node (lf 87421510402190) (lf 6241787981) (lf 139104664576213) (lf 15436374118)) (node (lf 102816082665643) (lf 63228026200147) (lf 3162407) (lf 16912449603))) (node (node (lf 13356032135) (lf 16443154611) (lf 53332555800657) (lf 3539313)) (node (lf 86321931657363) (lf 1745101) (lf 68726792478797) (lf 12215091228)) (node (lf 352291) (lf 44535523106831) (lf 68727329366109) (lf 11677769774)) (node (lf 7315365933) (lf 16443482325) (lf 3506491) (lf 16107044954))) (node (node (lf 17043571204107) (lf 1414162721943142426) (lf 860261) (lf 3539325)) (node (lf 32437673631771) (lf 927851487757353094) (lf 9298226494919463764140) (lf 95668115193886)) (node (lf 1876149) (lf 44535523155985) (lf 3227907) (lf 15704965226)) (node (lf 1360113478899417126) (lf 123709622395033) (lf 3342661) (lf 16241279077))) (node (node (lf 96217938927759) (lf 68723570860061) (lf 128108608413863) (lf 113259361976336)) (node (lf 102265185861787) (lf 50033081294923) (lf 132506722107568) (lf 1490979)) (node (lf 11342766217) (lf 114912858316945) (lf 3375389) (lf 13826023502)) (node (lf 7583703087) (lf 68725718605909) (lf 3408215) (lf 7583703087)))) (node (node (node (lf 4764852231) (lf 1378133375235407890) (lf 1135028616360984732) (lf 3391851)) (node (lf 1812127763) (lf 1630403) (lf 1630362445917470762) (lf 15033630816)) (node (lf 10671562897) (lf 7315496973) (lf 1135041812513980596) (lf 16107462768)) (node (lf 837765199746654370) (lf 63228026183699) (lf 3309867) (lf 13825253454))) (node (node (lf 92918464454791) (lf 100617327796375) (lf 1585320401457315920) (lf 3309941)) (node (lf 2080563219) (lf 5302198343) (lf 110016382146554406048989228) (lf 113260167282716)) (node (lf 1400995) (lf 12322848423588720590862) (lf 1711436585662906428) (lf 131953073193006)) (node (lf 11611234445) (lf 1540282755513466902) (lf 3375425) (lf 15369764960))) (node (node (lf 25840603766799) (lf 102816351084699) (lf 1908965) (lf 3441023)) (node (lf 50029859659795) (lf 5973286983) (lf 62129722695729) (lf 13087522846)) (node (lf 1324083581831888902) (lf 53331750412305) (lf 3350935) (lf 12482797626)) (node (lf 97318524510375) (lf 51133398278171) (lf 3293515) (lf 128658296356966))) (node (node (lf 113810124955783) (lf 11658900734477227884572) (lf 1908841) (lf 126453501706256)) (node (lf 10478164998020038606868) (lf 58829174300683) (lf 64329148424243) (lf 1597475)) (node (lf 15637749897) (lf 123709085573265) (lf 3359007) (lf 15033983072)) (node (lf 7583703057) (lf 68725987057749) (lf 3391835) (lf 7583703057))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030849705) (lf 68725718556701) (lf 3318163)) (node (lf 927837190414786694) (lf 139100906021021) (lf 132506789404841) (lf 10470227996)) (node (lf 17044242358287) (lf 129206509478091) (lf 16443662563) (lf 737315)) (node (lf 58827831877675) (lf 132505178546321) (lf 3522847) (lf 15436636262))) (node (node (lf 11208302727) (lf 133603213615283) (lf 778331) (lf 3342701)) (node (lf 5570453523) (lf 11953940565911115726914) (lf 129758144512170) (lf 16107372656)) (node (lf 15100780689) (lf 14832771277) (lf 16242229430) (lf 12215238702)) (node (lf 4094009387) (lf 6241820755) (lf 3309873) (lf 133054732320846))) (node (node (lf 2885804043) (lf 1531963) (lf 63229100089443) (lf 3449251)) (node (lf 87421443301511) (lf 56630151012359) (lf 132507057873069) (lf 126454307012636)) (node (lf 1417379) (lf 114363102478534) (lf 139104597409980) (lf 1597622)) (node (lf 15906349229) (lf 729173) (lf 3522881) (lf 138553498501216))) (node (node (lf 25840603750407) (lf 846779546229620890) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 50031738707979) (lf 14564270279) (lf 1657386792259289136) (lf 15369224222)) (node (lf 100616656707719) (lf 53331750363153) (lf 3293449) (lf 12483076154)) (node (lf 96768768688294) (lf 12765570287955624935450) (lf 3178833) (lf 133056611369066)))) (node (node (node (lf 1335443) (lf 797232803100295312) (lf 123709890928797) (lf 3490145)) (node (lf 10035389090457605750796) (lf 499761) (lf 1049465172316979368) (lf 11678187566)) (node (lf 10551960965571011592206) (lf 5436448843) (lf 8389566579) (lf 1876003)) (node (lf 90067113590792198824411146) (lf 1728595) (lf 3260709) (lf 16107724912))) (node (node (lf 13355835527) (lf 8929043885775664726162) (lf 778271) (lf 3457393)) (node (lf 12013723795) (lf 1679561) (lf 68727060930667) (lf 10469269532)) (node (lf 123155772539024) (lf 1695823) (lf 860249) (lf 113261375242286)) (node (lf 3288702989) (lf 7852433429) (lf 3326259) (lf 1876058))) (node (node (lf 42333143965709) (lf 1414163272303001642) (lf 8929278099347788546210) (lf 3391869)) (node (lf 100615985488007) (lf 113812943986823) (lf 139104396091565) (lf 138548935098396)) (node (lf 1876137) (lf 113813011087502) (lf 3129438) (lf 1491045)) (node (lf 26941189349391) (lf 6510288981) (lf 3227973) (lf 15705350250))) (node (node (lf 87420906365063) (lf 4094124061) (lf 15638257891) (lf 12214992912)) (node (lf 102814874558611) (lf 15638077641) (lf 132506990739664) (lf 133051511095326)) (node (lf 8486285992611741450374) (lf 101553901350691461164236816) (lf 3490065) (lf 131953878499386)) (node (lf 1450033) (lf 53332555817037) (lf 3342673) (lf 138554706460786)))) (node (node (node (lf 2617319431) (lf 1080961228892078224) (lf 139103053717661) (lf 3342691)) (node (lf 7674638247921714299016) (lf 614467) (lf 59930564976683) (lf 1597592)) (node (lf 10671595673) (lf 7315529805) (lf 139104664576181) (lf 15704342563)) (node (lf 129204361732267) (lf 7718264915) (lf 3211559) (lf 16913031292))) (node (node (lf 7305658333200028598407) (lf 12685058197) (lf 12986944728738600517712) (lf 3391859)) (node (lf 99516071190675) (lf 1876173) (lf 68726792478765) (lf 102265050841116)) (node (lf 417827) (lf 43435743043599) (lf 68726792364093) (lf 15369355310)) (node (lf 7315234829) (lf 5973368855) (lf 3522875) (lf 16241279066))) (node (node (lf 25839664226315) (lf 103916399648939) (lf 893029) (lf 3359103)) (node (lf 50029859676187) (lf 1035937878814244998) (lf 9298240007367613317292) (lf 12215107614)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 3260675) (lf 16107618416)) (node (lf 1360113478899417102) (lf 123159866671304) (lf 3162439) (lf 16242221170))) (node (node (lf 113810124972175) (lf 4094009373) (lf 15504007335) (lf 9664413712)) (node (lf 102265051635858) (lf 58829979623499) (lf 1085497268139327664) (lf 1491107)) (node (lf 15637749927) (lf 123709085573321) (lf 3391773) (lf 737347)) (node (lf 62125695688721) (lf 51133398294557) (lf 3424599) (lf 62125695688721)))) (node (node (node (lf 2617434119) (lf 1378164161560985618) (lf 6510338139) (lf 3457387)) (node (lf 3422740499) (lf 1663171) (lf 1630362445917274154) (lf 1245285)) (node (lf 15100797081) (lf 14027432139) (lf 1103514964915290292) (lf 16241279011)) (node (lf 1053937981860438178) (lf 102158438020455122562727954) (lf 3326251) (lf 15369617486))) (node (node (lf 900812294115631238) (lf 12282388647) (lf 15101305041) (lf 3342709)) (node (lf 2080563207) (lf 56630151028807) (lf 110016824868412175078228012) (lf 10469720092)) (node (lf 1466531) (lf 12322848423038629232654) (lf 1711436585126035516) (lf 133052584837166)) (node (lf 15906218155) (lf 1540282755513368598) (lf 3408193) (lf 126458870415456))) (node (node (lf 43432789811215) (lf 846779546229620890) (lf 1941733) (lf 3473791)) (node (lf 32437673615371) (lf 5973352521) (lf 62129722499121) (lf 113260301500446)) (node (lf 1324114368157466630) (lf 62127843434513) (lf 3482023) (lf 13087752250)) (node (lf 97318524510351) (lf 51133398212635) (lf 3342667) (lf 131956831289446))) (node (node (lf 113811198697607) (lf 103916399665309) (lf 7584161895) (lf 128652524994576)) (node (lf 10478164998020038606860) (lf 58829979607051) (lf 1666395641519816786) (lf 1335363)) (node (lf 1044931881915957384) (lf 132505178595473) (lf 3408159) (lf 1876035)) (node (lf 11216124826914795126800) (lf 53332555767837) (lf 3473755) (lf 11216124826914795126800))))) (node (node (node (node (lf 1204359) (lf 132503030849681) (lf 68725718491165) (lf 3375457)) (node (lf 1187857) (lf 139100905971869) (lf 132506789159081) (lf 10604445726)) (node (lf 1288081172555055126) (lf 113263389532354) (lf 16443662515) (lf 1335386)) (node (lf 58827831894059) (lf 132506252353681) (lf 3178789) (lf 15704342595))) (node (node (lf 13355786375) (lf 102816619585683) (lf 6376087631) (lf 3285391)) (node (lf 10403094675) (lf 1646787) (lf 129758144315562) (lf 16241590386)) (node (lf 15100747921) (lf 15906513101) (lf 7852597337) (lf 102266258800686)) (node (lf 3020251149) (lf 6241853525) (lf 3162419) (lf 138552290541646))) (node (node (lf 5033287691) (lf 33539064487979) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 100615985504407) (lf 6912794631) (lf 139104127639757) (lf 128653330300956)) (node (lf 1482915) (lf 936862535504150670) (lf 139104597278908) (lf 13825917006)) (node (lf 15906218125) (lf 6510288969) (lf 3547567) (lf 15435874405))) (node (node (lf 43432789794823) (lf 102816283967642) (lf 1612345848116297766) (lf 86871082516496)) (node (lf 85231410240267290920763402) (lf 15638012103) (lf 132507057856721) (lf 126454441230366)) (node (lf 100617059360903) (lf 62128917192721) (lf 3244303) (lf 15369453626)) (node (lf 96768768688270) (lf 12765570287405265141786) (lf 3211601) (lf 138554169589866)))) (node (node (node (lf 1597587) (lf 1080961229026328744) (lf 139103322218701) (lf 3514795)) (node (lf 10035389090457605750792) (lf 21475328048) (lf 1080992018976014504) (lf 1491096)) (node (lf 10671579279) (lf 6241755211) (lf 7852679253) (lf 1335397)) (node (lf 90068884478223274941366282) (lf 6107603027) (lf 3309861) (lf 16241279043))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 6375989279) (lf 3482023)) (node (lf 12013756563) (lf 1745097) (lf 62129722712141) (lf 10940022812)) (node (lf 1335331) (lf 44535523139655) (lf 206715971502168) (lf 11677679662)) (node (lf 7315267629) (lf 14832836821) (lf 3359035) (lf 15435874394))) (node (node (lf 112161730035853) (lf 1414163272303001626) (lf 1876069) (lf 3416479)) (node (lf 972861642219094152) (lf 127007083520135) (lf 139104127393965) (lf 10603487262)) (node (lf 1482925) (lf 1712209) (lf 3162371) (lf 1876150)) (node (lf 26941189316623) (lf 6510288969) (lf 3260741) (lf 16107044965))) (node (node (lf 96216999387271) (lf 8389107771) (lf 15638257863) (lf 102264245534736)) (node (lf 102815008776339) (lf 15638143177) (lf 132506990739632) (lf 138549069316126)) (node (lf 8486322021408760414342) (lf 123709085573325) (lf 3162391) (lf 133053390143546)) (node (lf 3288719405) (lf 68725987057755) (lf 3277139) (lf 3288719405)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 139103053652125) (lf 3424615)) (node (lf 1204243) (lf 680003) (lf 58830516477995) (lf 13825671246)) (node (lf 10671595665) (lf 5436448781) (lf 139104664330421) (lf 15704809578)) (node (lf 129205167038635) (lf 6107586579) (lf 3162411) (lf 13825163342))) (node (node (lf 145140366778374) (lf 16443220149) (lf 1585320401457348696) (lf 3424627)) (node (lf 117110136316053) (lf 1026937276964864194) (lf 68727060930637) (lf 10469531676)) (node (lf 811043) (lf 12322848423588720623686) (lf 1711436585663037532) (lf 126455514972206)) (node (lf 11879686315) (lf 5570617367) (lf 3277117) (lf 16912449626))) (node (node (lf 17043571204103) (lf 103916399648923) (lf 958565) (lf 3383707)) (node (lf 50031738724379) (lf 1646665) (lf 1974385) (lf 102265185058846)) (node (lf 1368103) (lf 44535523123217) (lf 3293443) (lf 16241836146)) (node (lf 1360113478899384334) (lf 119311240331416) (lf 3342663) (lf 16912449637))) (node (node (lf 113811198713999) (lf 8389107757) (lf 15503777959) (lf 123154966773776)) (node (lf 1286173) (lf 58829979639883) (lf 1990771) (lf 12482723875)) (node (lf 11879653513) (lf 132505178595529) (lf 3490077) (lf 1597530)) (node (lf 3288702993) (lf 68725718605901) (lf 3490135) (lf 3288702993)))) (node (node (node (lf 4764917767) (lf 102816619602099) (lf 794719) (lf 3178861)) (node (lf 5570224147) (lf 1728707) (lf 1630361895557480490) (lf 1876120)) (node (lf 15100797073) (lf 14832738507) (lf 1990887) (lf 16241680498)) (node (lf 1053944578930204834) (lf 133055135768770) (lf 3359023) (lf 126457662455886))) (node (node (lf 900812294652559497) (lf 12282388631) (lf 15101272273) (lf 3252619)) (node (lf 1252017190627065862) (lf 6912811079) (lf 110016824881924623227781164) (lf 123155772080156)) (node (lf 1859747) (lf 114912858300615) (lf 139104664527069) (lf 138550143057966)) (node (lf 12685025453) (lf 1540282755110715414) (lf 3440961) (lf 128657893703776))) (node (node (lf 43433863553039) (lf 103366643826858) (lf 2007269) (lf 3506559)) (node (lf 50029859659787) (lf 7047094345) (lf 1657386792527921232) (lf 10603937822)) (node (lf 100617059377319) (lf 62128917192781) (lf 3514795) (lf 113262180548666)) (node (lf 97318524477583) (lf 50033349713947) (lf 3359055) (lf 133056342933606))) (node (node (lf 113811198828687) (lf 139100906021045) (lf 7047274569) (lf 131951059927056)) (node (lf 12684861595) (lf 99739700883462732043010058) (lf 1666395641519816754) (lf 1597603)) (node (lf 1400875) (lf 132506252353741) (lf 3440927) (lf 1597541)) (node (lf 97318524526737) (lf 68725987057741) (lf 3490139) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19aa3f7c4550979 0xcda3f8c1fb03e6 0x11923f9c3590842 0x119a3fac2930532) (w 0xd223fbc131026e 0x13923fcc34d05c6 0x16c0ea47fb8fe2 0x15ee32b857a8ffb)) (q (w 0x11f43de47ff8b76 0x200e32b85ba9003 0x41a402c7ff051d 0x2ac130480781c2) (w 0xdce1b983489013 0x190a2e2c5610b89 0x20362df880b8c8a 0x182a407c0e10ec5))) (q (q (w 0x1392305c6430c8a 0x11f4297464383f6 0x204e2bd86069023 0x157c40ac65f0a99) (w 0x206608588178b06 0x206e2b186550a99 0x195c32a481d8c82 0x10ec40fc54d0c0e)) (q (w 0x16be32b85ae9043 0x208e3ee83670cf5 0x209637583670ccd 0x5042e886050b1d) (w 0x157430c4827854a 0x2042414c46b0c33 0x200c2cf482b903a 0xa7415084a28b3f)))) (q (q (q (w 0x20b632b86289007 0x11f42a684e50caa 0x20c6303843a905f 0x18822c2c5610b09) (w 0x12f42c588338c7e 0x20cc2e648358282 0x15b225ec2a5097a 0x6640f5456d8c1e)) (q (w 0x1ecc1f886c89067 0x16843178580906f 0x20ee13686c89073 0x10ea40ec81d0a5d) (w 0x10943d4483d86ce 0x384084483f883e 0x1fee23e87fa9083 0x2082421c18703a9))) (q (q (w 0x1392422c7630792 0x18a421d88478a5a 0x8ac00848498c0e 0x191c2d3484b827a) (w 0x50410e85870b4f 0xb9c239848c843b 0x213e41c8108909b 0x21460dc81bd0a89)) (q (w 0x13b22d7c5af0b75 0x16840eb48538982 0x18fc2e648558aba 0x216626084a290af) (w 0x216e326864f0c11 0x170c42ec60f0c19 0x178631785e08b87 0x16f22f1c60f0bc5))))) (q (q (q (q (w 0x16f6147864d0c9e 0x17e242fc4250dbd 0x218e30388618cae 0x16c22d9c55f0b65) (w 0x16cc2ff48658c9e 0x1ddc38380108b67 0x219e3b080ed0e0f 0x42434c8610c95)) (q (w 0x42435c7230f2a 0x42385c70b0ef6 0x153237cc75d0df2 0x102c15b465b8cb6) (w 0x170c147486d881e 0x16862ae85a08b87 0xada42ac8550b81 0x117c2a1486f86de))) (q (q (w 0x19142fa487188ba 0x17c2439c57f0beb 0xc9c2a145f18cae 0x16ea43ac2b70a3a) (w 0x4243bc28f1036 0x168a37ac7450dea 0xf243a545a38ac2 0x21ee327864c90f3)) (q (w 0x44a2afc55f0b05 0x1fc0f3487d80fe 0x22062e482a490ff 0x220e22e845f0a89) (w 0x1c8e3ec872302a9 0x156e0a0855b0b21 0x1d8a2c8c81f0871 0x3bc3834885883e)))) (q (q (q (w 0x22260cc81e4910f 0x129a445c0ef0021 0x2154147488d8332 0x223e32b85de90ab) (w 0x193c2fd48918c0e 0x16022f9c5f31127 0x10b436948958bc2 0x2266040834a912f)) (q (w 0x217a44dc29b05a9 0xe543d7442d885a 0x1b3244ec7df10bf 0x21da44fc26f04da) (w 0x9b436248a184f2 0x9b43b748a38ed2 0x9e439f48a58d96 0x11f423448a78d62))) (q (q (w 0x1dcc38180109153 0x22ae22286e88e07 0x11143df48ad8dda 0x1afc06a87a8915f) (w 0x5b609c816c9163 0x13c427782ed0919 0x197e307865e9167 0x87c12f45838b06)) (q (w 0xbac17784f2916b 0x15762ae862c916f 0x1afc3e283f90f51 0xabc159838a9173) (w 0x22ee168834a8717 0x134a31bc6450c6d 0x6e40ce48bd88ba 0x222c45fc26104ce)))))) (q (q (q (q (q (w 0x191c2a7488b80f6 0x50400285871183 0x60e0c181891187 0x1d7c36b80750cdd) (w 0x231e28684fe918b 0x76231ac64f0c69 0x89c44548c9830e 0x232e290874a9117)) (q (w 0x148c3a548cd8f86 0x234628686ee919f 0x167e0ea859f051d 0x12469c2170485) (w 0x226a2a7c5510a9e 0x21ec315455185c6 0x2356018834a8c57 0xd2246bc50d0a01))) (q (q (w 0x67a2a8c34d0aa2 0x23660f581e9036e 0x236409c813b03d5 0x16be2d7825091b3) (w 0x16d246dc377056d 0x143429d45618ac2 0x4fc22c844a8b6b 0x237e137853891bb)) (q (w 0x1392470c17f04a1 0x1292471c36703ea 0x20b42ef48e58982 0x20b628585428bbf) (w 0x239e2a483b30831 0x1512474c19903cd 0x13042a148e791ce 0x1484291844a91d7)))) (q (q (q (w 0x23b629384fc8897 0x151a477c3b10a39 0x12ac41648f18466 0x1876317861c905b) (w 0x23ce2a482370a85 0x23d60de81c103cd 0x23de0dc81bf03cd 0x186a47cc17103cd)) (q (w 0xddc1a5461b8c9e 0x23f627484d091f7 0x9a447fc4ab0a91 0x240e2b0824c9203) (w 0x1262482c48309d9 0xecc2a449078956 0x242e28687a69213 0x22fa486c3790881))) (q (q (w 0x5f245fc2670276 0x19fa487c2e905ce 0x7cc488c73b03e2 0x1fc448849138392) (w 0x2456256853c9223 0x185a48bc4ad09c5 0x53c10a46178c8a 0x13c40bc848c8c8b)) (q (w 0x524108491989da 0x187424e42118426 0xdd61ba886e8427 0xd12437c07f0699) (w 0x1a2c008491b86f2 0x192c29e468b8d2a 0x23042e445638ac6 0x422e4c2a5000a))))) (q (q (q (q (w 0xe0415b41438286 0x230611482668d2b 0x1cba48ec3b10a85 0x109434c491f884a) (w 0x243e48782d49243 0x18c22e1c5c3086d 0x16c33646318c1e 0xc6c0da88269247)) (q (w 0x3f429d853d075a 0x6d62b9864b01f6 0xc6e0838813086d 0x10da1d6c64f0af9) (w 0x224c32c4573903e 0x204e2a683e10afb 0x172240fc41d07de 0x6d2179c2f305f2))) (q (q (w 0x134a0dac27901aa 0x92c28142f98652 0x158c2fc424b893e 0x142c29744d387c2) (w 0x12b424c456388f6 0xeb61d685fa8bf3 0xda415288570bd1 0xe5c1c785c88bf7)) (q (w 0xf4c1e882b690af 0x7b423d84f2924b 0x1a561bf8694924f 0x24a617b80d507c9) (w 0x13cc27681c105f1 0x8cc11b825e9257 0x24be0698106925b 0x7aa498c3ef07c9)))) (q (q (q (w 0xac44c48f991f2 0x218c21b48998696 0x42249ac3e31267 0x17722c1c54d0b06) (w 0x1418085590b72 0x1836318860c926f 0x2062318c817020d 0xd6426f481780ba)) (q (w 0x24ee1aa843a9273 0x18c249ec3e90ae5 0x197c2fb493f81c2 0x182421b465f8a9a) (w 0x15324a0c64d0c9e 0x100c2b949438cb2 0x1cfc14286b0928b 0x15ca4a3c3ef07e2))) (q (q (w 0x193c32c494987de 0x14dc326c54d0c9a 0x2de05b80ce8cb3 0x15322e9c5d30549) (w 0x252e317865d8cba 0x1c924a6c85b0a6d 0x181c21c494f8a42 0x17da32ac6550cae)) (q (w 0x158433045f78c1e 0x1b4a32bc54d04a6 0xd3c1a24951823a 0xd24016834492a7) (w 0x255e139824e92ab 0x2552316c94b0c59 0x193c4a1494b86f2 0x256e1ac843892b3))))))) (q (q (q (q (q (q (w 0xb561a2895505a9 0x257619483270881 0x1a324afc1270d19 0x11f4232495192a2) (w 0x17362e682a492c3 0x20c2499c93307c1 0x25642d84831869e 0x25224acc2510b63)) (q (w 0x3841294949883a 0xdd418282d492c7 0x3841f24965856e 0x17462e882a492cf) (w 0xf5a4b4c4290a99 0x6bc25e496b823a 0x182e305852e897b 0x17419c88910871))) (q (q (w 0x183c2ff489186b6 0x16c62d8824e8bff 0x150a4b6c3070945 0x19544b4496f8816) (w 0x15f41f1465587de 0xb0419b457d8a9a 0x25c616087f292d3 0x25ce12a81b90335)) (q (w 0x1c9a4bac05d0211 0xa8446e497784a2 0x8be09e822e91bb 0x147228cc45f0a31) (w 0x4fc226451d88be 0xb4e14d82d2889b 0x66a116c13d0459 0x4ec0cf419b8276)))) (q (q (q (w 0x67609d819c833f 0xe7a183c29d060d 0x4e40b7429f853e 0xe7e22d884c82df) (w 0xc2228dc45f0a35 0x11742684309853a 0xc2e14e830a89a3 0x1222245c45b0915)) (q (w 0x116c247448988b6 0x135622e84d4891f 0x23ba246c45b0919 0x4fc225484d88be) (w 0x23be09e89728897 0x14420c7c133031d 0xa54181451188ae 0xc0614a83008607))) (q (q (w 0x64217fc29505fd 0x4d410d41918266 0x56e098815a8437 0x12ea25fc455097d) (w 0xa5c1ce44bb88aa 0x636099818c873b 0xb220aec13102b9 0x4dc22442c98526)) (q (w 0x111e09b84468893 0x201a47ec45d11f9 0x107449848078852 0x25ce21188409263) (w 0x243a10ec1350439 0xa5449b490f8536 0x60e0998182926f 0x215a14ac29505e5))))) (q (q (q (q (w 0x107449a42f3852e 0x222e006888a90af 0x21d232ac4230ca9 0x155c002487590e2) (w 0x15662ac80048aaf 0x122a9c5530009 0x161c0a040058aaa 0x161e2c481408aab)) (q (w 0x5022c4c58b0281 0x163c0a0458b8b1a 0x16362e582a48283 0x1532152c5cf0549) (w 0x193c2ba454d8cc2 0x15ae317856a8aeb 0x15e22bbc60f0aed 0x191c2ea45798b8e))) (q (q (w 0x15be323856e8b1f 0x165a2c9c6470b25 0x19242c345978c8e 0x1636324858c8b0f) (w 0x16222a9c63f0aa5 0x18fc2e645898c7e 0x172e31385ea8b8f 0x162a002c6270009)) (q (w 0x189c152458b8c4e 0x15963028564854b 0x155a2e6c6050bb5 0x18142e845578c0a) (w 0x16762dc859c8b9f 0x15622d6c5b90b59 0x4e400845598b72 0x51e0a380108273)))) (q (q (q (w 0x4209fc13f0021 0x4ec008412f825e 0x4f609e80108277 0x420a2c1450021) (w 0x1c3c00845b98dfa 0x175636880108ba3 0x422edc7130021 0x1c6c00845eb8e3e)) (q (w 0x183e35780108c0b 0x42313c7170021 0x240aa40118cd2 0x3600681548013) (w 0x11220aac6ff02a9 0xa6422344498532 0x11262288448888f 0x1132223c451088d))) (q (q (w 0x5d41cf444d88b2 0x112e150844a873f 0x4ba09fc2a1027d 0xa442dc412f8df6) (w 0x16e63bf85d08523 0x23f20aac78102a9 0x1b6c2ea45d1864e 0x176e3c285da8bab)) (q (w 0x18122f5c7910bd5 0x1ae430746058f1a 0x189e3c486268c1f 0x222a008c6710021) (w 0x2214422462f80fe 0xf2c1e285ce8c7f 0x192615c83448c8f 0xf9c1df81050679)))))) (q (q (q (q (q (w 0x197444985f50bc2 0x25a2327c9430cb6 0x1234279466185ee 0x19a645e81c10292) (w 0x14e2357c0d712ad 0x157443d84e1051a 0x4f2368c65d1286 0x48c34646fd8012)) (q (w 0x204a387c6b10dff 0xb74413471385ee 0x1c6e23f88268e2f 0x138a38fc5c5051d) (w 0x1102316c7f10c5a 0x132c48c478192d6 0x211644a81089027 0xc241a24885867a))) (q (q (w 0x13cc0e088bc9117 0x714268489589da 0x24d64b788fd8a8e 0x138a4abc0eb04c1) (w 0x25a61a7837b0fe2 0x24a24b7c2770ab5 0x211419c497987f2 0x25ee00380f4908b)) (q (w 0x211602e835d1089 0xf944bec39b0529 0x14ea4bfc42707c6 0x143445389818c9a) (w 0x10341f4891f0e7e 0xadc205894f0e7a 0xf8a48fc72b0e6a 0x3544a8486990d2)))) (q (q (q (w 0x148c392498387c6 0x261e1d683e2930b 0x14ea4c4c4ab09e1 0x21a613980d710d2) (w 0xf8427e84930a6d 0x13ec1f1449390f6 0xe2227dc53b0d5e 0xf2c1dc438992be)) (q (w 0x2ec05e8335052a 0x17dc2af86310212 0x250c44983e7102a 0x9e42de853a8d5f) (w 0x21da2dec50d07f2 0xa142a3498b84d2 0x16f44af87f0931b 0xa3c480896892bf))) (q (q (w 0x1fc440d85bb0c52 0xe244af873f06f6 0x1cec48f86ff0d62 0x247c220894f0e7a) (w 0x1fc601581388713 0xe241e8c3d10d19 0xe263958735056e 0x1b4c35880d50d5d)) (q (w 0x1bc4399811d0246 0x17406a85829203 0x47409186d30d62 0x12ec2e786228b07) (w 0x160c34649698366 0x1cb422083870cd6 0xe241e8891f121a 0xe263958735056e))))) (q (q (q (q (w 0x33a1e8c0510699 0xe243974583807a 0x1a3408e88968713 0xfe443443898712) (w 0x12e425b882690d3 0x15642eb82c8912f 0x23f647e85428baf 0x13ea48fc26f10ed)) (q (w 0xf8a27dc3f901ae 0x15224c7c0d507f2 0x23cc43a4991846e 0x1bfc358895f0e7e) (w 0x1cac193837f0e76 0x253c39e83890566 0x224c1fa83e290eb 0x1abe06a89430d5e))) (q (q (w 0x1c3a11bc2370a39 0x7b42de470f92be 0x104427886b10b7b 0x1cec1bf84410652) (w 0x253c39e83890e1e 0x103c43a84409327 0x1cbc1c489930e7e 0x13b423d881c90eb)) (q (w 0x152240ec50d0986 0x128a11bc543046e 0x7b41474993863e 0x12640d484be932b) (w 0xfa44a38548932f 0x105420b82b6928f 0x18924ccc549082f 0xebc48e499b8ab6)))) (q (q (q (w 0xf9a48ec237075f 0x5c4bf499d8496 0x1b4c06a86310212 0x19ac090811b0d62) (w 0x1bc4399843906b6 0x12ee31084ba92ff 0xf3c1e6897f0d19 0x205442e85ff0abe)) (q (w 0x48434646218ae6 0x10ec1ad897f8cd6 0xfc4358881510ba 0x13b2310c3c90c42) (w 0x13ba4cfc2e705c6 0x15ca4d0c4f105da 0x5c19e49a38792 0x14ba4d2c2c3077a))) (q (q (w 0xf643f945118a22 0x147c39b47f38772 0x1fcc16089a78e7a 0x196c40a85f50bc6) (w 0x269e31089a68fe7 0x12ac260849d0e71 0x251c13489769353 0xbcc02289a90a92)) (q (w 0x269419b833d06aa 0x178c1dc83d907b6 0x20542b085f50c36 0xb042a6865b1286) (w 0x1ccc3f9873b134e 0x1cfc1f683e90de2 0xf2431089a307de 0xc4c18783368c43)))))))) (q (q (q (q (q (q (q (w 0x1886310872e8fe7 0x25de14782750281 0xee41de809f0739 0x171c3018408873b) (w 0x180e1ac88208813 0x137c27283190979 0xc3c24c44bd88fa 0x8cc28e49a78632)) (q (w 0x99c141819c9353 0x141628284a49357 0x8b24d6c34f09d9 0x26be13382630462) (w 0xbae17582ef10a5 0x1a32059c0b30161 0x1a5422082ef87a6 0x188439887350e56))) (q (q (w 0xf0440e468d855e 0x1cc41c4837f10ea 0x1bfc20d481d8c42 0x207640e873c9363) (w 0x7b429c84ab09e9 0x11ec35888a1051a 0xf041eb852f0246 0xdfc159850d0882)) (q (w 0x21ec32d880b0712 0xe5438949b39286 0x1ce44d983e90e5e 0x1cf43108731103a) (w 0xab44d8868c903b 0x207415786210e62 0xb041dc468d8e7e 0x26c6295853a903b)))) (q (q (q (w 0x6d2346c94f0d19 0x1c3c39841b587f2 0x1a3439d872f0c42 0x1a364a7873f0e7a) (w 0x12a4251819709a9 0xe041bf83888e1f 0x261c4ba43818882 0xfd4369866b01aa)) (q (w 0x240408e81270d62 0xacc1eb83950246 0xfd631087310712 0x21d2335c4cb046d) (w 0x1884398872f07ea 0xe0c31643f58e7a 0xe04220873b069e 0x1cc434682370956))) (q (q (w 0xbbc1fa82af0c42 0xe061fa86210e62 0x23721c1c6af12a1 0x1304429896d0906) (w 0x1ccc1ca838287eb 0xe0e31087310de2 0x1cba316c35d0c85 0xe0420986b10706)) (q (w 0x1cf431087310d1a 0x16640c74381929e 0x9bc14743838b12 0x132414185488b33) (w 0x98c057822c8c43 0x18dc27e464384be 0xa242a4468d8cb6 0xe22357c4c90513))))) (q (q (q (q (w 0x156243ac2af0566 0x1c9c4ce818b0736 0xfb41f589470ba6 0x127c37887290e66) (w 0x25f2393c4990956 0x1abc35849018726 0x2072357c3e907e2 0x254632f881d872a)) (q (w 0x151a4b6c34f09e1 0x13342a2497d838a 0x19261788648930f 0xf8227dc27309f5) (w 0x17c443083b90c92 0xee400f82c88be3 0x131c11b42c98776 0xabc20c4649856e))) (q (q (w 0x26ce0fc855a933b 0xd224dac9a30e61 0xc141b949b785e2 0x26e619084ec86e7) (w 0xada46dc37111b5 0xebe26082eb075e 0xf5615682b307a9 0x2252334c3210cd1)) (q (w 0x19a448c49b99372 0x26ee11582668cd3 0x140a4dec5a90435 0x173c31d49bf842e) (w 0x270e1e4843a9383 0x1cc44da83ef0e5d 0x62c24f49c58e7e 0x66e0cd84a4938f)))) (q (q (q (w 0x1abe26086af128e 0x10ea4a3c6410a5d 0x9a4147460b8c16 0x181c41e897e9393) (w 0x2374357873b1036 0xfc435889c5130a 0x1abe3978731136a 0x1562335c2b30cd5)) (q (w 0x2742e9872705fa 0xee4281801f057e 0x17fc30d86350776 0x111440a89430bee) (w 0x1abc39c89850e6e 0x271437887290e66 0x1cc44da83eb07da 0xf24397873d072a))) (q (q (w 0xada357c94f0e62 0xacc26846f19026 0x20f430684e48e4f 0xb341a5460d86ce) (w 0x1cce1ca83ba8e53 0xd24178839507cd 0x1ce61ca83b88e6f 0x1aba409c84b04c1)) (q (w 0x229c2da483d8dfe 0xf041ca85f10c96 0x1cb4357887506ea 0xfe439587350702) (w 0x20f4358873f0e5e 0x16ce2d982508be3 0x1cfc397895f0e75 0x1cee41e86af0d62)))))) (q (q (q (q (q (w 0x257439d85bd09e1 0x1cbc2f884410836 0x1cb4357887506ea 0x1ac439587350702) (w 0x1cf22dec73f107a 0x19222dec5bd129e 0xbbc35745f190da 0x1cac39a88750be2)) (q (w 0x1cda177c6af0b7a 0x1cb4357887506ea 0x17c639587350702 0x1926357887512d5) (w 0x35408480510be1 0x1bfc35886490da6 0x17fc2a685850d5e 0xb9444545f1902a))) (q (q (w 0xdd417785f1055a 0xe0439686af10ea 0x1cf4397872b0e6a 0x86c2d685d285df) (w 0x20542ff89828be3 0xfa439783950d5e 0x110420986b10e7a 0x1cd443a837505de)) (q (w 0x1abc1c0872d0e56 0xf8a177c94f0b7a 0xa14359438181ae 0x16f61f783f10eb2) (w 0x209a324c1170cd9 0x3ec0d683170752 0x3a437a41ad81fa 0xea61368876862f)))) (q (q (q (w 0xa3a357c19904cd 0x9e43ac46d384da 0x1cae0bf81e68dff 0x1a3a396c481112d) (w 0x7bc2aa47358182 0x9bc2d785988e6f 0x36c06f85568e77 0x104420682b68e7f)) (q (w 0x104618a84be881b 0x10ea41ec1ef0281 0x99a43ac431107e 0x1bd2453c2630462) (w 0x253e004874f001a 0x7a24afc47103c9 0x664131496b80de 0x260e27581e892ff))) (q (q (w 0x260a4c2c20103cd 0x5bc0f5498388e2 0x11c49b49b591f2 0x272e01981ea938b) (w 0x151a4e6c19f03c9 0x1fc1a549cf850e 0x274e18e830893a3 0x275e4e889d5869a)) (q (w 0x17ce1f385f30771 0xc1a4ecc0ef0de9 0x276e25484a50642 0x14424eec60710e9) (w 0x1d3c4a749c19382 0x8ae1158260929f 0x5ba4efc07703d1 0x5d40b749e188ee))))) (q (q (q (q (w 0x27960b181e493c7 0x279e13180af04bd 0x4224f4c1bf09e1 0xd124f5c0d50852) (w 0x8cc11649ed86ee 0x52410088b293df 0x27ce2d181d493e3 0x4f24fac5af051d)) (q (w 0x274c1a549f7815a 0x27e625a853893a7 0x23624fdc1a51185 0x4e40f549fd82ce) (w 0xa7443749ff8276 0xdf433b486f8536 0x28060f981f10f82 0x1062501c1591185))) (q (q (w 0x28162a385450652 0x1402503c1f50cdd 0x168c0e94a098c6a 0x19dc08d869a9417) (w 0x283e0f88598941b 0x23ea4d5c9ab04c1 0xb9c1a548fb859a 0x74a508c377112a)) (q (w 0x1440894a1382ae 0x133e2678548942b 0x285e0c384450935 0x21b250cc50d0f6d) (w 0xb9c44d4a1b8596 0x20fc08e8920943b 0x287e172889a9243 0x12a2510c44509fd)))) (q (q (q (w 0x199a511c4a50642 0x19ca512c05f00d2 0x289651286dd00b6 0x1392513c2c10675) (w 0x1a440c4a2986ba 0x28b613c86be9457 0x34c3644a2f8f8a 0x1292518c76d0dd6)) (q (w 0x40420d44c5898a 0x240c2a64a338882 0x166a51ac26f1207 0x17aa0c6c18d0aae) (w 0x79251bc7d50012 0x2451cc13b0272 0x1fc40f24a3b82aa 0xe5442b47f183ce))) (q (q (w 0xfe42a48758947b 0x279c3f84a3f87d2 0x28ee0068a3a9483 0x1752521c1931481) (w 0x1b9400686e50012 0x15141d9851c948b 0x22f2524c549148f 0x292e27784f3064e)) (q (w 0x293606080ef0225 0x1882527c44b13b5 0x132614184c9148e 0x1472523c2830c85) (w 0x25f42a149099212 0x7ac0ca88d892fb 0x294e26689f094a3 0x29560c988f704c5))))))) (q (q (q (q (q (q (w 0x1e8a28dc9090a35 0x1b32484c35b06ce 0x1c2a52bc3ef07e2 0x13ca52cc76301de) (w 0xfc435a4a5b8d2a 0x13042774a5d8ec6 0xcde17b833694bf 0x99a530c2f70671)) (q (w 0xfbc42b4a6383c2 0x1af420187b690af 0x242c3d24a5794ae 0x1a0c286868094cb) (w 0x29a628687b494cf 0x1d42535c2c10e8d 0xca42684a6d888a 0x29c613f825e94df))) (q (q (w 0x106a4edc19913b5 0x22e220dc2ad055e 0x12b437448b994ae 0x1514537854694e7) (w 0x25ae0b0896a94df 0x29d6014802f03d1 0x29de10282011489 0x105c192886d0831)) (q (w 0x6542624a798766 0x6ac189871694f7 0x138429c853709be 0xb8400a803689bf) (w 0x542b28140802b 0x56046808f034e 0x7cc047c47d09c1 0x1c5e04e821a85c3)))) (q (q (q (w 0x2646260899111d5 0x29e62a28a790a91 0x20fe218883f0ae5 0x1a542204a7d8782) (w 0x29fe26085448d2b 0xf92540c2f70dbd 0x24f42a34a8385ee 0x2a160c3849a927b)) (q (w 0xd22543c3ef0dbd 0x1972544c37b00ee 0x123a414c4451052 0x7144594a8b85da) (w 0x59c01a4a8d82a2 0x1a6a547c079019a 0xbdc3f34a918792 0xde41c38a249527))) (q (q (w 0x5e40ba81e8952b 0x28461568a10952f 0x1fe615683090ff1 0x32c1138a630225) (w 0x2a66111826094c7 0x177254dc9f704c1 0xd643a3459d8b3a 0x1a43a345dd8eaa)) (q (w 0x174c0308558953b 0x2a8628b82b6953f 0x2a8e06080c50de9 0x112a226c2a10899) (w 0x7042e8444b88b2 0xbe622e82f88ba3 0x2a8a4f0c03313c1 0x10a44b34aa3818e))))) (q (q (q (q (w 0x2a96065873492cf 0x1cca37ec00d0df9 0x5445294733884a 0x24a6213892894a7) (w 0x263a330c4270cc1 0x10bc4ba498f8852 0x25e6213897892eb 0x2072420c4291081)) (q (w 0x108c40a481d884e 0x13260a784c88847 0x2542317c00f0c5d 0x4cc0c64951884e) (w 0x269621589a4831b 0x225a422c42f1089 0xa9c1fa489788aa 0x17ce21285f287eb))) (q (q (w 0x280a396c4530e59 0x114c38d4a038262 0x193e217864e8e37 0x1bf2553c3070945) (w 0x109439c46fd82aa 0x256e210895a8e73 0x1c4a4f8c15113e1 0xab41fa4713884e)) (q (w 0x275e03f89d687eb 0x26a2554c1bd09a1 0x6cc41349a98a0e 0x2ab622284669557) (w 0x11ce019847313c5 0x2abe3d3835b0d05 0x2ac6332835b0d75 0x2ace0f281bd033d)))) (q (q (q (w 0x13ba55ac2ad1179 0x1f8255bc45b08ba 0x5b255cc7a70582 0x22ca0b6c14b0a46) (w 0x123255dc16902be 0x1fe444d4ab5956a 0x17ca55fc9d7157b 0x2b061a482b905e2)) (q (w 0x1f82561c4f908c9 0x1dc1a54ac588fa 0x2b262ca815a958f 0x27fa565c07b11f5) (w 0x1e62566c0cb019a 0x2352567c67706ba 0x288c26a4ad180fa 0x11f43ef44d5894a))) (q (q (w 0x2b5600689fe95a7 0x2b5e0b380cd0485 0x1ea256cc0cb0225 0x127a56dc7c30e66) (w 0x13a42514add85ee 0x2b8605580f095bf 0x13a571c19503c9 0xd04251432b8656)) (q (w 0x1522573c4f115cb 0xe5427e4ae9899a 0x133428d898689fb 0x1f5428687d8930f) (w 0x21ac2868a368fb3 0x1f663ec8009001a 0x4fa575c1990949 0x2bb622c8009001a)))))) (q (q (q (q (q (w 0x4e2577c21f0df9 0x14343f44af1801a 0xfe43da4af38fd6 0x162c2db4af58d96) (w 0x2bde46886ec8b6f 0x2be64f380f104c5 0x12ac256888d0ea5 0x2bf60cc8a4095f7)) (q (w 0xa8414e82a90e1d 0x2bde2908af68e1f 0x2bfe577828104c5 0x18ae48a862b122d) (w 0x99a580c20703cd 0x1bc0f54aff95fe 0x2c1605582669607 0x1102583c9b30ba5))) (q (q (w 0x1c9c28e43d787ae 0x97a393ca6f1492 0xa42ea4b09844e 0x2c3601482429617) (w 0x2c3e39381c11491 0x2c4626a81c10949 0x292a589c5871591 0x19342da4ab5956a)) (q (w 0x10dc42d85b48c9b 0x197e32f873290b7 0xb0436e4b158dbe 0x1cb41e5852e962f) (w 0x9fc1304b19912e 0x20542f1833c9637 0x2c7e13c828e963b 0x2434f800d0d15)))) (q (q (q (w 0x64c4f3469f8d3e 0x34004813a9643 0x2c9606986bc9647 0x1eba593c1091082) (w 0xbdc3d44b29888a 0x3845924b2b8f32 0x2cb602f87a4964b 0x2cbe3a081870ea5)) (q (w 0x183c38583f10e0d 0x34004870a9663 0x35c07086aa9667 0x2cde06a86b4966b) (w 0x29863a98a610e8d 0x20e60ea88391081 0x176a599c7bb1665 0x1f263e4800d0012))) (q (q (w 0x20e251bc00d146d 0x282c2a6483980b6 0x20e60c388389417 0x1d0259cc37d09e5) (w 0x10bc4424b3b8a42 0xb04034833c910b 0x22161608884967b 0x50259fc1f3051d)) (q (w 0x1a43cc4b4188ae 0xec61d885189687 0x1f6a28cc5f715b5 0xcec19c82c105ee) (w 0x2d1e0398b00968b 0x7a22d9c5b307c9 0xfec2e74b4982c2 0xffc1fd85d29697))))) (q (q (q (q (w 0x24ee1e7893a969b 0x5725a5c3ff1695 0x660e981d50032 0x156a54cc0ed1531) (w 0x2d461478b4f84d6 0x662aa85930031 0x26da5a9c0ab0d5d 0x187424d49b780a2)) (q (w 0xf341e7889696ab 0x284e0bf8a1296af 0x7a25acc07d11b1 0x15ca5adc07d02ce) (w 0x26c640d864b1362 0x12ea5aec0dd0a9d 0xe1c27844bb8b12 0x129e18284a68b13))) (q (q (w 0x1443954b5f8986 0x2d860ab81e48e57 0x2c1a52fc48514bd 0xac4f14b0786be) (w 0x2d8e1f8838093c7 0x1642478c23111e1 0x7cc48f4b6587e2 0x2d7606c8b5c96cf)) (q (w 0x240a5b4c3ef0a75 0x1842ab4903830e 0x11c1f34b6b80ca 0x2dbe289854696db) (w 0x11025b8c4c109e1 0xde42794b738782 0x2dde10384f096eb 0x94412680a10439)))) (q (q (q (w 0x2de62228502849b 0x24125bdc15f1399 0x266c25f4385870a 0xd1e17883469337) (w 0x156c1888625097d 0x26625beca85093e 0x186c24f4385870a 0x14ba4ccc4451286)) (q (w 0x210216dc46505b6 0x121c15b4b7f80d2 0x2e0e146808e9703 0x1b324dbc9b70939) (w 0x7525c2c6cb0a1a 0xe5446b4b8780be 0x2e2e4a487489713 0x10da5c6c2690e3d))) (q (q (w 0x262c1304b8f8792 0x99c0dc828a9317 0x155c41e4b9184c2 0x2e5603e81e89727) (w 0x55c0e781e905dd 0x9ea5cbc1ed00a2 0x9e435d427b8b6e 0x2c0e0cc8b028b6f)) (q (w 0x270a5ccc07d03d5 0x2abc4e14b9b9562 0x270e5c78b9b0806 0x242433983590cfd) (w 0x2abe1ad867a9213 0xc6a4c7c395131d 0xd6c3cb431b81aa 0x26061f78980973b))))))))) (q (q (q (q (q (q (q (q (w 0x2e7e0c981ff03cd 0x1d6254eca9d0da9 0x65c2624b8b9716 0x2e861ad8674898b) (w 0x2e8e101815f03d1 0x2c8a5d2c1f310ed 0x131c2534b2382aa 0x17fc1da83e2894f)) (q (w 0x2e9e00680f0898f 0x2ea6141827f1665 0xe8c1868065153d 0xf8c1f289eb0736) (w 0x15cc44982dd0b0a 0xfc44a185910a9a 0x7cc4bb4a9f81aa 0x82410586fc92ef))) (q (q (w 0x2eae15c87388413 0x15cc40a84c70c61 0xc6e1f8831a898f 0x28da5d6c19d04bd) (w 0xfc45cd4a378faa 0x7c43364b8f971e 0xfbc33a4b9b851e 0x2a1c3774baf8d06)) (q (w 0x1b2413c87ea950f 0x2ece2a7861e9763 0x99a5dac5cf1079 0x174a5dbcb23174e) (w 0x131a200c40107fa 0x2dc436344c781c2 0x114c2974bb98d92 0x9ac0a04bbb88ae)))) (q (q (q (w 0x2ef61b288770b9e 0x27aa5dfc0db0b91 0xc544b44bc18abe 0xf9229bc5370a76) (w 0x250c2c88893061a 0x1c078496987da 0x2ede37e8bb69787 0x1d025e2c2330df9)) (q (w 0x7c441c4bc781c2 0x171c2f4836a9073 0x1f3c3c58b928b8f 0x121c59c45e983e6) (w 0x3b43854b398416 0x6060c081d49727 0x28c2a9857101cd 0xf9448083e281cf))) (q (q (w 0x24061ca881e8ae3 0x1e8a5e4c0450aad 0x183a5e5c7a1095a 0x2b725e6c009001a) (w 0xd544104bcf830e 0x343024bd1878e 0x1e2c4134bd38012 0x292a413c7190f9e)) (q (w 0x1ec25eac4ef038a 0x17225ebc7e707de 0x25a42e94bd98722 0x18403281050ab2) (w 0x2f6e23f8510820b 0x24a24b1c18712c5 0xbf41f34bdd87e2 0x2c8a5efc0df05fb))))) (q (q (q (q (w 0x1ad25f0c179036e 0x1f6a5eec76b17ba 0x21125f1c7a1103a 0x1f8a422c2f701aa) (w 0x1bba5f2c76d030e 0x1b5a5f3c7711082 0x1db25f4c75f00d2 0x285c3624a07940e)) (q (w 0x340048706942f 0x2f4e3e88bd297d7 0x1eca5f6c2c10fb9 0x2faa5f7c76d16fe) (w 0xd6c3314beb8f5a 0x15ca5f8c4390d2e 0x1aa25f9c4311172 0x1e9a5f8cbf107de))) (q (q (w 0xeac4e04bcb9796 0x20ac1b183131016 0x20842b9865b08fa 0x66e260819a9383) (w 0x21ce3998873100d 0x1eda5f8cbf10d31 0xd6c3404be797ce 0x61c3f34bf58f4a)) (q (w 0x299c4084bf78ee2 0x2bc2533c8230cfe 0x8da578c1550012 0x1e5a5fcc919055e) (w 0x41c0348be901c2 0x8cc1174be98216 0x297652e87608467 0x1d825fdc4851495)))) (q (q (q (w 0x238a5fec6b501aa 0x2bcc51048e388fa 0x282a5ffc7e90fc6 0x7d43064c019406) (w 0x24bc40386bc8c1b 0x1b2454f87b29807 0x1e2c38c87cf0fd2 0x301e2568658980b)) (q (w 0x2f32427c84f03a9 0x14344154bcd8d86 0x2cb659686809813 0xcaa605c31f0611) (w 0x44458541c7838e 0xcae0988b408223 0x289a54cc27d1531 0x109c19b4a278856))) (q (q (w 0x2c2e20e8b62866f 0x2022214c42917bd 0x10ac59e4809815a 0x1086210893a8857) (w 0x24d2459cab71165 0x53c4c349358816 0x261e0778a629277 0x266a25dc4550975)) (q (w 0x10945a2499b88aa 0xc6e20e831a884b 0x2c72217c42f1455 0x107c4e14a2b884e) (w 0x560998014883f 0x4424e1c41d153d 0x109c54141118156 0x144e289893494c7)))))) (q (q (q (q (q (w 0x15c220ec41d1301 0x32c09d4427884e 0x29944084571819a 0x1f7249ac7a30f3e) (w 0xd9c533498197fe 0xa4c39c878e94cb 0x2a0e04787b294cf 0x17aa54fc1bd1645)) (q (w 0x10c44438b31147a 0xc9448c4a3d81a2 0x15141d98419055a 0x1b1a192c1530a92) (w 0x90a20cc6cb142e 0x11f43064a1782ae 0x2ade0db819c8c1b 0x1ebc33a88e30f65))) (q (q (w 0x2c7625687be91c7 0x124e44986350925 0x1b9a56dc0b915b5 0x7d433e4b17962e) (w 0x1ad259ec18717ca 0x90a5a0c76107f2 0x19320b6c23102da 0x2d163e187c51172)) (q (w 0x23a5b1c2c10f5d 0xd745134bdf895a 0x30360e284d497ff 0x1d8a607c2270279) (w 0x1c3c5204c118792 0x144de470f8332 0x2ad655a88b2937b 0x14f429c83f91709)))) (q (q (q (w 0x1f12534c53914d2 0x2a3455a4b858792 0x2ebe1b38bae951b 0x79a609c3dd0939) (w 0x7741a448e191c2 0x137e44b84de982b 0x93a44bc0511081 0x2a0c3d74c1781a6)) (q (w 0xa74040834c9507 0x2cca60cc00b0536 0xf243e04c1b8792 0x2cd459286de983b) (w 0x202c5328820983f 0x30243b74a658cb6 0x30863b8876d0ed2 0x74a611c13b09a9))) (q (q (w 0x3ac51e41d383e6 0x32c4c38242947b 0x14344084987844e 0x1a9435486a10d4e) (w 0x10c4548881b0c82 0x2af41a54c258a42 0x1812614c077184f 0x30244354c2b930e)) (q (w 0x2c22604c5eb0bb6 0x168c13482431426 0xbbc0f9854d174a 0x309460480c3044e) (w 0x25bc41e88769427 0x11fc2b98b4d1696 0x206c3208b098a5e 0x1f3c3f587dd15e6))))) (q (q (q (q (w 0xbbc50987190f16 0x1f2405a80ce9427 0x226c45482e505d2 0x57c5cf834b0572) (w 0x24d4121807702ae 0x180c3208617069e 0x206c32d882114ca 0x284c60480c3044e)) (q (w 0x25243d942e5984a 0x14841e482e50fd6 0x143426e853885cb 0x1f843ef826f123e) (w 0x26cc135887685d3 0xeac2e785d30282 0x11f43fa87f71056 0xd7c1b18bbb05d2))) (q (q (w 0x15cc320864b0c2e 0x308440d865b1042 0x6bc43b42e985ca 0xfec29785390e36) (w 0x1934320864b07fe 0x1f743c587191036 0x1fac13787e915e6 0xfbc4a08b68926b)) (q (w 0x308417489349283 0xb9629083c905ca 0x152a174c86f13fd 0x9a449ac2e10956) (w 0x21dc314850b07d2 0x7cc40d882b0ae6 0xb9417786a113ff 0x1ebc4e187de9427)))) (q (q (q (w 0x1e0c3e386e70d8a 0xf2450949c38e22 0x5fc134859e9427 0x422cfc26704c2) (w 0x167c11385db0c1a 0x31c089811b00a2 0x1bb22cfc2ef03e6 0x6cc170460d962a)) (q (w 0x21dc31483f104f6 0x1b3c36f881b0ae6 0x1e42532c1f30dc6 0x98409d82290cbe) (w 0xc6c307828504c6 0x197e4fb82668637 0x30c2ea831b0e0d 0x4140ea4b158172))) (q (q (w 0x168c05d83ab06c6 0xc6c41585731042 0x4bc14887070a9a 0x9840bf82270b72) (w 0x20b4170431b84c6 0xfa4405855d1022 0xa3c2e185bf0b82 0x299418d85bf84d2)) (q (w 0xbbc0f982450a62 0x176c113898a8637 0xc6e17781f30636 0x98c13082270275) (w 0xb942cf831a8b83 0xfa449a431b9426 0x20ac2b986290a16 0x28f22cfc2ef1036))))))) (q (q (q (q (q (q (w 0x3b44e1482d81de 0x16fc2cf49358bb6 0x7cc290882d126a 0xf24172831b05de) (w 0x14448988548637 0x1baa2cfc1130236 0x14840ab859f180a 0xa1435280c30486)) (q (w 0x3c11385c104d2 0xc6c17282ef0c0a 0x1bac2908c048b3f 0x167c30280ed01de) (w 0x2aaa18dc31b05de 0xd7c3fa87f708aa 0x18a4424861705c2 0x7cc40d865b174a))) (q (q (w 0x27fc1e683cf08fa 0x484350459f85de 0x2e9441088a31046 0xc6c172859f0792) (w 0x17a4600459f85de 0x258c128809d04d6 0x1e2c38c87e317ca 0x3842a685610f9e)) (q (w 0x45435245bf8eda 0x17a441b89a28bd3 0x144416c8ac28bd3 0xf2423f88210a5e) (w 0x259c1f383eb020a 0x16fc31d8491126e 0x1940308b6b12d2 0x2fbc49f897301c2)))) (q (q (q (w 0x1c643d985e90dd6 0x25c3b687cf0f16 0x17fc2af881b0c82 0x41632d8617102a) (w 0x4122dfc11b0d49 0x20da082c6050a62 0x41417245e981d2 0x167c3ee831b05de)) (q (w 0xd8c4d98400820b 0x21dc0d9808e8637 0xeac2e989b30ab6 0x11f43fa87f71056) (w 0x2eec32d86170c52 0xd7c1b1881b0c82 0x167e1e488210ae6 0x21dc410831b0ae5))) (q (q (w 0x9a414286c50792 0x1f1c2ed800f0b82 0xc6e2cf87110f06 0x94410b80b31145) (w 0x156408480450cae 0x1b9c05e86a116ba 0xe9443e88810ba6 0xef41dc80b9071a)) (q (w 0x1e7c03b834b0572 0xd3c1af83631046 0x180c2af85f70ac2 0x20542a688210ae6) (w 0x1da43e387830e22 0x167c2ed83c9012e 0x2ce08282e50636 0xc6e0cc822704cd))))) (q (q (q (q (w 0xae443088310695 0x154417885f307ce 0x17cc290889c8be7 0x180c411879f00ee) (w 0xf2406887af1042 0x2ce082859f0166 0x20822cfc2850b81 0x21f40398909183a)) (q (w 0x10c430280cb0226 0x23822f9c0b3020a 0x17a44d148238ac2 0x17a605985f30c0a) (w 0x159c5e8836500d5 0x2ec2ac85530ba6 0x2245de406b802e 0x224090867e8113))) (q (q (w 0x17ce1f585678d4a 0x1a941218c1d1629 0x9fc1418bd302be 0xb9421885c1044e) (w 0x2cc302800f020a 0x20dc2f98972820b 0x1f3c3c587190f66 0x208418988150abe)) (q (w 0x4143b683c90ae6 0x41605985e90dd6 0xb9607688370ae5 0x157c1f585670211) (w 0x20544b485731042 0x1e2c38c87b301e6 0x3442f486eb0f9e 0x10c460e82e50eda)))) (q (q (q (w 0x2ce05981050c0a 0x4160a080171791 0x140a172c0cb10f9 0x15642b3c135026e) (w 0x2f405d82bf0ba6 0x17a61ca87330e72 0x268a2f9c4ab0939 0x2cc44d1482d9172)) (q (w 0x26ac41648318862 0x20b62188831044e 0x215628182d90be1 0x11141ca83b9012e) (w 0x2f5c3f687e110d6 0x299c5dd83eb07da 0x17dc2b988211292 0x196c31b880b102a))) (q (q (w 0xe545bc48e18792 0x1e4410b85db126b 0x167c4d5800f0f12 0x18dc122882d11c2) (w 0x2ed443b482d8cb6 0xe541dc826905b2 0x1e543f687210b82 0x299c5dd83eb07da)) (q (w 0x17dc2b988211292 0xf2432d880b102a 0x7b45dc493785de 0x20841f8834f10ee) (w 0x170413483c90ae6 0x1304251829d0b3e 0x135c4168491126e 0x4f2416c8dd0166)))))) (q (q (q (q (q (w 0x66413384a9053a 0x243c445431b8636 0xd3c35d820502be 0x2c6c4108951179a) (w 0x19ac11386cb0d8a 0x15cc1f48b3107e2 0x9144708a530862 0x20b446e80b30636)) (q (w 0x9844d4893c921f 0x243c2cf82850556 0x91446e831b11c2 0x20b629083c9105a) (w 0x196c405850d1611 0x26ac2608bf891c3 0xfa41a788e10f6e 0x1cbc1e485731042))) (q (q (w 0x1c143d587750166 0x1c1c3d782270f5a 0x17c2397c82d0f6a 0xfec29784ff08fe) (w 0x30c12145f18a1a 0x3434c815f121f 0x17c43db8a531636 0x1dd41228573134e)) (q (w 0x89c04b87ad0f56 0x196c31b880b088a 0xf243d789430c36 0x1ed4397831b0f62) (w 0x20b438380b311ba 0x45434b45f18a42 0x20742f486dc8e5f 0x1e7c5bf86e6905b)))) (q (q (q (w 0x6cc1ee8958926f 0x1114542849f1336 0x1fb45eb87210fc2 0x250c30d877117ee) (w 0x24f62b983ed1292 0x2f9c1f583ed0111 0x1dc439087930d06 0x15cc410855f0fae)) (q (w 0x1bda4b1c8151292 0x25ce09981350cae 0x214a4c5c1f11085 0xfa41a788eb0ac6) (w 0x196c2b988211016 0xe5442a87388ac7 0x196c31b88150bee 0x10ec1f583ed10ab))) (q (q (w 0x1d9440d8607086e 0x1dac22280970eb6 0x1be42188c110ed2 0x15bc05f475b8ede) (w 0x1ce400f82d91102 0x23ae5338bbb0e66 0x268e36581150d4d 0x1b72306c93f0c19)) (q (w 0x20745f1882d0852 0x2dfc3d249a9872a 0x1c0a4d9c9a90dda 0x23ac15c80971116) (w 0x268c1a78739103a 0x2104376481d8206 0x154415c80510e72 0x20744d989a39116))))) (q (q (q (q (w 0x17fc2af866b0612 0x2eec3ad865b0c6e 0x2cc26b893d0c82 0xfb41f883eb07d2) (w 0x181c21d834f086e 0x20542fb8a671036 0xf9a40ec5f105de 0x153c16480e505f6)) (q (w 0x7c16c88810b1e 0x1f6c04b87330e72 0x1c442ed87df113a 0x17fc2fb8a67103a) (w 0x2eec21d875b102a 0x10dc1f683eb0c82 0x3962f8881b0c0e 0x10ee351898b0cc5))) (q (q (w 0x268c40ec9b3126d 0xf24072493794ce 0x1440c040e58a42 0x174c2e7883d0ab6) (w 0xae416c8ab90696 0x1dc439087930e72 0xfb41a787ed0fae 0x25242fb85a307d6)) (q (w 0x20542a685731042 0x6e449d41818792 0x25023c9c19b11ca 0x60249ec50d04de) (w 0x17c417788dd0f26 0x39629080b301ca 0x2ae443e8c2912c5 0x1fb439987390172)))) (q (q (q (w 0x20844a485f7069e 0x21520c0c3c9102a 0x1dac04b8855888a 0x262e3b486f90ede) (w 0x4541a588970ba9 0x1ce434587030572 0x176c2f5883112a2 0xd3c40a85f70abe)) (q (w 0x2fa418c3c91042 0x246244bc0970206 0xd1415682b50642 0x225c4d449b39116) (w 0x1ccc39c801f1776 0x153c21480be912f 0x26cc5f188970e22 0x7c16c88810ade))) (q (q (w 0xe5439987390572 0x225e04b8bbb069e 0x1440448b010d01 0x1a9c08a86ed1082) (w 0x20c444b871d0d96 0xfb45dd8a671316 0x17fc31b83eb07e2 0x2084320855f0bee)) (q (w 0x206c40a865b0ae6 0x2cc0c08a53033e 0x2262f880e50792 0xd2c172807712c5) (w 0x21ac39c82b91572 0x25242fb834f0fda 0x6061e488151042 0x1be42f5893d10d5)))))))) (q (q (q (q (q (q (q (w 0x17c40c080e485cb 0x57c57381e881cb 0x341838181840a 0x128c4c888710cd6) (w 0x158c07248318982 0x22605983c90112 0x39615983710de1 0x1e5a044c5210111)) (q (w 0x287423283450582 0x12ac3d784ed08f6 0x11144cc849b05e2 0x185c30d834f030e) (w 0x196c4a188210f62 0x1dd447087b70ac6 0x1d843d787050f56 0x1c6a44bc3c90f6a))) (q (q (w 0x247c2978539035e 0x19041fd850d04de 0x15cc189881b0c96 0x57c0f2471b9042) (w 0xb543cb48e1840a 0x20a415783090582 0x2c40ab829f0cd6 0x3411080b50486)) (q (w 0x1ec434c80c311c2 0x1edc5298563033e 0x208438d83e9069e 0x1c143ba87770ae6) (w 0x1ed43b087af0f5a 0x225c17787070792 0x14842f880890166 0x23940dc819a8113)))) (q (q (q (w 0x30e0768bf2816b 0x215a110c2e50e0d 0x1c1c2f5886b072a 0x2241e480d10186) (w 0x17a41ca8b6c8187 0xfac53387e10fda 0x1c6c433429f9292 0x1dd43d787b50f6e)) (q (w 0x3a45438109053e 0x18dc45c83131776 0x19042af85f70bfe 0x205432d85731042) (w 0x34421889731036 0xb960d1821c853f 0x224061829f0441 0x17a435540c38792))) (q (q (w 0xfc453386cb0d8a 0xbfc24f422187d6 0x154c0c180690bb2 0xff405e80bb00d6) (w 0x1af422286310212 0x1ebc3da87b10dbe 0x157c11087750e0a 0x196c31b88150bee)) (q (w 0x208418989430c36 0x10a42f442218ae6 0x17dc2ff863707d6 0x15cc1ca85d512d2) (w 0x176c51e88150cb6 0x1c1c2f585b90522 0xa4604480d10c4e 0x2394251829d0275))))) (q (q (q (q (w 0x237405982910982 0x215436342918186 0xfac1f886cb0d8a 0x222c3cb429f8626) (w 0x1ec441482b90582 0xc14f87af0f6a 0x19ac121822102ae 0x19041f4834f1776)) (q (w 0x91440d85731042 0xc945244003812e 0x237426088e504b2 0x2ac07780ed0006) (w 0x2cc2188291015e 0xf24061808901a2 0xee415c89b28007 0xe5438185f7069e))) (q (q (w 0x176c4a888151042 0x88605987070bd6 0x20b41f382f70f3d 0x882148c39517c6) (w 0x106417742218792 0x7b4255807f0752 0x226c27984ed0ff2 0x1b2a14fc9b3143a)) (q (w 0x225c1f883eb11d6 0x2e7433a42ff8626 0x67c5a38b8f064b 0xa7c17f82ef14a6) (w 0x17dc30d8a5d069e 0x15cc41086070c82 0x10c440d88151286 0x30c05980e90206)))) (q (q (q (w 0x22411083c9012e 0x24dc4c5429f8006 0xa5c1d283090812 0x226c1dc82ad05ae) (w 0x17fc2fb855f0572 0xd3c32d8637102a 0x299c40e42ff8626 0x17dc2af875b07d6)) (q (w 0x196c31b88150bfe 0xbbc17f89b30626 0x15cc40d86411776 0x30c29880f301ee) (w 0x2241e48821069e 0x225c0598003053e 0xbfe00180b305de 0x226c15683091345))) (q (q (w 0xbf414844199366 0x1aa148c39517c6 0x1bb43d2884100c6 0x262c30684190522) (w 0x157c4b983eb14ce 0x18dc40a85ff0bee 0x2084189834f0cb6 0x206c3208bbb0ae6)) (q (w 0x11ac1db868c80d7 0x7ac11c81570a16 0x424222828700a2 0x1b7c3d88beb0c62) (w 0x238403587af0f6a 0xbfc0e48a53033e 0x205432d855f0c2e 0xf2405380c301a2)))))) (q (q (q (q (q (w 0x884057829f01e6 0x1ae00180b30112 0x22cc079c1db0485 0x20c418f8aa70302) (w 0xa7409d80af0156 0x23943c984a313e2 0x2374044806b0982 0xe00180b30186)) (q (w 0xa035c341060d 0x111456e40038a42 0x30e03b8b008113 0x3d20c0c39917b1) (w 0x16bc36942218232 0xa7e09186868523 0xba217ec16716b1 0xa741a242e980fe))) (q (q (w 0x116c4dc42ff8536 0x248421643418cd2 0x116c22e84ec8733 0xdbc28983748833) (w 0x9e429e436f86f2 0x474347442d87d2 0x5160a28c2288d7 0x18aa087c10f0691)) (q (w 0x4fc0a2456383f6 0x67c0a489e0828b 0x3bc302457391b2 0x158e13c85628b5f) (w 0x23a22f4c07b0225 0x2a9a2f8c1991622 0x2acc278460d8982 0x19a609386a88c57)))) (q (q (q (w 0x1b4e1cc80e107c5 0xe6406b82730b65 0x1d6e1cc891e8e37 0x1baa40ec3991361) (w 0xe642c8482d94e6 0x20c658e87c08b23 0x1eca42ac05f0021 0x206a42bc79706b2)) (q (w 0x81c0f4481b8732 0x225e26089a090cf 0x2672475c1150d35 0xd64375491f855a) (w 0x55c01a49218dba 0x24f659a824e926f 0x21da21bc399086d 0x16dc3d348778732))) (q (q (w 0x258e1cc8ba48b6f 0x25ce11281930df9 0x39a4c5c14917f5 0xf84531804300b2) (w 0x181c44788610672 0xe6417b835b0872 0x39e1cc889080b3 0x223e131897304c1)) (q (w 0x2d22448c0ed1471 0x3b409f4973840a 0x3b409d825e827f 0x1f12409c8131096) (w 0xe6432d48319062 0x15f61cc857c8cb7 0x24624ceca810dd1 0x268e44184c114f2))))) (q (q (q (q (w 0x41a073c2f701cd 0xe6408541078732 0xee61cc83b88217 0x432084c3990211) (w 0xe641f2410d8732 0xf8e1cc83e287cb 0x10e21f0c39907c1 0xe6421a44398732)) (q (w 0xef61cc83bc886b 0xeea1dfc399077d 0xe641f343bb8732 0x21261cc884887cf) (w 0xcea19cc3990671 0xe6419e433b8732 0x20661cc8818867b 0x134a450c3991141))) (q (q (w 0xe642e144d38732 0x24be1cc892e8b87 0x1b42434c39910d1 0xe642a646d18732) (w 0x250e1cc89428a9b 0x197240ac3991029 0xe6432b465d8732 0xe761cc839c8caf)) (q (w 0x13ea318c3990c61 0xe643f944fb8732 0xbbe1cc82ee8fe7 0x2082164c3990591) (w 0xe6451a48218732 0xe061cc83809353 0x1a32414c3991051 0xe64305468d8732)))) (q (q (q (w 0xea61cc83a88c17 0x2982415c3991055 0xe6432c49b18732 0x270e1cc8b268cb3) (w 0x16c2326c3990c99 0xe642d945b18732 0x240e1cc89028b67 0x2d924f0c39916cd)) (q (w 0xe644cc49ff8732 0x282e1cc8a0a9333 0x2e5a263c399098d 0xe644b44a138732) (w 0x25661cc895892d3 0x270240bc399102d 0xe6442749c18732 0x28d61cc8c06909f))) (q (q (w 0x300a51cc3991689 0xe645f84a3d8732 0x29961cc8be894c3 0x124a4a2c3991289) (w 0xe6442d44938732 0xe1cc800290b7 0x2ca4a0c3991281 0xe6430140b38732)) (q (w 0x20be1cc882e8c07 0x24ca49fc399127d 0xa40f543998732 0x8ee113823b027a) (w 0x2052499cbc11029 0x49c3534a678bfe 0xb54190830894e7 0xbba540c37909e2))))))) (q (q (q (q (q (q (w 0x14402f8ac383ce 0x2c562fb83bc9613 0x16ca38dc3f90e35 0xac0b745b381ae) (w 0x278c0f3416f83ce 0x201c59b49e383ca 0x66457c4b1d820e 0x2cde09086ca964f)) (q (w 0x2d161a883ed0871 0x1a025acc0930429 0x34c0844b6583f6 0x15ee2bd89dc96cf) (w 0x27761d280a30b91 0x26c024801d13f5 0x42c08481d703aa 0x27a24fdc5850b46))) (q (q (w 0x27ec14749e9899a 0x3042f549fb8b8a 0xd143d240c1818a 0x2db6068810c96d3) (w 0x250a5bcc5850a99 0x7b443b4b7f90f6 0x195e0c38656971f 0x2cfa5cbc26910ed)) (q (w 0xc740354b9d84f2 0x218e43183e480d7 0x156a3fec1f50ff9 0x112c4ed41ab8356) (w 0x2ed60b38832974b 0x2c125dccb990279 0x274c1a64b05844e 0x2a042438b7493a7)))) (q (q (q (w 0x2ef60cc89b4890f 0x1ce22bec3950af9 0xe541f34bc18bee 0x2f3610282ee9793) (w 0x12fa1d6c3ad07cd 0xc7c1834bb39766 0x2b560048ad4860f 0x6720e3c1c70129)) (q (w 0x2f460db8309182a 0x286e17f8a1b1115 0x7925ecc11d0d49 0x21fc488416f82de) (w 0xbc45e44be383da 0x2fa622287c297cb 0xbba5f5c7f105dd 0x2441a54bef83d6))) (q (q (w 0x222a048c4f1133e 0x187c25f4bf185ce 0x62c0c28bb297e7 0x2fe6207866a9767) (w 0xbba5fdc5230ea9 0x12c5014c019066 0x10f41fa4c038142 0x3c00843f590da)) (q (w 0xa262668288980b 0x301e07083ad1081 0xf8a604c05b0211 0xe541df43e3872a) (w 0x30860288818982b 0x1d82611c3950d19 0x29e251eca3d163a 0x2a9a58ec4c11006))))) (q (q (q (q (w 0x197218ec4a3063a 0xafc2324c258aba 0x30b609386969853 0x138a617c1790915) (w 0x15744234c3183f6 0x16740c748478cba 0x17dc1df43018602 0x30ce5bf85388b3b)) (q (w 0x1a440a855f0211 0x28265048942986b 0x10a45df4c37872a 0x224c1fb83f307ce) (w 0x250c38982c30576 0x1a3215dc2f70c9e 0x127a161c45708a2 0xaea1f9c133026e))) (q (q (w 0xe5432782c30526 0xbdc4a1861b07e6 0x43419a83be8577 0x178432e410d87ce) (w 0xcd61be84f08587 0x19721dfc2f107c9 0xfbc21b42138426 0x1ffe3ff810687e7)) (q (w 0x83a5dfc48509e5 0xb4a61cc14b029e 0x187432e42d3805a 0x30ce2568c329877) (w 0x1a3a61ec3ef12b5 0x5ac5cc4c3f824e 0x13cc1a184789883 0x24b42a2434383d2)))) (q (q (q (w 0x664472492d84fe 0x11e417182d29887 0x12140b18bbf03d2 0xb8e0f8887685a7) (w 0x206c3204c4584d2 0x312603a834a988f 0x28ea109c2f70425 0xf9a625c28104fa)) (q (w 0x313e1ca8c4d85ee 0x31463a487470ea6 0x1b7c3748c4f0dd9 0x2dfc29e4c4f8dba) (w 0x2fc61568bf098a7 0xd1262acc0b05a9 0x1440844c57863e 0x76459e8a0698b3))) (q (q (w 0x11c2e44a0783ae 0xe044b3809f0746 0x42400b85ff12d2 0x34c31888150abe) (w 0xe062c8883f05ba 0x11400b81851185 0x157c318810904a2 0x230e4a18865102a)) (q (w 0x2cf61e183c70ba5 0x1a3a330c2c30cc1 0x27664ec887d1546 0x2a8e28f844d08f1) (w 0x21f462dc0c50d1d 0x317e08a868e98bb 0x31740038c6181ea 0x319603f883318c7)))))) (q (q (q (q (q (w 0x2812148c26d0521 0x218c21c438b8716 0xbc4068874b07e2 0x1acc1a68749069e) (w 0xcc4e88c5d01d6 0x97a431c07f18ca 0x23dc32185f10a12 0xde410a814f0c42)) (q (w 0x23a40498863087a 0xcc4e881610332 0x1c630807f18ca 0x100c2c8416198ba) (w 0x218e01989d28be3 0xd3c1bc85630ea9 0x158c2f8874a8ac7 0x19b453c8a3f0eb2))) (q (q (w 0x1d3c1a780930ba2 0x3ac35987f90e8a 0x1d4c03f81e90e92 0x275c0198b9904b2) (w 0x158e62e8c6302c2 0x127425683410ea9 0xf943ac85fd0c3a 0xc841788549147e)) (q (w 0x158c5e8834918aa 0x2e640f4817f04b2 0x1fe435982d10066 0x318c075874913ae) (w 0x317406881610ea6 0x7aa0b0c07f0e8a 0x158e03f89b508ee 0x1fc1a585738ae6)))) (q (q (q (w 0x276403f85728ba3 0x174403f89d502c2 0x2d622b9c16113b2 0x129427488f511f2) (w 0x27440f589b508ea 0x15cc03f856310fe 0x27fc3a4456382c2 0x17460b083170d66)) (q (w 0x19b43aa81fb0521 0x17443a5811f06f2 0x1d0406883170d66 0x5842b1817f13b2) (w 0x2a9443e4291869e 0xa460b086f50522 0x239a18bcaa50de9 0x1c6c2d9875904d2))) (q (q (w 0x1d2c3a486b307e2 0x3a418b887c8ba3 0x5fc4ec87410ba2 0xc1417881610dea) (w 0x1fc14883490942 0x2562148c5730ac6 0x1acc18bc0d704da 0x5fc3a482910232)) (q (w 0x5844ec87410ac6 0xa460bf895882c3 0x20522b1c50d10d1 0x17461608573962a) (w 0x21e2292c4f70a49 0x1d2c1ad882108d6 0x5860b0874708d6 0x19b42fec11b0d1d))))) (q (q (q (q (w 0x299c531416182c2 0x21a61378c528e37 0x223232cc50d0cb1 0x7dc2aa487f8982) (w 0xbcc1dc488d851e 0xd841b2888091cf 0x59c4f3860491eb 0xe54222868c93ab)) (q (w 0x148428587e90f66 0x6640c987e314de 0x27560b487dd13aa 0x275413f828317a5) (w 0xe3434649d582be 0x1f8c30284450162 0x1a32058c7dd0d5e 0x11144148631076e))) (q (q (w 0x34412c84d50fc6 0x2bcc61586eb0162 0x8d4290844b0fd2 0x55c3e88aef17a6) (w 0x1f744ea816702be 0x24cc3d940b182d2 0xa0436488f700a2 0x2c40b385af0dd6)) (q (w 0xe3411e8266871b 0x1702058c0b10372 0x2c605881670f1a 0x1fa21c6c0ed0c09) (w 0x1ecc1fc85210afa 0x1b2406889d50fd6 0x2c60b380b1071a 0x1c9c1c6c6371301)))) (q (q (q (w 0x22240f282550cb6 0xe3432d43b7842e 0x22143d1438d961e 0x1f406882f10dd6) (w 0x25fc254805100f2 0x1f741c688330332 0xedc0f68b9711ba 0xe321dbc2170292)) (q (w 0x7940df81c1094a 0x23741db8bd30326 0x85c05885210a46 0x90c1138605043e) (w 0x33430240b18162 0xa3a1c6c0b10196 0x1e343f881ed0ffe 0x99c06886eb04d2))) (q (q (w 0x2c458280b9071a 0x8ee058878d0476 0x2c411d823f04bd 0x9045c781e88477) (w 0x2e461080b104d2 0x2c43c685710dd6 0x324352423b8476 0x8fc13080ab0c0a)) (q (w 0x1eca058c23b0162 0x30ec24f423b8576 0xe3639c87488483 0x12ea1dbc96305dd) (w 0x150417c449f8632 0x2d8417742f9838a 0x90430b818708ce 0x22cc3e088010cb6)))))))))) (q (q (q (q (q (q (w 0x250a26ac7bd088a 0xbba2d7c4ff0c6a 0x18d446347f18402 0x85c52489430f8a) (w 0x1ffe27b814f04be 0x13fc0528a030031 0x210c28680470d1a 0x151431a85a10f8a)) (q (w 0x146c4a1865d1416 0x1c243bc81a1029e 0x1d8c0c382410f72 0x6fc0e081b70ffe) (w 0x23343df81ed09ee 0x14845f487bc8033 0x643a588858a46 0x1ffa00cc7bf0e62))) (q (q (w 0x6dc0a78643110a 0x1f0c3df81bf0382 0x9bc61948c79196 0x146c2a287c50a1a) (w 0x231c3b189818f86 0x6410087c11196 0x1efc0a781bf0382 0x231e54287308033)) (q (w 0x21442a281e50956 0x13fc285850d0f8a 0x1f02428c6350c36 0x1f14233893b08fa) (w 0x13fc428850d02ae 0x197430c89430c6a 0x62c24d485189ee 0x1554459854f0956)))) (q (q (q (w 0x119c163847d0f82 0x1de40d081491052 0x250c30d87b90e12 0x62e3de865d0c32) (w 0x12ac163c50d11bd 0x52449d88b30f8a 0x2acc46348cb89ee 0x232c3e089810956)) (q (w 0x214410c818b02ae 0x1d2c29188850f7a 0x206c3258245029e 0x1efc00c89430c36) (w 0x300c128418b89ee 0x79439881871206 0x219430c846702ae 0x1f044a1865d1002))) (q (q (w 0x1ef445984d5088a 0x1de40d08149119e 0x9a400c87bf0f72 0x62e0c581b9038a) (w 0x22cc3e0883105c1 0x640a481c50506 0x24ec3e244678f7a 0x13fc170850d0f82)) (q (w 0x97c3ff82170956 0x197431a855d08ce 0x62c3b187311286 0x1efc3de844509ee) (w 0xa041418a3888cf 0x1dec2338a4104d2 0x640c5876309ee 0x20c424d418b919e))))) (q (q (q (q (w 0x233c3de88b3088a 0x6f452489430c36 0x13dc0c5817f0372 0x643df8149029e) (w 0xb3c23c4019919a 0x6e610289e48317 0x127a167cb791081 0x49c3404467835e)) (q (w 0x2dc40bc885289ab 0x79c0b888328e63 0x3ac13147ff8332 0x2b4c2724831850a) (w 0x2216142895690a3 0x1bf2463c0690679 0x23840f288cb8402 0x27cc2a648cd843e))) (q (q (w 0x1bb461186de919f 0x1e8449a879e91bf 0x1ef24abc7970f4a 0xb0460a48af915e) (w 0xc8e191804e9303 0x275604a81bb0339 0x133a4ebc40f0611 0x1392267c40f0506)) (q (w 0x28843d849d9984a 0x140628083950f6a 0xa3a4f9c91110ed 0x2a1c3704a059762) (w 0x242456787c09443 0x1b9c45685ae9213 0x2d9c37745af8dda 0x2d9a51fc7710d9a)))) (q (q (q (w 0x1dca552c05116f2 0xd7419d4ab385fe 0xdd43948964959f 0x226c1578a3292cb) (w 0x21bc5664a33943e 0x2dec51d4acd80fe 0xa6c14e834c95a7 0x2c1602d866295e7)) (q (w 0x291a58ac3790831 0x2e0452d4a47829e 0xadc45b869496b3 0x2d861e48436916f) (w 0x243a5bdc3c910e9 0x594121490f844e 0x1c447d4b818192 0x2ec64048112971f))) (q (q (w 0x144a54fc45d153d 0xbb45f845138566 0x24ae20c892a97a7 0xb5248cc4191231) (w 0x220c53c42d585fe 0x29960818a649107 0xe0a0aac15515a9 0x1fc55f43838266)) (q (w 0x2461be809094f3 0xb4a4eec29713b9 0xa5c0c042d3840a 0x2afe0998bb28303) (w 0x3924b2c00b12c9 0x39c02c40e58552 0x7c4402810880b3 0x71445e40e780b6)))))) (q (q (q (q (w 0x2b5603e8b48900b 0x22a2138c27113f1 0x2d8c19d49f99426 0x2e2436f4425884a) (w 0x2d261618bfe9427 0x198a161c2c30849 0x2ece43b8b6383e2 0x1d8a5f4c1f10ced)) (q (w 0x140444e4bf19042 0x1a62601ca090c6a 0x305621c86a907de 0x13b2610c8f10df9) (w 0x130c18e84f117c2 0xa1440944c39446 0x2f860708c4c9027 0x270e4e18bfd0211))) (q (q (w 0x1eda5fec0070105 0xfc41c04a939526 0x308e59a89588703 0x199a261c4c30c19) (w 0x422615c6eb03f6 0x2d0c370457b8af6 0x30ee1f787a69687 0x313637580690f45)) (q (w 0x227c35a82790ee1 0x273e28a89ce913f 0x232a61dcc3b0f2d 0xb041dc48cb840a) (w 0x31760f8867498a7 0x139427083591795 0x128c54f84a898c3 0xcfe19f8ade8947)))) (q (q (q (w 0x1e8a54fcaf50fd9 0x29ac3a84adf97da 0xd545a64a6b8772 0xe0a57ac43710ea) (w 0x9b449e4bed8346 0xb740d6493d8d56 0xadc2658548835b 0x30ac43b4c63882e)) (q (w 0xfa432686ec98cb 0x1b6c43686ef0a3e 0x21b437782790dca 0x1b9436d840d0d56) (w 0x1aac21686ee98cf 0x319c48c84ab081a 0x10f437286db10da 0x21143a9440d96fe))) (q (w 0x10b63aa86b30cda 0x258221ec2f70671 0x852422c2c1088a 0x2dfe0a681510832) (w 0x319e06a8b350d69 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,126456119214177),(2,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073939),(8,80274013601808),(10,5517063027102662613042349071278094),(12,128657894252640),(44,17780392065163277217908578819422519313),(53,14027415695),(68,109412029908202684592807978),(71,1657386792527913008),(72,1085497266461548689),(88,1080966727188471920),(89,1080990366688133217),(90,76473450479738993235148974),(91,7969952806079227412616),(96,1089958531266961522),(97,1085481321395208337),(114,76473450457222095818039496),(115,270241818246070289),(121,6752310069029892350102),(130,247607956756606848324866293775),(131,157232243359766),(132,157232243359758),(133,157232243326990),(134,7018560560291902945999783310082070),(135,936862535503831195),(136,85222285762590),(151,9798991907),(156,106663836270726),(157,106664104706182),(158,106664641577094),(159,1022419930287661190),(160,222108060057634),(161,106663970488454),(162,9298240006265819512966),(163,106664775794822),(170,8412526041763293757582),(173,161631296610310),(174,161635054706694),(176,12215247007),(182,6973693518111499796614),(183,8486322025807343861928),(192,284756435243629658348332335110),(193,32342455320769489149247494),(197,8560329705973458714759),(198,163425616307353245215308726278),(199,10994736874783114616842),(200,10994736881380184383498),(205,76473450479738993033724076),(206,128654538801323),(207,128655344107691),(213,1842027227269963810),(214,386577386038335467288934415979709762609178),(218,8356662271940812681817596153290781),(220,1085494515534741673),(227,71636529450420747830935688),(233,1360149213027319846),(260,8892357563211104788625),(264,131953275027600),(265,486447589735653418),(269,168229171781650),(270,513465336524537874),(272,1013412181411324050),(277,1094478076094660755),(278,1089971177462849682),(279,1089973376486105234),(281,1103514962096447634),(283,1139543762471190740),(285,72540161380871714850332703),(288,58830449360938),(293,7505387856700126030729720984199195),(294,94904883147790148037869610),(312,14020088509751536082989),(317,37480390031619712386088988),(324,1139543211641249949),(328,94012271190042),(330,2028466290842674116885172300431366),(335,123705662611486),(338,14794739153262386675778),(349,4612203991214515150879),(353,1053968762011246606),(355,1711436585595928635),(356,103375185313602399072010312),(359,50031738740750),(361,8892371099300566261929),(362,1035942277397692616),(365,113652235435006656753975369),(368,1657386792527913007),(369,4026916881),(370,4206308036809350012946),(372,932341340804628614),(373,1139543212648243401),(375,1425454),(377,247615513981974117185715519494),(380,130307833176253),(382,8634008573885799587975),(383,13960339651),(384,262466865186225998015146319882),(385,12175328519691929477130),(387,14832746699),(388,15705145547),(389,15705161931),(395,50031738830877),(397,71032730672954528108855430),(398,1062978719844016334),(401,111611974221965),(402,927820694585819217),(405,222109200908327),(410,1085497266461343889),(411,12322906976431257542726),(412,1504246261309063182),(413,1504246261309030414),(414,1504245711217672206),(415,72846451619424479909306545),(416,76171219020333936612565192),(417,596757225156504630374375481510),(419,936862535235256395),(439,626471110756047178741516460226),(441,1058459725644046478),(442,8412728724089973891266),(448,247617327665806401165731291165),(449,3911160128880882573322),(450,5132046388157954950503711359869073),(452,1013422079767593006),(453,626471413208844988087312547984),(454,1540331135837077574),(460,3579082731499056414794),(462,103375628089504463544025158),(463,15637995687),(468,3959816221),(470,1292583126337929242),(471,76473450479740094625972418),(472,138554908754137),(475,11677868092),(476,188022394601542),(477,188022394601494),(478,188022394503190),(479,1558357077675171866),(488,113813011087375),(490,15034163405),(491,8302025741649512562840),(496,1558296054712647754),(497,1558308699163549722),(498,1558296054712582170),(499,1558295504352788506),(505,1585335794821455960),(506,5132048865549338369752181948137666),(512,123314123386407213708361757),(516,2515266406971510306941989988876316),(518,8892344074953620176926),(520,13429788193594314203180),(523,9335079443521531822237),(524,16175112400),(525,138553297805468),(526,563013731606028348),(527,12987642848257789526113),(528,193520556695625),(529,28723388447),(530,12323479009999991726094),(531,57491443542417847953778846112267059206),(532,12765628834200420605963),(533,12322888955435275378719),(534,594281947732747471301391278111),(535,43433863667734),(538,1585320401323098192),(539,193520556802136),(540,193520556802128),(541,91282533141757310917795854),(542,12322906976431257542670),(547,194620672491619),(548,194621209362531),(549,1859767),(550,16242262243),(563,4132561623150680743970),(565,15100985503),(569,128106460790951),(579,596757829582516445943124328617),(580,131957033582792),(581,131957033582760),(582,128108541313192),(583,131957033337000),(585,1032479775976032704315389599826),(591,4132561623150680703010),(593,1058470170803470504),(595,1139539912234213546),(605,4132561623149539852322),(606,500916249433730844048614312445708524388418),(607,13429788193594314162220),(609,76473450479740095229968564),(610,1085496717980688557),(611,436899747497205791),(612,1139543762403811501),(615,1139534414541709485),(616,1080994218401956012),(617,37782916774058281973399612),(618,1089994815150374928),(623,4237642504136466491769223306672095225784582178),(637,940939013525403965817992208413),(638,1666395641519816795),(640,111834567592390966280773682),(642,1103515515208163498),(648,113652751979875015265550420),(649,9335147007963584798933),(652,15828396409504364429334),(653,1103514965451964596),(654,134706416484532),(658,15436529779),(667,517249969260297448407461202620828797698114),(678,432),(679,14351864145614343323654),(680,1035941727305842822),(681,14647012050793696149510),(682,213311967035426),(683,14942159955973048975366),(684,15089733908562725388294),(685,224856839127074),(686,3481969),(687,3514655),(688,3547451),(689,4612203982417817985053),(690,3318025),(691,203417369329699),(693,3481873),(694,3514641),(695,3186967),(696,873798944500736151),(697,5906153494),(698,3416349),(699,3514653),(700,3547421),(701,3579064711049407315982),(702,63228093358106),(705,534850549461060152197859377286),(706,3547423),(707,216060746104866),(708,1085497267669303441),(709,220458792615970),(710,14499591248083033849922),(711,3187015),(712,6510313552),(713,3186983),(715,3186987),(716,175930249535536),(718,235850747658262),(719,76471716269599640775770246),(720,3481903),(721,3547439),(723,3186995),(726,3350835),(727,73148646198826344638726174),(728,32989308665882),(729,27808651491857247890653213),(730,1711436585595797564),(731,1135020366264647741),(732,9798991973),(734,6973711533054597242971),(735,131952066830448),(736,7158183480145871061126),(737,436899747295887408),(738,3547457),(739,2271877489007275099306782794203152),(740,2028448957264014187361744988487686),(741,3285329),(742,3318091),(743,14942313105852063088706),(744,56630755057686),(745,15052993570294320398402),(746,86871217586206),(747,2068998919981883390543564107759622),(749,126453636186214),(750,1080977172481187921),(751,3023183),(752,3481935),(753,3514703),(756,932332544376094855),(757,133050705952882),(760,68725986951197),(761,1630433364417265706),(762,3449175),(763,3514711),(764,13356005721448725102666),(765,2028478670243140771177216585777168),(766,12215115921),(767,3514715),(769,62128917250127),(770,131951194325104),(773,522474737889902672),(774,9335137998015013961932),(775,85771705958428),(779,3449191),(780,3481959),(781,3416427),(782,3481963),(784,1139539913106481325),(787,128652659441770),(789,72846414644858892733243558),(790,1657386792259280913),(791,70729798241776068778418319),(792,2080587798),(794,3416435),(795,3449203),(799,123157785215034),(801,8929070911221921120426),(802,1080963428250878096),(803,1824012830639751234),(804,100066229723152),(806,68727195009084),(807,3357676760020258701343),(810,563003285842821151),(811,481917599077490714),(812,68727195140188),(813,420),(814,424),(815,7158178967198448672902),(816,481941791085035599),(820,138553565782140),(821,1139543762806735053),(837,10201743494),(838,63779392733266),(842,72846193360509896266252482),(847,98967590600856),(855,1058448728716075162),(872,563013732679909480),(873,12765561280206010277919),(888,626470506145563411690359947458),(890,12215009414),(892,102264380375098),(894,1026919683100868776),(895,138550679412765),(897,113259496652878),(899,9798991962),(901,123155101302880),(903,76171182131326297667141807),(905,481935743771099215),(907,168229171781655),(909,481935743771074586),(911,29058629680),(913,1135006073687965820),(915,76473487395749536770457772),(916,936862535436583047),(917,96768767647759),(918,37783101318067909449760802),(919,113260369256526),(920,1139543212648169641),(921,1540294300586934294),(922,100066229674131),(923,1747451634289860642),(924,1540294300586934342),(925,562982392235900954),(927,122407096840658888262115334),(941,8389091376),(960,8302025741649512562847),(969,76473487400253688703828142),(996,1035926881885814886),(1004,9298248983227028275317),(1015,13429788191944845393964),(1016,132503030833198),(1017,1504253408134668358),(1018,196819561537603),(1019,196819561537571),(1020,128656753631374),(1021,13577587343757813801040),(1022,11142342353119804121105),(1023,1058448728514699406),(1024,1035951067181686880),(1025,15839617219),(1026,1135037413930401981),(1027,1288079525166702614),(1028,103366643605651),(1029,3449209),(1030,3088705),(1031,8264979067335235330075),(1032,1693417239149863000),(1033,9335146982671662686342),(1034,428),(1035,43432789852177),(1036,2080555022),(1037,413),(1038,68725987049532),(1039,563003285842837578),(1040,6510280784),(1041,130872714015405558066536474),(1042,8855148803293056737310),(1043,8854941604723439501356),(1044,517972787932479526),(1045,63779258556504),(1046,8855491084563197567006),(1047,62129319837744),(1048,1139513521471742109),(1049,1058448728514674830),(1050,37480722275698114281439266),(1051,1080949679992873053),(1052,3948013091778682150929),(1053,1080949679992578107),(1054,1819509228327788578),(1055,6510313560),(1056,1288079525166702606),(1057,11142315338119512449038),(1058,13208386732862775025743),(1059,62128380313648),(1060,1855545175393828912),(1061,1094481374629748870),(1062,134706416525492),(1063,1771099123350428139534),(1064,111230104664568153537904688),(1065,1139543212648366288),(1066,5387097861542111469583),(1067,1080977166776877137),(1068,1139543212648317130),(1069,4612203985717024194620),(1070,3514721),(1071,126451555549267),(1072,3383643),(1073,1053956123466514567),(1074,3416379),(1075,1085463728604979342),(1076,68726725247035),(1077,138548264091772),(1078,9335079445721964413122),(1079,113812541137055),(1080,16980418780),(1081,4243161012901758885910),(1082,193520556769360),(1083,491568),(1084,15033876569),(1085,3416445),(1086,932341340804694166),(1087,9335137998013403193519),(1088,14315123807345938333762),(1089,9335115465721481019580),(1090,1139513522008613021),(1091,842260551895662682),(1092,1058448728581857446),(1093,1053956675907190982),(1094,14316114608058978811921),(1095,73450656103665879947215002),(1096,58639802126322834567553158),(1097,3416411),(1098,9298244509318241714380),(1099,1139543212648112304),(1100,62871780463815627778539664),(1101,126457260597382),(1102,133056342835283),(1103,138550948626493),(1104,8389001245),(1105,1035930179346415677),(1106,1089973374874959933),(1107,102816485294234),(1108,1612350795918393382),(1109,8633787858466026315806),(1110,8929278060856559296542),(1111,8634112177563386011744),(1112,1008892084880662555),(1113,1085497268004847784),(1114,846779546565255338),(1115,596756016009297068013580206256),(1116,138553498763357),(1117,1040445877024571527),(1118,1135037413930401964),(1119,1053945129088696474),(1120,1094477526070542490),(1121,2170465435548075710078634034413586),(1122,6862832853051513225232),(1123,12322780866295170981919),(1124,11142315338119445266446),(1125,8892357563211104788655),(1126,596756014607177867081553363110),(1127,26391433527310),(1128,1134993975368638494),(1129,100616455241779),(1130,936862532081139847),(1131,1666400589322010674),(1132,1053944579131490446),(1133,8892357580805304344770),(1134,16242229475),(1135,1089957979027685406),(1136,1085468127255675049),(1137,111230030877608350300454959),(1138,1139543212648317098),(1139,56826525286097205055880275287808753670),(1140,1058448728581857422),(1141,123155973906528),(1142,13651108586233153658962),(1143,103915862737067),(1144,139102986346675),(1145,139104060407989),(1146,117269494288329120636485649),(1147,103915594293390),(1148,96218677321870),(1149,1085481323139809415),(1150,9335151511563212128460),(1151,139102986403949),(1152,563013181850214474),(1153,481918149437308975),(1154,1085497268072218825),(1155,1630433364417462346),(1156,1080987069696835665),(1157,1135020363647705166),(1158,1085491220020134095),(1159,842273746773549203),(1160,131953073455153),(1161,131951059410991),(1162,14020088508102268911676),(1163,13577366650333239574576),(1164,1085497268005109960),(1165,1085491219147604166),(1166,1139543762471190745),(1167,123160135016604),(1168,8855364983771751915550),(1169,819734300173000719),(1170,8412728726838417309849),(1171,132505110650929),(1172,104576031414278396255133725),(1173,9298244509318241820880),(1174,1139540460647653546),(1175,1288061931101593622),(1176,12765709902292852490266),(1177,50029859676174),(1178,13651108587333000847410),(1179,7305586271207541497895),(1180,13577312604388730871887),(1181,1139543762806472877),(1182,94906506713487256041439262),(1183,50031738740758),(1184,4612208489316584456252),(1185,416),(1186,68725987016733),(1187,226507180802136),(1188,68725987041368),(1189,1085491219147604103),(1190,1589839395724034140),(1191,100067639132328),(1192,517970588104065103),(1193,113813011087441),(1194,114363102478471),(1195,111834567592453644550258738),(1196,32989308600346),(1197,1585329197751697487),(1198,130307229155533),(1199,1049465718582927530),(1200,1612350795918622790),(1201,7583793199),(1202,581901340111485294469973131399),(1203,12765561280205473407007),(1204,53332421484570),(1205,792729753027223687),(1206,132506990280785),(1207,1842040973782655010),(1208,12322934004627232383050),(1209,1085463728806281351),(1210,1288072926217846801),(1211,122113314206246457387008029),(1212,104576695564619044209549341),(1213,102265051635847),(1214,139104597278893),(1215,1058449279075868826),(1216,12618090917005437296662),(1217,8892380109248801398926),(1218,1085463729074946190),(1219,842273747377578131),(1220,132505111232621),(1221,9298244509318174343337),(1222,1139544860908806301),(1223,12765709912188456787997),(1224,1139543212648267957),(1225,1062978719844114637),(1226,21476286524),(1227,7383693401798483610300883088785451),(1228,517972787932512298),(1229,4575296993366718644258),(1230,1053929179525505054),(1231,132506990485703),(1232,132506990485680),(1233,76473450479741192996667580),(1234,12619077197076688879623),(1235,1630361895557636173),(1236,68723436568618),(1237,9335106446426121814170),(1238,132506990739537),(1239,8929066404872709161106),(1240,100953939941889617062133774),(1241,8892384612298606108870),(1242,8486322025257252274310),(1243,109415461452963107158966287),(1244,9298244509318241714379),(1245,1094477525197996179),(1246,19949416075656205592248326),(1247,1666430276136091730),(1248,307043588298061411508531429442),(1249,1288131758478581774),(1250,262466865186225991416331493382),(1251,13355924648406880313355),(1252,21476384816),(1253,896312544523829383),(1254,8633913992795529773222),(1255,1139544311152943261),(1256,936862535235526815),(1257,128656753606798),(1258,579418809022215563668775616648),(1259,1139539363686490315),(1260,62129386946608),(1261,1058470171071963311),(1262,2028471242300489109506482273075206),(1263,932341891634348177),(1264,68727060521007),(1265,8597218666330316988586),(1266,1040428282691272873),(1267,103366643761299),(1268,1139543210836074669),(1269,1288079523287638030),(1270,1085481323207401670),(1271,1103514961828012178),(1272,1085497268004839597),(1273,131953073455164),(1274,270248416456818714),(1275,106664641618054),(1276,13208377720163478675471),(1277,1072086299601816100144589037582),(1278,8633913996643820224647),(1279,53332421509149),(1280,8265082711149895884847),(1281,255045873673460613462607675402),(1282,11807051246232075632688),(1283,747788327911460538984306098190),(1284,63779392602162),(1285,26391433527334),(1286,123155973406736),(1287,1441220604195102737),(1288,9298244509316563935374),(1289,13651302252013387399198),(1290,87421510402063),(1291,100617260548135),(1292,138546317779034),(1293,5132029055486136986701179913887948),(1294,128108541304966),(1295,126458401448070),(1296,1135030262003638302),(1297,129207784546474),(1298,927828394320977935),(1299,1504258905759932430),(1300,13577312602188029493265),(1301,409871001766641678),(1302,1008892086827352125),(1303,1135030261869445181),(1304,8855274911783164182555),(1305,623991301336431193782037471366),(1306,563013732679901276),(1307,1089970077414260850),(1308,9298249007415209754684),(1309,8412526042313250930856),(1310,1288131758478581782),(1311,86447494099215538185011214),(1312,7158183480145401471146),(1313,7158183480145401471149),(1314,810742502202261534),(1315,9335142475223409205418),(1316,1139543762470928564),(1317,9298244509318241452204),(1318,842260551761551502),(1319,1058471270583558314),(1320,837765749569536142),(1321,1139543212312354989),(1322,842269349196808334),(1323,138548934877277),(1324,8264857502583775559738),(1325,72846340947976033335263408),(1326,1008908581582118970),(1327,9335137998015349260457),(1328,12987642848257521090657),(1329,12765628834750780792858),(1330,10552465453942837600278),(1331,347),(1332,114857251112359801331220540),(1333,12618608887593540714578),(1334,1035927977571737699),(1335,9335151511563211866284),(1336,1139513522210095274),(1337,133056007643250),(1338,96768768532615),(1339,8892141388779454971934),(1340,8634112168221564199046),(1341,1085496717980590253),(1342,14563418204),(1343,1139544862318485692),(1344,596757829582516445943527129264),(1345,13577884628611884597296),(1346,13355929156955920621615),(1347,1134993974026280990),(1348,1013423729169260689),(1349,131957033410728),(1350,76171219020333935337275560),(1351,7305734908138730094727),(1352,15033630809),(1353,1135035757279961163),(1354,8892344068353730928655),(1355,128104850071694),(1356,102816485187731),(1357,7158183480143924879494),(1358,927841589400035343),(1359,1135040157474242653),(1360,76473598022154291630325941),(1361,1053969871657287846),(1362,78619041062941),(1363,1062978719843991756),(1364,1080994218401956011),(1365,269901154809098583199109849122),(1366,13208386729564038815782),(1367,8486150848334338334799),(1368,7600761199081552486428),(1369,13960241230),(1370,76171219020333934464827560),(1371,128654740144299),(1372,1135033563760001095),(1373,72846488521905530851418279),(1374,8634112168223174672518),(1375,20605305834445075151186452002658992134),(1376,515045625596326953935000191002),(1377,96768432914478),(1378,1135033558256984169),(1379,936862535235526801),(1380,215507366371334),(1381,1085481323139948679),(1382,932345739924988055),(1383,12322933991431280402446),(1384,936862533691826311),(1385,579424854020289055635369484460),(1386,932341891634372743),(1387,824256600089026695),(1388,824246153319178382),(1389,12618662940682593501272),(1390,13355924648408021327914),(1391,1080990368231456839),(1392,86871888846999),(1393,1058442681200779430),(1394,8707921672962181816463),(1395,72846488553454369823391887),(1396,1139543211641372845),(1397,1062978719843836079),(1398,124806650757288),(1399,8412557571359201657000),(1400,1026919682631073959),(1401,13893132430),(1402,1010265462141132823407404638274),(1403,1135007722015465502),(1404,846779545692651676),(1405,61057653792573688533360749),(1406,8670843516337842946223),(1407,68915671624569631903293594),(1408,1085463728873414798),(1409,8670811983992216232071),(1410,684626311351885839),(1411,2292159902540046377451316576657442),(1412,792726998207307791),(1413,12765583798204147130397),(1414,824256599484915847),(1415,76473487395749536770457777),(1416,9298240006267967250602),(1417,3689556004516642701318),(1418,132506520920271),(1419,1035941174596657182),(1420,930968692754622515673381224482),(1421,1139513522210095258),(1422,76473450479740094089068732),(1423,175930249445405),(1424,846779546028318867),(1425,1026919682631098536),(1426,85765866643483),(1427,8670816494189517455516),(1428,1035891143395270746),(1429,1008919573410086987),(1430,8929151952371149299727),(1431,1053944579600277547),(1432,1008892088236949597),(1433,1008905284121591904),(1434,711654509138894875),(1435,1089955232194904092),(1436,1085481323140030609),(1437,16308977722),(1438,15052993577442018426946),(1439,175929444237359),(1440,837755300987248698),(1441,8265069173412978876431),(1442,1585320401255915597),(1443,1085463728873529489),(1444,508963388043436046),(1445,122408351372412926619615298),(1446,123315045737123898500644930),(1447,1842027227270045730),(1448,15090877859154712985634),(1449,8670811985642087702675),(1450,1914089222441812010),(1451,37783101318063511738794018),(1452,596756016009261034817843495081),(1453,932345739992227975),(1454,117570471193471488694116358),(1455,1085496716705767594),(1456,23623114844),(1457,83572547788847),(1458,1089950282312196145),(1459,1288061931101593614),(1460,8929160991461878939726),(1461,122406174417886809864421391),(1462,1288114707659669518),(1463,1139544311153205436),(1464,1139543212648169648),(1465,123709823778905),(1466,1085495068646301872),(1467,1085497266528444561),(1468,287),(1469,23623114832),(1470,492749472607348386295151917373951203164194),(1471,125908041474192),(1472,824256599686324359),(1473,1657386792527913021),(1474,138553498501209),(1475,11142189231282564972561),(1476,1666400589322084402),(1477,138550679707736),(1478,29059686448),(1479,1085481323139833991),(1480,9298001285247925452954),(1481,8264983604474263158880),(1482,932341891634348167),(1483,1548336),(1484,932341341542989959),(1485,1441251945980854319),(1486,1441220607818981405),(1487,842269349196734606),(1488,648571678695759951),(1489,824254950418817166),(1490,1058459174680584367),(1491,68915413320611903885770907),(1492,9335061411529963667552),(1493,1540340481685938264),(1494,8633923006042299809964),(1495,9297807593624872656977),(1496,6936818032266620067982),(1497,83572547878959),(1498,8670811988390866698375),(1499,68915671611059932532818076),(1500,62569069307998211073687698),(1501,25233760344),(1502,71032878246906568029356166),(1503,1085494517749383337),(1504,1932107468168167494),(1505,86871888846983),(1506,1103507265045233832),(1507,837769592356200475),(1508,1558308699096301594),(1509,9298240005716868702286),(1510,132503030800430),(1511,109411734719758510718410799),(1512,8634013089031708352683),(1513,128658498511049),(1514,9298244509318241558704),(1515,1135035756072149085),(1516,131956496130160),(1517,931043344219136124505633226825),(1518,7018293135022669957784852675117087),(1519,13577366650333239762992),(1520,104576031409769848825667615),(1521,8855369493972610318385),(1522,1558357079218675738),(1523,10552672619533146488846),(1524,1008885487811043375),(1525,873795096142823470),(1526,3911160130530284232714),(1527,93469629595694),(1528,1008908577018609722),(1529,14315231909132372639788),(1530,8929151952371149709393),(1531,9298212957725321977899),(1532,1139543762806776013),(1533,16108019824),(1534,927828394523099279),(1535,12322934004626023915534),(1536,1058448727910498350),(1537,126039445972925531313561650),(1538,107212048482320),(1539,3357676757270472679438),(1540,1288055334031802385),(1541,15705284811),(1542,76171182140359338062487722),(1543,873801144329461894),(1544,123157785288762),(1545,109411771653780155100643355),(1546,1585405617500856400),(1547,11584825526706189361181),(1548,932352336927637648),(1549,1008905284121591897),(1550,131956428636249),(1551,86871888060443),(1552,9335079442970366541992),(1553,5829873738865894187050),(1554,369),(1555,8634112168773467357318),(1556,1612345848116297801),(1557,1080950781651591198),(1558,123708883738702),(1559,131957033582769),(1560,1657386792527724561),(1561,563013732679901244),(1562,43433863667738),(1563,63779392675890),(1564,131953543487662),(1565,1135020362305347662),(1566,12987070839973862924367),(1567,15100985489),(1568,1040445325121503367),(1569,9335137998015013806255),(1570,12683960337),(1571,377),(1572,936862535235395729),(1573,68915745429563624255717533),(1574,8855364983772758269967),(1575,104581012674752672140869658),(1576,12766200854581726830618),(1577,1540287703315791951),(1578,70730646945139593865396418),(1579,995409880751382726),(1580,157239759593498),(1581,100066229674119),(1582,79170877399087),(1583,12215115933),(1584,7464550728467797728579036809797680),(1585,626470506071704371203474423965),(1586,1080950781651681310),(1587,6862900449929091866651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2578003,get4 s2578003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2578003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c36186b910d9 0x2c9463387608d87 0x319e13686ba964b 0x25d63a389750cd9) (w 0x2562634c8150abe 0x2f1c3a44c6b830e 0x31b642285da978f 0x31be3f4862d0d01)) (q (w 0x27ea52fc20514bd 0x1c643e7878b1226 0x31c609386a48f17 0x23f2639c0691265) (w 0x23f615682af0a3a 0x30de1098c370fc9 0x30c263acb3f0ea9 0x24d43ee4c3186ba))) (q (q (w 0x31de3f487b30fc6 0x31dc63cc1f309c5 0x196c32e86370aba 0x133c52185230712) (w 0x97c10b81c10956 0x133431088fd037a 0x147415582830a92 0x25f44268441069e)) (q (w 0xd3c0874389829e 0x31dc08f8be309c6 0x197431b855d01e2 0x98c10b8c0b0cb6) (w 0x12ac0de825f13ce 0xe2429184130506 0x1324141814f1492 0xa0c0a78a48821f)))) (q (q (q (w 0x157461886628993 0x47408f86970cba 0x1fa42be87b2899f 0x279c1f480f1099e) (w 0x12ac0de826301a2 0xe24209810f0992 0x21143d741bd8506 0x24ec0de43898f62)) (q (w 0x8720dec5210506 0x3f407d81a70132 0xfc419240998af2 0x3ee41f88211562) (w 0x664150829d0951 0xc9620a8b6e843b 0x10563b584450ed1 0x2082264ca6d0ea5))) (q (q (w 0x178c19e44cf8792 0x2dc4398820c8a3b 0x13044c9860c8af3 0x188617889068c1b) (w 0x23f62608ae50af1 0x7a24bec1230cc5 0x3841f349939576 0x3342f44a43872a)) (q (w 0x2b9603e8bb494db 0x1a045b7c05b13f5 0x2dba5dac78f0dda 0x30744104b6f83e2) (w 0xd3c2674be38f82 0x275655b89d4983b 0x2ade3f082790d89 0x106448c8209038d))))) (q (q (q (q (w 0x8264388c20838f 0x140c27f83951431 0x13843c586ea9433 0x7540bf84a50956) (w 0x14403d85a30c52 0xd2c445854d1036 0xb3417682ef1222 0x12246178ad5055a)) (q (w 0x11ec29088dd0916 0x1c443e38b6e8913 0x1f4a245c67b0f06 0x115c22887ab09fa) (w 0xeec04e89bc89fb 0xe5449a83c90852 0x1a0433a86770cfa 0x122c3fa87f716de))) (q (q (w 0x169c47a478b89fa 0x1ccc49a850f0e2e 0xf2436f88df099e 0x1ba437388ad0dc2) (w 0x1e2c33386d90dda 0x153440a85ff0bee 0x18d427e865d0c32 0x227428146d99286)) (q (w 0x1ce2281c4650fbe 0xee238bc7af0792 0x1c5c28084f90792 0xfc45b044f9915e) (w 0x13e43da87c30d96 0x3ac15c82170a06 0x33453680350486 0x217430c86350db2)))) (q (q (q (w 0x205432e89430bee 0x5ec54b8a8105de 0x1fe4246817902ea 0x148412280130016) (w 0x5e6291848908f6 0xbbc4d983790db1 0x5e403d807d005a 0x11ec29082450026)) (q (w 0x1a0a016c5230912 0x1a040bcc6751712 0x140650986ee89f3 0x1fd43fb8b6f176a) (w 0x1b9a281c4f903e2 0x18d427e85030916 0x153432e89430c32 0x1b6609186c48a07))) (q (q (w 0x85c28147178d42 0x1ec014802b0486 0x11ec1bc85790696 0x148c46e8489098a) (w 0xb457282ef0a42 0x23bc5c08bb28f17 0x23ec58e848d04d2 0x116c47288fd0af2)) (q (w 0x305456d489d85de 0x5ec5c080351522 0x13ac573848d02ea 0x23741a784e705da) (w 0xd2c44c8b0c89d7 0x2274281821709d6 0x11ec40a85f710ba 0x148c46e8489098a)))))) (q (q (q (q (q (w 0xb457282ef0a42 0x5ec01a44c58f16 0x334565848d02ea 0x148c24484c500f6) (w 0x1edc45086bc82f7 0x2a7c1f244c59792 0x13e40f884c50f6a 0x20544a185ff0c6a)) (q (w 0x96c47284a905e2 0x237453680d101d6 0x2b9417785210a46 0x23bc4d144eb842e) (w 0x13ac281800b11ca 0xcc0188243042e 0x2b94177817b059a 0x148c46e8489005a))) (q (q (w 0x250a016c47b0a42 0x2f7c3f2417b9806 0x1ce2244c7df0fda 0x5ec28687b70a56) (w 0x2c3c24488150bee 0x18a4121821704aa 0x206c15c80310296 0x64c4e981ed042a)) (q (w 0x2e6457280b103d2 0x148c290807d02ce 0x43c1c589548a07 0x9a42a38a6f1816) (w 0x148453680eb12c6 0x31e41a78954821f 0x151419484ab0612 0x9a459f43298a8e)))) (q (q (q (w 0x18a42a685c50652 0x24d433e43299036 0x24d4374438b8cf6 0x27ea3c5c6e70dbe) (w 0x24d402d87870e2a 0x19d2245c48b0716 0x122c382877516de 0xd3c417448b8f16)) (q (w 0x131455b82f112aa 0x29b407580d112c6 0x5ec28583290916 0x17fc2a6891105de) (w 0x18d463b84fd102a 0x148429185031286 0x25dc25786468653 0x43c28582e11056))) (q (q (w 0x3ac3658b9d0fda 0x1f7c3f28bb514da 0x31dc194871d0f1e 0x15342e2891105de) (w 0x18d427e881b0c52 0x148429185031286 0x97c0bf8a0a821f 0x274a194c24302ae)) (q (w 0x218a245c0290062 0x85c24582430056 0x2e5c194410f821e 0x2e5a245c91105de) (w 0x3445e444c59222 0x1dd6254826305e2 0x128c1a6802702f9 0x13e402d8500804f))))) (q (q (q (q (w 0x2ed401384a11492 0x282c0ea813100a2 0x13f42a685a302fe 0x2ed2013c9430c6a) (w 0x12ac54187750e3a 0xbbc0168027094a 0x17fc2a682111222 0x13f440d8629102a)) (q (w 0x87c10b89430c6a 0x140c08784c5047a 0x9e290852311ba 0x1dd43ef82e10fd1) (w 0x96c25284ab1506 0x2374262802714da 0x20542ff891105de 0x148c281881b0c52))) (q (q (w 0x97a013c10f0a42 0x1baa108c4a1098a 0x1b9a262c67f00b6 0x7542628b050ff6) (w 0xd3c10884a502fe 0x324018834b069a 0x9c2458029019a 0x206c2d18629021e)) (q (w 0x140c17789110a9a 0x9e290852311ba 0x43e40a88210a31 0xd2c1a783791522) (w 0x2e401480c90062 0x1ef2108c0270a42 0x13ac184448b96f6 0x9a403d834d0652)))) (q (q (q (w 0x1ce443b86e10572 0x1c243e18a0116de 0x208433b87a90ef2 0x15341b8834f0422) (w 0x18d427e88150bee 0x148401383791286 0x9a410b8328898b 0xe5429588771412)) (q (w 0xf243d487c31402 0x9c1bc8211098a 0x140437643298a42 0x98c06884f91812) (w 0x21dc2af863504d2 0x13ac29088151286 0x1cc42508243042e 0xc84106830902e2))) (q (q (w 0x13cc27681ed0382 0xbbc108832912aa 0x2552016c027005a 0x208459942118682) (w 0xca6121821f1836 0x844262c34f06f2 0x2e640c988fb0a46 0xc40b381e9040a)) (q (w 0xb4572807d13a6 0x3945e84211804e 0x148c10884c516fe 0x8145cc819311f6) (w 0x274c018816703d2 0x9c0168ae500fa 0xb61c58674804f 0x258c17083631555))))))) (q (q (q (q (q (q (w 0x1a2434986a507d6 0x208441f83130d32 0x13f440d86290d36 0x1a8454889430c6a) (w 0xc5428785fa8423 0x20bc1708811057e 0x1a9c352873903e6 0x17dc04386990d26)) (q (w 0x206c3208629102a 0x10c44a1863509fa 0xcb435080270422 0xb8418a85fa8717) (w 0xf2c1e281f3105e 0x1a841c586930d4a 0x13f440d8629010e 0x10c419689430c6a))) (q (q (w 0x148417780270422 0x49406a86848423 0x47c17886871792 0xe2e34c80271296) (w 0xafc18983eb0b8d 0x1a6c39c8821107e 0x17dc2ff838b1522 0x1a8434986a7102a)) (q (w 0x21c19686990d3a 0x148410884d7004e 0x87c09081c68423 0x23ec01c80c90486) (w 0x1c41be834b0066 0x1fba0e3c211004e 0x173c3128363145a 0xc540d981410ab6)))) (q (q (q (w 0x20bc23e82e10fea 0x29241d08a05156e 0xdcc2508131056e 0x5fc4ea8a0b0922) (w 0x5c401a82cd15f2 0x18a406482ef041e 0x13f432e86191036 0x48408d89430c6a)) (q (w 0x255443b82691872 0x14842a685c503da 0x1c401c81c7024e 0x5c6108800b004e) (w 0x5c215fc1b715f1 0x9a415f820f029a 0x48408d81ed10ee 0x5c61088027038e))) (q (q (w 0x98a107c32312a9 0x25410781c30376 0x46c0908bc302e2 0x84401380710072) (w 0x2f8c0f9882e82e3 0xd3c40a885d0916 0x8440e3812702e2 0x5c629182ef004e)) (q (w 0x2f4412182b515dd 0x2e7c5cc8329069e 0x274c0188ba303d2 0x1c40b881671606) (w 0xacc1eb41bb804e 0x6ec1bd8bd118aa 0x7a45cc800b0ff2 0x5c40b38b030a46))))) (q (q (q (q (w 0x90a0ddc02700e2 0x306c39c41c395de 0x70c0a987d50f5a 0x148401a82b9024e) (w 0x17dc0dd80c90072 0x59c5d18b9f102a 0x9e013807102e2 0x29b20b8cb6f0a99)) (q (w 0xa446a41bb8442 0x83e290822e838f 0x90a108c8db1365 0x8040f2420f841e) (w 0x21a2110c1670326 0x8be3ad859109ba 0x191215fc32f0939 0x211c41042cd8296))) (q (q (w 0x1072194c1f30647 0x19921b9c83f0a56 0x14b426f438b824e 0x10d426c865887af) (w 0x14e221ac81b0c0e 0x1ab436084d912de 0x14e40d584e2898b 0x12045a684c50e5a)) (q (w 0x1adc35686c10a5e 0x190431483fb0a1a 0xf5a0d5c81b0c96 0x18a432581ab079e) (w 0x1adc35686c11036 0x6ae35f83fb0a1a 0x206c314864b07ad 0x143435b86ad0d82)))) (q (q (q (w 0x1afc1e683cf098b 0x206c21a894689b3 0x143435f81ab09b2 0x111c1c8868c8357) (w 0x12e4396855b0c2a 0x1adc35686c10cb2 0x20ac297850d146a 0x139221acc470a1a)) (q (w 0x111e24082dd051a 0x2dbc44f8aeb0d61 0x47409386ab0cca 0xe8c342868d0886) (w 0x18a42558447098a 0x206c2a6864d0cb2 0x1b0451a86c7086a 0x143429886b70d5a))) (q (q (w 0x148c36243a38356 0x21dc29a86b31706 0x18a4093866503f6 0x1a140d583a31036) (w 0xe8e60684a48357 0x10d617b80d71791 0x28a2223c5ff07c1 0x2b7438a44818bbe)) (q (w 0x1e62262c133026e 0x182a26cc7bf0e36 0x137626d84dd16ae 0x1c3a26fc12516c9) (w 0x138e0cc83a31622 0x26da275c2b9126d 0x13e632e88190c3a 0x2ba2126c28d0499)))))) (q (q (q (q (q (w 0x7c426a45018506 0x2ed226ac6a70e7a 0x1f4c38e8127023a 0x153426a86a70e7a) (w 0xde01b808a89ab 0xf9a045c1210d4d 0x18c2281c631013e 0x14663da80db0176)) (q (w 0x258c3538275166d 0x14645b581410e7a 0x7cc3c7854d13f6 0x146638e873d0fa6) (w 0x20542ff80db0a05 0x13541e487c28a07 0x13543e188210a6b 0x1f0c2198b608b8f))) (q (q (w 0x177e40a885d09aa 0x17dc1ce83ef0a21 0x1f0c21b865b1016 0xb7c26a881510ba) (w 0x10dc189836b0546 0x18ec2f285ef0bbe 0x1f0c5b5854f000a 0xcb440a885d010e)) (q (w 0x1fa41be834b0572 0x27ec03280610a32 0x1c7426a854d0f1e 0x162e3873d0fa6) (w 0x1429a80bb0779 0xd2c15c88150bee 0x1628c87e906fa 0x13c40e685f30fc9)))) (q (q (q (w 0xf6c3f6810916e2 0x1cf41dc87b507de 0x197430e85f70abe 0xd2c15c834905e2) (w 0x21743e1843703da 0x1fa41be84d5102a 0x1629a80050a32 0x157c35389eb166d)) (q (w 0x1ed40028051102a 0x1b2c06a87b4800b 0x1a4084808b010f 0x20542af80050f4a) (w 0x1c740b840058e7a 0x1434087d30f1e 0x6fc2a440058e7a 0x22e2608b710af2))) (q (q (w 0xa8e2bc89e91275 0xfc41cec1150d95 0x1a9c26a87c30b22 0xf6e1a780050dda) (w 0x14376811b0d4d 0xf6e1ed87b48a23 0x1bb435382790739 0xb8c340439d800a)) (q (w 0xe74171c73d0a22 0x17c42bb81ac873b 0x14662018815128a 0x9a41ce88ff0fd9) (w 0x285229ac3e905c6 0x98c0bf81d50182 0x9a400286ed0d4e 0x1cf42a685a305c6))))) (q (q (q (q (w 0x25541f883be8af3 0x3bc07585eb0d96 0x13543e1857901a2 0x1ed41ed80050dda) (w 0x22921dfc8150bfe 0x1bb435383bf022a 0x10f2002c2e3000a 0x1f0c3d28bf5165a)) (q (w 0x178c28887b509aa 0x12171c73d102a 0x1cf4288868103e2 0x31e2002c7e505c6) (w 0x206c2c886290a6a 0x1415187e906ce 0xe743f685110d02 0x1cf426a87c307b6))) (q (q (w 0xb8e1e48602800b 0x20d21cec5230ead 0x3043534315862a 0x27dc4e4825c8183) (w 0x79c0f581ed005e 0x20642dd80d100a2 0x143c8881b0c62 0x8141a1425d8172)) (q (w 0x1a021a1c48502c6 0x1a9c179812100ae 0x13e417884b3103e 0x1f943e9871d0692) (w 0xd3c40c804300a2 0x1b2c4a4865505ba 0x15e31887b501aa 0x19c5a282f30e25)))) (q (q (q (w 0xfbc16e80570f4a 0x1c743da86551292 0x206c30387e50fa6 0x5fc31888190086) (w 0x30437680b904ba 0x2a6c142808680af 0x2ac31880570fda 0x1bb405c87910bd6)) (q (w 0x81c3f440578182 0x2b443d28bf512b6 0x181c0028591069e 0xaf419b40879036) (w 0x904440844906aa 0xf743d2854f0c26 0x36c1f6873f07d6 0x1e3c38e87b513a6))) (q (q (w 0x20542f187e50fa6 0x18c440c80870086 0x4c018802914ea 0x5fc05c800500ae) (w 0x15e06086ed04ba 0xbe01780291065 0x21e2f589f716a5 0x143c88057005e)) (q (w 0xbc3c8808680af 0x1e4432f4087800a 0x21da12ec5eb0156 0x1fb425684b503fa) (w 0x3542d286cb050a 0x205c08380670e7e 0x7243c7871d1032 0x20542af8269000a)))))))) (q (q (q (q (q (q (q (w 0x7f406086ec83fb 0x2e43d287b50426 0x9740bf80870fca 0x1e442f580ab1536) (w 0x12b4609891483fb 0x2a5c0f68b750fd2 0x9f43f68a3710ee 0x9a406a86cb050a)) (q (w 0x187440d864b000a 0x41c02887b50cba 0x157c06086ed1032 0x21c3f280b9102a) (w 0x2a6c12e819302fe 0x1f0c3c885eb0156 0x15e00281fd00ae 0x9a4130823f0ead))) (q (q (w 0x1453a81ed10ee 0x1bb405c863101a2 0x29ea02bc0570182 0xa440f3408788ea) (w 0x1bb40698273000a 0x3063b787ed0d96 0x304083c1ed0eb5 0x1bb4552876f0fda)) (q (w 0x1ed2060c76f0d96 0x13418041fd81ae 0x9441f281a70082 0x15d4432889301fa) (w 0x3f608387ec809b 0x79c0bf81fd12b1 0x9cc002807f01fa 0x3043f6876f0d96)))) (q (q (q (w 0x47c618868081fb 0x12b448a84030f86 0x47435341078fda 0x2fd42558b76834f) (w 0x100c2f8853d069e 0x41c3f481a70f86 0x1f9440d86290c96 0x41e3d287ed000a)) (q (w 0x1a9c08d8bf50be1 0x3020fec6cb0f86 0x30407e81fd034e 0x225c58e40c18fda) (w 0x268444184f081fb 0xe5c05d810c83fb 0x8fe45487de821b 0x1fb41e489490f69))) (q (q (w 0x1e940d98c3684bb 0x142c10b87b513b6 0x112c2a38243004e 0x1d5c291800302ce) (w 0x1c7407b827b034a 0x21dc13480050fa6 0x15c12e82450a62 0x18f45ed87de8523)) (q (w 0x5042ad85230b9e 0x1f4c3c7871d0eae 0xff413a865b1016 0x14c443b82910d96) (w 0x20fc18983e904ba 0x53c6104291899e 0x59c10782430296 0xa16ec0070192))))) (q (q (q (q (w 0x1a9c16e82f38a46 0x20fc1f482910eae 0xf2412e80050faa 0xae423b823e84bb) (w 0x1dc4ef834b02ae 0xd641b387a50d02 0x5ba11fc34f000a 0xae0f0802b0006)) (q (w 0xd2c0bf82bf0f49 0x1f7c234802b03ce 0x140ba8471073e 0x13c4255865d0c3a) (w 0x8fc3f484f308f6 0x133c1a7865b0c2e 0xae41978b688057 0x1f7a148c2f1069e))) (q (q (w 0xa4423482bf873a 0xac0f2817f093a 0x12ac32e861d000a 0x11ec5b887e509e2) (w 0x185c11f87e909e6 0x7b4267834f0cb6 0x1bc5fa402b84ba 0x11843ab8003004e)) (q (w 0x55c31581e9057e 0x8fc3f48b710056 0xd3c32d8617000a 0xae12e81ed099e) (w 0x1403782f30ead 0x173c1e6883e847f 0xd941b081411696 0x5a4001429183ee)))) (q (q (q (w 0x7a43ab816982ce 0x1a0400281ed047e 0x97401587ed0522 0x1c743c787d3099e) (w 0x7a4239834a8057 0x3f607e8b70847f 0x27b211fc23f09e5 0x5ac581425d8596)) (q (w 0x30426f875a857f 0x80404381e48183 0x26544c44087832a 0x1dba165c7ed0a7a) (w 0x143f684e30182 0xe7446e802b0f86 0xd2c1fa40c18fd2 0xbac0ee82e70d2a))) (q (q (w 0xabc5b888e510a6 0xbae46e84c11232 0xde42768bd31231 0xac3e1837905d6) (w 0xe743ea8791000a 0x1f5449286a68603 0xcbe01587c30f22 0x2f4451b88b51149)) (q (w 0xb9c52d8205132a 0x102c2a084131116 0x1334197844110da 0x206c2dd83010996) (w 0x1e443ea837905d6 0x1401587c3073a 0x128455443018eae 0x1a0403b8a8903ce)))))) (q (q (q (q (q (w 0x103c04781ed03f6 0x18a4002802b0f86 0x1f7c18087e91036 0x23a0f3c4ab073a) (w 0xc84544868103f6 0x12ac0f38441065e 0x18a4002802b0f86 0x1f7c18087e91036)) (q (w 0xacc11b81e7873a 0xac3e18441065e 0xc5c04c824e846f 0x1f4c3b788a501ae) (w 0x266365854d0ac2 0x14403f89eb0dd9 0x9c61342b3800a 0x1ed404c82b315d6))) (q (q (w 0x8dc1f484130d96 0xac3e188dd03ce 0xe742a68585000a 0x7ec42841e78eae) (w 0x79c1a7837b0d02 0xc043f4881b0c52 0x79e1ce802b0f86 0x289c02e81a70dd9)) (q (w 0x79c3d288150bc6 0x1a041a7839d0fbe 0x69e01587c3070e 0x185c42889f9144d) (w 0x205432d86290bc6 0xb040d387e91036 0x1f7c0f387a5069e 0x29cc63741a7873a)))) (q (q (q (w 0x1f7c01587c308fa 0x135c0f387a5073a 0xace40d8629046f 0xc0615684cb1231) (w 0xcf40688a150dd9 0xbdc53189290582 0x1e9446e860d0fca 0x178c1ce87df03ce)) (q (w 0x104c36583e90bfe 0x15c01587c30f6a 0x15c11b87e880af 0xfa420987b50132) (w 0x69c01587c30882 0x15e40d8629102a 0xe740d38301065d 0x15e15987e900ae))) (q (q (w 0x12240fd8a730d01 0x18a402b802b0f86 0x3041ce87e91036 0x9e4534409980ae) (w 0x246409184ab0d96 0x192c19782ad0d4e 0x26402b87ed073a 0x10fc40d802b0f86)) (q (w 0x1a9a060c02b0f86 0xac3e181a78246 0x23a408386ec83cf 0x2654513805100ba) (w 0x1f7c0f386cb04f2 0x1402b87ed073a 0x20542f1881b0b76 0x1a041bc87a5069e))))) (q (q (q (q (w 0x1601587c3070e 0x9340bf8b09144d 0x9bc3ad899503ee 0x1e9434080050ede) (w 0x1f4c1a78379070e 0xe743ef802b0f86 0x206c2dd80570fda 0x20542f1854d0ac2)) (q (w 0x16ec02b82ca800b 0x11041f4881b0c96 0xac3e180c1000a 0x9e40d386ca800b) (w 0x1f0c02b87ed000a 0x2b3a002c0990056 0x136c4cd402b8902 0x18645568a0b035e))) (q (q (w 0x111412083110cba 0x1a14092866280af 0x306139864c8133 0xc72083c50d1865) (w 0xf7419c41a786f2 0x8de28f800483cf 0x9361f583ed1101 0x9ce336805d0e8d)) (q (w 0x27ba159c8210dc1 0x2f12057c0af0a0e 0xae41a342cb88be 0xcde1bc8348865f) (w 0xa6c14e891b0ee5 0xabc1738210868f 0x13dc5244211891a 0xe1e282854286cb)))) (q (q (q (w 0x246a1cbc05d17fd 0x14cc346439d8642 0x197430e84990e26 0x26ec002439f85ee) (w 0xf6e2078a1a877f 0xfd63b6883b10ed 0x1bac3f1823b0fd5 0xff60d784ba8477)) (q (w 0x103e1ca850d0d19 0x1da2086c0db0219 0x2b8a21fc76d12c2 0x215438144498402) (w 0x1b6c034877288d3 0x11ce290800488e3 0x12112c2250009 0x212c00244778a2a))) (q (q (w 0x113627b844c8903 0x8b2242c5090009 0x8a4002422d89ee 0x122627b88dc8453) (w 0x12246c4f71099 0x13dc48e449d8a26 0x135627b866a899b 0x1226fc4f70a35)) (q (w 0x13dc49d422b8456 0x141627b87d889f3 0x12283c4f70e4d 0x13dc32145099676) (w 0x144e27b8a388a23 0x1228ac4f70f25 0x13dc5fc451b911e 0x148646080048a3f))))))) (q (q (q (q (q (q (w 0x313a29ac4f713dd 0x13dc1d8454189ee 0x150e27b89568763 0x16ba2bac4f7135d) (w 0x13dc523457989ee 0x16be40980048b4b 0x122e3c9cf0009 0x13dc1514325864a)) (q (w 0x5ee27b817a8547 0x8ca27ec4f709f9 0xdbc002423389ee 0x43e27b810e86df) (w 0x12175c4f705d5 0x20ec3b64005870e 0x13de400862c870f 0x98a213c421084d))) (q (q (w 0x1c6a115c22b0276 0x208c30845df87f2 0x17962e1843703da 0x15242a384cb1541) (w 0x84c3a345eb82a6 0x19742228b548bdf 0x17ce3cf87a10be3 0x18741098b290935)) (q (w 0xf243d445fb8cba 0x1d7c10987608c17 0x17be2f787528c27 0x2ab230ac5230e91) (w 0x168432e462588fa 0x18ee1b18b068c57 0x18f63b18a5d107d 0x20542ff885d084d)))) (q (q (q (w 0x1acc4a28758884f 0x180c3aa46438782 0x1acc1f887488c8b 0xd143a3465594fa) (w 0x12ac19383211862 0x19b428f84cd0eaa 0xf4c492812710da 0x206c31487450e9e)) (q (w 0x20542fb87390572 0x19543a587490782 0xdfc27a43278d1e 0x7b426d84ab0eaa) (w 0x11ec13c88a10a72 0xc9c321437f924a 0x1d2c1bf868e87a7 0x192c286852f07a6))) (q (q (w 0xc9c3ac881b0c82 0xf043a2874f0d66 0xdfe3478123064f 0x196a1e9c1230d1d) (w 0x2f22266c7330bea 0x37c0848643808e 0x20fc16c824d0a9e 0x133405d80bd1042)) (q (w 0x195640a85ff0abe 0x2d442e9465f871a 0x1b52335c3630c76 0x1642340c72502c2) (w 0x14cc2c8469387de 0x5240c9816e8a67 0x1d2416786d48293 0x49c336416f8e82))))) (q (q (q (q (w 0xe441d5868c8d4f 0xb7e16f8c288723 0x1232164c3950591 0x16f4442854711e2) (w 0xfa41bf874b064e 0x8640718252864f 0x15bc0a080bf030a 0xb643a9824d0b9e)) (q (w 0x133439c83af003e 0x1bcc3a6866b0eaa 0x20843a787450e86 0x196c2fa83ed07d6) (w 0x206c2dd894310ca 0x1d6419387410206 0xdfc3a5883f1292 0x1b5205fc7490782))) (q (q (w 0x196c2fa80bf0cbe 0x1bcc3a683c10e92 0x2fe1bf874b0e86 0x2fe05f837f07a9) (w 0x38e3a386450e95 0x1c0a193c52302c1 0xeae5e4862705ee 0x2052193c32705dd)) (q (w 0x19843e643d58b3a 0xad422c879d154e 0x1d3a1f6c7ad08ba 0xf2c1eb456f88e6) (w 0x20ac43d855d078a 0x14143e489430cba 0x113c3a784730a46 0x534391877d0e1a)))) (q (q (q (w 0x1f22227c15302a2 0x5340a9852307da 0x116c276834f02a2 0x113c3e88b1508ba) (w 0xe5438943ed8e9e 0xfb43d6887107d2 0x7ec147444f8f9a 0x354372811f0cf2)) (q (w 0x1f442a685c50afa 0x1b0c227879d162a 0x117c2a282690562 0x1eb443883e908ba) (w 0x2bac1db444f87da 0x2c542d987d10ece 0x129455382f102fe 0x11640a9844f0946))) (q (q (w 0xac436182b5029a 0x117422f854504d2 0xfb43d6887107d2 0x306c41f42b58ade) (w 0xad43dd887107d2 0xede0a88153029a 0x1eb21f6c4ad0be1 0x116425182f11202)) (q (w 0xedc39182b50f76 0x113e0a8814d02a6 0xbc41ac82d50f39 0x113c3e684450bf2) (w 0xad43dd82b10fa2 0x250c30d87c90e46 0x5440a68153076e 0x133c3dd42b1869e)))))) (q (q (q (q (q (w 0x148c4a742b5856a 0x54c1a784190562 0xad42b7814d02a2 0x5461e0852e829b) (w 0x26a20a9c2fd0005 0x2db408842b1842e 0x1aaa088c0510172 0x3841d642b58246)) (q (w 0xc241a643ad900e 0x2a1c51a86ee876f 0x1fac5fb87fc8833 0x116644f8876889f) (w 0xada22dcb8b0e95 0x53443642b7829a 0xdd60a6837488bb 0x3222fc14d1249))) (q (q (w 0x534004400d829a 0xebe0a683ae8013 0x1bf220bc14d082d 0x53434a44a3829a) (w 0x15760a688da8a0b 0x28ea2b7c14d149d 0x534577459d829a 0x17e60a68afe8b67)) (q (w 0xe12322c14d1575 0x5345db4385829a 0x19ae0a68ba68cbf 0x1bc233cc14d1645) (w 0x5340724695829a 0x146e0a6851a81cb 0x2c720aac14d02a9 0x53462546b1829a)))) (q (q (q (w 0x1b0e0a68b588d6f 0x2bc2365c14d15a5 0x53446646e5829a 0x1bc60a689648ddb) (w 0x232a37ec14d18c5 0x534261470d829a 0x1c3e0a689928987 0x70a1b7c14d06dd)) (q (w 0x53417541c3829a 0x1c6e0a688b685d7 0x84216ec14d05b9 0x53407e4211829a) (w 0x5360a683da81fb 0x24621edcc2b051d 0x11cc3a1471d933e 0x1c960a684408e47))) (q (q (w 0x305a393c5230e85 0x149c3fa472d84da 0x196c2fb86170772 0x1c9c3c188150d1a) (w 0x1c8c14b82990526 0xa5e29f84408527 0x37e03180df0211 0x44a14cc0b10ed9)) (q (w 0x229c0aa43b980da 0x1c8e0cc87ff14aa 0x1faa393c9dd0775 0x21d44a4883f175e) (w 0xfca399c81b0c0e 0x266a39ec3ef129a 0x215a39fc1af03e6 0x1d0e41f882107e2))))) (q (q (q (q (w 0x1d3e40d85bb18e9 0x10c06d801b0bad 0x206431883d5078e 0x175e1498395099a) (w 0x264216dc47f05b5 0x45420f460d8c1a 0x10c3f985c88eaf 0xa5451583e107ce)) (q (w 0xa4c1ca83cb078a 0xf9e30684c287c3 0x2600485b314e1 0x65e14081970a21) (w 0x2d9a261c1cd16cd 0xfd42af81a3020a 0x1c6440a863112b2 0x1b243b686eb0f9e))) (q (q (w 0x2082082c293070e 0x412199c5730666 0x18ac42141059462 0x172622287e287eb) (w 0x25c35281230209 0x1f0429180b28c57 0x1c3aa811d0ecf 0x3b42cf476f8d4a)) (q (w 0xbba2cfc00f000e 0x18aa3bac29302e2 0x2c43ba462b8ede 0x1a94093867f0c56) (w 0x1d5437587cf0e32 0x265c56e462b8ede 0xa4c0c1467f85ee 0x6d614981b48307)))) (q (q (q (w 0x154a323c2930c8d 0xa4c2ab45538526 0x156614985588aaf 0x102225ec2930979) (w 0xa4c15244098526 0x173e14985ce854b 0x174a3bac2931101 0xa4c2c645d38526)) (q (w 0x153e149854e8b1b 0x280a0c6c2930319 0xa4c58c47798526 0x1e0e1498b4a8efb) (w 0x2d723c3c29316d5 0xa4c200478b8526 0x14de14985368803 0x1623c7c2931381))) (q (q (w 0xa4c4fd40598526 0x1e4e1498abe8f23 0x2cf23cec2931185 0xa4c1c047a58526) (w 0x18ee149863a8703 0x2bd20d6c2930359 0xa4c0b847ad8526 0xf5e14983d682e3)) (q (w 0x13723dac29316dd 0xa4c4de44dd8526 0x146614985188f77 0x932148c2930521) (w 0xa4c32a424d8526 0x19560818b248527 0x7520cbc14f032d 0x424124c28f0492))))))))) (q (q (q (q (q (q (q (q (w 0x15342af85c50b46 0x34c4ac47c3902a 0x21dc0fd866c8f93 0x1f5c3ce87e68f9b) (w 0x180c3f547d18e42 0x1f562a787748fa7 0x2b7424c81a90319 0x7c45c3418d85ee)) (q (w 0x1f663c8854c8353 0x27723efc35b099d 0x15523f2c2d90626 0x219a3f4c87704ee) (w 0x1f45d247ed80de 0x1b5c49e86de8fdf 0x85c10484131386 0x90c2a685610b0a))) (q (q (w 0x1da41cb82988feb 0x2f9c4d48a130ebe 0x20542f1854d0b0a 0x85c32d863702f2) (w 0x1bc02887f50486 0x15bc0ca817f00f2 0xa40b3807d0a46 0x52c10741958fde)) (q (w 0xa40b381950533 0x90a0cac7ef000e 0x14e2158c6910562 0x48c44f89c315ee) (w 0x206c3258be70562 0x22cc255854d0b0a 0x7740ca83e70532 0x1c244856f02fe)))) (q (q (q (w 0x1f403c805102ce 0x11cc01487ef0a46 0x656469824e8053 0xb340f6812508b1) (w 0x20cc0f48007041e 0x1a1a127c1670052 0x2a0c1ca86910da6 0x206c40a86290bfe)) (q (w 0x8242a283e90956 0x8cc118824f024e 0x52c0f6824308e6 0x294410782cd023e) (w 0x20cc29181e9000e 0xc72118c1670052 0x1aa2127c37909d2 0x20cc0f5817f0562))) (q (q (w 0x246214cc1670052 0xac619b88fb0942 0xa6418ec12308b1 0x59c41981e903da) (w 0x93c158860d0052 0x122410781e903d6 0x1c11884730a46 0x7ae0b380291066)) (q (w 0x1a44343893f0d31 0x7ac05c80cd0192 0xa60b380291066 0xe0a0f5c2fb138d) (w 0x153c2aa4231808a 0xa662918744849f 0x1bd2158c3470f19 0x15c2f843478a46))))) (q (q (q (q (w 0x19c41be8ab280af 0x7540f981f10f1a 0x19742d08af300a2 0xdb21c1c2ef065a) (w 0xc340f9858d0bce 0x28ac19d81a903aa 0x178c2d083c50796 0x205432e82c112a2)) (q (w 0xcee2dc84310e0e 0xcec1b6c0030e15 0xbbc37a83830e06 0x5fc09d83470bb6) (w 0xe5e598857c8677 0x44c08b80d1023e 0xb041ca83d50172 0x14423884690e0e))) (q (q (w 0x5fc1c187030676 0xd1c2ed82ef0276 0xe0e08f84688677 0xcec1e2c4730de9) (w 0xf2e23987448677 0x25b429943d58276 0xf7448d84930e16 0xfb4120878d07be)) (q (w 0x22f408484450be2 0x1d7410e81930c4e 0x250c2af8707059e 0xa6c0bf886b102a) (w 0x21bc2ea82a9053a 0x7741a385db07aa 0xaa619d813b0ee6 0x90413083df137d)))) (q (q (q (w 0x183c22280d1050a 0x8744f586270212 0x196c3ae855f0c6e 0x5fc38382cf102a) (w 0x176c1ea886f0baa 0x4ec19d8773068e 0xa7414d834d0552 0x1dcc1e8813b0ee6)) (q (w 0xaa609d829d0536 0x193c1e383c30529 0xb044a88395021a 0x20542ff85f70abe) (w 0x1dec092860e852b 0x3844ac829504da 0x2243c481990df2 0x4bc0bf865d0c3a))) (q (q (w 0xaa419d813b0b72 0xf5438383470bb6 0x19c09d805d0ce2 0xc3a2412f8552) (w 0x1c2a14ac13b068e 0x254430781190792 0x1e240cc86f9062e 0xf1432e861d0112)) (q (w 0xaa40bf812f0db6 0xcec38383470bb6 0x146443b412f8276 0x147440a43c384f2) (w 0x11141e543c58582 0x176c17b817f0482 0x87431382a9068e 0xcee383833b0276)))))) (q (q (q (q (q (w 0x20542af88410ba9 0xc5c30781190df2 0xa543bd833b0df2 0x5fc09d812f0e0e) (w 0xa5613489f4825f 0x11c1c983cf0fa9 0x2c2c21b8439061a 0x17fc42e810912ce)) (q (w 0x1dc2023c3f10abe 0xc5e1f483ef1322 0x164443b85770359 0xcee06a8423107e) (w 0xd1e14384170bd5 0xd4419c830f0b21 0x16421e5c8150bc6 0x153c12641e783ce))) (q (q (w 0x19341fc81aa87ab 0x1b340d586c887bf 0x105e23d89d88357 0xfd63df83f50ec5) (w 0x244a22cc8d905dd 0xbba234c1ed09e2 0x78c1774493968e 0x30e06182ee8943)) (q (w 0x174a274c07705dd 0x81c17745198ab6 0x14ce0f987d88a3b 0x154e2a985d90605) (w 0x1636024804b0481 0xbba0c9c19305dd 0x295417742218442 0x17563ff82ee8b73)))) (q (q (q (w 0x20fa199c3331031 0x1c8c17745d987e2 0x108c1498bc08bcf 0x10c18987268527) (w 0x20fc2fb82d90036 0x20542b986311032 0x1c143d5810f0f52 0x1c043f2410f899a)) (q (w 0xccc41f88210f36 0x18c440c80430036 0xef440a85f70776 0x20542e885f70f32) (w 0x1e7c19987bc8037 0x163c126401b8036 0x17dc39c82d90592 0x10e40a883f1042))) (q (q (w 0x1b9c36e89510dbd 0x6c58b85728593 0xcce4c282ee8037 0xeee12684290a9d) (w 0x18c084804b0789 0x1fcc1aa8c530302 0x2f42c285f50bc2 0x196c32e883f1042)) (q (w 0x60616085d10a9a 0x1ea21dec1210d65 0x27140844423901e 0x17fc2af89691792) (w 0x9ac4464573902a 0x163e2ab854f0282 0x1d8460889490ee1 0xfcc39082928c1b))))) (q (q (q (q (w 0x4bc254460f8792 0x1bba327c00f053a 0x1562369ca21045e 0x25a43d280bb017a) (w 0x10a22ebc0430bae 0x38440a85d70bfe 0x1ebc42f87db0ed2 0x25445d044298e22)) (q (w 0x52610081488e47 0x8063cf86030fb9 0xa4a214c4290dcd 0x1eca393c7b10e2a) (w 0x18923c6c7190526 0x173c3c6882b0656 0x1c9c222839105be 0x2084189865b0c2e))) (q (q (w 0x10c3d747d5907e 0x1fbe39b87e88fcb 0x153417789130f21 0x1ba41ca839e8fe7) (w 0xe7e45586df0dde 0x1fd63a982bb0e91 0xf4c3a4898f0d65 0x4cc09881d88ff7)) (q (w 0x1ffe1e986b28ffb 0x2f1c2eb8643059d 0x20542ff874b0e82 0xe544a186350ace) (w 0x175e4a1863509fa 0x158a071c87901c5 0xe043594563872a 0x1d34379874b0e82)))) (q (q (q (w 0xf243c743818e92 0x1d443a6878e8c6b 0x11dc1438a7e8c87 0x1e3e1378c6a88ef) (w 0xcc62c8833107c9 0x8321f2c5230701 0x29fc1c284df0296 0x83626084f901fa)) (q (w 0xe1614488f315d9 0xe1426fc3e90af9 0x314426083e714be 0x250c449832d178e) (w 0x1d621c2c3e50a46 0x157c084833107de 0xe145e3874b102a 0x1d2429189431126))) (q (q (w 0x7c51543858a46 0x1dac30982f70306 0xcb42788b710956 0xf342e943e58eca) (w 0x25241b9896f0c27 0xd3c1f28be707de 0x10843c881e703da 0x108c06d8765168a)) (q (w 0x40c61a8a651082 0x21742f1855f065a 0xbbc03487fd102a 0x36e2a685a3070a) (w 0x79e00e854f0e6d 0x155c181801f118d 0x79c46481410b9a 0x92406e80d903de))))))) (q (q (q (q (q (q (w 0x1d841e58c3514ca 0x1ff406d87ab0f52 0x168c1c282ef00d2 0x15342af85e30b8a) (w 0x153a06dc32d102a 0x1d4c3ba82f70a06 0x20542af80df0e9a 0xcc41f5842103cf)) (q (w 0x19c262885d168a 0x92640a855f0212 0x19ba06dc0db046d 0x148c3a04303824e) (w 0x9cc10385888663 0x3841968c510982 0x30d444982ef0a46 0x38406d82cf1286))) (q (q (w 0x1d345f642078662 0xdce44f88771846 0xdcc24887f50eb1 0x18c0708c3507a6) (w 0x81c2918103059e 0x36e11b80db0662 0x1852103cc3f04e5 0x117422040db81b6)) (q (w 0x147c1bc83af120a 0xdce608829284e7 0x200c3a382730bad 0x148c06d84610982) (w 0xe1623085d684e7 0xde41bfc37f0e49 0x148c1398747070a 0x1fec3ac427381b6)))) (q (q (q (w 0x148c4a188930bae 0x36e06d846104e6 0xd3c2fa8bab0689 0x301c2bd857f05e2) (w 0x9ce1ca80e11082 0x163a1d7cac10695 0x19b430880530b8a 0xebc1a7837d16f6)) (q (w 0x2ec05e827300a2 0x21cc3a5874d0de6 0x9ce1ca80e110f2 0x30621f2cc571115) (w 0x2efa2bdc2ff06fa 0x36c11b4205840a 0x1d8c60883f281b7 0x1664406852e8aff))) (q (q (w 0x13c427681ed08f6 0x249c29745898a1a 0x19442e2880b0b32 0x162425585390ca6) (w 0x18522c4c50d04de 0xb8c3aa80db81b6 0x148c3a585230e8e 0x36e06d8bfa8b9b)) (q (w 0x148c3a08207059d 0x21222e6c6150b9a 0xe122ebc1fb06ce 0x1d2429185cd065a) (w 0x9b43ff43858a46 0x2f941a445f58f9a 0x205416785ff00a2 0xcc42fa837b01c2))))) (q (q (q (q (w 0xe1429185cd01b6 0x36e11b85230e92 0xcc6229845509c1 0x2ec2e98b4f0f39) (w 0x24fc4b483eb06c6 0x1bcc3a984c7099e 0xdee070874b0e9a 0xe161a883ff0871)) (q (w 0x166a1f5c75b0eb1 0x7620c7c18f0aae 0x14ca263c15d0092 0x30fc3e6459b80d2) (w 0x1acc3aa826d0b9b 0x1d8a2fac74107a6 0x1e943d6465196c2 0x1c965a185328ca7))) (q (q (w 0x1e9622984551271 0x1c921c2c3850ca5 0x194e3dc87090206 0x4c609881d30e31) (w 0x2a54392c70f05dd 0x41c3ac47ab80a2 0x1bcc04e879c8f5b 0x34c396892f0e9a)) (q (w 0x20542af889f0d66 0x1d8a3fdc54d0ac2 0x20063b0875f17ba 0x31aa26cc4d90f51) (w 0x1b1a406cc3518ce 0x1ec43df8715008e 0x1ea45958bc8808f 0x203c4fe8002901f)))) (q (q (q (w 0x2ec023880d05de 0x195432d863709fa 0x270c51e801700a2 0x20542ff88010abe) (w 0x187a023c38101b6 0x19fc28180130a9e 0x2d1417b80df0006 0x1d8c3b58741082a)) (q (w 0x181c3b086f70ebe 0xe0640a855f1036 0x182a2fdc5fb0be5 0x157c081801b100e) (w 0x159c1ea401b902a 0x1ce41ca806105b2 0x18dc40a85f7059e 0xf56410883f0cb6))) (q (q (w 0x1c143d781810f2d 0x90a0c0c2ef07aa 0x6040b388e10412 0xfa41448003033e) (w 0x18dc27e83c9107e 0x2ec05e80b90cb6 0x36c24483e70036 0x60640787be8037)) (q (w 0x20542ff801b0846 0x6e06d848907ce 0x1d2c3a38bc70491 0x11c1c0801b0e92) (w 0x20544a185ff0c36 0x14c406d848907ce 0x9b43e4401b89ae 0xe5418b8398808f)))))) (q (q (q (q (q (w 0x1f44b98c1102aa 0xbc428a8a7b0006 0x1d8c24488590ec2 0x6c06d87410413) (w 0x1c3c10b80f28493 0x158402880b904a6 0xe543008c07075a 0x3860bf80e11486)) (q (w 0x9a41f486550bc9 0x5544d18991068e 0xc03e897311f6 0x239407087a90c16) (w 0x1304401851514f6 0x386244885905e2 0x92407082730e91 0x2462070c01b01b6))) (q (q (w 0xdf45c782d50c42 0xbf417781710cde 0x1dac37b87650006 0x10544a1861b0e82) (w 0x38400d80db0ec6 0x1264281879281e7 0x24fc16780170482 0xc2460e83488493)) (q (w 0x1f0a129c8fb01ca 0x144038884118ba 0xbbc40a855f04a6 0x6c06d800305fa) (w 0x922139c0f301c2 0xa2624c89670632 0x11fc0ad85930ee9 0xe8441484651072)))) (q (q (q (w 0xdf42ae82b90cee 0xbc417a8349069a 0x5c30b861b0512 0x196c4a185ff00a2) (w 0x1ef440a82cf127e 0x1ea43df877b0f72 0x23b2144c4d7115e 0x1644410846507b2)) (q (w 0xd241a6834f0572 0x18dc30d824905e2 0x196c4a189690c2e 0x1d4c264816f00a2) (w 0x9cc3a88749178e 0x14c406d81030512 0x3cc070801b09ae 0x1bdc3b283728037))) (q (q (w 0xa4a070c7610ec6 0x215c3c686030e02 0x18dc27e84cf0792 0xf82079c01b0cb6) (w 0x2ec1ca8c530582 0x1e64167893f00ce 0x1ea438487b90f7a 0x17fc2fb85e301e6)) (q (w 0x15ca0b7c0db102a 0xea420442498176 0xbc43fb863b1486 0x25541b1847d0a1e) (w 0xc4c3c687e51022 0x133c1e48b61069e 0x1904303800309fa 0x185c40a85ff1036))))) (q (q (q (q (w 0x9ce196865b0c6e 0xb3c49f80170491 0x9cc3798749178e 0x2712124c32d01b6) (w 0x15f452180bb061e 0x1c24167893f002e 0xcb412487a90846 0x14c440a85ff02de)) (q (w 0x5be07084910036 0x256c21083cd0979 0x9263d283590c06 0x2a143d984b10fa9) (w 0x2ec22280e107aa 0x10a41e4810f0e4e 0x4c17e82ef09fa 0x186c32d86370166))) (q (q (w 0x6c0b781031286 0x386079832d01b6 0x1d22079c05113a5 0x3843a0875506f6) (w 0x1dd2070c01b02de 0x269c281854f0726 0x2cac0f58be1057a 0x20542ff879909b2)) (q (w 0x1ee438487bf0f52 0x7ae10c8778821f 0x8402889d3021d 0x258416786250572) (w 0x1efc3b187bd0f82 0x38445787a90846 0x250c30d865b0c2e 0x6e06d801b02de)))) (q (q (q (w 0x5a43f687df0d05 0xffc1fe40e18006 0x119c29c410f8a72 0x1434137875b0a76) (w 0x5be3b187090f8a 0x25241e683cf0a6d 0x206c32583ef0d26 0x1dc4286876104e7)) (q (w 0x183a144c4910eca 0x206c30387b70fae 0x6bc38284ba857b 0x207429c841d07fe) (w 0xaf4286826f0eb6 0x1244144881b0c96 0x6c40d864b02de 0x2fb20b7c4d70922))) (q (q (w 0xf3c1eb4289808a 0x20ac314864b079a 0x1dc43b4850d1036 0xb3e3b286f70eda) (w 0x25043d7882b0f65 0x36c286826f0792 0x5bc06d82cf057a 0xe9c3be42bd8036)) (q (w 0x206c326864105ab 0x20ac23e826f0da2 0x1ef43e087c50a1a 0x5bc15e87630e12) (w 0xdaa0b7c01b01b6 0x19642c884b30522 0x172c3c183850fd2 0x16a42d585ad0b4e)))))))) (q (q (q (q (q (q (w 0xb6c27f80a50436 0x217432086170c6e 0x1a3440d865b09ae 0x1054167850d102a) (w 0x1bdc3b587710ed2 0x3843d342918eca 0x7bc25f40e182a6 0x1a43c587c30c3e)) (q (w 0xdf44aa42bd986a 0xc4417882bd0f4e 0x5c454282410d06 0x4c07082ef17ee) (w 0x1c843eb84d70006 0x186c3f087e7088a 0x5bc14887591286 0x43a070c0db0036))) (q (q (w 0x206c3ad881d0c96 0x54c177410f84de 0x43e38a810e82a7 0xaf60b489f11399) (w 0x37406c8135049d 0xaf41778c6b1206 0x12ac22a81af021e 0x1d6c32581ed0a72)) (q (w 0x135c00180131036 0xb6c28c40d984de 0x13243a8874d0de6 0x185c1ff83fb04e2) (w 0x207408786410c96 0x1434137881b0cb6 0x135c070850d01b2 0x36c00d816f0522)))) (q (q (q (w 0xe4064803481b3 0x180c3d386a900e2 0xae43ac8003170a 0x18944b0868302ae) (w 0x1f9c3f584450bae 0x196c30b881b0fc2 0x1f8c38a84dc806b 0x38622282da81bb)) (q (w 0x37408387dd104e 0x14e41ff83fb035e 0x9bc3ad850d103a 0x19043258617006a) (w 0xa4406c881b0cb6 0xd60b7801b01b6 0x9c44d383a50a31 0x185c30d864d05b6))) (q (q (w 0x9bc34686410c96 0x143440d865b1286 0x1c243dc87bd0f8a 0xd445787bf0ec6) (w 0x6e06d801b02de 0xd60c281af0935 0x130440181a705d5 0x69c5b840d98912)) (q (w 0x376260887703da 0x36c24480d90a29 0x48c35440d98036 0x7341444107913e) (w 0x48c3668a3f008e 0x157c08388770d52 0x1f5c3b88103102a 0x5be22f80ce821f))))) (q (q (q (q (w 0x6c24880d9021d 0x48c02e89c281b3 0x1d8432a83e2821f 0xc0422f890d07d2) (w 0x19bc087875f06f2 0x17fc2af8123024e 0x6c348875d102a 0x742e8418581b6)) (q (w 0x20a4232815b0a5a 0x26ca0d3c4450582 0xde417e890d143e 0x104c2ca81a70d2e) (w 0x1a24342868f0b0e 0x196c30b86a30d3a 0x15f2138c1c90e2e 0x24341f486bd0caa))) (q (q (w 0x1aec1bc830108be 0x1ae40938665021e 0x157c1388123021f 0xe2a138c0db102a) (w 0x1f0c02d80990246 0x6c146827105de 0x17aa02dc26b04da 0x132c209871b055e)) (q (w 0x11140c38b7c8133 0x1b1c36286ad0d82 0x61406c805a8513 0x1cb410c879c80b7) (w 0x1a8c34e868901a6 0xa462a685610d0a 0x43e40a855f021d 0x43c023872b16cd)))) (q (q (q (w 0x43e0f688150abe 0x7bc14484c3008d 0x135c148810f05de 0x43e43b88150abe) (w 0x9c404c81f70ce1 0x1b2c4e682870c8a 0x3dc0f680db14a6 0x26600d812507a6)) (q (w 0x26417781f112f9 0x16c43b810f024a 0x36c4a1861b030a 0x1f4202dc0d90036) (w 0x1b34069872d0432 0x158408386a90246 0x36402d87710a9a 0x6cc18a405b8036))) (q (q (w 0x11f4146808f09ca 0x36640d86290133 0x16c3b686f70eca 0x41e24880db0ed2) (w 0x21dc34881fb0605 0x12c40b88b12821f 0xa34093808f0cde 0x1d9440d86290d22)) (q (w 0x10fc010810f0dee 0x41c3b584150c4a 0x6c3b4876d021e 0x36c32d861700b6) (w 0x1a2404c86a0820f 0x262087c6a50d3a 0x48c1c386ad0d82 0x616248810f0db2)))))) (q (q (q (q (w 0x6ce40d862904da 0x157c023823116cd 0x4943424231902a 0x7cc0fc86630462) (w 0x9c6352869d03f6 0xa1e36481fb0715 0x11400b8219031d 0x1cb409981cd0346)) (q (w 0x157c023892f16ce 0x1162a68561102a 0x9c40228123050d 0x16c24881b310ee) (w 0x63e083801b01b6 0x152c323850b1055 0x50420984ab095e 0x1a243508685011e))) (q (q (w 0x6ce35186a50d3a 0x19942ca817102b5 0x49c2c389610042 0x1ab436084450c4a) (w 0x185c1c388a30d8e 0x9a414681b30cb6 0x6cc091881b0c52 0x9a440d8629051a)) (q (w 0x2b220d9c26b04da 0x7cc2c389610042 0x1a842228625006a 0x1a8c352869d0d12) (w 0x55c31287c6806b 0xbbc0f181050f3a 0x4cc0bf80510432 0x2d9c396804518d6)))) (q (q (w 0x40c14380d3008e 0x196c30b88150abe 0x21dc0f6854d0ac2 0x6cc43b80350246) (w 0x16c00d8107031e 0x250c30d865b0c2e 0x113c1b4403581b6 0x12bc16c815b186a)) (q (w 0x13942f685950f16 0x156c2c38555011e 0x168c40d8629051a 0x1fac39087d70a9a) (w 0x1dc413580210fce 0x1f9c22289610c4a 0x1fac32d86170fc2 0x11f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,126456119214177),(2,9335115480016474161266),(4,76471457997162163891142791),(6,98967590600851),(8,80274013601808),(10,5517063027102662613042349071278094),(12,128657894252640),(13,123157785501727),(19,113812004331655),(20,1058469619772547207),(21,34155991682703462462791694),(22,111834272426486781580820496),(23,1058448728514551943),(26,1139512968628559903),(27,673519173131888763813731860486),(33,34760380900124920679956558),(34,4243228550952579751965),(35,32438411845661),(38,567608602161276519391595796364699631829009),(43,307043890308155357140560953378),(44,2170458015767001613509831155744785),(45,1085469773100113951),(53,14027415695),(67,1085496718316134573),(68,109412029908202684592807978),(69,76473450479735695975235728),(71,343044507442832874539456795214815953395743),(72,1085497266461548689),(76,911161349783889534680591474722),(87,134702389682331),(88,1080966727188471920),(89,1080990366688133217),(90,76473450479738993235148974),(91,7969952806079227412616),(95,14564114547),(96,563013181514407965),(97,1085481321059459118),(108,37480869849652354836045858),(109,15503671327),(110,9335137998015014117436),(111,1288079526508879883),(112,113652235435012704336404553),(113,131956429406390),(114,9335137995264959815880),(115,270241818246070289),(121,128656753606671),(125,927827294809759832),(126,1139543212648005808),(132,157232243359758),(133,157232243326990),(134,104584702257691367454269459),(135,111230030877612750159036477),(136,157240565883023),(151,11476811910),(152,1360219032015683619),(156,106663836270726),(157,106664104706182),(158,106664641577094),(159,1022419930287661190),(160,222108060057634),(161,106663970488454),(162,9298240006265819512966),(163,106664775794822),(164,8892366574258851537069),(166,76473192207307015183794383),(168,206722749595752),(169,70730646882077102842847278),(170,810744151738220686),(174,161635054706694),(176,12215247007),(180,100617059360865),(182,6973693518111499796614),(183,68009604498687414991224968),(184,450385803542257681),(188,13651725600823720689680),(189,1053968764427460658),(192,104580717481811493629198362),(193,3948053617577990176774),(194,7464521016395550116590089522356252),(197,8560329705973458714759),(198,60149737269758787654810196241998233606),(199,1058448175335890975),(200,10994736881380184383498),(201,102815948431406),(202,94907429095759373452927002),(203,8670811987840976789619),(205,76473450479738993033724076),(206,128654538801323),(207,128655344107691),(211,108209708058997440285106222),(212,1360130521329647633),(213,1135039057962623004),(214,47189622319132747471766724304563314714),(218,1020100374992774985571289522205),(220,1085494515534741673),(221,68009715143139553507950727),(222,1139534413333717165),(225,6899906536868456743062),(227,114363102060679),(233,1360149213027319846),(243,38883610500587131393532508959733440518),(245,2332732150293357322966412684484618),(254,9335137998562622144688),(256,8855473096551423549528),(258,1085494517749375145),(259,1013423178070089743),(260,42041724009313784496985332360667881530),(262,5132046387855723342474367261188211),(263,6863013053118949802130),(264,72846414757473074753847464),(265,486447589735653418),(269,168229171781650),(270,129205704024239),(272,8892172917275247042606),(274,102816485367922),(276,102816619585650),(277,7158183480143924740210),(278,819754100241612915),(279,563012082338594875),(280,32040223834340084775378973),(281,1103484175300837491),(283,1892466),(285,76171182126806200532992079),(287,72845455409661261185933454),(288,58830449360938),(292,911230258961467465012020518991),(293,7505387856700126030729720984199195),(294,14315123814493904920648),(295,3689546991818420338694),(297,626470506293146368726082314337),(302,1085494517682487497),(313,37783212012043701418991707),(317,37480390031619712386088988),(329,34760307099634528222986271),(330,851212768387612698),(331,9335156013512968044752),(332,1892547),(335,123705662611486),(337,76473450479729096623521907),(338,1805998431794724936),(340,94018043166798),(344,123708145270862),(345,1008893183855820830),(346,1013396787844857884),(347,116561924391106),(349,4612203991214515150879),(351,8671010148973494280327),(353,1053968762011246606),(355,1711436585595928635),(356,8486430102298768900126),(357,134702188298408),(358,131953543487632),(361,8892371099300566261929),(362,930968692754622515673985392674),(365,13873563895874768879689),(366,76472675495787875253035143),(367,1612345298024800329),(368,1657386792527913007),(369,7584096335),(370,4206308036809350012946),(372,932341340804628614),(373,5132046387855686588608804749172851),(375,1425454),(377,12282019937),(380,130307833176253),(382,8634008573885799587975),(383,13960339651),(384,1139543212312625357),(387,14832746699),(388,15705145547),(389,15705161931),(397,71032730672954528108855430),(398,1135030813638991920),(401,62128917184560),(402,1139527816330846322),(403,15503450158),(404,62128917184559),(405,222109200908327),(407,936862531476611143),(408,202317723639856),(409,1085462629361762350),(410,1085497266461343889),(411,1085491219147604110),(412,1504246261309063182),(413,247617327702812479853590470685),(414,1504245711217672206),(415,72846451619424479909306545),(416,76171219020333936612565192),(417,8892371099300633370793),(419,9335137978771412787357),(434,1139540460714754163),(438,1035951071879643270),(439,76473192180276620386910322),(442,1013426478418354370),(447,626468390562259061238750691443),(449,68009678128033873506197519),(450,15054128499942016950351),(452,108207494967626951004209231),(454,1540331135837077574),(456,63228496027733),(459,67705601940169451757068314),(462,8892398120348642025670),(463,76170960423580104032641054),(465,9298240006267967348906),(468,3959816221),(469,856725236946646763625842958362),(471,62871780211568413611016218),(472,138554908549235),(475,1053956125950001294),(476,716157013214765191),(477,3858174576816157536475397603896128374485172230),(478,100065826971676),(479,842266599142613106),(481,4612136431718720839706),(482,56630151036942),(485,53331616178190),(488,113813011087375),(489,15100985501),(493,11806997157955764715550),(495,5755947164180304060476),(496,471006293420127573605149637940037407621126),(497,1558308699163549722),(498,1053963822799904966),(499,1139543212648317134),(501,138550679396400),(502,4612203994514123972650),(505,1585335794821455960),(506,70730425426523139070091278),(510,4132561623149539893282),(512,15052993577442286829597),(518,8892344074953620176926),(519,68727195058267),(520,13429788193594314203180),(522,8634112156672665083962),(523,128100688592944),(524,76168156329328616588189726),(525,138553297805468),(527,12987642848257789526113),(528,193520556695625),(530,12323479009999991726094),(531,2332724721747644911244232848785414),(533,12322888955435275378719),(534,594281947732747471301391278111),(535,43433863667734),(538,104576326629737570018746397),(539,193520556802136),(540,193520556802128),(541,91282533141757310917795854),(542,12322906976431257542670),(547,1932094823784398922),(548,1085496714558021798),(549,1859767),(550,15705333875),(556,1053944578527313966),(557,138553498976344),(558,1139534415615557826),(559,1013429226861772953),(564,1062963870932803631),(565,15100985503),(568,927848736225615887),(569,1499250),(571,9335137998011993661554),(576,873801144060657778),(578,15235178610),(579,596757829582516445943124328617),(580,15436898419),(581,1585393527704830032),(582,134704738500723),(583,131957033337000),(585,1085460979356147758),(590,9335133493865563725938),(591,4132561623150680703010),(592,792727004046802990),(593,98968060395688),(595,1139539912234213546),(605,4132561623149539852322),(610,1630431714076123171),(611,747804643539458836346993467398),(612,1053968768856645731),(614,63228026224662),(615,794704),(616,1080994218401956012),(617,37782916774058281973399612),(618,1139543211641512051),(620,8634085146068742012954),(623,121503753134106),(625,9298240006267967332527),(628,113809185431598),(629,5534662808035803062311),(635,111229661915688235847770129),(636,1139543209493766259),(637,940939013525403965817992208413),(638,24831221861),(640,1139543211641364653),(641,50032745373715),(642,8892344074404938547394),(643,76473413581726354863652979),(644,12483182650),(648,6936818044912748806259),(649,9298167905235770277948),(650,76473450479738993033724019),(653,6936818041063652671602),(654,132503030603822),(655,1139543211977056371),(656,842273747041992818),(658,15436529779),(665,4169414546461900922894),(666,1103481976277581939),(672,104580717400720312056922138),(673,111834272426520866441510962),(678,432),(679,1751918947952836614),(680,1035941727305842822),(681,262470491963684835303855570950),(682,213311967035426),(683,1823976541990764550),(684,1841990940500246534),(685,224856839127074),(686,1085484072456282306),(687,3514655),(688,3547451),(689,563013181447299101),(690,3318025),(693,3481873),(694,3514641),(695,129206442188970),(696,873798944500736151),(698,6899902032168378056819),(699,3514653),(700,70730646661362233630933022),(701,1085481322737418398),(702,63228093358106),(703,12987516736471026065466),(705,534850549461060152197859377286),(706,3547423),(708,8892267460977691918395),(709,220458792615970),(710,58830448975883),(711,792311850465002674646610427910),(712,6510313552),(713,3186983),(715,3186987),(716,175930249535536),(717,4169414564054959407135),(718,810744701695393960),(719,1139513522344140947),(720,3481903),(721,3547439),(722,9334894774494520754291),(723,3186995),(727,9334926302439617380466),(728,32989308665882),(729,842273747646120104),(730,1711436585595797564),(731,1135020366264647741),(732,842268248410013742),(734,6973711533054597242971),(735,131952066830448),(736,7158183480145871061126),(737,436899747295887408),(738,3547457),(739,1139531664151781490),(740,8855491060922825105507),(742,123707272863804),(743,1824012830304206920),(745,1837523629186318408),(746,1058448728111824942),(747,226506979418129),(748,53332421574685),(749,126453636186214),(750,1080977172481187921),(751,4612167953620597448730),(752,3481935),(753,3514703),(755,1058448727105191982),(756,932332544376094855),(757,76473450412170705508991157),(759,8634004068082115108906),(760,517973337956999210),(761,70730646877534465519370282),(762,131956496351414),(763,3514711),(764,6899906535768945041562),(765,70730646877534465519607850),(766,12215115921),(767,3514715),(769,62128917250127),(770,131951194325104),(774,1135030263882719290),(777,15052993577442018426952),(778,1892442),(779,3449191),(780,3481959),(781,3416427),(782,3481963),(786,13208386732862775025702),(787,128652659441770),(789,131956496031856),(790,1657386792259280913),(791,70729798241776068778418319),(792,2080587798),(794,4575306002766809038945),(795,3449203),(798,1008908581582078010),(799,123157785215034),(801,69519949801193041363214424),(803,222657816240204),(804,100066229723152),(806,68727195009084),(807,129207784464518),(808,1585390226619727930),(809,8265069148673967251487),(811,481917599077490714),(812,68727195140188),(813,420),(814,424),(815,6899893026069574566044),(816,481941791085035599),(820,138553565782140),(821,6641602578040927518875),(828,98967590625448),(832,12214190110),(837,10201743494),(838,63779392733266),(841,68725987041360),(842,76473450457213299792085186),(847,98967590600856),(851,123707273191440),(855,1058448728716075162),(856,9335137998013873062076),(859,6973711529761297465501),(865,72846082621489861283414185),(872,563013732679909480),(873,76170591488697529927163934),(882,98967590600871),(886,72844680538322124993282214),(888,71032878418059848691335303),(890,12215009414),(892,102264380375098),(894,76473450376141908490027165),(895,138550679412765),(897,113259496652878),(899,9798991962),(901,123155101302880),(902,1085466478256726191),(905,481935743771099215),(907,126458937524252),(909,72846082657523057020125360),(910,1085497268005109959),(911,29058629680),(913,43525572721187697325645903),(914,8892393593657189580846),(916,936862535436583047),(919,113260369256526),(920,1139543212648169641),(921,9298239956231530438744),(922,100066229674131),(923,1747451634289860642),(925,562982392235900954),(926,4612208495364301086808),(927,4575283464424082759714),(929,1080977166776860701),(935,131953609637935),(939,106394770212929461669724257),(941,8389091376),(947,1080987068153249904),(951,131952066846832),(956,31133529415584817518624778),(960,8302025741649512562847),(961,14942425704640249831496),(963,14942074387581001416719),(967,563008781253206042),(968,130869909538296972991258638),(978,1657386792058101839),(981,596758433860886741731230597135),(982,9297978731511298220092),(986,15975330753636013957137),(989,2140052014824209596422),(998,100065222729788),(1001,9298239945236414136399),(1004,3689565013364829315086),(1007,6510206993),(1012,1747465381607768098),(1014,1085463728604979335),(1015,1747465381607759906),(1016,132503030833198),(1017,72541969292388725611028494),(1018,8633895950355446489119),(1019,196819561537571),(1020,128656753631374),(1021,76169189644257959229218847),(1022,166029410197518),(1023,15100985372),(1026,1135037413930401981),(1028,103366643605651),(1029,3449209),(1031,104580348465815197829562394),(1032,1693417239149863000),(1034,428),(1036,2080555022),(1037,413),(1038,68725987049532),(1040,6510280784),(1042,8855148803293056737310),(1043,8854941604723439501356),(1044,517972787932479526),(1045,63779258556504),(1046,8855491084563197567006),(1047,62129319837744),(1048,1139513521471742109),(1051,1080949679992873053),(1054,1819509228327788578),(1055,6510313560),(1057,11142315338119512449038),(1058,13208386732862775025743),(1063,1771099123350428139534),(1065,1139543212648366288),(1067,1080977166776877137),(1068,1139543212648317130),(1069,4612203985717024194620),(1070,3514721),(1072,3383643),(1073,1053956123466514567),(1077,138548264091772),(1079,113812541137055),(1082,193520556769360),(1083,491568),(1084,15033876569),(1085,3416445),(1086,932341340804694166),(1087,9335137998013403193519),(1089,9335115465721481019580),(1091,842260551895662682),(1092,1058448728581857446),(1094,14316114608058978811921),(1096,58639802126322834567553158),(1098,9298244509318241714380),(1101,126457260597382),(1103,138550948626493),(1104,8389001245),(1107,102816485294234),(1109,8633787858466026315806),(1111,8634112177563386011744),(1112,1008892084880662555),(1116,138553498763357),(1117,1040445877024571527),(1119,1053945129088696474),(1122,6862832853051513225232),(1123,12322780866295170981919),(1127,26391433527310),(1128,1134993975368638494),(1131,1666400589322010674),(1136,1085468127255675049),(1137,111230030877608350300454959),(1138,1139543212648317098),(1139,56826525286097205055880275287808753670),(1141,123155973906528),(1147,103915594293390),(1148,96218677321870),(1149,1085481323139809415),(1155,1630433364417462346),(1156,1080987069696835665),(1157,1135020363647705166),(1158,1085491220020134095),(1159,842273746773549203),(1161,131951059410991),(1163,13577366650333239574576),(1164,1085497268005109960),(1167,123160135016604),(1168,8855364983771751915550),(1169,819734300173000719),(1173,9298244509318241820880),(1174,1139540460647653546),(1176,12765709902292852490266),(1177,50029859676174),(1178,13651108587333000847410),(1185,416),(1188,68725987041368),(1191,100067639132328),(1192,517970588104065103),(1193,113813011087441),(1194,114363102478471),(1196,32989308600346),(1197,1585329197751697487),(1198,130307229155533),(1199,1049465718582927530),(1200,1612350795918622790),(1201,7583793199),(1204,53332421484570),(1205,792729753027223687),(1207,1842040973782655010),(1208,12322934004627232383050),(1209,1085463728806281351),(1210,10552465451750323904538),(1212,104576695564619044209549341),(1213,102265051635847),(1215,1058449279075868826),(1216,12618090917005437296662),(1217,8892380109248801398926),(1219,842273747377578131),(1221,9298244509318174343337),(1222,1139544860908806301),(1224,1139543212648267957),(1226,21476286524),(1228,517972787932512298),(1230,1053929179525505054),(1231,132506990485703),(1233,76473450479741192996667580),(1234,12619077197076688879623),(1237,9335106446426121814170),(1238,132506990739537),(1240,100953939941889617062133774),(1241,8892384612298606108870),(1242,8486322025257252274310),(1244,9298244509318241714379),(1253,896312544523829383),(1256,936862535235526815),(1257,128656753606798),(1259,1139539363686490315),(1261,1058470171071963311),(1263,932341891634348177),(1264,68727060521007),(1265,8597218666330316988586),(1266,1040428282691272873),(1267,103366643761299),(1269,1288079523287638030),(1273,131953073455164),(1275,106664641618054),(1279,53332421509149),(1280,8265082711149895884847),(1283,747788327911460538984306098190),(1284,63779392602162),(1285,26391433527334),(1286,123155973406736),(1287,1441220604195102737),(1288,9298244509316563935374),(1291,100617260548135),(1292,1666470408310505522),(1294,128108541304966),(1295,126458401448070),(1296,1135030262003638302),(1297,129207784546474),(1298,927828394320977935),(1299,1504258905759932430),(1301,409871001766641678),(1302,1008892086827352125),(1303,1135030261869445181),(1305,623991301336431193782037471366),(1312,7158183480145401471146),(1314,810742502202261534),(1317,9298244509318241452204),(1318,842260551761551502),(1321,1139543212312354989),(1323,138548934877277),(1324,8264857502583775559738),(1328,12987642848257521090657),(1329,12765628834750780792858),(1331,347),(1333,12618608887593540714578),(1334,932345738851205255),(1335,9335151511563211866284),(1339,8892141388779454971934),(1340,8634112168221564199046),(1347,1134993974026280990),(1349,131957033410728),(1350,76171219020333935337275560),(1351,7305734908138730094727),(1352,15033630809),(1353,1135035757279961163),(1355,128104850071694),(1356,102816485187731),(1358,927841589400035343),(1361,1053969871657287846),(1366,13208386729564038815782),(1367,8486150848334338334799),(1368,7600761199081552486428),(1370,76171219020333934464827560),(1372,1135033563760001095),(1374,8634112168223174672518),(1377,96768432914478),(1378,1135033558256984169),(1379,936862535235526801),(1381,1085481323139948679),(1382,932345739924988055),(1387,824256600089026695),(1388,824246153319178382),(1391,1080990368231456839),(1392,86871888846999),(1397,1062978719843836079),(1398,124806650757288),(1401,13893132430),(1404,846779545692651676),(1405,61057653792573688533360749),(1406,8670843516337842946223),(1408,1085463728873414798),(1412,792726998207307791),(1417,3689556004516642701318),(1419,1035941174596657182),(1421,1139513522210095258),(1423,175930249445405),(1424,846779546028318867),(1427,8670816494189517455516),(1429,1008919573410086987),(1431,1053944579600277547),(1432,1008892088236949597),(1434,711654509138894875),(1436,1085481323140030609),(1440,837755300987248698),(1442,1585320401255915597),(1444,508963388043436046),(1453,932345739992227975),(1455,1085496716705767594),(1456,23623114844),(1457,83572547788847),(1459,1288061931101593614),(1465,123709823778905),(1466,1085495068646301872),(1468,287),(1469,23623114832),(1474,138553498501209),(1478,29059686448),(1480,9298001285247925452954),(1481,8264983604474263158880),(1482,932341891634348167),(1483,1548336),(1485,1441251945980854319),(1486,1441220607818981405),(1490,1058459174680584367),(1492,9335061411529963667552),(1494,8633923006042299809964),(1495,9297807593624872656977),(1496,6936818032266620067982),(1500,62569069307998211073687698),(1501,25233760344),(1502,71032878246906568029356166),(1505,86871888846983),(1507,102266795450395),(1508,1558308699096301594),(1509,9298240005716868702286),(1510,132503030800430),(1511,109411734719758510718410799),(1514,9298244509318241558704),(1515,1135035756072149085),(1516,131956496130160),(1524,1008885487811043375),(1525,873795096142823470),(1527,93469629595694),(1528,1008908577018609722),(1529,14315231909132372639788),(1534,927828394523099279),(1536,1058448727910498350),(1538,107212048482320),(1543,873801144329461894),(1544,123157785288762),(1546,1585405617500856400),(1550,1712225),(1551,86871888060443),(1554,369),(1557,1080950781651591198),(1558,123708883738702),(1560,1657386792527716369),(1562,43433863667738),(1565,1135020362305347662),(1566,12987070839973862924367),(1567,15100985489),(1568,1040445325121503367),(1569,9335137998015013806255),(1570,12683960337),(1572,936862535235395729),(1574,8855364983772758269967),(1576,12766200854581726830618),(1580,157239759593498),(1581,100066229674119),(1583,12215115933),(1584,7464550728467797728579036809797680),(1586,1080950781651681310),(1588,927841588460380186),(1590,886434586750012933108078043215),(1592,131956496015472),(1593,409870999954382877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2578003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21dc4b181f91625 0x18944b08021011e 0x2b140c787e7088a 0x1f843eb87210fd6) (w 0x36c32d8617006a 0x8602d801b0862 0x193429c840707f9 0x48c44f86b510ee)) (q (w 0x135c29886f70d22 0x6c248850d0c96 0x1fda01ac0211036 0x1c5c27784bb08f6) (w 0x11425581af0632 0x1d6c326853903da 0x185c286803504de 0x36c40d865b0c96))) (q (q (w 0x124400d84d70042 0x1165b98588806b 0x16a429c84b50b15 0x1a44091821b113e) (w 0x29437b87650a62 0x1a34325863709fe 0x1dac20a881b0cb6 0xe442e9405b8a1a)) (q (w 0x1a84222855b05b6 0x206c32086a30d12 0x12ea047c65b0c2e 0x11ec0a840d38e2a) (w 0x1aea082c4f50882 0x1eac5b38717144e 0x157c06d81030ff6 0xde41a788150bc6)))) (q (q (q (w 0x23c06981050246 0x12ac22a8319035e 0x192c0f683e90a72 0x206c3ad864d0c82) (w 0x9bc28684d70a62 0x36c00d803500b6 0x191c0a0401b8042 0x1b4401ac4b70972)) (q (w 0x1da43b6882b08fa 0x16e28687650dee 0x136c0a086470a5d 0x6bc22a87dd0e22) (w 0x34e38c84ba811f 0x11f440887f705a9 0x185c320808f01a6 0x6bc32683190cb6))) (q (q (w 0x9bc40d864b0a72 0x209a047c75b0a1a 0x111434682db074a 0x6bc04784ad0fba) (w 0x192c30b85390632 0x196c3ad864d0c82 0x16c137850d1036 0x6e01080db0036)) (q (w 0xbba010c5cf0c45 0x11cc5e3405b83d2 0x2644b1408f8036 0x40e00d850881a7) (w 0x11ca082c6430ea9 0xd3c48c41078036 0x5460018b7b11f6 0xa0adc2e71231))))) (q (q (q (q (w 0x1084473418f84a6 0x18c3a5887912d2 0x1bcc3a381270582 0x1a3c63487510e9a) (w 0x17dc40d86070e92 0x20542af8109002e 0x36c00d84730c62 0x14e029858e80c7)) (q (w 0x56e260815b10a5 0x56c0d7c3010611 0x19b41be83490696 0x2ec3a686f300a6) (w 0x424028801700c6 0x205431885bb0abe 0x6c06d84731036 0x4161e4810480c7))) (q (q (w 0x23c08180630036 0x1a9a031c0db020e 0x1d2c3a686f300a6 0x5c031868f0176) (w 0x18c42dd855f0212 0x23c083881b102a 0x41c3ac40538206 0xbf4177405380a6)) (q (w 0x1be03782ee80c7 0xb92047cb5b05dd 0x18c42d889590176 0x9bc1f58bc70e9a) (w 0x14c400d81070e82 0xd0419b401b80a6 0x19ec09286c480a7 0xde4508805281b7)))) (q (q (q (w 0x153c41e87e880a7 0x154a030c0610f0e 0x289c19e830d0096 0xf82081c0bd0097) (w 0xb040868981017a 0x17dc2f1855f12a2 0xf12083c8150bfe 0x1ff43c8410d85ee)) (q (w 0x178c02541258b46 0x66c0db80fc8097 0x215a05ac0b511ca 0xe320cdc87507e6) (w 0x272c4da41b38572 0x1dc11f41b7869a 0x2c327407786fa 0x7a6216874683c7))) (q (q (w 0x1cca10cc50d04e5 0x206c31488e30792 0x1d842bf8770847f 0x1db41b3863e84a7) (w 0x248426742718cde 0x24845108590850f 0xf240cd87d28513 0x1a620cdcb611876)) (q (w 0xbba146c68509f6 0x664177415f82be 0x59e0b382ee8333 0xbba03ec07d05dd) (w 0x1e4177416b82d6 0x2160e4808480f3 0xbba040c1c90101 0x7240ce41e583ca)))))) (q (q (q (q (q (w 0x1ce03982ee833b 0xbba0f0c1e105dd 0x1fc17741df83be 0x7760ee82ee80ff) (w 0xbba0b1c16305dd 0x7fc17742038406 0x76e0ed82ee83ff 0xbba148c8f705dd)) (q (w 0x257c17742bd91f2 0xb564c182ee859f 0xbba16cc88905dd 0x7244d542e593be) (w 0xbd643782ee85cf 0xbba17ec9e505dd 0x2904177430194a6 0xc3653b82ee8607))) (q (q (w 0xbba187c9db05dd 0x16741774315951e 0xc6643e82ee862f 0xbba19ecb0105dd) (w 0x2b5c177436395f6 0xdae4e882ee86d3 0xbba1b9ca9705dd 0x2c84177437b94f2)) (q (w 0xe1e0e485148703 0x2d21c5c8e105dd 0x7240b640b58392 0xc6e18d82ee82db) (w 0xbba1c6c98705dd 0x146c17743999122 0xe960e488be8743 0xbba1d3c9e305dd)))) (q (q (q (w 0x55417743ad974a 0xf5659382ee82ab 0xbba1ebc97f05dd 0x1adc17743d98d5e) (w 0xfae0e48bac87c3 0xbba0b0c16105dd 0x2bac17740b18162 0xfee62182ee87e7)) (q (w 0xbba169c2d305dd 0x21fc17743fd95fa 0x10264b982ee87ff 0xbba0dcc1b905dd) (w 0x1bb4177441d9882 0x10a656682ee8847 0x27ca216cbb905dd 0x1c3417744318392))) (q (q (w 0x113e4b582ee887f 0xbba045c1c90115 0x21c17743438686 0xa8e0e482a2810f) (w 0xbba233c4e305dd 0xbc177447b972a 0xbae17582ee805f 0xbba16ec2dd05dd)) (q (w 0x87417742bf857e 0x112622482ee843b 0xbba0b4c16905dd 0xba417741498292) (w 0x11fe5de82ee85d3 0xbba24dc1c90fe5 0xa417744af8fda 0x12c60e4857a8053))))) (q (q (q (q (w 0xbba03bc07705dd 0x7241064205840a 0x83656382ee8393 0x78a0dbc1b705dd) (w 0xa3435441e38542 0xbbe0ad836a851b 0xbba25ac15b0695 0x114427f44b786f2)) (q (w 0x12ac269445788ae 0x12a625484a505e2 0x17a203bc51d00ed 0x205225cc1c712f6) (w 0x111e3b08395088e 0xa8a25ec37d1891 0x138225fc379023e 0x9243ed44c383e6))) (q (q (w 0x181c3df87e30f42 0x1f72124c81b0c52 0x6c46844cb8b92 0x1c14044870089a7) (w 0x18b433144db8266 0x4c6099813089bb 0x17c1ae84950671 0x21da099c1a91862)) (q (w 0x23c31481ed0132 0x1b8c37080b31036 0x1b5437586e70d9e 0x8cc1b443398036) (w 0x404074854705d2 0x2f2207fc31901fe 0x15443d482f114ce 0x1fc07f897b0166)))) (q (q (q (w 0x584214831901a2 0x3fe24885310672 0x1bac36b86d30dc1 0x1d241f7822e8203) (w 0x1d043aa874b0eb2 0x23c166820e845f 0x45c07482e902ce 0x2cc289420f8632)) (q (w 0xc64107889f12f6 0x3fc080822f0852 0x54c37040ff8036 0xdaa080c01b0daa) (w 0x11f423282b9183a 0x1d543a587510992 0x3fc080865b0c2e 0x18940ab845882a7))) (q (q (w 0x2cc3e087bd0f7e 0x40403f815300c6 0x3fe07f865b0c2e 0x3fc00d84730da9) (w 0x54c239816082a7 0x148c36a40ff81fe 0xc9c07f801b02a7 0x92c5e440ff81fe)) (q (w 0x196c31b88150bfe 0x83e1ca89430c36 0x11c43b81a30461 0x1d343a0849104da) (w 0x1a0407f83d30d66 0x2f2414f8b34808f 0xa42a882f10dbe 0x20542ff86d701fe))))))) (q (q (q (q (q (q (w 0x6120d1c0470036 0x30ac1ed875b0752 0x171431481a309d2 0x6c36b854d1036) (w 0x616023847301fe 0x15441788bc90d31 0x34401488150bfe 0x3fc214811d0632)) (q (w 0x11cc023818500fe 0x6c3404047808e 0x9b415a8686830b 0x55c22c84e918ca) (w 0x196c23e8617155a 0x1b5c37486e70dd6 0x3fe02380ff0036 0x61407f806306f5))) (q (q (w 0x2af44e94047808e 0x614023847281ff 0x68e2918184808f 0x307c0264047808e) (w 0x9a41f486090d56 0x26440a883470dbe 0x124419684c11346 0xc3403e88fb0db6)) (q (w 0xc2578667011e 0x252436f404d82d2 0x11c1e4804d0dde 0x13600d86d7030a) (w 0x106a117c37905d5 0x11420686870246 0xde411780458dde 0x1b5c36d804d0dc2)))) (q (q (q (w 0x1c72026c0470036 0xd2c17884990956 0x15e2117c379066e 0xa3c2f882470a52) (w 0x13b423281ed0956 0x26cc10882b916ea 0x1b6c180819f0716 0x1b5c40d85bb06f2)) (q (w 0x1b9c222865b0c2e 0x61402681010dd2 0xde4022801b008e 0x11c00d81010dae) (w 0xa544d14045809a 0xddc0bf80d103da 0x239418c87250412 0x10a426084b705de))) (q (q (w 0xbd403f8489030a 0x1efa026c047008a 0x1d8c45787a9041e 0x18c2a882f10006) (w 0xcda080c07f00c7 0x1340808379035e 0x11403f8185008e 0x4063068762809b)) (q (w 0x1f143d485630d7d 0xc6417480e90006 0x13402281010852 0xe541d740e9830a) (w 0x1cec18a87b7067e 0x4540bf8a91007e 0x10244bd8bef03da 0x59c0478acb095e))))) (q (q (q (q (w 0x1fc023810101d2 0xc64244804d01a2 0xfe0c280450852 0xcdc1b583051465) (w 0xc6401f83790052 0x1fc0c280470852 0x18a01fc04d008a 0x11c026803f00a6)) (q (w 0x11cc022807f030a 0xfe0c28523030a 0x2784022c0d90e9d 0x1bcc3a687550ea2) (w 0x11e248803f0e82 0x1b9c4f080d912c5 0x1bac36b86cf0dc6 0x45c4bd404d8036))) (q (q (w 0x34a031c0cd0772 0x1ee43de807f93c2 0x206c31487630f82 0x23e2a685a30262) (w 0x8fc2188531021d 0x17a407a8117022a 0x23c0598007019a 0x1244026881b0c52)) (q (w 0x1812047c047007e 0x18a437c85db00fe 0x15342d181311036 0x2e7408740d9807e) (w 0x46408e89630d0a 0x18a42dd80d90c56 0x18dc27e803f1036 0x1244026808f0cb6)))) (q (q (q (w 0x1c0dd40d9807e 0x11c248804d01b2 0x1de2026c08f007e 0x134239408f812e) (w 0x175c3244047808e 0x1a3c359811d0e96 0x1b543a7881b04da 0xfc00d87410eaa)) (q (w 0x1b840908824809b 0xea434386ab0246 0x1b5c37381f3105e 0x36601f801b0dd6) (w 0x61c4cc834f065d 0x1efc0f9882f12c2 0x1d8c3e087bd115e 0xfc32d8617008e))) (q (q (w 0x1f8c03f87da81d3 0x206c31487cb0ed6 0x1fe2a685a30262 0x1a4448983a90d09) (w 0x3d608c811d023e 0xfc02680b301d2 0x23c37c410181b2 0x210c0c487650ed2)) (q (w 0x754218807f034a 0x14403a8a071226 0x168c06c80470202 0x9c2047c03f0a9a) (w 0x74a080c6910236 0x842084189942e 0x132c2f8839105be 0x9ac10b81890fba)))))) (q (q (q (q (q (w 0x61c128865704de 0x133c5dd83130202 0x3d407483c916c2 0x205442e804700fe) (w 0x15842d1881b0c82 0xfc32d86170a9a 0x3342f480d100f6 0x11cc06c808f009a)) (q (w 0x6c14f4021809a 0x1360938666808f 0x9b4147868703e2 0x1b5c01f80470d56) (w 0x11e00d881b0b76 0x2d841a784b5150d 0x1b8440a885d099e 0x1fe00d8021008e))) (q (q (w 0x1bbc047c44b0169 0x1fc0388667141e 0xc40d85bb0dae 0x8401f80470dc2) (w 0x11ca038c01b0daa 0x255403fc2f11332 0x1b8400184cf069e 0x61c36a86e7008e)) (q (w 0x1b5c01f80710dd2 0x6b421b40478036 0xea41f880d713fe 0x205442e857704da) (w 0x9b42fe8b9a80e3 0x16ec3a08c5f0d66 0x2d6023803f1036 0x4641788b41088d)))) (q (q (q (w 0xc7434840d7866e 0x1dc406b88c503e2 0xc3b18473097e 0x8400d803f065a) (w 0x127a06bc047016a 0x1664163864d03de 0x12241c387c504de 0x366384849109ae)) (q (w 0x192c2dd803f08e6 0x35c01080031036 0x106c28240e9816a 0x12fc44d8a1f055e) (w 0xde4239834b0232 0x8401f8af301d2 0x2d2074c047016a 0x23c3e240f58006))) (q (q (w 0xa32047c677141e 0x20542ff8119023a 0x11cc25f85610c96 0x3a403a80f5011e) (w 0x153440d85bb01ae 0xfc02380b50042 0x8bc20a8472811f 0x35e010876b016a)) (q (w 0xc3b1811d0d21 0x1542074c0b5008e 0x1efc3de818700fe 0x287c4eb890c80ff) (w 0xde402983370696 0x3a4001802100fe 0x1fe01f80b5011e 0x10ea07acbe907e9))))) (q (q (q (q (w 0x14403a80f5023a 0x168c074800300fe 0x23c05a80470a9a 0x45c045407f807e) (w 0x18f41a783e904a6 0x846088bf10ca2 0xfc40a885d008e 0x23e08c897a8117)) (q (w 0x65408a826f0d51 0xd2c0ad80330972 0x23c04580d100f6 0x11c03f80cd0bd2) (w 0x2d42a685610042 0x9a44d187c481d3 0x307450088770eb6 0x2b2c005803f01d2))) (q (q (w 0x3342f4808f0116 0x84023807f016a 0x54420a89068117 0x1dac40a885d08e6) (w 0x133c1a7895505e2 0x11c03d80d70ec6 0x22c05a89430c36 0x82047c02100fe)) (q (w 0x11c03f807b031e 0x2b2c1a0808b016a 0x11c0458c1d12aa 0x282a06bc07f0042) (w 0x195c02a826b03d6 0x19dc07a8877030e 0x280424587bf0f72 0x3441a7837906fa)))) (q (q (q (w 0x8402380cd0bd2 0x2d440a885d00fe 0x35c047803f0116 0x3a6246829680ab) (w 0x39402a830912a9 0x840238acb08e6 0x15605a808b00fe 0x14c3e2878f0f7d)) (q (w 0x34404780d700aa 0xfc04580cd0bd2 0x2d4010804700f6 0x6c0a9802180fe) (w 0x11e2918020807f 0x118419680430e91 0x8dc01083c90e9a 0x11e023874b0042))) (q (q (w 0x148c023846b007d 0x26e41a440218042 0x6c14386e0807f 0x46c34b40478042) (w 0x11c01084cf1212 0x16fc484405385c6 0x11c0108053099e 0x1d64349874880a7)) (q (w 0x148c27b8a0c80ab 0x206c31487990e96 0x14c01080470f82 0x14e1ac8328808f) (w 0x1a1a03fc5f5008d 0x199c023808b824e 0x18a436e847d0c5a 0x1bac01086e71036)))))))) (q (q (q (q (q (q (q (w 0x11f426e408f8036 0x474350811d0d2e 0x23c40d8629008e 0x23c023811f0042) (w 0x11e023808f17b2 0x11e023852300fd 0x1b74512802b0ccd 0x1fe0b484ae8057)) (q (w 0x9bc2da87831079 0x484343408f8eb6 0xf2415940b58036 0x1b841ad801b0dc2) (w 0x8436e812301af 0x1a1c00d80b50cce 0x1fc00140b58036 0x1fc09386e080ff))) (q (q (w 0x8406b86dc81cb 0x11c36a80e50cce 0x69c37440d78036 0x186437386dd01ba) (w 0x199c44685930cba 0x1b8c02386d501ca 0x35c367881b0b76 0x122400d80210d0e)) (q (w 0x12ec07085d281af 0x30429c8407080a 0x135c06b86ef09a6 0x18644a1887b0dce) (w 0x156c32d880b0cba 0x1a1c072866703ee 0x1b3c43b80470daa 0x6c36b826d0dc6)))) (q (q (q (w 0x148c00d86d508e6 0x6c36a80b50d56 0x20fc1a8861281af 0x1b8421084010b22) (w 0x7bc333855b024e 0x205443b885d03e2 0x1b5c13686e30d9e 0x1a1c010801b0dba)) (q (w 0x6c06b80b50d56 0x35e2ad8400816b 0xf9c44f89590d21 0x15c408b811301a2) (w 0x124c0bf84890042 0x2d4039811b0d1e 0xc040cf40dd808e 0xc28940e1808e))) (q (q (w 0x3740708117113e 0x147402d868f02ce 0x2d424980730236 0x841f34073808e) (w 0x12ec29c40dd808e 0x304203850d03ee 0x1afc3e28677051e 0x192c20f87630e12)) (q (w 0x8440d85bb0c0e 0x45444f804709ae 0x181c530869a8183 0x30440d80e18042) (w 0x1cc244849101ba 0x1f7c33e40c1816a 0xfa416e40dd8f42 0x206c3038b610006))))) (q (q (q (q (w 0x22342c981a681cb 0x1ef43df867704da 0x1ee438487990d7e 0x206c2dd80e50ec6) (w 0x454010865d0c32 0xf2407d40e582c2 0x67c5f740f58042 0x1a6a080c16700f2)) (q (w 0xc0407281010006 0x2d40398161008e 0x3d428940c18182 0x3040708115113e) (w 0x1ce05a80731036 0x1d4c59780890e91 0x10840478759070e 0x1974303864b0c3a))) (q (q (w 0x1d2c3a387511036 0x11c3a086f30e9a 0x2082060c0210912 0xd6c0d481d7002a) (w 0xa00ac05f03e2 0x1efa031c0c100c6 0x1ea406c88af179e 0x16ec02387630f32)) (q (w 0x197430e881b0c96 0x1c8c55740c18042 0xf2426780fb0e5e 0x8403980c100c6) (w 0x1ce0d18063816a 0x26c2060c5cf1079 0x17c1ad82690392 0x1d6408b866d1736)))) (q (q (q (w 0x17843598421011e 0x1c42dd86070c96 0x1d1c3a4881b0cba 0x1d04379874d0e96) (w 0x11c03180b50042 0x18e031852300e6 0x1c603181190169 0xf9c08e828d0d21)) (q (w 0x12242a685610042 0x192c40a85ff00e2 0x2d402380631036 0x1ce08e80b4808f) (w 0x1a62047c0210d2d 0x1a8c3488685086a 0x17fc039808f008e 0x148c0318071102a))) (q (q (w 0x11e05a806308d6 0x1f843f38ab91051 0x1d3400a866c80c7 0x15342d1881b0ad2) (w 0x1d2c0108747022e 0x35a00ac185016a 0xd541d4883f03de 0x1d3437988791042)) (q (w 0x1d2c0c280210e8e 0x563a080150d66 0x5600a846b0169 0x5600a804708e5) (w 0x1dec3a2800b05e5 0x4743454021802a 0x6c36d800f0042 0x21200ac0150016)))))) (q (q (q (q (q (w 0x91400a401b823e 0x11e29a8a6e8043 0x52038c3ed0ddd 0x88c00a4073843e) (w 0x2d61128014811f 0x5206bc27f0029 0x66400a40d984fa 0x396240801481c3)) (q (w 0x5207ac25b0029 0x3ac00a410184ae 0x3be077801481d7 0x52076c0ed0029) (w 0x98c00a411784be 0x54613280148243 0x520a9c2610029 0x99c00a415b850a))) (q (q (w 0x616010819082d3 0x520c3c0210435 0x64c00a418f8452 0x64e11380148323) (w 0x520cac2550029 0xa0400a41998506 0x68e12c8014833f 0x520d3c8870029)) (q (w 0x16f400a41ad8c5e 0x6ee1df8014835f 0x520e4c2d90029 0xb9c00a41d393ce) (w 0x7ae0108a5883ab 0x520fbc3030029 0xc3c00a4209949a 0x86e6008014841f)))) (q (q (q (w 0x5210fc5b90029 0x17e400a42238b66 0x89e1b18014844b 0x52114c8090029) (w 0x2c6c00a423195f2 0x8fe1c080148467 0x9ea122ca990029 0x2ea400a42478042)) (q (w 0x9465c980148497 0x52129c5c10029 0xe3400a42558636 0x4fe09f801484af) (w 0x5212cc3990029 0x2e4400a425b8742 0x166010805884bf 0x52130c3a50029))) (q (q (w 0x148400a4263875a 0x99e32f801484cb 0x52135c5110029 0xf5c00a426d87aa) (w 0x9c61ec801484df 0x5213dc92d0029 0x20c400a427d87c2 0xa061f5801484ff)) (q (w 0x52058c0b10029 0xfec00a428387e6 0xa361fe8014850b 0x5214ac3ff0029) (w 0x108c00a42978baa 0xabe5d88014853f 0x52159c5750029 0x169400a42b5921e))))) (q (q (q (q (w 0x6f60de8014858f 0x1eea16cc98d0029 0x119c00a42dd8042 0x70e0e1801485bf) (w 0x52171c5010029 0x88400a4027804e 0xbe01780148443 0x5215fc2bf0029)) (q (w 0x87400a42e7914e 0xbae2d78014843b 0x520a4c1490029 0x303c00a422b8456) (w 0xc0623f801485df 0x52181c5e70029 0x65c00a40098012 0x562cf8014832f))) (q (q (w 0x552010c0210319 0x1f343aa418d857a 0x87e10f818c861b 0xbc40db430f85ce) (w 0x1fac1e186c88627 0xc5638c87cf0f82 0x1aca18dc203089d 0x1bcc3a687590786)) (q (w 0xcbe1e48a6a863b 0x90a19bcbcd129d 0x57c121433982ce 0xd061348116867f) (w 0x11ea1a8c08f0a0d 0x1d521aac07d10c6 0x12b43ac43638f5a 0xdae3a985fb0eaa)))) (q (q (q (w 0x1d4c1b182690241 0x1acc0d7833a8703 0x1b54379874d0e92 0x19b20d7c26902b6) (w 0x8ac12d85d70636 0x14943aa881b035e 0xf2422d433b8e96 0x87a19dc33b070f)) (q (w 0xb9c0b4813d00fa 0xcec3a541bb8376 0xcee3d2879a843f 0x3ca02ac5dd00a9) (w 0x132408489610572 0x15342c286d50ea2 0x384068865d0c32 0x1062079c21f0eaa))) (q (q (w 0xf240d942b991a2 0xae4084805113a6 0x20542fb854d0b0a 0x4120d9c7530eaa) (w 0x3ce1c380f30a62 0xb3401980930419 0x74c135842d028e 0xb7c0d7828d022e)) (q (w 0x77c43140938912 0x9ac0fb842d028e 0x6cc0d7811703a6 0x3cc10f80d10126) (w 0xd3c19187548127 0x10b403e80330696 0x45c0e981ed01ca 0x3cc04981af051a))))))) (q (q (q (q (q (q (w 0x253c0f6844e8067 0x4fc0cf80d9175e 0xc74267883f0e3e 0x9a41e480d10a9a) (w 0xb7c24281170eaa 0x24c079821f0066 0x10b403e88628067 0x39608b81d301ca)) (q (w 0xcc07281af070d 0x1d1a019c0f30126 0x9243a887490112 0x5fc070836b0a62) (w 0x24e019865d0c3a 0x6bc0e98047022d 0x12241078093058e 0x15601980550066))) (q (q (w 0xcec29886350ea1 0xcc3aa881b0c52 0x206c303819b00aa 0xe243d940338066) (w 0xcc3a540558f2e 0x1d0c30186ba8067 0x2b84017813e8127 0x3962818020805f)) (q (w 0x1cc2079cbcb0be5 0x9ec576818d00d6 0x38447284c1052a 0x14341e4873c80d7) (w 0x129425587490eb2 0x3840a4806b0912 0x24c40288312820b 0x181c2c288610212)))) (q (q (q (w 0x1d641f78b610c22 0x4140dd80d10e92 0x384019814900d6 0x12082c74b0daa) (w 0x130414a8489060e 0x9ca002c0e111ca 0x1d343a489490a56 0x1424884d70eb2)) (q (w 0x163a58033020a 0xc9403e88fb0df9 0x1762082c15b05d6 0x4fe359874910f2) (w 0x1d2c0198525020a 0x6be4b785d2820b 0xd841e783cd103a 0x19b44a483ef0d26))) (q (q (w 0x1bcc3a687490eb2 0x1d2c082803300ee 0x2d144d281e68067 0x1d1c43c842105ee) (w 0x206c30386f30ea6 0xe3c40a85f70bc6 0x20542fb832f0e92 0x1d2c00280330daa)) (q (w 0x2a4c22280e4800b 0x197430e87e10fce 0xce2a6858501be 0x83c072c0270005) (w 0x24cc0288296820b 0x6ce24482df0496 0x1f1445c83950951 0x1afc13481b3050a))))) (q (q (q (q (w 0x9541778251022e 0x12240708005004e 0x41410787a90dc2 0x1423980050912) (w 0x14449986be820b 0x9c1b680ff002a 0x12cc32c41b38f52 0x61c2d482a507ee)) (q (w 0x13fc16d83930736 0x6cc3e2850d0d1a 0x197430c881b0c82 0x1ee43de865b0c6e) (w 0x1b8445787bf0f52 0x6ce002810501ca 0x197430c83890f2d 0xf2414941df8162))) (q (q (w 0x197430e84db03cf 0x206c31480b10676 0x8341e48200841b 0x211436e41df83be) (w 0x14c412481df0dce 0x806058865d0c32 0x77c3d08bd712b5 0x206c30382010512)) (q (w 0x1f7c33a41df8162 0x1c040f342018f2e 0x9341c98712841b 0x140c2ac854f0ba6) (w 0x13145a280df0842 0x374100820d05ee 0x181c2a6858509fa 0x18dc32e861d1036)))) (q (q (q (w 0xf2416442018cb6 0xc03f80130402 0x806076814680ff 0x414002807f03bd) (w 0xb14515407f8366 0x140c06f802100ce 0x1efc4578b2b0f32 0x1fc37087bd0f52)) (q (w 0x153432e85850c3a 0x1423981050366 0x340cc823e800b 0x1fe1f8857c8043) (w 0x298a082c1610009 0x2a4426641b387e2 0x7ac18c80b9018e 0x9c23980e50f52))) (q (q (w 0x33403c8112818f 0x1aea0efc00301cb 0x70a0f5c79700fe 0x2c4110805b179a) (w 0x11cc26781eb06b2 0xdb4066807902ce 0x77c06880eb01de 0x149c34641c3818e)) (q (w 0x18641ca895108ca 0x1efc32e8473088a 0x77e3de82c10f52 0x31c0e1879904c6) (w 0xf8a002c105000a 0x3ac06881a71662 0x46c33a40c781de 0x1f32082c35b0d32)))))) (q (q (q (q (q (w 0x1ca415b41c389d2 0xe9c5ba420d86ea 0x8860ca8506843f 0x54c11fc2690b99) (w 0x1c4374424b8eaa 0xd8c3a940718dce 0x1edc1f687b0849b 0x14449942518f5e)) (q (w 0x2ad40ba805a84e7 0x9443d941759496 0x1b7404486de84a3 0x18aa142c6e70dd2) (w 0x89c2f7423f847e 0x49c134830c844f 0x3841aa868f0456 0x1522144c525000a))) (q (q (w 0x83422e8321171a 0x7743fc80ff0692 0x12742a6828903da 0x149400280e106de) (w 0x8ac11f813a841b 0xa2605a8232847f 0xc6c3a483d303d1 0x14070823f041a)) (q (w 0x64429282890cf2 0x13a418641e98daa 0x8ac13480ff041b 0x1d62115c0e10a4a) (w 0x8fe1e986b3163e 0x14115835503da 0x3840f4881b0b76 0x1d2411387588457)))) (q (q (q (w 0xc2c0f4817f0eaa 0x84a0f4c0e10456 0x1bbc36e86df105a 0x81c4f542138dd2) (w 0x157c3a483d30d66 0x121c36a8207902a 0x3841448679179a 0x149400281e90322)) (q (w 0x1d2406a87fe844f 0x8ae40a855f0212 0x1b74144c99d0789 0x121c028822b0dce) (w 0x8ae0028ab502ea 0x7b45e68b9704b5 0x6440f482270456 0x1d520f4c52501c2))) (q (q (w 0x1d1a113c2690b9a 0x1d4c359875912f2 0x12115c74907a6 0x89e0f48121044e) (w 0xd3c10382c30db9 0xe9c028820f09e6 0x89c21f830f090a 0x7a417381690376)) (q (w 0x1baa0ddc0050a4a 0x5cc0f2407180e2 0x70c0c6417382ee 0x38413480d70332) (w 0x2bc20982d882ef 0x5dc0e9811701e2 0x3840dd80050eaa 0xc1422f80b6815f))))) (q (q (q (q (w 0x1a3c01286f102aa 0xaf40db821b0522 0x1408480510602 0xb7c01780e101a2) (w 0xa2a012c1bb015e 0x2de4012402f859a 0x942428116804b 0x2bc16f80e10a4a)) (q (w 0x106c01e40258daa 0x4a422f816f121a 0x36411a8bc315c2 0xcdc5e680b5022e) (w 0x1ac5af8077043e 0x1407080250292 0x3fa012c5250376 0x42402883d31786))) (q (q (w 0x20542af800501a2 0x9601281bb0daa 0xf62a685c5047d 0x1b54057cc3f18d1) (w 0x6ec01280d1000a 0x1b9c1cf86dc804b 0x5260bf8120816f 0x31b4381415584d2)) (q (w 0x58401241778c4e 0x5865cb8116804b 0x35c570833f04cd 0x666070811702b6) (w 0x1104053841b0b05 0x117c0938ae101e2 0x1a7a078c3790246 0x3c4061812901b2)))) (q (q (q (w 0x7140cc82df0716 0x288c1778255022e 0xa423984890506 0x6660708025000a) (w 0x6660cc82630049 0x6de085805100b5 0x50c15a82e50cc5 0x7b40fd831702be)) (q (w 0x9a406c819f10ee 0x9c12980b1004e 0x2e4121419f804a 0x13a4632810b0377) (w 0x9c0ca80ff00a2 0x42e13488150abe 0x57c08582ef02d1 0x140de80d704ce))) (q (q (w 0x9c129819f0332 0x9cc07f410b804a 0x5a40bf825100e2 0x9c08581ab05de) (w 0x67c01284730332 0x28740ee84f28217 0x26cc012802701fe 0x5a20cfc00506f2)) (q (w 0x13cc3f881c38446 0x940cf838b0422 0x664085800506f2 0x1cc110818e8217) (w 0x90c05c81b6831f 0x20542af887703da 0x197430e8285036f 0x9a433c815f08e6))))))))) (q (q (q (q (q (q (q (q (w 0x940c781530466 0x6440bf81990216 0x24cc0338556831f 0x7e413e81ab0282) (w 0x6dc43b815f03b6 0x20542af80b101be 0x3cc32e861d098a 0x13f4134817f04a2)) (q (w 0x19e239865b0c6e 0x25c09d8167036d 0x940a9826900ce 0x1741ae82c280cf) (w 0x4e60b38138838b 0x63c2398067016d 0x19e0cc80250216 0x88c177831b02f1))) (q (q (w 0x18dc0e28067042e 0x11cc05b80f30cb6 0x42c0bf8191031e 0x19e01280b10332) (w 0x57c43b81ed03c9 0x4840b482690446 0x940338005037a 0x8941ef8062831f)) (q (w 0x9a4132815702be 0x7fc11140638242 0x1bc17741e98406 0x5e40f480630942) (w 0x5a410b8543038a 0x18dc0c780b700aa 0x99432e865b0c32 0x2c40cc810b00ce)))) (q (q (q (w 0x6f40e14063804a 0x9a40af81b680cf 0x64411981530cf2 0x151c27380e880df) (w 0x1024011840b02fa 0xbbc11e81fd0d86 0x1cc21f81950446 0x187428f828500de)) (q (w 0x1403184730cba 0x5fc0cc810b004a 0x76c55a40238322 0x54a037c19102be) (w 0x1ec2074c1b704d2 0x17ec38a87db020e 0xb0c1a784f10956 0x115c0ba80510a86))) (q (q (w 0x3a410b8073087e 0x644011828500de 0x18dc32e861d02fe 0x9403184730cb6) (w 0x2a32011c1990216 0x3a6134887703da 0x8c1c580670242 0x9400280630332)) (q (w 0x3fc0f082428047 0x94013813b0156 0x18e01180f50332 0x25743ed83c11055) (w 0x19e25584d10bf6 0x157c08480170c61 0x137c2a44017902a 0x1864031805500ce))))) (q (q (q (q (w 0x2c40bf80d10cba 0x664537850b004a 0x1401181a30322 0x18c202ac02508e6) (w 0x316407f40638376 0x3440cc8025004e 0x9e41ef40678046 0xce409d40ab8356)) (q (w 0x2e401980ab01da 0x19c0798631002e 0x1c440a855f04a2 0x8c07a817f01a2) (w 0x1540cc80250162 0x1c6a00bc02508e6 0x29c11c85170a7e 0x76c372813b03fa))) (q (q (w 0x2e4121815f02ce 0x197430e82850c62 0x3440cc851f033e 0x68c07a819102fe) (w 0x8c002801708e6 0x18c05b4033804a 0x11cc019806f033e 0x940cc80f5002e)) (q (w 0x141a00bc02301a2 0x90a019c0730202 0x19ac0af818d0222 0xcc08b80d702b6) (w 0x5c01188150abe 0x1401281bd0332 0x3192019c02508e6 0x2b0c02884e90212)))) (q (q (q (w 0x20542af887703da 0x5c01180d10682 0x4240288ac280ab 0x157c43b81ed016e) (w 0x8c0688341102a 0x6640198055002e 0x4240288bee80ab 0x15e2031c8150abe)) (q (w 0x8f4031406791a2 0x19c011801701a2 0x6640198055042e 0x8e0128473004a) (w 0x35c52286e5036d 0xce0de811704d2 0xcc08b838b01d1 0x66400b80230716))) (q (q (w 0x2faa019c005004a 0xcc0398193087e 0x5e01280170046 0x9407282570275) (w 0x3941778169002e 0x4ea011c017004a 0x8c07780f506d2 0x83a019c025002e)) (q (w 0xa6077802905d2 0x5da02ac02706f5 0x1e45f7406f81de 0x197430c805500de) (w 0x11cc05884890052 0x8c07781390066 0x1be00b8025000a 0xa7c1b483ab034d)))))) (q (q (q (q (q (w 0x15440a85ff0066 0x34407780290272 0x1bc23984890046 0x1600b8025000a) (w 0x5e0b1899500b5 0x5c33c82330499 0x6442a685c5041a 0x54c1348271000a)) (q (w 0x6ac37f824c802f 0xbb41b9848e8047 0xb4403e834b08f2 0x5c11b402582d6) (w 0x5e12580e3000a 0x5a2014c2fb0aad 0x2a2c5514017802e 0xb4403e88bb0296))) (q (q (w 0x1409d822d02d6 0x384110403381c2 0x64400b8033011e 0x1561c3874a8067) (w 0x15407083d30045 0x64402340338066 0x6441a880e1032a 0x1d2a023c0e1032a)) (q (w 0x16e40a885d0336 0x20542ff822b0425 0x384019804700b6 0x1411b801702fe) (w 0x11e0b781288067 0x80c5fe84a70256 0x56c01082fd02e6 0xb9c1378303000a)))) (q (q (q (w 0xcc15980ad0152 0x2fc0674021802e 0x6fc10a81730d1e 0x13a416f84750392) (w 0x2b4054826f0606 0x11d40f2405b8566 0x9bc00681bf00df 0x8416f82b305ce)) (q (w 0xbf2006c0050066 0x16c041800d0406 0xc0c15980070042 0x360198017000a) (w 0x48418782690419 0xb9c25140218066 0x5c1c0805b858e 0x2ff2006c00d0066))) (q (q (w 0xbf41168bef0406 0x84006814b02c6 0x8dc0198017000a 0xb541a5400d800a) (w 0x5ac168807d08f2 0x1d2c201885a802f 0x863ac86b310f2 0x11341a18679048a)) (q (w 0xce134819101c2 0x13c4237839d1009 0xfa038c37916ea 0x1c40ee89d308de) (w 0x4ec0a9803306f2 0xd0c33c8233002e 0x34070844d000a 0x5c09d808f0322))))) (q (q (q (q (w 0x3400283430cf2 0xce070844d0322 0x19e201fcbcd1315 0x1e60c8823305a6) (w 0x1f63ac87f50e8d 0xcc03c80a98daa 0x1400680e1089a 0x1acc06a85de80f3)) (q (w 0x1d4c3ac87470e92 0x79c3e240ab8daa 0x120c0c540ad8f6e 0x12ac2f787488163) (w 0x1416982cb0a8a 0x11340c8817f001a 0x1e40ca803301c2 0x1b7402c8666816f))) (q (q (w 0x1b8437486df150e 0x3dc1e9807d0d9e 0x23c09d816b095e 0x14006803f0cf2) (w 0xcc05b80790322 0xcc05b80ab01c2 0x16c0b4403381c2 0xb9c04384a2807f)) (q (w 0x1400681b904e2 0xcc0b440598066 0x10fc1678bd480b7 0x6e401f812105ce) (w 0x1bcc0f3874a80f3 0x1e402d407d8e9a 0x1640198005001a 0x10a006c005046e)))) (q (q (q (w 0x1d343a4874b10f2 0x145c1ba837e8067 0xcb4230803314de 0x3840d181910067) (w 0x15f2021c005001a 0x10c011405987f2 0x14012813b01da 0x10e00680e1089a)) (q (w 0x6ac3ac80590e91 0x4ec07680430a0e 0x6440688005004a 0x384226800d0346) (w 0x1b5405780e2804b 0x96006802501a2 0x1854359807f0e95 0x53412e85ea8087))) (q (q (w 0x4ac28f83790612 0xd0c33c80770346 0x5c09d80ed0322 0x1401280e1089a) (w 0x1f43a44059801a 0xf94237892a80b7 0x24341d8823880ef 0x1b5203cc37900ee)) (q (w 0x29c02c807900b6 0xd0c00b86790276 0x3d40d18191000a 0x94070844d001a) (w 0x4ec0b580b0802f 0x16600280ed068e 0x16406880af0085 0x1400b82d30cf2))))))) (q (q (q (q (q (q (w 0x38422680250322 0x299c2a04025801a 0x38400680d1004a 0x38400b80a9002e) (w 0x9aa00bc005046e 0x3b40a3814502b6 0x634274812a804b 0x34163802501ae)) (q (w 0x11c00b8005083a 0x5cc0a18ae1014e 0x35c0c6826709d2 0x9413682c7094e) (w 0x5c0068005083a 0x13a40df802e8087 0xe8c23a8bef03ca 0x1074012826d0086))) (q (q (w 0x9600b800d000a 0x18a017c4750435 0x83c06886d508ea 0x140068017004a) (w 0x10e20e86f4804b 0xb1c06b820d0319 0x3b4021404784d2 0x9a4023824c8087)) (q (w 0xb1c0198506808f 0x1400b8025008e 0x3400280430046 0x3142011c025002e) (w 0x20542ff800d01a2 0x8e01280230067 0xcda012c2c700d5 0x65c0768259028e)))) (q (q (q (w 0x4a2021c005083a 0x2d7c06181b901e2 0x3400b8005083a 0x10c13682690042) (w 0x5c011800d004a 0x130413d8aec804b 0x83a021c2c711ca 0x1400b802500de)) (q (w 0x1474041802e808f 0x14012820f008e 0x25d436a402f8046 0x85c50c86390b0a) (w 0x112457680d9022e 0xbc15f816b1786 0x9410784430086 0x8c0dc800d01a2))) (q (q (w 0xc5a012c005002e 0x4f2017c1f701ae 0xcdc06b811703a6 0x10740dc82c7005e) (w 0x1c4010402f800a 0xbc01281f704d2 0x5c20e82590046 0x1102021c00d000a)) (q (w 0x841bc8077017e 0xcdc100823104d2 0x107401780430fe2 0x1400b8023001a) (w 0x8dc0128033004a 0x360028523000a 0x5e3e28a2d0a25 0x1600683270009))))) (q (q (q (q (w 0x4c419880450ea1 0x168440d862903e6 0x1cfc43b400d8cba 0x12ac188836504d2) (w 0x8629885f10482 0x8e0e881cb0249 0x2fca012c01f0305 0x9040ac83110a9e)) (q (w 0x19742d081d90be2 0xce05282dc805f 0xcc0ac801f1051 0x157c40c81090b1a) (w 0x196c31b84ff102a 0x73c0e680568067 0x11602888ce8087 0xadc2ae899f0696))) (q (q (w 0xc7c18383b303da 0x68c2a4854501fa 0x2394260885902fe 0x1d22023c489000a) (w 0x1a3c093874b03ce 0x1d3437981710cda 0x76202bc6d5000a 0x148c02b40598306)) (q (w 0x166c04c879e80b7 0x18a44b181f30662 0x2ec08140639036 0x2064084810715be) (w 0x1f3c62687a30fba 0x178c2d1813100c6 0x14c440a854d0abe 0x18e02d8491000a)))) (q (q (q (w 0x18a40f983310b35 0x2b7c081406b9036 0x1ac3e787dd020e 0x1a42178c350136) (w 0x2042037c8150bc6 0x1e8c48582e1006a 0x1bc3cf879b0f4e 0x168c31486410262)) (q (w 0x14031854d1036 0xa1c01ac05b0922 0x1a1c093802a80c7 0x16c373847d162e) (w 0x1b8400286eb03e6 0x1192015c03500c6 0x11f4064803909d6 0x14451284450c4a))) (q (q (w 0x166c299879f0d2e 0x185c19d80b30262 0x196c32985a30c52 0x148c124854d1036) (w 0x14c4015800500ae 0x1634009824e806b 0x26c29184cb0166 0x1f6440c8c3503de)) (q (w 0x31343d187c10fc6 0x15c01a87cf0e32 0x1e7a01ac02b000a 0x194c0358c6108fa) (w 0x168c314813103e6 0x15c291854d1036 0xe601a802b000a 0xd401c823b0f45)))))) (q (q (q (q (q (w 0x30b433940358056 0x7cc035833102e2 0x206c2d186290262 0xe601a80050a9a) (w 0x126a019c0330d19 0x1f3c38c8c4d18e2 0xd600280350072 0x1bac37089210651)) (q (w 0x13201cc005006a 0x178c31486870266 0x153440a881b0b46 0xac37486dd0072) (w 0xae00280350dd6 0x1cdc2c9815d00b1 0x155c2c984c6806b 0xe63fe883d0e6e))) (q (q (w 0x231c0ec849709fd 0x169c00f801d030e 0x76200fc737006a 0x400e8035830a) (w 0x26c39b80390b2e 0x178c00f400183de 0x1ff432d8637102a 0x76034854d0b46)) (q (w 0x18405180a111ad 0x18dc318881900ca 0x27c504401f8cb6 0x194030404d813a) (w 0x18e28780c080b3 0x41c05e80bb0095 0xb042178c35102a 0xf9c3f087d70e42)))) (q (q (q (w 0x1244002848900d2 0x12c1f387a68097 0x12e02d84890056 0x1de40c182c51051) (w 0x1962c681ef005e 0x115c3c8806302f5 0xf2c21081d5042e 0x196c31b881510ba)) (q (w 0x15342d180690ffa 0x222031cc3501a2 0x22c43d4815b0292 0x186c03187bf0f7a) (w 0x18e61a80d11286 0x1ebc0b88c7301b5 0x168c03487fd0f8e 0xa43d8406b8a9a))) (q (q (w 0x20f4083842b017a 0x1ff440a85e30f22 0x26c2a685a300d2 0x13f4002842f186a) (w 0x196c31b806300d6 0x11140324029800a 0x1f843eb87e70f22 0x30d43fe809b0052)) (q (w 0x168c26b8069085e 0x20a2014c0050a9a 0x7bc01781cb004a 0x4243c8809b0b1a) (w 0x20542af854d1032 0x8c5564025888a 0x1cc27f80210a52 0x9a427c8281042e))))) (q (q (q (q (w 0x1114012804310ee 0x1e6c38087a70f42 0x185c31b80290f3e 0x15c025854d0cb6) (w 0x16c002802b09ae 0x1f1c00087908047 0x40a000c5a30ffa 0x20542f1809b0582)) (q (w 0x15342d180690ffa 0xd2014c42f186a 0x7bc39b87790b2e 0xbe2d187fd0f22) (w 0x115c23282c505b9 0x37c017845308a2 0x1ff404d80010052 0x157c034842f186a))) (q (q (w 0x185c2a685a3102a 0x1244002865b0c6e 0xed4231852e8003 0x7640c388d709fe) (w 0xbc39b80490b4e 0x20542af81090f22 0x18dc40d86410b46 0x7c026854d0cb6)) (q (w 0x7c02680590053 0x1e7c3cd87011216 0x14c400284910002 0x1f6c00e87908003) (w 0x168c03487fd0f8e 0x10bc61a809b0a9a 0xa42228032803b 0x14342a685a30ffa)))) (q (q (q (w 0x16340ac82dc8053 0x11443e58457155a 0x143400e802908a6 0x10bc61a87fd0136) (w 0x185c2a685a300d2 0x16200ec65b0c6e 0x242c014801f009a 0x743cf879b0e02)) (q (w 0x16c01185310002 0x12241f34001800a 0x1b8200ec02b00b6 0x199c2ad83850116) (w 0x1b8c36781ef03e2 0x156c1c286e08047 0x1aac13b86870246 0x1bbc01188a110ee))) (q (q (w 0x1b3c40a885d003a 0x400286dd0dc6 0x1b9c36e8289003b 0x2ab2011c00100b6) (w 0x15e4010852903a2 0x13e4140821700e6 0x8c021887704d2 0x15c367802b0dde)) (q (w 0x196c30b88ab0dd2 0x16c3738005003a 0x169c3f740218002 0x19c34680a5030e) (w 0x22ac01085310a1a 0x1b8c02d86e7003a 0x600280010d9e 0x114c22a84c30f9d)))))))) (q (q (q (q (q (q (w 0x1ef406987c0803b 0x1812010c81b0c52 0x8a40c440238c56 0x9a408b817f0276) (w 0xae177800512c6 0x2cc01580230f81 0x16c013854d0b46 0x2b2011c0570002)) (q (w 0xe43ec402f8e42 0x2ec05e80610212 0x168c40a855f003e 0x4dc50c40338a9a) (w 0x19a43414035826a 0x1ea44588bc88073 0xa8c04889188093 0x54001804906f2))) (q (q (w 0x239426082f10276 0x1224013800510b2 0x2f40308028802b 0xd400f87bd0053) (w 0xdb401780970006 0x12632d863709fa 0x7c02680290065 0xd40b880390a1a)) (q (w 0x9c27e80150092 0x20542ff8023000a 0x402d865b0c6e 0x85c0b0401580ae) (w 0x9449a819d0086 0x1ef43df87a90032 0x135c29880030e12 0x9c32d863709fa)))) (q (q (q (w 0x22bc20787a88033 0x9c00c802f0006 0x6632d863709fa 0xbe4209819d0461) (w 0xab448681c1112a 0x226c50f8b7509da 0x641bc89b3143a 0x8c02d8015004e)) (q (w 0x560008057000a 0x1bba00cc0270055 0xa8c35581f11142 0x1a1c09381230cce) (w 0x9c00186e106f2 0x15342d180190dd6 0x54000800500b6 0x49c040401980ae))) (q (q (w 0xc370822f0d0e 0x250c30d8023004e 0x1ba402d86e71156 0x15c00080150032) (w 0xd3c20b4001800a 0x6609d82b2802b 0x484157817f0089 0x672011c269003f)) (q (w 0x984159822d029e 0x1c2a014c007004b 0x21ac3818605187a 0x256c517402b8e0e) (w 0xc5442e89630b6e 0x21da017c8b9102a 0x4f40a840238046 0x14c3a540338552))))) (q (q (q (q (w 0xd600287550e8e 0xe608d80850411 0xcc3b781f3003d 0x4002874f04d2) (w 0x17a200fc035065a 0x401a801f18b6 0xd6194874a803f 0xd43e088370871)) (q (w 0x19b201ac81510ba 0x1a3c3a5811b06ce 0x7c07580350eaa 0x94a00fc001000a) (w 0x7c002896304d2 0x233a01ac01f0ece 0x244c028843102aa 0xd406681130772))) (q (q (w 0xd600f8001000a 0xca2021c52306d9 0x24c548811b1212 0x1144078020808b) (w 0x14c4098801d0a46 0xbc2ff85a30c52 0x1440a854d1036 0xd4075801f01a2)) (q (w 0x20dc213401d8002 0x1f3c38c87c10f66 0x3ac068801d0f46 0xd407780430026) (w 0x10c0138001003e 0x400f803501de 0x14f425584688027 0xd3c55882791142)))) (q (q (q (w 0x206c32588b90b22 0x6401c868e803b 0x133a00fc0050002 0xf9c260846d135a) (w 0x46c3ab40218026 0x84244402f8d1e 0x205442e802f07ce 0x1401280130002)) (q (w 0x1e3a5801f000e 0x1a012c75714c1 0x112c1f3402f85e6 0x205442e8025006b) (w 0x401780cd0772 0x5a012c0070026 0x4012803511d6 0x1e62012c0070026))) (q (q (w 0xbe291800303be 0xd6c33d89350ce9 0x196c31b854301ba 0x18dc2a1842503be) (w 0x14440a865b0bc6 0xee41308113042e 0x14291802f019a 0x1e00380250002)) (q (w 0x2e6c1bb82690d61 0x1cd408980750546 0x64002854d0b8a 0x660008013000e) (w 0x1d2c3ac82190e91 0x4c24884d70e9a 0x56c35840198032 0x9460a874a804b)))))) (q (q (q (q (w 0xd3c096881510ba 0x31401881c7097a 0x400c8acb0bd2 0x75200cc013000e) (w 0x1403a811313ee 0x13e40ce8120804b 0x140128b9b04d2 0x171400980070002)) (q (w 0x982012c0190a9a 0xbe00c800513ee 0x140088c450065 0xb60f8802c8023) (w 0x8c10b81f102f1 0x1d432d863704c2 0x44c03a80110226 0x40028025005e))) (q (q (w 0xa400c8007065a 0x10a00cc0050032 0x2fa2011c0010196 0x5fc29188cf0006) (w 0xbbc028807502d2 0x400280230226 0x6453680070032 0x1d2a001c001000e)) (q (w 0xc7400b40078042 0xc07580d1000e 0xf0c35e40078002 0x15f43d487050f6e) (w 0x1c02380199172 0x4c32d863709fa 0x400180eb01a2 0x1d240d98752800f)))) (q (w 0x17fc3a587470d66 0x1c06880eb102a 0x72003c0010006 0x20fc5488b850236) (w 0x1401a88b9002e 0x400180eb0026 0x17800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13020414067),(1,123158322692211),(2,1589294),(3,1008919579249262707),(4,9334876754598251790471),(6,72544035498874966362636335),(8,7158030335215934685262),(9,131956429308019),(10,128107131314224),(11,1058469071560392819),(12,9298167905235770310682),(13,8301962662113308622895),(15,7600932356761939132531),(19,13893034119),(21,106394770366087586685010054),(22,916146359717779714710081773615),(26,1139543212648153271),(27,673519173131888763813731860486),(30,138553566085168),(31,9334872249898978459763),(35,76473450479741192593694835),(42,16913268918),(66,927820697673187375),(76,911161349783889534680591474722),(90,12148170866),(99,12766155792745118089331),(115,270241818246070289),(117,10671595675),(119,10671579283),(125,927827294809759832),(130,716125673106317391),(132,157232243359758),(134,481941791085027342),(135,111230030877612750159036477),(139,12617924778),(144,12617859226),(151,11476811910),(157,106664104706182),(159,123157517402209),(160,222108060057634),(173,16980091037),(180,11946770586),(182,6973693518109889052719),(184,450385803542257681),(189,1053968764427460658),(192,104580717481811493629198362),(194,1342130966025822218),(206,128654404575279),(211,87421577379930),(212,1360130521329647633),(214,8634008572234921304207),(215,37782621590116058593206306),(218,1020100374992774985571289522205),(222,139103321907373),(234,1139539360531824687),(241,1925315),(245,7600761183138633859098),(258,1085494517749325870),(270,15772180526),(283,1892466),(291,4575242923780763566108),(297,873801694085070982),(303,1135006074090520730),(319,139099630723229),(332,1892547),(344,123708145270862),(349,4612203991214515150879),(350,93469830922286),(369,139104395952301),(375,106664910282886),(378,113812541005870),(383,13960339651),(391,93468824289326),(402,1139527816330846322),(405,222109200908327),(409,1085462629361762350),(410,1085497266461343889),(414,1085460978416599086),(449,68009678128033873506197519),(459,67705601940169451757068314),(475,1053956125950001294),(477,3858174576816157536475397603896128374485172230),(478,100065826971676),(482,56630151036942),(488,113813011087375),(489,15100985501),(530,12323479009999991726094),(536,131951059501103),(540,193520556802128),(542,12322906976431257542670),(568,927848736225615887),(569,1499250),(571,9335137998011993661554),(585,1085460979356147758),(600,1085481322737287215),(607,626470506330017338876505251887),(615,794704),(618,1139543211641512051),(620,8634085146068742012954),(628,113809185431598),(638,24831221861),(658,15436529779),(665,4169414546461900922894),(673,111834272426520866441510962),(678,432),(682,213311967035426),(686,1085484072456282306),(690,3318025),(693,3481873),(694,3514641),(695,129206442188970),(702,63228093358106),(712,6510313552),(715,3186987),(720,3481903),(721,3547439),(737,436899747295887408),(738,3547457),(739,1139531664151781490),(743,1824012830304206920),(753,3514703),(756,932332544376094855),(767,3514715),(770,131951194325104),(779,3449191),(794,4575306002766809038945),(795,3449203),(813,420),(816,481941791085035599),(837,10201743494),(841,68725987041360),(842,76473450457213299792085186),(851,123707273191440),(882,98967590600871),(905,481935743771099215),(920,1139543212648169641),(960,8302025741649512562847),(986,15975330753636013957137),(1034,428),(1036,2080555022),(1037,413),(1040,6510280784),(1047,62129319837744),(1055,6510313560),(1058,13208386732862775025743),(1063,1771099123350428139534),(1070,3514721),(1083,491568),(1084,15033876569),(1089,9335115465721481019580),(1104,8389001245),(1117,1040445877024571527),(1127,26391433527310),(1161,131951059410991),(1163,13577366650333239574576),(1167,123160135016604),(1169,819734300173000719),(1188,68725987041368),(1191,100067639132328),(1193,113813011087441),(1201,7583793199),(1208,12322934004627232383050),(1233,76473450479741192996667580),(1269,1288079523287638030),(1323,138548934877277),(1358,927841589400035343),(1381,1085481323139948679),(1388,824246153319178382),(1412,792726998207307791),(1432,1008892088236949597),(1436,1085481323140030609),(1444,508963388043436046),(1456,23623114844),(1457,83572547788847),(1468,287),(1485,1441251945980854319),(1508,1558308699096301594),(1527,93469629595694),(1538,107212048482320),(1554,369),(1562,43433863667738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2578003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x10e42be810503d5 0x7640a885d09b2 0x1b401d820b0129 0x133c1a7843301f6) (w 0x67400484d5009e 0xfa40c08a5705c6 0x20542ff80c7003a 0x4c0028007002e)) (q (w 0x400180eb01a2 0xdf41348b9a800f 0x11c26088bb1106 0x403d8acb000a) (w 0xb441b883b6802f 0x171400b85251176 0x64000807b0a9a 0x17fc31b80c709fa))) (q (q (w 0x34400988150cb6 0x1c000800301d6 0x9c1cb81a68027 0x3ac07780070026) (w 0xe000800301a2 0x44a003c001023e 0x4ec0b440138036 0x214089401785de)) (q (w 0x7c00380170196 0x233a00cc001000a 0x5b412f84bf1226 0x464065817f00a2) (w 0x94c00b816915b2 0x6408f868f05de 0x5e0018001000a 0x228200cc02d10ed)))) (q (q (q (w 0x6e354868516c6 0x1a3c34580cb0025 0x4e0018001000a 0x4c08f832d0021) (w 0x2b62008c0010006 0x4c3478011035a 0x15ba008c001002e 0xd448988cf02fe)) (q (w 0x47c00d811300a2 0x1a3c06681190bd2 0x1400080030022 0x48413480188023) (w 0x7540ce82170a46 0x6c32d8637037a 0x47c34781190022 0x4740018001000a))) (q (q (w 0x10c2008c0030002 0xd440d8629021e 0x14298868f0a46 0x1c00d80070922) (w 0x400880eb000a 0x5e077868a8027 0x173a00cc0010022 0xcac1ab83530a1e)) (q (w 0x6a40eb8425034a 0x85c2a1817b00be 0x198c0f8828f0486 0x17142d1863709fa) (w 0x20542a6865b0bc6 0x33400481650a46 0x1a3c0de819d0032 0x1c00280130006))))) (q (q (q (q (w 0x3ac00d40098002 0x4400280070012 0x4001811d0002 0x5c013868e800f) (w 0x47400080070022 0x11cc000c0010006 0x1e00082368007 0x2600084730d1d)) (q (w 0x32008c7b50cd9 0x14c400380050922 0x258c1af81ae801b 0x252434983cf079a) (w 0x1d343a587490eb2 0x1d5400680050de6 0xf12006c00108e6 0x21e441f8c3507ba))) (q (q (w 0x1d243a88747153a 0x4e00380050e96 0x170c4a781a1048d 0x15242ae83e90e62) (w 0x1acc23b815b064a 0x1bcc26085310002 0x247c2a440178e9a 0xfc42e182691346)) (q (w 0x1c260801701ee 0x5e43c87490e96 0x7b40f883350cd9 0x13040028013002e) (w 0xc02a86d5001a 0xb5c0208036801b 0x165c4d18159030a 0x15543aa81d70aca)))) (q (q (q (w 0x2642b585a10282 0x18cc2c0826904ea 0x1ed44f580e7109e 0x49c336892303e2) (w 0x1bcc24880090a62 0x35400287510e9a 0x1a9a009c3d30d66 0x1d24009803d03e2)) (q (w 0x240008005046e 0x423986d5001a 0x2a740868746801b 0x1a5459c894e8027) (w 0xd3c17185c7064a 0x4c0ad875507d2 0x4fc31a8b61099e 0x5c440d866d0c0e))) (q (q (w 0x1d2c3a987490ea2 0x429886f30e9a 0x1e003800d000a 0x19b41e781b50779) (w 0x1d643a481711292 0x206c379874d0e96 0x1b540048005000e 0x1d3400840078006)) (q (w 0x49c2a680050de6 0xc36a80070012 0x1608a80088007 0xc002813f0e95) (w 0x11cc0018009023a 0xe15080018002 0x2002c00b0001 0xa6c0004007854e)))))) (q (q (q (q (q (w 0x2e15580008013 0x2006c00f0001 0x1bec000400f853a 0x4e3bf80008023) (w 0x5e002800d025d 0x14ca00cc2990001 0x181423880110026 0x3400080050db6)) (q (w 0x760f180008037 0x1dec00fc11f1809 0xac13f8b308043 0x211423940238b22) (w 0x1e2432d86170e8a 0x18143b9801b043a 0x3400080190f0a 0xd64011401b800a))) (q (q (w 0x6c40a885d0ef6 0x1400b87730c0a 0x7a011c001001a 0xe0c00280011692) (w 0x1e1430287730046 0x34002801b0032 0xd74010401f8002 0xbdc33085e312e2)) (q (w 0x7c10e8789102a 0x643c2801b0eee 0x400287730c0a 0xcf46024019801a) (w 0x643b9805100ba 0x6e00b80050002 0xbdc1e282990f09 0x743c484710eee)))) (q (q (q (w 0xfa00fc0010ee6 0xaec5e4879501a2 0x1e141028523046e 0xbdc21e83c5069e) (w 0x20542f185ff0eee 0x1e2436d801f0036 0x5c3b98019003a 0x9fc3ca401b8002)) (q (w 0x2d844a4801f9662 0x205442e801b0eee 0x400b877b0792 0x1e02010c00d000a) (w 0x8dc1ca871307d2 0x10f41a783c50f0a 0x178c00d877705ee 0x1dcc00e8789102a))) (q (q (w 0x400580070042 0x6c0108383000f 0x2d2005c00d000a 0xc3c08b80d11792) (w 0x7b4372887704d2 0x2c2419982bd17de 0x20542ff800700a2 0xbdc0058493180a)) (q (w 0x743c4801b0eee 0x400b87730032 0x2e1968007800a 0x4c00085330db5) (w 0x12c400040198022 0x64302401b800e 0xf44002800d0036 0x660078009000e))))) (q (q (q (q (w 0x1ddc349801f0b21 0x3400280170ef6 0xd3c17f400d8002 0x640008007001a) (w 0x11e400a8344801b 0x6408f8c0503ea 0x1c007800d0562 0x2c00080030012)) (q (w 0x254c4174003800a 0x75c0ab80030f0a 0x30140fa854d0b46 0x341588019023e) (w 0x40048007001e 0x1c1e880050016 0x1a001c00f0012 0x16001800105ea))) (q (q (w 0x3c004834d000d 0x1c0048344801b 0x1b6c0004009801e 0x1e240004005800a) (w 0x144006400f803a 0x1c00184e8802b 0xd3c0044003801a 0xc3388000800f)) (q (w 0x2ec1da83ba8007 0x17fc1e38777017a 0x205441085911032 0x3c00280110ef6) (w 0x1c00a80010026 0x2c15880008013 0x15b440a40018012 0x40fd80028013)))) (q (q (w 0x2de408480048017 0x1c0464005802a 0xe0048003002a 0x3c61289170001) (w 0x441234001800e 0xc0d880f90026 0x1400588770002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h43 h55 h59 h60 h61 h69 h80 h95 h96 h107 h109 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2578003 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1212,Z2344,Z3741⟩,⟨(R Z347 u69 69),Z1534,(R u60 Z2664 60),Z3915⟩,⟨(R u80 Z701 80),Z1875,(R (R Z2935 u59 59) u61 61),Z3993⟩,⟨Z1025,Z2054,Z3464,Z4090⟩⟩,⟨⟨(R u1 Z104 1),Z1264,(R u63 Z2390 63),Z3813⟩,⟨(R u1 Z423 1),(R u98 (R u65 Z1695 65) 98),Z2736,(R Z3934 u12 12)⟩,⟨(R u80 Z814 80),(R u98 Z1937 98),(R u127 (R u123 Z3057 123) 127),Z4015⟩,⟨Z1076,Z2117,Z3540,Z4109⟩⟩,⟨⟨(R u1 Z200 1),(R u123 Z1387 123),(R (R Z2482 u111 111) u128 128),Z3858⟩,⟨Z539,(R u43 Z1763 43),Z2781,Z3953⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),Z1988,Z3223,(R Z4034 u27 27)⟩,⟨(R u82 Z1115 82),Z2223,Z3617,Z4137⟩⟩,⟨⟨Z314,(R (R Z1496 u95 95) u125 125),Z2594,Z3886⟩,⟨Z634,(R u34 Z1814 34),(R (R Z2881 u55 55) u64 64),Z3972⟩,⟨Z949,Z2026,Z3339,(R Z4055 u109 109)⟩,⟨Z1167,(R Z2297 u61 61),Z3684,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1224,Z2354,Z3759⟩,⟨Z363,Z1546,(R Z2694 u124 124),(R Z3920 u12 12)⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z1903 u69 69) u109 109),(R u123 Z2953 123),Z3999⟩,⟨Z1039,Z2060,Z3489,Z4094⟩⟩,⟨⟨(R u65 Z125 65),Z1274,(R u63 Z2398 63),Z3826⟩,⟨(R u65 Z440 65),(R u98 Z1731 98),(R (R Z2752 u119 119) u125 125),(R Z3939 u12 12)⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1948 98),(R u60 (R u28 Z3086 28) 60),Z4020⟩,⟨(R u18 Z1083 18),(R u34 Z2132 34),Z3559,(R Z4124 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),Z1455,Z2512,Z3868⟩,⟨Z546,Z1769,Z2788,Z3957⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R (R Z4040 u27 27) u109 109)⟩,⟨Z1129,(R u60 (R u43 Z2229 43) 60),Z3632,Z4142⟩⟩,⟨⟨Z320,Z1500,(R (R Z2619 u55 55) u59 59),Z3899⟩,⟨Z645,(R u98 Z1829 98),Z2901,Z3976⟩,⟨Z961,Z2033,Z3392,Z4059⟩,⟨(R (R Z1180 u95 95) u119 119),Z2329,Z3691,Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1232 u96 96),Z2370,Z3764⟩,⟨(R u80 Z387 80),Z1659,Z2700,(R Z3924 u12 12)⟩,⟨Z761,(R u34 Z1911 34),(R Z2990 u26 26),Z4005⟩,⟨Z1048,(R u43 Z2067 43),Z3496,Z4098⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),Z2435,Z3831⟩,⟨Z455,(R u98 Z1737 98),Z2757,Z3943⟩,⟨(R u18 (R u1 Z833 1) 18),Z1962,Z3177,Z4025⟩,⟨(R u18 Z1093 18),(R u98 Z2157 98),Z3591,(R Z4128 u109 109)⟩⟩,⟨⟨Z300,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨Z618,Z1791,Z2802,Z3962⟩,⟨(R u82 Z912 82),Z2013,Z3318,(R Z4044 u27 27)⟩,⟨Z1141,Z2262,Z3639,Z4146⟩⟩,⟨⟨Z333,Z1509,(R u123 Z2629 123),Z3905⟩,⟨(R (R Z666 u69 69) u109 109),Z1852,(R (R Z2909 u119 119) u128 128),Z3981⟩,⟨(R u82 Z997 82),Z2040,Z3445,Z4064⟩,⟨(R u32 Z1190 32),Z2333,Z3716,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,(R Z2377 u109 109),Z3789⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),(R (R Z3930 u12 12) u109 109)⟩,⟨(R u80 Z807 80),(R u34 Z1922 34),(R Z3012 u124 124),Z4009⟩,⟨Z1064,(R u43 Z2080 43),Z3521,Z4105⟩⟩,⟨⟨Z172,(R Z1337 u92 92),(R (R Z2459 u16 16) u64 64),Z3841⟩,⟨Z512,Z1746,Z2768,Z3948⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),(R (R Z3199 u61 61) u64 64),Z4029⟩,⟨(R u82 Z1107 82),(R (R u43 Z2191 43) u59 59),Z3613,Z4133⟩⟩,⟨⟨Z307,Z1481,(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨Z630,(R u34 Z1800 34),Z2871,Z3967⟩,⟨Z936,Z2019,Z3327,(R Z4049 u27 27)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2281,Z3665,Z4152⟩⟩,⟨⟨Z343,(R u32 Z1516 32),(R Z2643 u119 119),Z3911⟩,⟨Z679,Z1867,Z2920,Z3986⟩,⟨(R u82 Z1009 82),Z2045,Z3458,Z4085⟩,⟨(R u32 Z1197 32),Z2339,Z3733,(R u32 Z1197 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1214,Z2345,Z3745⟩,⟨(R Z348 u69 69),Z1535,Z2679,Z3917⟩,⟨Z724,Z1877,(R (R Z2938 u59 59) u61 61),Z3994⟩,⟨Z1027,Z2055,Z3465,Z4091⟩⟩,⟨⟨(R u65 Z115 65),Z1267,(R u63 Z2392 63),Z3816⟩,⟨(R u1 Z424 1),(R u34 Z1720 34),(R (R Z2747 u119 119) u125 125),(R Z3935 u12 12)⟩,⟨(R u80 Z816 80),(R u98 Z1938 98),(R u127 (R u123 Z3062 123) 127),Z4016⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),Z3543,Z4110⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1388 u92 92) u95 95),Z2488,Z3860⟩,⟨Z541,(R u43 Z1764 43),Z2782,Z3954⟩,⟨(R u82 Z901 82),Z1991,(R (R Z3224 u125 125) u128 128),(R Z4036 u27 27)⟩,⟨(R u82 Z1119 82),(R u43 Z2224 43),Z3618,Z4138⟩⟩,⟨⟨Z315,(R (R Z1497 u95 95) u125 125),Z2598,(R Z3895 u12 12)⟩,⟨Z637,(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64),Z3973⟩,⟨Z950,Z2028,Z3341,Z4056⟩,⟨(R Z1176 u95 95),(R Z2299 u61 61),Z3686,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1227,Z2367,Z3760⟩,⟨(R Z374 u16 16),(R Z1552 u96 96),(R Z2695 u124 124),(R Z3921 u12 12)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z1904 u69 69) u109 109),Z2965,Z4000⟩,⟨Z1043,Z2063,Z3491,Z4095⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R u63 (R u43 Z2399 43) 63),Z3827⟩,⟨(R u65 Z443 65),(R u98 Z1732 98),Z2753,Z3940⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1950 98),(R u60 (R u28 Z3087 28) 60),Z4021⟩,⟨(R u18 Z1087 18),(R u34 Z2134 34),Z3560,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),Z1464,Z2538,Z3873⟩,⟨Z550,Z1778,Z2793,Z3958⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R Z3228 u125 125),(R Z4041 u27 27)⟩,⟨Z1130,(R u60 (R u43 Z2231 43) 60),Z3633,Z4143⟩⟩,⟨⟨Z323,(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3900⟩,⟨Z647,(R u98 Z1836 98),Z2904,Z3977⟩,⟨Z962,Z2034,Z3395,Z4060⟩,⟨(R (R Z1181 u95 95) u119 119),Z2330,Z3692,Z4164⟩⟩⟩,⟨⟨⟨Z88,(R Z1233 u96 96),Z2371,Z3773⟩,⟨(R u80 Z399 80),(R u34 (R u1 Z1663 1) 34),Z2706,(R Z3926 u12 12)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1916 34),Z2997,Z4006⟩,⟨Z1051,Z2070,Z3498,Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),Z2446,Z3832⟩,⟨Z486,(R u98 Z1739 98),Z2761,(R Z3944 u27 27)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1965,Z3194,Z4026⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3595,(R Z4129 u109 109)⟩⟩,⟨⟨Z302,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨Z621,(R Z1794 u107 107),Z2804,Z3963⟩,⟨(R u82 Z914 82),Z2015,Z3321,(R Z4045 u27 27)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2267,Z3641,Z4147⟩⟩,⟨⟨Z334,Z1510,Z2630,Z3906⟩,⟨(R (R Z668 u69 69) u109 109),Z1854,(R (R Z2910 u119 119) u128 128),(R Z3983 u27 27)⟩,⟨(R u82 Z999 82),Z2041,Z3451,Z4080⟩,⟨(R u32 Z1191 32),Z2335,Z3718,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1256 u26 26) u27 27),(R Z2380 u109 109),Z3803⟩,⟨(R u1 Z417 1),(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u55 55) u61 61),(R Z3931 u12 12)⟩,⟨(R u80 Z808 80),(R u34 Z1924 34),(R Z3013 u124 124),Z4010⟩,⟨(R Z1070 u69 69),Z2083,Z3524,Z4106⟩⟩,⟨⟨Z173,Z1381,(R (R Z2460 u16 16) u64 64),Z3848⟩,⟨(R u43 Z525 43),(R u43 Z1751 43),Z2776,Z3949⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u55 55),(R (R Z3200 u61 61) u64 64),Z4030⟩,⟨(R u82 Z1108 82),(R (R u43 Z2193 43) u59 59),Z3614,Z4134⟩⟩,⟨⟨Z308,Z1490,(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨Z631,(R u34 Z1801 34),Z2872,Z3968⟩,⟨(R (R Z938 u20 20) u27 27),Z2020,Z3328,Z4051⟩,⟨Z1156,Z2283,Z3668,Z4153⟩⟩,⟨⟨Z344,(R Z1525 u26 26),Z2647,Z3912⟩,⟨(R Z694 u16 16),Z1868,Z2922,Z3990⟩,⟨(R u82 Z1012 82),Z2046,Z3460,Z4086⟩,⟨(R u32 Z1202 32),Z2341,Z3735,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1215,Z2348,Z3756⟩,⟨(R Z349 u69 69),Z1536,Z2680,(R Z3918 u12 12)⟩,⟨Z735,Z1881,(R u123 Z2940 123),(R Z3997 u109 109)⟩,⟨Z1032,Z2056,Z3467,Z4092⟩⟩,⟨⟨(R u65 Z117 65),Z1268,(R u63 (R u43 Z2394 43) 63),Z3817⟩,⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),(R Z3936 u12 12)⟩,⟨(R u80 Z818 80),(R u98 Z1942 98),(R (R u123 (R Z3068 u107 107) 123) u124 124),(R Z4017 u27 27)⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3550,Z4111⟩⟩,⟨⟨(R u1 Z206 1),Z1447,Z2499,Z3861⟩,⟨Z543,Z1765,Z2783,Z3955⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R Z4037 u27 27)⟩,⟨(R u82 Z1120 82),(R u60 (R u43 Z2226 43) 60),Z3619,Z4140⟩⟩,⟨⟨Z317,(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨Z638,(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64),Z3974⟩,⟨Z951,Z2029,Z3357,Z4057⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2300 u61 61),Z3689,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1229 u96 96),Z2368,Z3762⟩,⟨(R Z377 u16 16),(R u32 (R u28 Z1617 28) 32),(R Z2697 u124 124),(R Z3922 u12 12)⟩,⟨(R Z750 u31 31),(R u34 Z1906 34),(R u60 Z2966 60),Z4002⟩,⟨Z1044,Z2064,Z3493,Z4096⟩⟩,⟨⟨(R u65 Z127 65),Z1285,(R u63 (R u43 Z2401 43) 63),Z3829⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),Z2755,Z3941⟩,⟨(R (R u80 Z829 80) u96 96),Z1958,(R u60 (R u28 Z3091 28) 60),Z4022⟩,⟨(R u18 Z1088 18),(R u34 Z2137 34),Z3561,(R Z4126 u109 109)⟩⟩,⟨⟨Z262,(R (R Z1469 u31 31) u61 61),Z2539,Z3874⟩,⟨Z555,Z1779,Z2794,Z3960⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4042 u27 27)⟩,⟨Z1132,(R u60 Z2235 60),Z3635,Z4144⟩⟩,⟨⟨Z331,(R u32 Z1503 32),(R u123 Z2622 123),(R Z3901 u27 27)⟩,⟨Z650,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3978⟩,⟨Z966,Z2037,Z3397,Z4061⟩,⟨Z1182,Z2331,Z3696,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1234 u96 96),Z2374,Z3774⟩,⟨Z402,(R u34 (R u1 Z1666 1) 34),Z2710,(R Z3927 u12 12)⟩,⟨(R u80 Z804 80),(R u34 Z1917 34),Z2998,Z4007⟩,⟨Z1053,(R u43 Z2076 43),Z3500,Z4102⟩⟩,⟨⟨Z139,(R u82 Z1331 82),(R Z2456 u64 64),Z3835⟩,⟨Z488,(R u98 Z1740 98),Z2762,Z3945⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,Z3197,Z4027⟩,⟨(R u18 Z1095 18),(R u43 Z2174 43),Z3596,(R Z4130 u109 109)⟩⟩,⟨⟨Z303,Z1478,(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨Z622,(R Z1796 u107 107),Z2805,(R Z3964 u27 27)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3323,(R Z4046 u27 27)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2270 u107 107) u124 124),Z3642,Z4148⟩⟩,⟨⟨Z335,(R u32 Z1514 32),(R u123 Z2635 123),(R Z3908 u109 109)⟩,⟨(R (R Z669 u69 69) u109 109),Z1860,(R Z2911 u128 128),(R Z3984 u27 27)⟩,⟨(R u82 Z1000 82),Z2042,Z3452,(R Z4083 u109 109)⟩,⟨Z1192,Z2336,Z3719,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1259 u26 26) u27 27),(R u63 Z2385 63),Z3806⟩,⟨(R u1 Z420 1),(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u55 55) u61 61),(R Z3932 u12 12)⟩,⟨(R u80 Z810 80),(R u98 Z1932 98),(R Z3015 u124 124),Z4011⟩,⟨(R Z1072 u69 69),Z2089,Z3525,Z4107⟩⟩,⟨⟨(R Z190 u66 66),(R u123 Z1382 123),(R u80 Z2476 80),Z3849⟩,⟨(R u43 Z530 43),Z1752,Z2778,(R Z3951 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),(R (R Z3201 u61 61) u64 64),Z4031⟩,⟨(R u82 Z1109 82),(R (R u43 Z2195 43) u59 59),Z3615,Z4135⟩⟩,⟨⟨Z309,(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨Z632,(R u34 Z1810 34),Z2875,Z3969⟩,⟨(R (R Z941 u20 20) u27 27),Z2021,Z3335,Z4052⟩,⟨Z1158,Z2285,Z3670,Z4154⟩⟩,⟨⟨Z345,Z1532,(R u60 Z2652 60),Z3913⟩,⟨(R Z695 u16 16),Z1872,(R (R Z2933 u59 59) u61 61),Z3991⟩,⟨(R Z1021 u92 92),Z2047,Z3462,Z4088⟩,⟨(R Z1205 u20 20),Z2342,Z3738,(R Z1205 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1218,Z2349,Z3758⟩,⟨Z353,Z1545,Z2692,(R Z3919 u12 12)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1900 u69 69) u109 109),(R u123 Z2942 123),(R Z3998 u109 109)⟩,⟨Z1038,Z2057,Z3488,Z4093⟩⟩,⟨⟨(R u65 Z118 65),Z1273,(R u63 Z2396 63),Z3823⟩,⟨(R u65 Z437 65),(R u98 Z1730 98),(R (R Z2750 u119 119) u125 125),(R Z3937 u12 12)⟩,⟨(R u80 Z821 80),(R u98 Z1943 98),(R u60 Z3085 60),Z4018⟩,⟨(R u18 Z1082 18),(R u34 Z2128 34),Z3553,Z4113⟩⟩,⟨⟨(R u1 Z207 1),Z1452,Z2511,Z3866⟩,⟨Z544,(R u43 Z1766 43),Z2787,Z3956⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128),(R Z4038 u27 27)⟩,⟨(R u82 Z1121 82),(R u43 Z2228 43),Z3620,Z4141⟩⟩,⟨⟨Z318,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3897⟩,⟨Z639,(R u98 Z1828 98),Z2897,Z3975⟩,⟨Z960,Z2031,Z3385,Z4058⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2302 u61 61),Z3690,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1230 u96 96),Z2369,Z3763⟩,⟨(R Z378 u16 16),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R Z2699 u124 124),(R (R Z3923 u12 12) u27 27)⟩,⟨(R u80 Z752 80),(R u34 Z1910 34),(R u60 Z2968 60),Z4003⟩,⟨Z1046,(R u43 Z2065 43),Z3495,Z4097⟩⟩,⟨⟨(R u65 Z128 65),Z1286,(R u63 Z2402 63),Z3830⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2756,Z3942⟩,⟨Z830,Z1959,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4024 u109 109)⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),Z3589,(R Z4127 u109 109)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1470 u31 31) u61 61),Z2541,Z3875⟩,⟨(R Z615 u92 92),Z1782,Z2799,Z3961⟩,⟨(R u82 Z910 82),Z2011,Z3317,(R Z4043 u27 27)⟩,⟨Z1135,(R u60 Z2240 60),Z3637,Z4145⟩⟩,⟨⟨Z332,(R u32 Z1504 32),(R u123 Z2628 123),Z3902⟩,⟨Z656,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z3980⟩,⟨Z967,Z2039,Z3422,Z4062⟩,⟨(R u32 Z1184 32),Z2332,Z3703,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,Z2375,Z3787⟩,⟨Z406,(R u34 (R u1 Z1668 1) 34),Z2719,(R Z3928 u12 12)⟩,⟨(R u80 Z805 80),(R u34 Z1918 34),Z3010,Z4008⟩,⟨Z1058,(R u43 Z2077 43),Z3517,(R Z4104 u109 109)⟩⟩,⟨⟨(R (R (R Z165 u2 2) u12 12) u20 20),(R u82 Z1332 82),(R (R Z2458 u16 16) u64 64),Z3837⟩,⟨Z501,(R u98 (R Z1745 u66 66) 98),Z2767,Z3947⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),(R (R Z3198 u61 61) u64 64),Z4028⟩,⟨(R u82 Z1103 82),(R u43 Z2185 43),Z3602,(R Z4132 u109 109)⟩⟩,⟨⟨Z305,Z1479,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z628,Z1799,Z2859,Z3965⟩,⟨Z917,Z2018,Z3325,(R Z4047 u27 27)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2273 u107 107) u124 124),Z3651,Z4151⟩⟩,⟨⟨Z336,(R u32 Z1515 32),(R u123 Z2640 123),Z3909⟩,⟨Z671,Z1866,Z2912,Z3985⟩,⟨(R u82 Z1008 82),Z2043,Z3456,(R Z4084 u109 109)⟩,⟨(R u32 Z1196 32),Z2337,Z3722,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1262,(R u63 (R u43 Z2388 43) 63),Z3810⟩,⟨(R u1 Z421 1),(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u61 61),(R Z3933 u12 12)⟩,⟨(R u80 Z812 80),(R u98 Z1936 98),(R u127 (R u123 Z3055 123) 127),Z4012⟩,⟨(R Z1074 u69 69),(R (R Z2111 u107 107) u109 109),Z3536,Z4108⟩⟩,⟨⟨(R Z193 u66 66),(R u123 Z1383 123),(R u80 Z2479 80),Z3854⟩,⟨(R (R Z533 u12 12) u27 27),(R u43 Z1754 43),Z2779,Z3952⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,Z3220,Z4033⟩,⟨(R u82 Z1113 82),(R (R u43 Z2196 43) u59 59),Z3616,Z4136⟩⟩,⟨⟨Z310,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨Z633,(R u34 Z1811 34),(R (R Z2880 u55 55) u64 64),(R Z3971 u109 109)⟩,⟨Z948,Z2025,Z3337,Z4053⟩,⟨Z1161,Z2294,Z3680,Z4155⟩⟩,⟨⟨Z346,Z1533,(R u60 Z2655 60),Z3914⟩,⟨(R u80 Z700 80),Z1874,(R (R Z2934 u59 59) u61 61),Z3992⟩,⟨Z1023,Z2051,Z3463,Z4089⟩,⟨Z1211,Z2343,Z3739,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
