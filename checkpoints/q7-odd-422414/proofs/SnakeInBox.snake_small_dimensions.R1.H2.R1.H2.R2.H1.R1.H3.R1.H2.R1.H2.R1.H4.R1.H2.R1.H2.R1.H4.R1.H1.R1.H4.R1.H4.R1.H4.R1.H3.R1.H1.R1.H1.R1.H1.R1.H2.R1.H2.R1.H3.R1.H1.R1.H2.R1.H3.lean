import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2564117 : Store4 := (node (node (node (node (node (lf 90119) (lf 56630151028807) (lf 7047274537) (lf 113259898847256)) (node (lf 1253401) (lf 12322848423038629232654) (lf 1693419988130267224) (lf 133052584837166)) (node (lf 127005875314855) (lf 52232641470535) (lf 3359031) (lf 15435874405)) (node (lf 16308936883) (lf 6241869901) (lf 3342697) (lf 16308936883))) (node (node (lf 1171471) (lf 5973352521) (lf 1630362445917274154) (lf 13825704014)) (node (lf 14698373275) (lf 6510223437) (lf 3129438) (lf 14362820694)) (node (lf 15637815465) (lf 53332287348809) (lf 3195205) (lf 15637815465)) (node (lf 1396146124410372118) (lf 6376054863) (lf 3424627) (lf 1396146124410372118))) (node (node (lf 95668115996815) (lf 58829174300683) (lf 7315529777) (lf 117658348077086)) (node (lf 15100797073) (lf 63228026216531) (lf 3547567) (lf 16241279043)) (node (lf 15906218125) (lf 123709622509721) (lf 3539279) (lf 15906218125)) (node (lf 66524279021593) (lf 106994141352965631956762658) (lf 3416479) (lf 66524279021593))) (node (node (lf 30238650343447) (lf 7315529805) (lf 134156727894194) (lf 1876003)) (node (lf 1482925) (lf 6241853525) (lf 3326245) (lf 128657222615126)) (node (lf 3288719401) (lf 12765570287955625000986) (lf 3440993) (lf 3288719401)) (node (lf 21475295280) (lf 57731273482311) (lf 117657408552976) (lf 21475295280)))) (node (node (node (lf 2617368583) (lf 98531217785703672605851654) (lf 8121032745) (lf 10201374744)) (node (lf 1269787) (lf 936862535504150670) (lf 16712114409) (lf 113261912113206)) (node (lf 126456052383911) (lf 12617996333166656798742) (lf 3522871) (lf 16241279077)) (node (lf 16308986035) (lf 123709890977997) (lf 3457387) (lf 16308986035))) (node (node (lf 43432789811215) (lf 14564270279) (lf 129207851638955) (lf 1278053)) (node (lf 1288081172555055126) (lf 123709085573325) (lf 3187075) (lf 1876154)) (node (lf 58827026554891) (lf 66526426882073) (lf 3342661) (lf 58827026554891)) (node (lf 101167352135830) (lf 53332555800657) (lf 3252619) (lf 101167352135830))) (node (node (lf 10035389090457605750792) (lf 99740291233316286277107722) (lf 202317387923504) (lf 15369224222)) (node (lf 15100747921) (lf 133605092925651) (lf 3490073) (lf 123159127523406)) (node (lf 25841409253391) (lf 136904298930389) (lf 3342675) (lf 25841409253391)) (node (lf 136901614297257) (lf 133056343867619) (lf 3408255) (lf 136901614297257))) (node (node (lf 47830836371463) (lf 15906480331) (lf 2007157) (lf 16643981347)) (node (lf 1368103) (lf 14832804051) (lf 3162411) (lf 14630559834)) (node (lf 401449) (lf 121510733373595) (lf 3539297) (lf 401449)) (node (lf 811075) (lf 1612345848116297766) (lf 15369109520) (lf 811075)))) (node (node (node (lf 4765048839) (lf 127008023109831) (lf 1049465172316979368) (lf 133051108442136)) (node (lf 102815008792731) (lf 1712209) (lf 16712016089) (lf 12214640694)) (node (lf 3825606697) (lf 118761685926086) (lf 3375425) (lf 128658296356966)) (node (lf 1499191) (lf 123709890863261) (lf 3408241) (lf 1499191))) (node (node (lf 25840603750407) (lf 15638077641) (lf 129758144315562) (lf 16241623154)) (node (lf 10671579279) (lf 123709085573265) (lf 3285391) (lf 16644522104)) (node (lf 129204361732267) (lf 53332287234073) (lf 3342663) (lf 129204361732267)) (node (lf 3825655849) (lf 1585320401457315920) (lf 3449251) (lf 3825655849))) (node (node (lf 1269911) (lf 129207314800843) (lf 63228563054643) (lf 136350046027806)) (node (lf 319523) (lf 16309199059) (lf 3440927) (lf 128656685744206)) (node (lf 1360112928808026126) (lf 9150593986187843141784) (lf 3473751) (lf 1360112928808026126)) (node (lf 102816351084699) (lf 860261) (lf 3539327) (lf 102816351084699))) (node (node (lf 14429659287) (lf 15906611405) (lf 13724918087124272316500) (lf 113261375242286)) (node (lf 56628540203047) (lf 16443482325) (lf 3408175) (lf 133055537627226)) (node (lf 97318323159184) (lf 120960977617050) (lf 3359079) (lf 97318323159184)) (node (lf 1745097) (lf 127558852821190) (lf 136349106503696) (lf 1745097)))) (node (node (node (lf 2885902347) (lf 1646665) (lf 59930564976683) (lf 11678220334)) (node (lf 120409073885339) (lf 5436465225) (lf 7852630109) (lf 133053121708086)) (node (lf 11879653543) (lf 118211594469526) (lf 3506497) (lf 136355146301546)) (node (lf 30239992635415) (lf 6510338079) (lf 3506545) (lf 30239992635415))) (node (node (lf 96217938927759) (lf 58829174317131) (lf 893005) (lf 100066161770526)) (node (lf 10671595665) (lf 1728595) (lf 3416479) (lf 15033172035)) (node (lf 128655344107691) (lf 136903762043093) (lf 3359055) (lf 128655344107691)) (node (lf 66524279136281) (lf 1843409) (lf 3187075) (lf 66524279136281))) (node (node (lf 1728667) (lf 1679437) (lf 1666395090623021106) (lf 13825064995)) (node (lf 160535408869410) (lf 16309248211) (lf 3178789) (lf 123159664394326)) (node (lf 96768768655502) (lf 51133398278171) (lf 3391835) (lf 96768768655502)) (node (lf 12550750362) (lf 1908965) (lf 95667175669776) (lf 12550750362))) (node (node (lf 12282224791) (lf 43435743043599) (lf 1103514964915290292) (lf 11677769774)) (node (lf 88859811084653856798556166) (lf 48934106587207) (lf 3522863) (lf 126458870415456)) (node (lf 102816619602099) (lf 53332555817045) (lf 3506535) (lf 102816619602099)) (node (lf 1876181) (lf 127008761233574) (lf 95667712540696) (lf 1876181))))) (node (node (node (node (lf 1161964990027087878) (lf 56630687948871) (lf 66527500755017) (lf 117657945423896)) (node (lf 48932092846103) (lf 114912858300615) (lf 1693419988130267192) (lf 136351119769646)) (node (lf 127005875364007) (lf 52232641470487) (lf 3408183) (lf 15436914790)) (node (lf 12550856883) (lf 6510321749) (lf 3359083) (lf 12550856883))) (node (node (lf 17043571204107) (lf 7047094345) (lf 1630361895557480490) (lf 14362574934)) (node (lf 990878240020267148) (lf 6510223433) (lf 2040033) (lf 14631256154)) (node (lf 15637881001) (lf 66526963769431) (lf 3227973) (lf 15637881001)) (node (lf 101717107859607) (lf 6376054815) (lf 3277173) (lf 101717107859607))) (node (node (lf 113261375783055) (lf 58829979607051) (lf 7047094321) (lf 119857371365406)) (node (lf 10537345169) (lf 12470404365078758056002) (lf 3383707) (lf 16643981379)) (node (lf 1433647) (lf 136903762043081) (lf 3244369) (lf 1433647)) (node (lf 11511308765289750265880) (lf 106994141370980030466244642) (lf 3441021) (lf 11511308765289750265880))) (node (node (lf 47830836387863) (lf 7315628109) (lf 134156727763122) (lf 15435874339)) (node (lf 1876141) (lf 7852466261) (lf 3162407) (lf 133055269191766)) (node (lf 3288719377) (lf 12765570287955624935450) (lf 3473761) (lf 3288719377)) (node (lf 581699) (lf 57731273482279) (lf 119856431841296) (lf 581699)))) (node (node (node (lf 4764852231) (lf 118211393167559) (lf 108807751456828358694338600) (lf 15369175064)) (node (lf 50029859659787) (lf 114363102478478) (lf 16712114393) (lf 117659958689846)) (node (lf 126456052433063) (lf 12617996332616565440534) (lf 3211577) (lf 16242221170)) (node (lf 12416622771) (lf 123709890977949) (lf 3539307) (lf 12416622771))) (node (node (lf 43433863553039) (lf 15638012103) (lf 129758144512202) (lf 1876124)) (node (lf 1288081172555055118) (lf 114912858316945) (lf 3195139) (lf 15436562534)) (node (lf 1342097980609806346) (lf 66526963769429) (lf 3162439) (lf 1342097980609806346)) (node (lf 101167352037526) (lf 12986944728738600517712) (lf 3375481) (lf 101167352037526))) (node (node (lf 14027202705) (lf 120410416455883) (lf 202317119488048) (lf 126454441230366)) (node (lf 123155906789528) (lf 14430150867) (lf 3244315) (lf 13825253454)) (node (lf 1360113478899417126) (lf 136904298930377) (lf 3359063) (lf 1360113478899417126)) (node (lf 136901614297241) (lf 133056612303075) (lf 3441023) (lf 136901614297241))) (node (node (lf 47832447049751) (lf 13758980237) (lf 8121131123) (lf 100067235512366)) (node (lf 30239724216359) (lf 16443416787) (lf 3309867) (lf 15369715802)) (node (lf 401425) (lf 120410684874907) (lf 3162467) (lf 401425)) (node (lf 696393) (lf 1612345848116068390) (lf 126453501706256) (lf 696393)))) (node (node (node (lf 1812062219) (lf 117661570236615) (lf 1117020815994978472) (lf 136349643374616)) (node (lf 120407194837147) (lf 53331750412365) (lf 16712016057) (lf 15369420854)) (node (lf 3288670217) (lf 118761685926038) (lf 3408193) (lf 133056342933606)) (node (lf 31339772796967) (lf 6510338139) (lf 3441009) (lf 31339772796967))) (node (node (lf 43432789794823) (lf 15638143177) (lf 129207784521898) (lf 16644276344)) (node (lf 10671546511) (lf 123709085556881) (lf 3293443) (lf 13825065027)) (node (lf 129205167038635) (lf 66526963769369) (lf 3162443) (lf 129205167038635)) (node (lf 3825655833) (lf 15101305049) (lf 3473785) (lf 3825655833))) (node (node (lf 1466519) (lf 119860593524939) (lf 1666395641519816786) (lf 11677319203)) (node (lf 352291) (lf 133605361377491) (lf 3473695) (lf 133054732320846)) (node (lf 96218744414351) (lf 9150593986187708924056) (lf 3490135) (lf 96218744414351)) (node (lf 102816283967642) (lf 893029) (lf 83572547584016) (lf 102816283967642))) (node (node (lf 100615985504407) (lf 15906480269) (lf 136905641320661) (lf 117659421818926)) (node (lf 56628003266567) (lf 16443416725) (lf 3440943) (lf 136354072559706)) (node (lf 1466419) (lf 120960977551514) (lf 3408231) (lf 1466419)) (node (lf 1876169) (lf 127558852821158) (lf 10470227992) (lf 1876169)))) (node (node (node (lf 5033385995) (lf 5436416071) (lf 58830516477995) (lf 12215091254)) (node (lf 12550660251) (lf 6510223439) (lf 958573) (lf 136351656640566)) (node (lf 12416524455) (lf 1777753) (lf 3522881) (lf 136355683172466)) (node (lf 1396146674501828646) (lf 6376087639) (lf 3539313) (lf 1396146674501828646))) (node (node (lf 113810124972175) (lf 58829979623499) (lf 130307900154029) (lf 12483543070)) (node (lf 15100797085) (lf 50033618231379) (lf 3449251) (lf 1876035)) (node (lf 11879686315) (lf 119311441764505) (lf 3408207) (lf 11879686315)) (node (lf 3825541145) (lf 1859683) (lf 3219847) (lf 3825541145))) (node (node (lf 1728691) (lf 5436448843) (lf 134706483716307) (lf 14362001443)) (node (lf 1417385) (lf 1744981) (lf 3195173) (lf 14362124374)) (node (lf 96218677297294) (lf 51133398212635) (lf 3490139) (lf 96218677297294)) (node (lf 102816283967642) (lf 1941733) (lf 100065222246416) (lf 102816283967642))) (node (node (lf 14429708439) (lf 12322848423588720623686) (lf 1117027413064843444) (lf 15369355310)) (node (lf 88859811120682653817520134) (lf 52232775721031) (lf 3162419) (lf 128657893703776)) (node (lf 12282405043) (lf 53332555817037) (lf 3539303) (lf 12282405043)) (node (lf 125358554317000) (lf 1908841) (lf 100065759117336) (lf 125358554317000))))) (node (node (node (node (lf 1006706695) (lf 56630151012359) (lf 66527500754985) (lf 119856968712216)) (node (lf 48932092846089) (lf 113813078204559) (lf 1693419988130136120) (lf 12483739702)) (node (lf 100067236446375) (lf 12617996333166656897094) (lf 3424567) (lf 15704342629)) (node (lf 133603213631667) (lf 6510321741) (lf 3391851) (lf 133603213631667))) (node (node (lf 17043571204103) (lf 7047159881) (lf 130307900334283) (lf 14631010394)) (node (lf 1302559) (lf 6510223377) (lf 2031840) (lf 15033909344)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 3260741) (lf 8560118009301034123400)) (node (lf 828762948696850582) (lf 6375989279) (lf 3309941) (lf 828762948696850582))) (node (node (lf 1187857) (lf 99739700883462732043010058) (lf 202317388120144) (lf 123155906297886)) (node (lf 15100780697) (lf 12470512453668838203458) (lf 3244303) (lf 117661569302606)) (node (lf 26941189349415) (lf 119311441666201) (lf 3162451) (lf 26941189349415)) (node (lf 101717107974297) (lf 133606435250403) (lf 3359103) (lf 101717107974297))) (node (node (lf 47832447000599) (lf 14027432139) (lf 1099011914909499570) (lf 15704342563)) (node (lf 1876149) (lf 7852499029) (lf 3309863) (lf 136353804124246)) (node (lf 401455) (lf 12765570287405265141786) (lf 3490145) (lf 401455)) (node (lf 614467) (lf 57731273252903) (lf 123154966773776) (lf 614467)))) (node (node (node (lf 2617434119) (lf 127007486189767) (lf 136904835915977) (lf 126454038577176)) (node (lf 155037179535370) (lf 114363102445710) (lf 16712114361) (lf 119858981978166)) (node (lf 1384489) (lf 119311441748167) (lf 3326265) (lf 16643981413)) (node (lf 16443154611) (lf 121510733455517) (lf 3285391) (lf 16443154611))) (node (node (lf 25840603750411) (lf 13490512009) (lf 129758144512170) (lf 15436316774)) (node (lf 1288081172555022350) (lf 123709085573321) (lf 3227907) (lf 15704997994)) (node (lf 1342130965958639626) (lf 53332287332377) (lf 3211591) (lf 1342130965958639626)) (node (lf 100617260679318) (lf 1585320401457348696) (lf 3408249) (lf 100617260679318))) (node (node (lf 1466517) (lf 129206509478091) (lf 1990771) (lf 128653464518686)) (node (lf 123155906789520) (lf 133605361361107) (lf 3326235) (lf 15369617486)) (node (lf 1360113478899417102) (lf 136904298930329) (lf 3408215) (lf 1360113478899417102)) (node (lf 136901614280857) (lf 1876069) (lf 3473791) (lf 136901614280857))) (node (node (lf 10671562903) (lf 14832771277) (lf 7852679253) (lf 12483674158)) (node (lf 56628003282983) (lf 14832836821) (lf 3326251) (lf 126458467762266)) (node (lf 97318524526737) (lf 120960977617098) (lf 3309923) (lf 97318524526737)) (node (lf 11953940565911115726914) (lf 1612345298024710182) (lf 128652524994576) (lf 11953940565911115726914)))) (node (node (node (lf 2885804043) (lf 126457663258823) (lf 1925227) (lf 10604478494)) (node (lf 12550643867) (lf 5436465229) (lf 16711884985) (lf 126456051843126)) (node (lf 7046832169) (lf 972895731106496662) (lf 3440961) (lf 136354877866086)) (node (lf 31339772796951) (lf 6510338135) (lf 3457393) (lf 31339772796951))) (node (node (lf 43433863667727) (lf 1663051) (lf 1941613) (lf 10603487262)) (node (lf 87421510402190) (lf 123709085524113) (lf 3326211) (lf 14362001475)) (node (lf 129205167055019) (lf 103972048106303450790821912) (lf 3244363) (lf 129205167055019)) (node (lf 8120639543) (lf 1843421) (lf 3506553) (lf 8120639543))) (node (node (lf 1728663) (lf 128656686547147) (lf 1666395641519816754) (lf 12214255651)) (node (lf 417827) (lf 14698602707) (lf 3490079) (lf 136353267253326)) (node (lf 96768768688294) (lf 1794139) (lf 3211609) (lf 96768768688294)) (node (lf 12550815914) (lf 958565) (lf 10470162448) (lf 12550815914))) (node (node (lf 118208171548823) (lf 1695823) (lf 136905641320629) (lf 119858445107246)) (node (lf 56628540137479) (lf 1761367) (lf 3457327) (lf 15033213024)) (node (lf 168228903346210) (lf 120410617757850) (lf 3424615) (lf 168228903346210)) (node (lf 1745101) (lf 1044962122311188646) (lf 86871619387416) (lf 1745101)))) (node (node (node (lf 5033517067) (lf 5973286983) (lf 1630362445917470794) (lf 1523868)) (node (lf 14698143899) (lf 53331750412305) (lf 893021) (lf 1523779)) (node (lf 15637749927) (lf 53332287348821) (lf 3547567) (lf 15637749927)) (node (lf 1396146674501828630) (lf 6376087631) (lf 3359091) (lf 1396146674501828630))) (node (node (lf 113811198713999) (lf 58829979639883) (lf 130307430383788) (lf 10603749406)) (node (lf 10671562897) (lf 63227757764691) (lf 3482023) (lf 15435874371)) (node (lf 15906218155) (lf 123709622509769) (lf 3457359) (lf 15906218155)) (node (lf 8120639529) (lf 63229100089443) (lf 3375485) (lf 8120639529))) (node (node (lf 1237015) (lf 6241755211) (lf 134706483585203) (lf 14630469667)) (node (lf 1482921) (lf 5973385299) (lf 3260709) (lf 15369683030)) (node (lf 1450033) (lf 52232909905995) (lf 3318163) (lf 1450033)) (node (lf 102816283967642) (lf 2007269) (lf 12483428368) (lf 102816283967642))) (node (node (lf 14429905047) (lf 12322848423588720623630) (lf 2039929) (lf 126455514972206)) (node (lf 100617059377319) (lf 52232775720983) (lf 3277107) (lf 133055940280416)) (node (lf 12550840499) (lf 6510321755) (lf 3211625) (lf 12550840499)) (node (lf 1630279) (lf 8121032807) (lf 12483493912) (lf 1630279))))) (node (node (node (node (lf 1543626759) (lf 98530627489893313900199942) (lf 8121032777) (lf 123155503644696)) (node (lf 10330573028832560988168) (lf 114363102478534) (lf 1693419987324829752) (lf 12214362166)) (node (lf 126455515512999) (lf 12617996333166656897046) (lf 3473719) (lf 15705350250)) (node (lf 16308953267) (lf 123709890978005) (lf 3441003) (lf 16308953267))) (node (node (lf 25840603766799) (lf 14027399367) (lf 130307900137643) (lf 15033663584)) (node (lf 17044242358287) (lf 101553310987325458780586000) (lf 3162371) (lf 1523813)) (node (lf 1400875) (lf 66526426882121) (lf 3293509) (lf 1400875)) (node (lf 101167352135846) (lf 1843297) (lf 3342709) (lf 101167352135846))) (node (node (lf 44533509398543) (lf 99740291179273090748661770) (lf 202317388120112) (lf 10604027934)) (node (lf 15100780689) (lf 120410953392339) (lf 3522833) (lf 119860592590926)) (node (lf 26941189316623) (lf 136903762043033) (lf 3277139) (lf 26941189316623)) (node (lf 136901614297269) (lf 128658297356515) (lf 3383707) (lf 136901614297269))) (node (node (lf 30238650327047) (lf 14832738507) (lf 133605831098546) (lf 16241279011)) (node (lf 125356406571176) (lf 14564368595) (lf 3326247) (lf 123159932829786)) (node (lf 3288719377) (lf 121510733439179) (lf 3514795) (lf 3288719377)) (node (lf 680003) (lf 1612345848116297798) (lf 9664503824) (lf 680003)))) (node (node (node (lf 4764917767) (lf 127008023060679) (lf 136904835915945) (lf 128653061865496)) (node (lf 10671595675) (lf 113813011087502) (lf 136905641238713) (lf 123157516910646)) (node (lf 3825541159) (lf 119311441649815) (lf 3350935) (lf 16644874360)) (node (lf 16443187381) (lf 121510733389981) (lf 3375473) (lf 16443187381))) (node (node (lf 43432789794827) (lf 14564335817) (lf 1062978719843958954) (lf 15704752234)) (node (lf 10671579287) (lf 114912858284177) (lf 3260675) (lf 16241868914)) (node (lf 102816082665643) (lf 66526963769417) (lf 3293511) (lf 102816082665643)) (node (lf 1515577) (lf 1585320401457348688) (lf 3424633) (lf 1515577))) (node (node (lf 1728661) (lf 129207314784459) (lf 64329148424243) (lf 133051511095326)) (node (lf 123155772539024) (lf 14698586323) (lf 3359007) (lf 126457662455886)) (node (lf 1360113478899384334) (lf 9150593986187843240088) (lf 3424599) (lf 1360113478899384334)) (node (lf 136901614182553) (lf 827491) (lf 3506559) (lf 136901614182553))) (node (node (lf 12282175639) (lf 15906513101) (lf 8121131093) (lf 11677491246)) (node (lf 56628540153895) (lf 16443449557) (lf 3359023) (lf 128657491050586)) (node (lf 97318524493969) (lf 990912328639266970) (lf 3342691) (lf 97318524493969)) (node (lf 1679561) (lf 127008828350631) (lf 133050571571216) (lf 1679561)))) (node (node (node (lf 5033287691) (lf 126458200129735) (lf 59930565173323) (lf 1277987)) (node (lf 14698127515) (lf 53331750412361) (lf 1121530463204868280) (lf 128655075131446)) (node (lf 7046897705) (lf 118761685827734) (lf 3473729) (lf 133056611369066)) (node (lf 31339772698647) (lf 6510338127) (lf 3482023) (lf 31339772698647))) (node (node (lf 81605370723237347941498886) (lf 50033081294923) (lf 893035) (lf 95668115193886)) (node (lf 10671595673) (lf 1008921229187940496) (lf 3350935) (lf 14630469699)) (node (lf 102266259734699) (lf 123709622509781) (lf 3342667) (lf 102266259734699)) (node (lf 66524279136297) (lf 1843417) (lf 3539321) (lf 66524279136297))) (node (node (lf 1466523) (lf 128657491853515) (lf 1666395641519685682) (lf 1523747)) (node (lf 811043) (lf 16309215443) (lf 3522847) (lf 119861129461846)) (node (lf 96768768688270) (lf 52233044189259) (lf 3359067) (lf 96768768688270)) (node (lf 12550815898) (lf 1876195) (lf 86871082516496) (lf 12550815898))) (node (node (lf 118209782161559) (lf 44535523139599) (lf 134706483601589) (lf 123156980039726)) (node (lf 88858040197222780681601030) (lf 52232775721043) (lf 3506479) (lf 15369764960)) (node (lf 168232929878050) (lf 1810525) (lf 3457383) (lf 168232929878050)) (node (lf 1876173) (lf 127558852591782) (lf 10200834072) (lf 1876173)))) (node (node (node (lf 112161729937549) (lf 7047028807) (lf 1630362445917470762) (lf 1278019)) (node (lf 120409073901723) (lf 5436465169) (lf 208914994790492) (lf 13825949774)) (node (lf 12416589993) (lf 66526426882133) (lf 3178821) (lf 12416589993)) (node (lf 1396146674501730326) (lf 6376087583) (lf 3391859) (lf 1396146674501730326))) (node (node (lf 113811198828687) (lf 50033081278475) (lf 7315726417) (lf 113260301500446)) (node (lf 15100797081) (lf 63228026200147) (lf 3514795) (lf 15704342595)) (node (lf 15906250925) (lf 136904298930391) (lf 3490127) (lf 15906250925)) (node (lf 8120639513) (lf 106993846205060452603936802) (lf 3391869) (lf 8120639513))) (node (node (lf 17044108140551) (lf 6241787981) (lf 134156727894226) (lf 15033172003)) (node (lf 1876137) (lf 6241820755) (lf 3309861) (lf 126458199326806)) (node (lf 3288719401) (lf 12765570287955625001034) (lf 3375457) (lf 3288719401)) (node (lf 466993) (lf 1892455) (lf 113259361976336) (lf 466993))) (node (node (lf 118209782210711) (lf 12322848423588720590862) (lf 66527500640313) (lf 128654538260526)) (node (lf 127005338443943) (lf 48934106488855) (lf 3309875) (lf 136354475212896)) (node (lf 133603213615283) (lf 6241869909) (lf 3309929) (lf 133603213615283)) (node (lf 47834058006599) (lf 7047274569) (lf 10201096216) (lf 47834058006599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176238ec2d30621 0x9ea38fc16b02ca 0x7ea390c29b072e 0x89c1454723845e) (w 0x9c0a64725851e 0x1ca62e385708e4f 0x75a267c5c7099d 0xaac145472b80a2)) (q (w 0x16ca397c03d0e5b 0x1cc62bb8483097a 0x784399c4c10a35 0x78425f85188e6b) (w 0x2240eb473789aa 0x1cee2d885ae8e73 0x16c42c9473d8a2a 0x5ac0f0473f8b5e))) (q (q (w 0x1d0e1e283f08e83 0x13ba1a2c34503f5 0xe641d844ef8b8e 0x1d1e1fe84808e8b) (w 0x12823a4c4cf0abd 0x135425f874b8b9e 0x12823a7c0ad0e9b 0x16ac3a8c4c30b8a)) (q (w 0x1d562e385aa8ea7 0x17123abc7490e89 0x12842af87598b8e 0x16aa3aec3b10eb7) (w 0x1d1c1f3875f8e52 0x157426f476187fa 0x1d8e0f680d90a4e 0x15da3b2c7530909)))) (q (q (q (w 0x1da61f68767897a 0x2a23b5c11b0351 0x1d4c3a347578eae 0x1dbe3ac85aa8edb) (w 0xdb23aac7550a01 0x1d4c241477184a2 0x1dd639883e88ee7 0xdb23bbc11d0825)) (q (w 0x994391477985a6 0x163a3bec28d0ef7 0x112c2e2877f8b8e 0x7ea3c0c3fd0942) (w 0x6a23c1c2ab055e 0x135a3c2c06f030e 0x3c40a547878982 0x1e2e0c281a88f13))) (q (q (w 0x7523c6c4ef0b1d 0x5940f0478f830a 0x1e4e1ca84a08f23 0x18ea3cac1fd0519) (w 0x3a40d64797826a 0xa941d8479987da 0x1e7601f81588f37 0x1e7e1c983950dad)) (q (w 0x1b9a3d0c09d06e1 0x1e7e3cf86d90736 0x190a3bec77d051d 0x19123d1c3930732) (w 0x1e8e3d186e7073e 0xec423fc47f0895 0x14442af858f03c2 0x1e9e158828c8f4b))))) (q (q (q (q (w 0x2d227dc5b909f5 0x6d40cd47a980fe 0x1eb60c7847a8f57 0x5860b08409088d) (w 0x1ebe113822f062d 0x1ec6222877f0ae1 0xff4243873f088d 0x18405647b3886e)) (q (w 0x1884128862e8f6b 0x13d40a747b78c4a 0x2b426987b9897a 0x1ef608183f28f77) (w 0x1efe335803f0d11 0x14643e0c5670ac9 0x1f162cb853c8f87 0x13dc29fc5670a7d))) (q (q (w 0x12ee25d850489ef 0x190a282c749075d 0x171c2ab47c78736 0x25404b86a28aaf) (w 0x1f2e25b85288f93 0x7ea3e6c4e103da 0x84414347cf855a 0x1f3e1c487ce8fa3)) (q (w 0xd123e9c5cb0941 0xe8436b43458676 0x12f427a47d5873a 0x1ee63dc85168faf) (w 0x1f661cb83a10db1 0x1f6e364803f0ced 0xe54362803f0ce5 0xe5433b47dd8fb6)))) (q (q (q (w 0xaa40fd47df8ce6 0x18fc1d186c48fc3 0xe941d086408fc7 0xe6c34647e38fc6) (w 0x171c28047e58d16 0x1f9e3aa819e8a03 0x67c3f4c5010a21 0x1fb62d8854e8fd7)) (q (w 0x171c2a547ef89a2 0x112c260859a8fe3 0x1d44288451b8a36 0x1fd62cb85cc8fe7) (w 0x53c27ac4a109ea 0x130626084f88fef 0x13e634581b50dc9 0x1a6a3fcc1030359))) (q (q (w 0x1fee347868b0646 0x16fa3fec7f10abd 0x12fc26a47ff8b82 0x13560da86fe897f) (w 0x72c0d448018d1e 0x201601f81569007 0x13740bb84b109f9 0x201e36e80e68963)) (q (w 0x1382404c51f03d9 0x9fa25bc0d9096e 0xe5432244e18a72 0x1d6c1d7480b8746) (w 0x1a941ca86a0901b 0x204616a8312901f 0x13862af84c309c1 0x75a409c03f0169)))))) (q (q (q (q (q (w 0xf14216481582e6 0x20661ca83ae902f 0x157c40dc5c70a71 0x207e2e08558903b) (w 0x82c146454d8a9a 0x134e3e284d29043 0x208e32483a30db9 0x1b5a3e3c7c70c81)) (q (w 0x1f1e3e383a3073e 0x1bca412c10302b5 0xfaa413c651073e 0xe9436a482987fa) (w 0xe8c372482b8ca2 0x1cdc056482d8ca2 0x1b641cc86408e6f 0xe64325480b9016))) (q (q (w 0xef4326482f8df2 0x1bea419c64f1063 0xe6437b4835877a 0xf7422f48378c92) (w 0x10ec217483987ae 0x173a217c24d0262 0x60c0d445cf8ace 0x12f42ca483b80de)) (q (w 0x19cc1918682907b 0x21062e38582907f 0x1ee40f048438b56 0xae41ba484582c6) (w 0x1e342234847846a 0x16862d885a08f1b 0x1672424c8430905 0x60c0eb484b8b8e)))) (q (q (q (w 0x1a3407886ec909b 0x21460788844909f 0xa32429c84b0b1d 0x62c0eb48558522) (w 0x16b63ff85ac90af 0x1b9a42cc1d70d41 0x129a42dc6c9073a 0xc26c885d8b72)) (q (w 0x2186094885f81b2 0x167a431c46b0ca1 0xbf40ce48658b82 0x12e42d58503090a) (w 0xbf62ce859f0986 0xbdc0ce87550909 0xbf617e84570606 0xc0e2cf85c10ae5))) (q (q (w 0x69225cc1b50e31 0x129c00141a582e6 0x89c10b44a78952 0x130c2c1841e8953) (w 0x140e23584568987 0x160e0cf8755090d 0x12a614784a90515 0x184a09cc13b0271)) (q (w 0x19aa2cec1b3036a 0xe5c310459f836a 0x219e04f83708eab 0x216c1c983970d8d) (w 0x21a6078815090b7 0xf22435c0f107d9 0x12f428343c987ae 0xbf623582fc897b))))) (q (q (q (q (w 0x21b636483950d89 0x21be3ec879f04a2 0x121a438c1b503c1 0x1dfc29c487387fa) (w 0xe5c1cc863e8a73 0x1b241d286448eff 0xe64303477f8efe 0x840a648758bea)) (q (w 0x1a3c1cc863890ef 0x21ee04e837490f3 0x532436c7d910d9 0xb541ba478d8f1a) (w 0x1fa40ce487d8142 0x19dc1cc86368fd3 0x2206050837090ff 0x220e37d83990c99))) (q (q (w 0x55a2c4c5970b11 0x12f42bb41198232 0x16162e08584897b 0x772442c3bd0845) (w 0xe4c3524887813e 0x27404d88898d46 0x1be41c986ec9117 0x1bec1c986ee911b)) (q (w 0x147c2dc8544911f 0x14ce2dc85328a8b 0x22460f682450a3e 0x1f3a449c0650c0d) (w 0x27c0eb47cf870e 0x225e1288374912b 0x496116822b0249 0x163a116c329090d)))) (q (q (q (w 0xed41b948998fe2 0x82c19b81fa9137 0xc5a44ec3190626 0x228619e889f8416) (w 0x1122451c2d306e9 0x16c42ba48a5886e 0x22a61db8312914f 0xa3a3b5c76b020d)) (q (w 0xe240fd48ab8422 0x22be1c4836c915b 0xc4c458c2ed03f5 0xa2a3d7c26d0f5e) (w 0x99c1b848b3807e 0x22de04e80b4916b 0x22e619b833d03f5 0x22ee0fd82ed06e1))) (q (q (w 0x1c7a1a5c34b03f5 0xe1c45648bd8076 0x11ac1948484917f 0xa0e14183109183) (w 0x12f61f584bd033d 0xdc2461c5890841 0x4141f948c5876a 0xab615687e0918f)) (q (w 0x6b23f0c7d70299 0x217428f48c98ed6 0x1bca42ec1ed0006 0x6b2465c6d5073a) (w 0xe6c36248cd830a 0x7723eac7d50d8e 0xe842ef48cf830a 0xe8433948d18bc2))))))) (q (q (q (q (q (q (w 0xe6c33a48d38ce2 0xf5c1e348d58ce6 0x19c41cb8676878f 0x23662b3859891af) (w 0x117a46dc2d30625 0x2376166837105e2 0x176a46fc251050d 0x12c406c48e1804e)) (q (w 0x2a43a483ac8963 0x228c1b6808906ee 0x22d41ba48e385a6 0xe8c03180a8916b) (w 0x239e0c2846691cb 0x6a2474c3ef0791 0x11ac3b248eb82f6 0x23be3ad83ac91db))) (q (q (w 0xd7c478c81f0b91 0x23ce1c9837d0942 0x8fe11b823f10b9 0xdb247ac3c508bd) (w 0x10dc20e48f784aa 0x1ff63fe83b091f3 0x3da15dc2bb10b9 0x23ee1f683e70802)) (q (w 0x94a1a4c3490695 0xc621a5c1fb058e 0xdf41b148fd8422 0x46608c815a91ff) (w 0x91c25a850f0a6d 0xec14649018006 0x1d4e3a984869207 0x111a46cc8d90ac9)))) (q (q (q (w 0x364200890582d2 0x7b4293855d09be 0x163c2de849f05c6 0x24260c28460920f) (w 0x242e04e807b0169 0xe5443f86730076 0xa8c222490d874e 0x2e430c490f87fe)) (q (w 0x111c08b81e09223 0x244e2c7851102d2 0x24361c9890d0ce9 0x7b41c18907075a) (w 0x15742be85270816 0x36426d84df0b76 0xa9415186710bb2 0x111c224829b0542))) (q (q (w 0x11f433c86530cde 0x163c2af83a7094a 0xb8c3e6457d9226 0x19bc48983ad01b2) (w 0xa842af86790ca6 0x24342de849f0546 0xa6c33882a50bb2 0x241620489048f9b)) (q (w 0x24361d3891110fd 0x1c7c48687cd075d 0x104a2bec55f0afa 0x1d3405447cd88e6) (w 0x243614d84448e9b 0xec2488c2970761 0x171c2af89138536 0x154a48ac4a10b8a))))) (q (q (q (q (w 0xc242e7c4a10b9e 0x24662e484a0922f 0x172248dc37d11dd 0x127c25085bf0b82) (w 0x14a629481ec8b7f 0xbbc48ec07d0625 0x12843fa8576923f 0x24861fe87f587ce)) (q (w 0x118a491c0770bf1 0x246a48fc91f030e 0x14c18949258726 0xce4494c463124f) (w 0x167c241492b88e6 0x15c42e385ab125b 0x4f421983bb07ce 0xc440fe843d07fa))) (q (q (w 0x7d433d846905de 0x1d7c243492f8cfa 0x24c633e83fd07ce 0x14c0dc831903fa) (w 0x19ac18d833b0bf2 0x24bc22f83bb08c6 0x24d62e684a09267 0x248433e49378b2e)) (q (w 0xc440fe83931243 0x24bc22f83bb1266 0x19d448f892b0d06 0x141c2cf819c9267) (w 0xff41f385770b2e 0x141e02e867d0cd6 0x141a3d8c7b107cd 0x22e444e831103fa)))) (q (q (q (w 0xeec0b989330cee 0x1a0c497845f08c6 0x7d433d891f1256 0x18dc035874e8a0f) (w 0xe9c01082b70076 0x61c335867303ea 0x11cc23184a30cee 0x247e10b8287051e)) (q (w 0x1652495c06b0159 0x24ce222892f926e 0xa4448f868307fa 0x141c46a8217050e) (w 0x2452283c67d086a 0x22e433b891f873a 0x7d433d83110636 0x15f63ac857c9273))) (q (q (w 0x17142e3855f075d 0x24ee1be880c8eb3 0x24fe1ce893d8536 0x24fc4a0c4a30ced) (w 0x25162b385529287 0x248248bc06b122d 0xeec3fa49478776 0x10f41fe813d0866)) (q (w 0x19c41ce81f50cf6 0x19cc4a186830406 0x141c33882151272 0x118a283c67d0cea) (w 0xdb4178893980ae 0x19f2283c50706ea 0x28c30c49438eda 0x10f402b81411293)))))) (q (q (q (q (q (w 0xbcc23381f50cf6 0x506212845f05e2 0x141a179c05706e1 0x1cfc22241418282) (w 0x147428444258e8e 0x12840ce85d10a0f 0x252e0e584968e7f 0xa444a6c75b0755)) (q (w 0x15f62be84a0929f 0x1dca4a8c37d086a 0x61c08247738b3e 0xf1406d87cd07e6) (w 0x119c33d81f5087a 0x5060a083c508be 0xeba3e6c2150621 0x243c48349538536))) (q (q (w 0x23bc2e285c70b1e 0x19e4329866f0942 0xc6c18849558cfa 0x256610b828692af) (w 0x10d41be839312a9 0x19ec0a081fb04b2 0x256e0c4813692ab 0x12841cf88bd0c6d)) (q (w 0x165c2c785cd088e 0xf9c2b885770b8e 0xeec251868307fa 0x22f633e895b0866) (w 0x171c2d581a71259 0x3741f381070ae2 0x1a0c3d6847b07fa 0x119c23483bb0946)))) (q (q (q (w 0xa2c0fe88bd08c6 0x15c633e867b050e 0x19ec0c684a308f5 0x80c1898672917b) (w 0x15d424383e70636 0x1742e385b10b56 0x128439f85c50b96 0x24b61fe866b0b3e)) (q (w 0x24b44aec1850cd9 0x117c1dd84a30d06 0xe7433e8173117a 0x255433b85710ce2) (w 0x7ec134826f0876 0x22f621a81410cf6 0x1dce1fe84690ee5 0x3743b98107034d))) (q (q (w 0x128c34187ad08f6 0x19c41ce88bd08c6 0x9bc13484350ae2 0x5040fd867d0876) (w 0x15c64aa86770cf6 0x9a42b8836d0ce9 0x19ec0a081fb04e2 0x119c4ad84328ae3)) (q (w 0x9a421d8571078a 0x50633d814103f6 0x80c22288990609 0x158c1d845718536) (w 0xa4422285950b2e 0x19dc1c989508b2b 0xe543fe83048ee7 0x26430c47fd8536))))) (q (q (q (q (w 0x116c21981371133 0x9a421d827106e6 0x19d433d82cd03f6 0x2a222dc1410ee6) (w 0x135c31b88bd80d6 0x174430c851d0126 0x2241ca866b0942 0x19cc134827106e6)) (q (w 0xb340fd867705a6 0x19ec0a087730cea 0x17e418d845b1296 0xf0c3d883fb064a) (w 0x7b4293855d0ada 0xae43fe8321063a 0x194c22684150cde 0x19c414d82030cf2))) (q (q (w 0x9a4137825912b2 0x19ec16681fb0cee 0x1dcc33a82d30ce6 0x116e21a867d0282) (w 0xff42b889590ce1 0x9bc22d8683107e 0x19cc0fd839504d2 0x1dcc33a82d3059a)) (q (w 0xae421a867b0cee 0x128c22dc67d0282 0x19ac0dc875289af 0x15ac2dc851e8ae3) (w 0xa6423783c303da 0x15e4222874707ce 0x171c2b3858f0b56 0xff4182854b0aa6)))) (q (q (q (w 0xf0c3d8454b8406 0x17642ae829f0ada 0x7b42fc80c90a4e 0x152c193831f0652) (w 0x256433888d30406 0x9a413782d70ce6 0x19e4329866f04b2 0xae421a8415089a)) (q (w 0x1a0c1fe845b0282 0x7ea22dc67d09ae 0x116c0a084d785a2 0xff41f3445b8cf6) (w 0x154e02a81a88a97 0x9a421d81370865 0x16c230477383f6 0x148e29181ec8f63))) (q (q (w 0xfc23fec29b1019 0x1ddc1fc492d8426 0x16c0eb477787e2 0x1dcc4a8c0591297) (w 0x116c33d83c50282 0xc4a0a0c14105a2 0x61c03e84630916 0xec3a7863688b7)) (q (w 0xa9414585d90042 0x171c2af83af0522 0xe4c1be84a10b8a 0xc6c189805d049a) (w 0x247c3384773924a 0x7ec3b987cd0636 0x1842fc47738cf6 0xc6c1a3866b11c6)))))))) (q (q (q (q (q (q (q (w 0x18dc43f831308b6 0x93c1d3809d00a2 0x7ec3b98675116a 0xc5222dc9410cf6) (w 0x157c40c431583fa 0xa443b9c5c50b8e 0xe5412689590942 0x3d411f48198ce6)) (q (w 0x15742b683c307da 0xc8418e81ed0a4e 0x15d429e83ab0e42 0x171c2d885970abe) (w 0xe542e285cb0b9a 0x8fe250829b0406 0x194c33788190ce2 0x7ec12c84150cf2))) (q (q (w 0xe54335867d0cf6 0x1282471c37d0ce6 0x2564338829b0ee6 0x93c1b6837704da) (w 0x7ec1ca88e30cea 0x25623b9c6730cf6 0x238e0fd82ad049a 0x116c22687731281)) (q (w 0x247e12788ae8ee7 0x241f649558cea 0x15b427283c311f6 0xc740f685270aba) (w 0x14f41d5827f0642 0x16c42cb855f0aea 0x17142e585cd0b8e 0xe5433c86530cde)))) (q (q (q (w 0x128447dc29b0406 0x105422688190ce2 0xe540c8867d04b2 0x19ca40cc37d0ce6) (w 0x256433888fb0f26 0x93c1b6837704da 0x105422688190cea 0x19cc33d81fb04b2)) (q (w 0x1dcc0c8867d08b6 0x8fc335445b9282 0x8fe33c86530cde 0x1df414382ab0081) (w 0x15d41f381fd0622 0x19ec25085cb0b62 0xc6403a83528ee7 0x15d41f381fd0622))) (q (q (w 0x1dcc25085cb0b62 0x7ec126842b0776 0xff41c981410cf6 0x11ea03ac6770d06) (w 0x15c09b846301c2 0x1d433a88b50142 0x7ec0a0824d0862 0x149c0f640758cf6)) (q (w 0xf9c2ae820106a7 0x117c06c83bb09be 0x112c234846f0222 0x15e42cc8747090e) (w 0xeac2b285670b6a 0xdb2088c29b07fa 0xddc1be8675049e 0x235c3e6831b0222))))) (q (q (q (q (w 0x19bc33b80750ce2 0x96433e86790ca6 0x116c341867b03f6 0x24c40df85f880eb) (w 0x1ec189831b0682 0xe7c25045278c6e 0x159445786748acb 0x15dc2cb85cd0a4e)) (q (w 0xa1c1dd81fd07ce 0xff412682a90856 0x1dbc24345278cfa 0x11ea2bbc1b90aca) (w 0x16d622f8467031a 0xeec34181bf1261 0x139a3b7c67b0b6a 0x70407b81ed0f96))) (q (q (w 0x1d1c24383e908de 0x171c2d885ab0aea 0x15dc2b285c50b96 0x19e4329866f0c6e) (w 0x16d41dd868307fa 0x1fc2b840f78cf6 0x804102831901ee 0xff41ce876f03fa)) (q (w 0x17e44aa867d0d06 0x19c43e6831b0682 0x9640a080750a4e 0x116c341867b03f6) (w 0x9344a7895880eb 0x20fc1be81110ce2 0x96433c86530cde 0x19cc1cd867d0d06)))) (q (q (q (w 0x19c410187f481ef 0xe6c07b867711c6 0x19f434183fd03f6 0x19ec22d85b50776) (w 0x44207bc0750ce6 0x19dc33888d3107e 0xddc136838912b2 0x3dc33a824f06da)) (q (w 0x19e4329866f00ea 0x19ec0fd82590cfa 0x7b203ac45b0d06 0xec207bc2c50a8a) (w 0xce4493411189c2 0x9662b3855a8383 0x23544ac82911275 0x8fa22dc67706aa))) (q (q (w 0x19c41018721046e 0x1134336818508b6 0x14f433b837d082a 0x19cc25085cd0b2e) (w 0x8de1aa88d50cfa 0xa841f3843f120d 0x23bc1d7832105f2 0x15d42e285c70abe)) (q (w 0xd7c25085cb0b62 0x17042ac8237046a 0x19dc1be84a10b92 0x235433c86530cde) (w 0x128c33e867306aa 0x118c22f83bb0382 0x19b211bc07508e6 0x10c41ba823f83a2)))))) (q (q (q (q (q (w 0x138649b853c88b7 0x94433882030e42 0x11cc231845b046a 0x19dc0e08673072a) (w 0x50411b86750946 0x1d423984630cfa 0x8de035819c8383 0x235c46983370f99)) (q (w 0x67417f848689cf 0x14244ae866b0b3e 0x17442e3851d0b56 0x24841fe84a10b8a) (w 0x1a0c284c1730cfa 0xeec23186730382 0x23bc33b452788be 0x1566129842a8a8b))) (q (q (w 0x7b421c8381093d 0x171c2dc85bd0a3e 0xf0c19385c50ad6 0x19bc28489430942) (w 0x105422686790ca6 0x167c07481a68703 0x15d424183e9035e 0x172c2e385b10b56)) (q (w 0x119c1dd84a10b8a 0x1a0c16d83fd0702 0x1d4234867d0382 0xdf42b083ac8703) (w 0x19cc1c085268a13 0x249c4a384668703 0xcdc28fc31103fa 0x156e0e0868300ea)))) (q (q (q (w 0x19dc494831b1235 0x248a2adc3810ab6 0x147a2b8c59f037e 0x1a0c03a855b05de) (w 0x3da1c0c3810382 0xf9c13d84030526 0x153c2ba853d060a 0x172c2e685b10b2e)) (q (w 0x116a07bc4a10406 0x138413d445b84a2 0x176406386188a3f 0x19f4101851f053e) (w 0x19e433780f68a3f 0x1a0c03a82db089a 0xe0433e82350382 0x119c11f842c81ef))) (q (q (w 0x19dc41f80f70776 0x1dc411a86710a3e 0x149c178836d06e2 0x19d40e080750282) (w 0x1f3207bc6730702 0xbb4179423f8ee2 0xe0433a80f70f9a 0x50422d846300ea)) (q (w 0xbce23183810cea 0xbcc17782f1047d 0x1d41c0867501ee 0x1dc41c3867681ef) (w 0x8fe33988d5072a 0x7d433d80531139 0x21ea178c4e7047e 0x21fc1c9867504a2))))) (q (q (q (q (w 0x1cc41f342f38cee 0x7f41c0c4690776 0x15c4231846707fa 0xcdc44e82f10622) (w 0x3dc273823f05e6 0x1a0c03a81f50cf6 0x159203ac67d0382 0x203207bc37d0eb2)) (q (w 0x23c41b041c186ee 0x80c390423f8942 0x36c20988c685e3 0x11cc0c48137030e) (w 0xbce33d846708be 0x19ec17984a30b69 0x50403a8817078a 0x119c02b88dc85e7))) (q (q (w 0x139e0fa825308b7 0x16bc24281870b3d 0x119c41f85090b62 0xe4c341845f08d2) (w 0x147e10883108a13 0x139c12886750a12 0x10ac22f82ef08e6 0x19dc03a8141078a)) (q (w 0x1344a442f385e6 0x99c135846700ae 0x10ac33d82f303f6 0x1360a08075078a) (w 0x9fa03ac0290155 0x165c18b853d03fa 0x12843a785cd00ba 0xbce0d981e084d7)))) (q (q (q (w 0x1eb223cc3dd08f1 0xf7423d44e787ba 0x10461ec841088f7 0x10f2209c3d90825) (w 0x794124443d87b6 0x91e0f282468493 0x4b2122c1e50489 0xf44205412d81a6)) (q (w 0x11c61ea84708817 0x5d20bbc0d502ed 0x79c162417581aa 0xb0e0f382c2858b) (w 0x3ea095c0d30255 0x34407c40fb81a2 0x8260f1820881f3 0xf02103c1e3040d))) (q (q (w 0x35c1df43c181ae 0xf0e06b83c2877f 0x202a284c3990f69 0xe4c47f45278fba) (w 0x153e0f289008a7b 0xaea2adc0d310c1 0xe643ab42bb83ce 0x3de1cc80f68acb)) (q (w 0xa259c4b30005 0x12ac00144b5896a 0x12b625680028957 0x362001c4af0005) (w 0x136c06c44af89b2 0x136e26e80d889b3 0x7b206cc4df01b1 0x14940f644dd8a42))))))) (q (q (q (q (q (q (w 0x12862e884a083db 0x131a264c5670991 0x16e42b544c78a3a 0x14762dc852a89bf) (w 0x13a2271c5b909c5 0x16ec25544e98b72 0x13662dd84d88957 0x12b226ec5bb09b9)) (q (w 0x16a429144ad8b52 0xe2c680028a43 0x7b226dc58d09b5 0x157429741ed8b1a) (w 0x12ce2ae84b28a47 0x13321a9c55d06a5 0x143c27644cd8a1e 0x1436287850c89db))) (q (q (w 0xf0225ac50f0969 0x7a41df43c183d2 0xf0e0f483c2877f 0xefa1e0c3cf0781) (w 0xf3c1e143bf879e 0xf2e1eb83ca8787 0x22f2287c7d90a4d 0xe8c48b45258746)) (q (w 0xc9c18f83528a4f 0x14be0fe82868a57 0x16ac22381df0905 0x157649a8751107a) (w 0x78222dc2cd08b5 0x10143b14567837e 0x15446444038806 0x207c39c83608ad7)))) (q (q (q (w 0x24bc22445719232 0x13fe25984fe8aeb 0x119a2bbc24b12b1 0x2aa2c6c46105d6) (w 0xa1a2cbc28109a6 0x162449a459f84ae 0x12d22d4c67f11f2 0x1fcc0f045af80d2)) (q (w 0x1386270827c8b63 0x16e60f0873d090d 0xfda2ddc4b50a91 0x1e40d445c181d2) (w 0x10dc2ba45c5830e 0x171e00e82448aeb 0xc622e4c2b906e1 0x5cc22b45cb85ae))) (q (q (w 0x15c648c857110ca 0x10cc2e6c13d0879 0x15fa398c42b0ba3 0x9441b9457f86a6) (w 0x1d1c42188f88e73 0xc4a39ec46b077a 0xb1c3abc37100a2 0x1dbe21c87628eb3)) (q (w 0x8223b9c4370889 0x1cc2298c4b50a62 0xae4189479384a2 0x146e28d81e08f5b) (w 0x17e22b5c05b0ad5 0x31c062871f0ace 0x1ed607483f28acf 0x127a3e5c29b1299))))) (q (q (q (q (w 0x1c7c3d247d9886e 0xccc30c85f90186 0x1d2c3a887c10762 0xc423eec6830536) (w 0x206618b87f580aa 0xfc2421c3bb08a9 0xf142da4861841e 0x21fe1e2842a90f7)) (q (w 0x9ea457c077062d 0x12d245ec25f04ba 0x9fc13d8017000e 0x23560fe83f091a7) (w 0x152246bc2c50609 0xc1418482c511a6 0x7fe14b81ff11bb 0x151c026821903d9))) (q (q (w 0x19e418288d70572 0x1320f6c6810cde 0x151e33d81fb059a 0x114a421c1731085) (w 0xb541b642c38586 0x9ec00b824891af 0x25c1b8424984fe 0x18641bb82d311c7)) (q (w 0x23ee0fe831691e3 0x23fe131825d0839 0x1602480c2d30ead 0x93c2a34917896e) (w 0x24863e183ac9237 0x1f62161c5bb0585 0x7bc21e492388d6 0x21fc2198141027a)))) (q (q (q (w 0x8ac1f94929878a 0x1414054492f87f2 0x24c628881e08a0b 0x6a249bc05906e5) (w 0x80c182493b80ae 0x250e3a1867c9283 0x1a0c2b3c5670c31 0x128439987dd0cee)) (q (w 0xa5421c84448fbb 0x12843998566928f 0x1743d645678d06 0x25260c281a68f5b) (w 0xc942fc80b70c31 0xa6c3a587c10762 0x7ea4a6c6370cee 0x17324a7c38f071a))) (q (q (w 0x1736215843304e2 0x186404982d506e1 0xddc3fe49558c6e 0x253433989550ffb) (w 0x14cc404494d8cee 0x80c12e89558492 0xb8414d82f10642 0x25364a6867492b7)) (q (w 0xe142bfc57f0815 0xec408a82250706 0x1f042228449075e 0x257649a874b107a) (w 0x257229cc5390891 0x19e41ef829b086e 0x19fc3ee847d0cde 0x258618d83b092bf)))))) (q (q (q (q (q (w 0x7ea3bdc2e70ef5 0xeba4b1c3430672 0x1f1420a83b112b6 0xa6c3a587c1126a) (w 0x7f416a831092cb 0x92417c845292cf 0x202426f8533077e 0xebc18e83210932)) (q (w 0x1f143e084390e8a 0x24d43a5895d0b42 0xfc24b4c29b0fa6 0x7ec0fe896b881a) (w 0x10ac11a824f0e42 0x25b41dd82c292db 0xcc1d783830932 0x1f143e08435005e))) (q (q (w 0x1d2c4ae826b0b42 0xf7c23e87d3126a 0x1034430426b8536 0x19ec3ac826a8587) (w 0x1a04329866f0cf2 0x19dc3ee8675129a 0x93c46b426b8ce6 0x25a4339826b12c6)) (q (w 0x11f433786790cf6 0x10544a686770d02 0x9ae3ee83df0cea 0x12661c1831d0755) (w 0x1d661f882291259 0x2186337867912c9 0x24b611a896704f5 0x14a44a6c401096d)))) (q (q (q (w 0x19bc33c890f088a 0x24b421549658ca6 0xe0c1c28965086a 0x24d441e87c5075e) (w 0x258414d874b0f82 0x19dc43086730536 0x1d2c3e083c90cea 0x1c8a135c26b0cfa)) (q (w 0x19da391c2ed04da 0xdb2135c26b0ffa 0x19e44ae47fd926e 0x21861ef847d0cde) (w 0x8942bfc1150afd 0x12da496c4450892 0x127a4b0c6530cf2 0x2584294838308da))) (q (q (w 0x8e448784450802 0x19e42d4829b086e 0x16f42c783bd0cde 0x257c33e867f0ea2) (w 0x8e613586770d02 0x9ae0ea805703b1 0xbc01984b50a6d 0x257e101827f0492)) (q (w 0x12bc4b0c4e90255 0x1f4c2d0845292cf 0x25b6014873692d3 0x24f43ee84a30471) (w 0x60c0d642398cee 0x176605c85d892df 0x8e611c84a30fb9 0x25024b8c3bb0859))))) (q (q (q (q (w 0x249433b49418582 0x25d618d854492e7 0x1322e7c5cf1281 0xf141148759061a) (w 0x4cc0ea47598e86 0x246c4944941830a 0xb64233491b881a 0x11c40f5840a92ef)) (q (w 0x25e613681fa83d7 0x25ca4bdc18503ad 0x23c447749738636 0x25cc33a831b0cee) (w 0xeec21548f18472 0xc142a8876707ce 0x93c43f867d0406 0x1340a085470572))) (q (q (w 0xa6c3b941418cea 0x19fc3a8858f0a8f 0x19dc1fd82330282 0x19cc11c89730636) (w 0xe0c46e414191e2 0x1d2c3e5853f128a 0x19bc2a8c29b0406 0xc6c33b844d0ca6)) (q (w 0x5043ac867d12e6 0x23c433982750472 0x11d40bf84628283 0xe140ff857e8eb3) (w 0x15443e584990892 0x157c14d84370a8e 0x251429f87510b1e 0x50433f81ff8e96)))) (q (q (q (w 0x19e44b988f10ce6 0x113423e86530cde 0xc6c33b87dd0472 0x126604f81d88283) (w 0x19da2bfc93d0ced 0x1dce3a8855f12a6 0x1f2e0fe82031285 0x246c33e895b0aa1)) (q (w 0x19bc33c85470cfe 0x163c33b844d0ca6 0x19cc3a5853f0ea2 0x1f743b983771202) (w 0x50411c857f0cea 0xc84290455187f6 0x1f2c12481ed0a6a 0x11343378679082a))) (q (q (w 0x7fc4b2892c83db 0xa6c0f6867f086e 0x11f4329866f0cf2 0x14fc3a8858f089a) (w 0xe141c1874b128a 0xddc48086730cee 0x15fc33a87dd0ee6 0x5062a881410472)) (q (w 0x12ba0f6c7b108bd 0x8e61e181ff89be 0x5063ee84a30281 0xc1429ac2350a5d) (w 0x1ff22a8c2c111e6 0xa442a8457f8b9a 0x1d2c2af89450756 0x8441f843ab8ea2))))))))) (q (q (q (q (q (q (q (q (w 0x173600e88908aa3 0x4da3b9c2e70ee1 0xa4440647cb827a 0x224610888188fbb) (w 0x91e4048533048d 0x75a46ec2e311dd 0x22418988f180a6 0x8d42b883630572)) (q (w 0x19fc215866d0936 0xa844838435086e 0x207c2af83af0546 0xf2448c89250ea2) (w 0x19bc33c88910cfa 0x19dc0a086710ca6 0x15c633a868112ea 0x6c1d782a1048d))) (q (q (w 0xc8418e855f06c2 0xeac3a888f3103e 0x19c433786791232 0xeae20a82c10282) (w 0x15f633f84370af9 0x19d42b886730756 0x18621d5c6810cee 0x15c633d87fd129e)) (q (w 0x15c22bfc2510afd 0x19c41288287041a 0x15fc1e487dd0282 0x50433883ab0afa) (w 0x236422443ab8cee 0x15f64a783728ae3 0xc1c182800f0411 0x1f761058818801f)))) (q (q (q (w 0xa1a3b9c2ed0ee5 0x1f447e491b841a 0x92c0fd8105058e 0x19ec44887d10466) (w 0x1374296492d823a 0x250e0b484b6927b 0x101620280ef07d1 0xa2a4adc1930905)) (q (w 0x82c0264965846a 0x83426b804c92e7 0x169c0f5467b8cf6 0x112408a84b70b02) (w 0x169423841eb888a 0x2c104458186a6 0x99e13388b08b4b 0x1602458c2511251))) (q (q (w 0x7ae24f81eb0542 0x103402682b911e5 0x93433a867b0e86 0x13649488b1046a) (w 0x1d442c785bd03d5 0x19e4026867f086e 0xf7c22686530cde 0x2244339831d0642)) (q (w 0x504338831b0d06 0x7ae1718580809b 0x117a33dc2d71239 0x7ac24f468388e6) (w 0xb5c4b9831083d7 0xeac0a086710ce6 0x19d2458c5450636 0xa1c11a825111e6))))) (q (q (q (q (w 0xf0c1f381fd05f2 0x7ac1a9843f0ada 0x19bc33c82910542 0xebc18e8321082a) (w 0x1d443e985bd114e 0x504338867d089a 0xb64050837485f3 0x1d6c17c88b0923b)) (q (w 0x19dc1d58545009a 0x168c20084da85f3 0xb8c1508471088a 0x16f4487849f03d6) (w 0x19fc21b87510b1e 0x19e4026867d05f2 0x113433b86530cde 0x20fa026c5450756))) (q (q (w 0x19c418d847d1122 0xc8c45842f98282 0xeae33b8545009a 0x163c22282a1120d) (w 0xeac33f84370ea2 0xcbc329866f0cf2 0x151417c867d07fa 0x1cb2026c04d0cee)) (q (w 0x93414342f9849a 0x136e16b83128757 0xdc22a2c7350ad1 0x6240ee45a3929e) (w 0x13f627e81748e5b 0xfe41fd85951259 0x17322cac2110aa2 0x161441e841f121e)))) (q (q (q (w 0xef448c89350b52 0x10dc0a0866f0cf2 0x16943a745a98cfe 0x16bc3e987ed0612) (w 0xa8c29488090a3a 0x16961c283830752 0xddc2d7c25111ad 0x19dc026837d0cea)) (q (w 0x19f22e6c1410ce2 0xf2c2d484370b2a 0x50433885cd0cfe 0xdf433a83850706) (w 0x16563408677009a 0x16bc2d488910cf9 0xe0c1bb85950636 0x1341be8675070a))) (q (q (w 0x1a040a086710cee 0x1dc412889368b2b 0xc1444c85c88b5f 0x428e82090cda) (w 0xec415185a51012 0xddc329866f0cf2 0xdf433a83850706 0x157c0a08677009a)) (q (w 0x63a589450ea2 0x41d48861107d 0x19fc2d484370cfa 0x19c42ca86730b5e) (w 0xe141c183770282 0x19dc026837d0cea 0xb3c1b840018d02 0x1e6c191895c8b4b)))))) (q (q (q (q (q (w 0x10dc3a8855f054a 0x19fc33786790b52 0x9442ca86730bb2 0x19d41bb809306e6) (w 0x431b81410ce2 0xe0c1c286190d02 0x633b804d06fa 0x40a0c2d911c5)) (q (w 0x19dc1be86750c32 0x147a000c04d06ee 0x14447e404d80aa 0x8cc3bb459580b2) (w 0x8344b545a987e2 0x9be13781fa8b93 0xec4243844303c1 0x1d443e0873b0a22))) (q (q (w 0x112a2e6c74b0fa6 0xb0418345d991b2 0x19b616083048ca7 0xc2a338c18903ad) (w 0x159a2a6c35f0a9a 0xc42000c0010946 0x15c43cd45678416 0xf143bb4571854a)) (q (w 0x11ec070843c8cf3 0x12bc274812c8cfb 0x1cd60ec86848cff 0x53241fc29b0d11) (w 0xd0418b4861824e 0x130443087349133 0x50c13a80428e6b 0x26c34248b1808a)))) (q (q (q (w 0x238e16c837491af 0xfec1fe83f10d29 0x10dc20e84470776 0x8d412882850d2e) (w 0x166c25087e51136 0x1a6c46b87350b16 0x58c17a80210946 0x12823f2c8b10d12)) (q (w 0x58c01087358e6a 0x235c3f2868f072a 0x226e05c861a8fcb 0x1f963f288b18bb6) (w 0x16c2483c29d0eb9 0xe84483492982d6 0x2fc0df85fa920f 0x1a3c251869b1252))) (q (q (w 0x17ea483c3a1120e 0x1a6c3fd8329017e 0x2dc30d492985ea 0x128c34783250bf6) (w 0x176c3df89071252 0x1f963f2866b0072 0x1cd2483c1d70d09 0x84492868d013a)) (q (w 0xa141ba492982c6 0x274496c2d50632 0x24a41c9868d126f 0x1ec0a180450086) (w 0x1a6a022c7e50d16 0x1144584929837e 0x176c0b18734808b 0xb5434683930042))))) (q (q (q (q (w 0x1ec18d831300b2 0x226c02287e50d16 0x1a3c05d861a808b 0x442022c0450e6b) (w 0xc4c18c831b03fa 0x4d40ee4111872e 0x1efc1cb875a9137 0xdf41d7475b808a)) (q (w 0xb54346875b1163 0x841cb829d0222 0x1ec01c85db0f7e 0x1f9434580450cd6) (w 0xf1421940458e6a 0x14c46b89068223 0x1cd602288d7016a 0x1cba3adc08b0965))) (q (q (w 0x1a4c073472f849a 0xbbc173845e8f7f 0x235e09a81d88fcb 0x241e04e806d0169) (w 0x42608c810902b5 0x23a208cc0170a9d 0xbb4456454f889a 0x56409c815a85db)) (q (w 0x22b607f83f28273 0x95a474c03f0519 0x9a4129495d84ca 0x7c41a8496b885a) (w 0xff42dc434f869e 0xfaa2dcc16506a3 0xf142e8475f8ebe 0x6244bb45d190fe)))) (q (q (q (w 0x5fc23a846092e7 0x1e8c05086a482ff 0x25f6440863a92eb 0xe643d1836b06d2) (w 0x2606028837492ff 0x18524c1c05106dd 0x1f44054985929e 0x25fc0eb863a930f)) (q (w 0xc6402982870c8a 0x1e8a4c4c77f1016 0x25fc1b849839306 0x1e8c4c487231306) (w 0x202c18883190c8a 0x1c8c4c1497f906e 0x26124c4c2871307 0x202c3bf897f0416))) (q (q (w 0xada4bfc8370f46 0x25fc4be42b784da 0x214c222497f8f46 0xc0e181845290a7) (w 0x1e8a4c2c469092d 0x25fe4bf880b05aa 0x1dc446f87230621 0xfec07485829317)) (q (w 0x118a2c1c3f107f2 0x160c1e5898d80a6 0xce443a86ff0372 0x1744c5833b05de) (w 0x147c4c388790636 0x1e8c4bf83990422 0x1dfc40588fd106e 0x121407487e68b07))))))) (q (q (q (q (q (q (w 0x8cc37f83f70372 0x92c23481fb12c6 0xc6c02e88a308c6 0x14c2ca898710f2) (w 0x147c2c1807110ea 0x1e8c4bf83990422 0x1dfc40588fd106e 0x92c4c187d08fcf)) (q (w 0xf2c1f8823303f6 0x147c4c585830fce 0x202c41b821111fa 0xc622c1c7a30efe) (w 0x1dfc40583111312 0x1cf437e47e7906e 0x262c4418583105e 0x258c37f82350636))) (q (q (w 0x1e8c3bf87e70496 0xe6441b880b0622 0x14c23347e792fe 0x262c18c83c70fce) (w 0x1e8c3bf880b106e 0x253c31345838b06 0x16323f3c24b06da 0x189a3f2c7e5124e)) (q (w 0x1e8c4bf8399071a 0x20bc4ba8370905f 0x20be4bf83990f46 0x82c41787e703f5) (w 0xe6441b880b0b06 0xb543bf87a312fe 0x22ea2c1c80b0f46 0xc4c114877f916a)))) (q (q (q (w 0xb5404e87a38632 0xfc287885b00f6 0x143e37b85830286 0x160a3f3c4370841) (w 0x222c05a480b80f6 0x20be2c1850f1016 0x27c41bc8f10169 0x160c417879f10eb)) (q (w 0x782287c6a50a1e 0xba44bc47eb8fd6 0x89e113837506e6 0xc5a174c95d0519) (w 0x8523bdc28d0ef6 0x85618c83130452 0xb4c233482f85aa 0x1b14485858290f3))) (q (q (w 0x216c2878395072e 0x216c2d187549107 0xc4c11483970d9a 0x2c405982d50632) (w 0xe5c36285831106 0x168e42d850f072a 0x2d23aac1030355 0x22ee01f888380f2)) (q (w 0xfc05a805310b1 0x143c1ca85830b46 0x160c2d1803f1216 0x1892485c583013a) (w 0x168c01f80b5011e 0x143c1c9890b0b06 0x168e0d987ea811f 0xe5436b807b011d))))) (q (q (q (q (w 0x160c28783931216 0xfe408e8104811f 0x1f2c215450f87e2 0x89c14547cb8866) (w 0x83c0fd4227851e 0x242e108850e8fd7 0x217a4aec1650295 0x160a076c0f301da)) (q (w 0x6fc2dc40f39116 0x222e1de84528b73 0x81a4bac4e9095d 0x115a49ec1e3127a) (w 0x13040a5497990ca 0x17941c985e292ff 0x181c1c986049307 0x19dc1c98674930f))) (q (q (w 0x160c40580b48cef 0x154438140f381e6 0xbca405c3d707b2 0x23c33b42f382ca) (w 0x22ac3bd88fc8cef 0xc343be477b8422 0xe4c37848ab85ce 0xe4c37949898dfa)) (q (w 0x1bda26ac1b509aa 0xc5a4c5c6cd072e 0x1162115c2330456 0x16144328423108e) (w 0x8ce1de886909e2 0x3cc2c180b3105d 0xc6c47d44f190b6 0xc4c107877e908f)))) (q (q (q (w 0x1244252420f8632 0xb54107477f87ee 0x216c4c584f1041f 0x160c07980b30162) (w 0x216e16b83ca89e3 0x19dc01084d510a1 0x3cc278803b1306 0x2cc49b44d58b06)) (q (w 0x21a62c180f309e2 0xc4a47dc1630ced 0x261c0eb834700b6 0x135442881b31112) (w 0x19dc05980b10042 0x3cc278803b1306 0x1f2a26ac8690b06 0x16c1e48319050a))) (q (q (w 0x1144648183030e 0x2cc047888d09aa 0x3cc434858309e2 0x8443bf889090a3) (w 0xfe23bfc4f110a2 0x214610888fd10b6 0x11446481831111 0x1dfc428888d09aa)) (q (w 0x13c4059808f10d2 0x2222022c58301e6 0x23f402d80b103ae 0x3cc2c180b309e2) (w 0xef43e5888e89ab 0x60c44680e907da 0x7f40c389890792 0x232402d8319050a)))))) (q (q (q (q (q (w 0x11404784d50216 0x3cc27885830166 0x130447d814e8217 0x19dc4c1810b0af6) (w 0x114074803b0042 0x24b42c180f309e2 0x3cc05880b309e2 0x23c3ef40458b06)) (q (w 0x15405a40f3808a 0x114407410b813a 0x49c02981dc89ab 0x22942cd84c1029a) (w 0xdd2278c2510dc2 0x3cc43684f10216 0x1e7c2c1809f016a 0x59c1ca84d5008a))) (q (q (w 0x2112085c2a501e6 0x6a40d681af01d2 0x1a8226ac37500b6 0x53c07481ad0306) (w 0x13bc2c788a489e3 0x94437084f10cef 0x2cc058816709aa 0xa940b386768167)) (q (w 0xfe226ac3950dc2 0x16c1e58375050a 0x49c36f81dd0e5a 0x53c0a680e901e2) (w 0x13560b3839509aa 0x1354437894b06e9 0x42c059868b0162 0x21b43cf80f3054a)))) (q (q (q (w 0x203c02283950b06 0xa4422440b3808a 0x178405c86228217 0xe5402285830166) (w 0x2cc01088748167 0x2ce022879f0b06 0x203a1cac2a51149 0x21da059c0450166)) (q (w 0x14c0d344d5824e 0x213233bc1ab09e3 0x1e7c4078583013e 0x143c37c477f808a) (w 0xa1437d83cb0466 0x49c37e837504a2 0x7640b9818900b6 0x27c079808f03ae))) (q (q (w 0x1dfc347879f101e 0x1142c1886d0042 0x203c04f88370166 0x116022879f0b06) (w 0x118a047c0f10df1 0x2ec31240b380aa 0x3ce1cd87c7008a 0x2d2119c46b0de1)) (q (w 0xca41a845838136 0xef422a4351837e 0x10b413484328eff 0x1e360b2878c8f3f) (w 0x1f7e01580350bad 0x1f7c31f80270bbd 0x203e101827e8fbf 0x112a2efc29b0bbd))))) (q (q (q (q (w 0x13d40a84845853e 0x216e01a874e90a3 0x1a3a3fbc0f10fed 0xa6c13e408f811e) (w 0x10d429c872090d3 0xa6c219842d046a 0x4ac25984ea8a73 0x21b6097826a8257)) (q (w 0x139a437c64901cd 0x160a43ac4610b1a 0x24bc109458380da 0x22261e283f890ef) (w 0x118a446c3c507e5 0x26c352488f80b2 0x10e081804291f7 0xccc2f94937842a))) (q (q (w 0x8f413d49838c66 0x262616b8214930f 0x9524c5c11b02b1 0x7ea12ac375116a) (w 0xdf431242cb8596 0x264623586d2931f 0x1a524c9c46b0bdd 0x4d42194995877a)) (q (w 0x26664c78626932f 0x1932447c88f0ce1 0xff4223499b886e 0x13824cfc165133b) (w 0x23ba270c39d047a 0x1d8a4d0c3a7008a 0x161420f49a384be 0x8f41b149a59232)))) (q (q (q (w 0x26a604c8370934f 0x24ca181c30307cd 0xdf43214933886e 0x21bc07f87ca9357) (w 0x117c23384750312 0x16433849ad878a 0x103c1f980ff0f96 0x11d40fd886f049a)) (q (w 0x1ec41e2864908e6 0x135a3d8c20d078a 0x1ec409e887f049a 0x135a3d8c20d0c92) (w 0xf1432487b10f3e 0x103c1f944d7841a 0x10ec4d6886f0f63 0x11d40fd824d10fe))) (q (q (w 0x192426b845f08e6 0x185226bc20d078a 0x16d402780590146 0x93443f827104e6) (w 0x9ce1e2864903ea 0x4c44d6c413118d 0x62431d49af81b6 0x9cc0fd858d1363)) (q (w 0xf14324820d09ae 0x135e16c825284e7 0x6a227bc4f7029d 0x135c2e849b390ea) (w 0xb5c109827303de 0x26c4233427384e6 0x6aa139c3c504e6 0x11d40f644d78926)))))))) (q (q (q (q (q (q (q (w 0x26d60d4850e9363 0x192423b85b500aa 0x26c40f6818d031e 0x11de3cb83c504e6) (w 0x117423d848f1369 0x11dc437813105d6 0xfe402a8743023a 0x16c23083c504e6)) (q (w 0x61c287445d878a 0x123c22e8466891f 0x47423b886f0262 0x9cc3a183c507f2) (w 0x7c4239867888bb 0x16d420681fa88ef 0x192402d845f08ee 0x11743cf82730e86))) (q (q (w 0x103433e4477878a 0x11dc230858d03f6 0x1d0c22e842d0f3e 0x9ce32483c504e6) (w 0xa2a206c2510515 0x16c222ec2b1007a 0x1da449a44778366 0xb042a6448f877a)) (q (w 0x1ac419485fc8a9b 0x8c611884128cf3 0x1b123b4c3330be9 0xc4a3cbc601064a) (w 0xc9430749b180b2 0xf1c23349b58df6 0x26e6139864e936f 0x26ee090811d02b1)))) (q (q (q (w 0x26f60f782570e49 0x26624dfc17d03ad 0x1a224e0c37706e2 0xcf417649c3806a) (w 0x3ce17a80f285db 0x1d2329c39b0ca5 0xe8c4954075874a 0x27161cc874a9257)) (q (w 0x16022dac8390b69 0x794123458187aa 0x173e1ce85ce848f 0x15da095c0d30255) (w 0xf4c3b7457783de 0x3b606880ec8edf 0x244a201c3d10805 0xe944af4913872e))) (q (q (w 0x19b61cd866c92bf 0x21a21a1c3430fb9 0xe5c4a947dd872e 0x223e0c4888e90d3) (w 0xda1cdc39b0a99 0x118201bc4ad098a 0xdc2262c58d08f6 0x84c3a1454d86ee)) (q (w 0x271e1de83e892a7 0x15624e4c20307d5 0x272e1eb81f707b6 0x104a10bc9bd042d) (w 0x102a4dec3f3125e 0xa7c364440b922e 0x1e7c21e49178bca 0xff438d49cd885a))))) (q (q (q (q (w 0xff438c49cf8e26 0x1c3c07349d18e22 0x21de43b83f893a7 0x1b6249dc0791275) (w 0x275637e86e70ca6 0x108a4ebc46b0dc5 0x11a423249d9847a 0x21d60c2887488cb)) (q (w 0x1c2a4edc2c108a5 0x39c4eec70f08d6 0x27861eb80e693bf 0x11e20bcc17901cd) (w 0x744b342eb85d6 0x278e235869a88f3 0x9aa4f2c3fd0905 0x16423349e7826a))) (q (q (w 0x27ae169845e93d3 0x14a24f6c09906e5 0x4bc0aa49ef9286 0x27ce04c861493e3) (w 0x17d24fac18303a9 0x4fc21649f780ee 0x59c2eb49f9939a 0x27f611a837493f7)) (q (w 0x15324ffc07d0351 0x4040bc454d8572 0x1932500c1a90356 0x2802139c64f04e6) (w 0x4041f9812309e2 0x28061da80448203 0x280e36780f10d11 0x180a502c3bd0dd9)))) (q (q (q (w 0x12f2503c06b00c2 0xe7c31f44bd81e2 0x18c3504a09873a 0x1a2a505c5fd0c76) (w 0x283650385fb00c6 0x283e07880610c19 0x39a508c6f701cd 0x8d42104a138e06)) (q (w 0x25fe4bf84a0942b 0x3c438a4a1781e2 0xb4c3d14a198d36 0x165e1d285968f47) (w 0x217a50dc06b033d 0x28760a7814b002a 0xb640ee842911cd 0x242250fc0a1123a))) (q (q (w 0x118a510c875091a 0xbbc2734a23891a 0x289e093814a944b 0x1b22059c0530165) (w 0xd40564a29806a 0x27564a289d49457 0x118a2d8c1b50b61 0x1fa41794a2d830a)) (q (w 0x16c49347e98366 0x28be0228750924f 0x1b82518c1850d41 0xeec21a84170856) (w 0x12342a94417846a 0xeec518846708c2 0x106c21986e09463 0x106e11a83bb024e)))))) (q (q (q (q (q (w 0x106c5188a170d15 0x285e0b284a3008a 0xa6c36285770f25 0x5944bf45778522) (w 0x1a2c07884a3008a 0x8e623582389463 0x1b5a519c38306a5 0x279c3504a3584a2)) (q (w 0x180a51cc6e1146f 0x28f60df8a3b9076 0x120c51fc1af09f2 0x1cec41e899f0936) (w 0x1b941fe85150a2e 0x180a520c1e10d42 0x2904521c1bf018a 0x19cc37284a50c46))) (q (q (w 0x15fc3f14a459472 0x28e43394a478f8e 0x29165228a3982ca 0x2926234890913ad) (w 0x292e3c5805511cd 0x7840d784f90d42 0x2936223859b0e66 0x188a527c0c10fc5)) (q (w 0x49c2104a51818e 0x5ac52885e094a7 0x10dc37283fd149a 0x1b8c1dd8a4d894a) (w 0x2852522ca45077a 0xf40ab828b024e 0x128c02284a0942b 0x4b2528c733148a)))) (q (q (q (w 0x29560a7814b002a 0x1dba52bc44b07c6 0x180c47981bb057e 0x15dc151883b0dae) (w 0x1ad4223844b082e 0x6bc36c83df0cb6 0x1d442c786e30776 0x105e52284a3008a)) (q (w 0x1b1451ac53d1469 0x10cc0ec85390112 0xf8c0a581270836 0x19cc25186d907c2) (w 0xf8e1dd8a4513ce 0x10d421681271461 0x9641f18447082e 0x163c250874b0982))) (q (q (w 0x19cc25180450ea2 0x105e1dd8a4513ce 0xae409388e71461 0x1b5c21a88f3085a) (w 0x295c1f18577088e 0x1d2c2c784c104b2 0x285c1ef87510942 0x15bc27689e70ce6)) (q (w 0x1a8420b844d0786 0x29440f083bb008a 0x1b8452284a30db2 0x59451b867287c7) (w 0xf8e37083e3082f 0x10dc1be81eb1249 0x106c4b986d68837 0x229448782a10d42))))) (q (q (q (q (w 0x1ad43a8858f0b7a 0x11423e83bb0db6 0x291421b84a30db2 0x106e1f183bd0dc6) (w 0x14e61c283830a51 0x23bc15082e30b01 0x250c29c880d0b7e 0x10dc3a8858f121e)) (q (w 0x1b141488a148aef 0xef42bb841a8b03 0x196c36d86b507c6 0x128c36c804508fa) (w 0x49c4e643e3948a 0x15de27887548837 0x3ac11c4a178206 0x1a2c27c81730336))) (q (q (w 0x11a44eb8a4908c2 0x128c372865b0db6 0x1b8435089e70ce6 0x28fc37240eb8776) (w 0x3ac24142398946 0x2954279873b0976 0x43420489bd01d2 0x279c3398239096e)) (q (w 0xeec32d86db0d42 0x15bc27686e10dbe 0x128c37283e3077e 0x8e643a8a4a81d7) (w 0x28ca279c32f1221 0x3ac5174875870a 0x28ec34540eb8a22 0x6bc25b81b10376)))) (q (q (q (w 0x244632d86db03c2 0xefc2b786a101d6 0x28ba075ca3907c6 0x205422b43bf8946) (w 0x14a41bf82df0f92 0xf04491846b04be 0x101c20484b70ade 0x115e21b88a5088e)) (q (w 0x97417084070a51 0x11ac21084850906 0x9ac1e081271246 0x115c0ef89430ade) (w 0x1b943508623086e 0x1ffc39d883d077e 0x145428b88411096 0x1b6c35a85110a26))) (q (q (w 0x115e07583e30cb6 0x111c15181170815 0x196c36d81e1114a 0x16041d74513886e) (w 0x27b436b458190d2 0x8d42c0837706fa 0x178413581270842 0x5740b2816b0ce6)) (q (w 0x10dc49a85890a26 0x11436c855f0b1e 0x144e23e84a3077e 0x7822c0c4f903c1) (w 0x144c37284a51486 0xf8c07584570c46 0x2407d4a318d42 0x178207dc14b029a))))))) (q (q (q (q (q (q (w 0x144c252816b018e 0x3ac22b86a10c46 0x26fa075ca3107c6 0x3407c43e3812a) (w 0xfcc4dd89bc81f3 0x135c24984f088af 0x11e226bc7bd0206 0x111c47c841f0802)) (q (w 0x1d4449a858f0b12 0x1b8426b86df086e 0x1b6c2518045146e 0x135e0a180eb0cb6) (w 0x40c4de81230aed 0xdb436b44f18f7a 0xae41ae823506ee 0x1ffc44588f91246))) (q (q (w 0x16442ae88411096 0x111c37189d70b1e 0x28dc3708437149a 0x13c436f83fd01d6) (w 0x11e21aec4d70dca 0x78447c841f0362 0x1d4449a85110b12 0x10dc075865b0db6)) (q (w 0x128c0228a370dc2 0x1f1a26bc68b0286 0x49c0ec80910132 0x144e4208751083e) (w 0x11e647c8479083d 0x2540eb4577886e 0x162c283819b02e6 0x1b7c1f980e90aee)))) (q (q (q (w 0x111c1fd83fd0812 0x1a8431185130b1e 0x1b6c51b86e1086e 0x1a2c0a180eb0cb6) (w 0x135c27c84d70dca 0x1154371435d86ba 0x69c4a4817309af 0x78407481af0936)) (q (w 0x1f5c43285110296 0x3ac49a89190ea2 0x10b409380450d42 0x25262518673086a) (w 0xd4c0e1832d11dd 0x136406c850b10ea 0x78411182a1022e 0x20f428884470892))) (q (q (w 0x1b6c35a89350ea2 0x1b64022847d0cb6 0x6444a484d98946 0x26429e86d68a17) (w 0x10cc0ec82350112 0x201a219c4a30db2 0x40636e810107c6 0x1b7c52081af1479)) (q (w 0x19cc21681330202 0x142c35086230dca 0x10244d184488203 0x25a42c782df080e) (w 0x291c3a885bf0aba 0x1b8c08084350176 0x1a843118a490472 0x3ac32d86db0d6a))))) (q (q (q (q (w 0x142c252850b0dca 0x289c4e6410186ba 0x231c1f980db01d2 0x126c0bf84d68473) (w 0xfec2078447100e 0x64c09986df0472 0x219452a843301e2 0x128448c84c1103e)) (q (w 0x128c022868b01d6 0x1b8435083bf0b1e 0x6c425784e90ce6 0x1b6c1df851103c2) (w 0x10ce311868b0cb6 0xe2c26bc0990e71 0x1d44285c7c70fc6 0x1a8439cc6230176))) (q (q (w 0x120c24d84469293 0x1b7c27a82389347 0x142c4d183fb07fa 0x16ac35086230176) (w 0x13e425289490b1e 0x1b8408084330dca 0x188a080c35d0ce6 0x10dc07586a10a26)) (q (w 0x1f240c188588473 0x127c12f835306fe 0x36435086231492 0x22942238161080e) (w 0x1b9411c858f0b7a 0x196c36d86b509b2 0x40421b835d0ce6 0x23742df41618322)))) (q (q (q (w 0xa8c06c887506a6 0x78445281b10542 0x11436c85110b1e 0x1b6c35a84a3077e) (w 0x1e421bfc4370cb6 0x1a8431185130a22 0x19cc075837f09f2 0x1a2c080843706ba)) (q (w 0x138c07d410182c2 0x135c31140fb895e 0x5861bb837d0dae 0x28ba1aec0990c45) (w 0xefe37086a10e72 0x9221aec35d10b1 0x58429c86c5043a 0xec41d7837d070a))) (q (q (w 0x14dc37086db0d6a 0x7640448a348493 0x1e2a219c2350852 0x6140f081af0e56) (w 0x8e611c83be89af 0x25921dfc2d91101 0xb744b4450b8042 0x14a429c846d11de)) (q (w 0x1f1412482a10546 0x11436c89351222 0x92607586db0d6a 0x128c3728a3f03c1) (w 0x4041e286e30492 0x1a8411c855f0a22 0x12741d742498dc2 0x14bc1f345138892)))))) (q (q (q (w 0x1d9c40f843f0866 0x1ad449a891903d6 0xa8414880eb0db6 0xa6c36281610546) (w 0xa6c3628161075a 0x128c02286d90a26 0x135c27c416188fa 0xf24226816103c2)) (q (w 0x40435082490dbe 0x16f42c7855f0a22 0x13620b0c6e10472 0x2692124c43706fe) (w 0x1e3c1ae81270f8e 0x160435080eb030a 0x129421b86230176 0x10541e582390a22))) (q (w 0x4060b082490202 0x1f8a0b0c6e1082e 0xf410942398072 0x9260ac892f07f2) (w 0x10dc49a858908f1 0x1b6c251804506ff 0x5a40b280eb0cb6 0x20bc1610202)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,1805979736741068806),(7,6937391252185562137352696987500616),(27,193138595101796550231355113478),(33,8523323604193573470351),(34,1835103),(38,1040450275608486039),(58,1288072926217846801),(71,8486511180284925698087),(89,16376553623),(108,222108060024866),(117,14362107990),(118,3800479675433942835210),(121,14630510679),(123,53332421509151),(124,10847144907794660253719),(125,6125540270295956640532462764884002),(128,14362001456),(132,1035927981598785678),(133,202324166148144),(136,1094503917571096746),(140,32039412254177977467789318),(146,7416487435123968778406),(149,297262867059654662),(150,163834346430474),(156,1053944579131490446),(160,133605428519069),(176,14362165334),(186,20535754803),(187,20536246323),(188,8412557571359201657000),(191,1121529913046163637),(210,828762947891413043),(224,121502545199184),(245,63140763971218915807341201539184787522),(246,16376553698),(255,195170025144354),(259,12027664488512367419398),(260,12027736546106405347334),(263,8523422703179806228630),(266,1035946125889749142),(267,70730646931632093518160014),(275,8412701699742960402574),(277,128107534688406),(278,13872496536164938219545),(280,136355079921832),(281,1089990964712218714),(283,11437373169657520209951),(284,7896134301287925801055),(287,423388948615282714),(290,12175256455500821782538),(291,262473514573395310948597170186),(292,69823804974933240582553745),(298,1053962723422486682),(300,3514715),(307,1026942225639629000),(309,1532074),(311,1067478470241165512),(313,1040418382992457758),(321,7969961829225159319755),(342,1026944424327389391),(347,1008927826593251472),(349,2028466291749516060052333485178886),(353,1121523315976626377),(354,1522279352254496851),(357,1026938926702100680),(372,8634058125027915120782),(373,134706416476340),(374,8412728729038447386839),(376,12322888965331752706122),(377,175925551816729),(380,1058459725644046478),(382,36574249222369282846285874),(385,35063091988392191936053318),(394,972895731106103367),(417,136903627759817),(418,1026940026482163865),(420,1121521666642092236),(421,68916704768358342830153928),(423,1117015867454570648),(424,544992185599524889),(425,14942313105852063088706),(430,986405978689126486),(447,32342455464910515949862946),(448,74055081818198237516447800),(458,1657383493254381585),(461,34760011924705551143452694),(469,1058460275534569670),(479,133605428519099),(480,194621209362531),(481,194621209395299),(483,15705358563),(484,16242229475),(485,16242262243),(497,12550840477),(513,36573880323514957749043234),(514,13208413748962376736809),(517,36271648864116496652369954),(518,1058466322915647630),(520,128108541313192),(521,136355079848104),(523,16711860310),(525,129207784276011),(530,36574286174413574424428624),(535,8670987641972487217325),(542,15906472108),(555,9150625516330419536014),(557,133605831172309),(558,1013423729169260689),(562,1094498968359288949),(568,1675405039932162132),(571,51680737886233),(573,136355885252788),(575,13577348622738778431536),(583,4243233078744483151910),(588,120409073991839),(592,3539038),(595,1751936541212622854),(596,1035945575932575886),(597,1769950939722104838),(598,1787965338231586822),(599,213311967002658),(600,513465336524505122),(601,1823994135250550790),(602,1842008533760032774),(603,224856839094306),(604,1117021357562339383),(605,3449143),(606,31435871654542306642878486),(607,3514655),(608,3547439),(609,1860046026913366058),(610,1117026313418735794),(611,3547409),(612,3514649),(614,3350811),(615,3383583),(617,2744607),(618,1360181105307025455),(621,133605160050838),(622,14499591248083033849922),(623,3187043),(624,481935193277063182),(625,3186983),(627,136355885252793),(628,3186987),(630,3350827),(631,3383599),(632,1117019716348993711),(633,12987052816779058995273),(634,2482270),(635,1508732266602610702),(636,1117010367546572857),(637,3186995),(638,26843988019),(639,1382641371768242182),(640,3383607),(641,1666398390298755122),(642,29319919527915763146113046),(643,3547447),(644,10551974489564368805902),(645,114363101437967),(646,3350841),(647,1040455772025569454),(653,57179973812272),(654,3187015),(655,1040450275608510671),(656,14647165200672710262850),(657,3318087),(658,1288077325875011610),(659,396364600662482975),(660,15052993570294320398402),(661,122408203798455938494070850),(664,252563344724350999822212349958),(665,3187019),(666,114363101438023),(668,15052993577442286829634),(670,1558298803491651610),(671,3514703),(674,23689887792),(675,1657383493724545103),(677,1612355193965133894),(678,120406858768467),(679,124807925784691),(680,1044962122311327951),(681,116010826260658),(683,3383643),(684,8707921672962785788108),(685,32342455320769489149427718),(686,544999333834850398),(690,3579064711049407315990),(691,972895731106570441),(693,126457998663854),(696,3984933620768070565905),(698,58830180974640),(699,109411734728769556049100834),(702,8412701696994047139994),(703,129207784661199),(705,102815008759950),(706,3416427),(708,3481963),(710,133605831123122),(714,127008023109787),(715,2914918868503522131982),(718,136349642858551),(719,8634058125577939419334),(720,3449203),(721,247724370334785558),(722,120960977641626),(724,9150625517433354133702),(726,3121529),(727,129207382008015),(728,66526762164272),(730,1117026313418997970),(732,544992185666625561),(733,1526756559844098054),(735,63778922938460),(736,127558852591655),(738,133603012305055),(739,12175256455500821782571),(740,1121523315976560841),(741,133605092802710),(742,544988887534731320),(743,4243215057748501389391),(744,1094503917571113162),(748,194070782279728),(751,927820694585745424),(809,12618090910408166268950),(822,12618090910408166268998),(824,16308986010),(827,12349530278),(828,1116994972370542679),(829,133605160050871),(830,1117027413668823244),(831,3911160127231346622474),(833,1121529913046376658),(910,1094495120471548102),(911,11678122033),(912,1504255607157899334),(913,125359158403281),(914,113813011112078),(915,11142049619144025038865),(916,3383655),(917,12550815895),(918,133603213525146),(919,1058459725644292241),(920,129207784538314),(921,3547457),(922,12215115830),(923,3468240113826888073230),(925,3449209),(926,4464630038625644118090),(927,423369154989801494),(928,21475295249),(929,1094503917638443206),(930,1585320401054597151),(931,1693419988130259032),(932,2892063),(933,3506270),(934,51679127093270),(935,51679127060494),(936,3383390),(937,544992735825428536),(938,1040432681274695830),(939,990912329042026706),(940,1121529911972421813),(941,122407096840658888262115334),(942,53332622901328),(943,1697914241036107814),(944,4464634540025912688710),(945,30226244885683271100596258),(946,544999332895195192),(947,3481959),(948,5829855740962542395422),(949,8486326530506415726742),(950,544999333499224152),(951,4021768550024229486626),(952,1058466873409683663),(953,1058466323519676623),(954,36574286156398625823326246),(955,9150625517433353994438),(956,1094495670428688586),(957,8523422700980246069390),(958,8412692695292820635790),(959,13651113095330943262770),(960,544992186069549104),(961,1026937277300465809),(962,133603012305049),(963,3547423),(964,11142297321521979711530),(966,486445937515118606),(967,133603213631658),(968,21475295279),(969,1058470171944542412),(970,114363101986887),(971,7896134288640320413774),(972,108205613165563492789141574),(973,1585320401457315857),(974,932341891634348191),(975,129207784546474),(976,120960977617055),(977,8966144560948835467414),(978,15200662105624205197360),(979,1013423728900579470),(980,968374535870169230),(981,1396182408629731366),(982,118761684885527),(983,8412710711340798976150),(984,1121523315976249510),(985,4464594007628595003440),(986,127558852821031),(987,914316493377454158),(988,1445681871819423758),(989,28411527860064937010446350),(990,1044962122311065775),(991,819754099772031030),(992,3514721),(993,2892097),(994,3481935),(995,119861130018911),(996,10537361498),(997,1058470170803519662),(998,8486475169637500305608),(999,8412728729038447321295),(1000,1040449725382910154),(1001,3440734),(1002,119861130412127),(1003,3481903),(1004,208914994782300),(1005,8264857495984155508782),(1006,1504255607157899278),(1007,927828394320977935),(1008,1914056233065988110),(1009,117661569892447),(1010,1094498968695120082),(1011,199018785882154),(1012,247725470450393110),(1013,8523422700980582056135),(1014,3449175),(1015,2810143),(1016,3383639),(1017,2629726),(1018,118761685827735),(1019,3800452647788931833870),(1020,1040432131183337622),(1021,9150593984536427307062),(1022,14765744330),(1023,3416445),(1024,1117015865104793657),(1025,1121496924475826326),(1026,932341891634380959),(1027,963869287847886934),(1028,14315123807345938333762),(1029,125908511481958),(1030,53332622934096),(1031,100949106390486919353589774),(1032,120411020517526),(1033,932341340804694166),(1034,12550619187),(1035,1094504467595583658),(1036,14497276102),(1037,3383631),(1038,2892111),(1039,3416411),(1040,968388282987126926),(1041,125908443971679),(1042,1040432130981970062),(1043,1117012564959494239),(1044,1612355193964904486),(1045,1117005967889727583),(1046,1117010365936238687),(1047,1035948325248549014),(1048,8633787858466026315806),(1049,8929278060856559296542),(1050,8634085096041432768608),(1051,102815008768142),(1052,16309330130),(1053,102816686727321),(1054,3481969),(1055,927841585306673206),(1056,3383659),(1057,1666456668710273139),(1058,1657381842778980369),(1059,118207567044679),(1060,1634873192974450744),(1061,3383667),(1062,12550856858),(1063,8486484158686758821927),(1064,423364206314962958),(1065,203966655561808),(1066,113812742193233),(1067,102816753819802),(1069,423381798836494358),(1070,247613398103517356855681695750),(1071,3689646074309831114758),(1072,1360181098931675150),(1073,1116979576859156510),(1074,3416435),(1075,990912328639144095),(1076,193520556802127),(1077,13208332681418425950255),(1078,12550791341),(1079,810742502202261534),(1080,175929981067312),(1081,1693419987257720888),(1082,14942313113000029519938),(1083,1040455773099507878),(1084,1094498968963571890),(1085,74962366992199753001500882),(1086,120410953302203),(1087,1094504467595583690),(1088,120960977617083),(1089,100615985512590),(1090,13355960682153647882282),(1091,986391134678106271),(1092,1094503917571063974),(1093,13651113095330943262802),(1094,1094503917638443174),(1095,16376553659),(1096,127008090284239),(1097,8264825944947636494359),(1098,120409074057375),(1099,1058466323049865370),(1100,1013428126947156118),(1101,1058448728716075162),(1102,68917073721256414755258518),(1103,972895730905194646),(1104,1013428127551529110),(1105,1094495120404332698),(1106,202317320814640),(1107,3449191),(1108,123709488251030),(1109,8412692696942356586638),(1110,1044962122311000233),(1111,972895730301067417),(1112,1585320401457340496),(1113,936862535503962271),(1114,120410617782426),(1115,120407194779790),(1116,1026944424662982860),(1117,932345739924988058),(1118,12322848430735546228806),(1119,1026944424931451080),(1120,13872496542212252172313),(1121,1914089222441615402),(1122,123709756686490),(1123,8560329705972183711912),(1124,1035928531555958934),(1125,1117012568180719711),(1126,1094477526070509718),(1127,1094477526070542490),(1128,963883579619401744),(1129,8296332500252484433236495423520791),(1130,127558852821063),(1131,129205167055002),(1132,3023201),(1133,1094495120471548054),(1135,1058466322915647686),(1136,6715263390866586460175),(1137,133605361270938),(1138,1288077324264357913),(1139,1094498968359362743),(1140,936862535235526815),(1141,101167352160406),(1142,544998783139381304),(1143,53332622934104),(1144,12550619287),(1145,53332421525578),(1146,1099011915513651410),(1147,8634067138824709456076),(1148,199018786078794),(1149,123155973890144),(1150,1040449725517127830),(1151,1630361895557636173),(1152,1094495670428696791),(1153,936862535235395729),(1154,202318260568105),(1155,120407194804366),(1156,1099011914909311159),(1157,8523413693780991590574),(1158,1657384043480358991),(1159,1657384043413250121),(1161,193520556769359),(1162,53332622901327),(1163,1008919575893114961),(1164,3407966),(1165,1040445877025063113),(1166,133605361270971),(1167,1058469622188753101),(1168,1445708813008863320),(1169,1711434386572664924),(1170,6510305368),(1171,14497276083),(1172,1116992766971658265),(1173,1288077325875011598),(1174,8080642292014457733263),(1176,27649310768),(1177,58830852178000),(1178,3473502),(1179,532377693099126095157727985807),(1180,134156727763099),(1181,101167351980187),(1182,247614002861602096447494873094),(1183,6510305359),(1184,1094503914618151085),(1185,224856839168034),(1186,3514711),(1187,202317119479885),(1189,14161502362),(1190,1842029978868023330),(1191,1026942225773822109),(1192,1728699),(1193,73450914556265487358607560),(1194,3724368744495445259213762556098501381221564482),(1195,118211594469465),(1196,8486466158589753508040),(1197,113643491678315715204898855),(1198,166029410254886),(1199,454634856566628982002666284584574281596959),(1200,213858098962442),(1201,1121521666105204940),(1202,114363101986891),(1203,3689556003966953996298),(1204,522480785271013458),(1205,8670987648019868508330),(1206,28412671598735401207119889),(1207,102816619479190),(1208,129758144053347),(1209,133605831172283),(1210,164383699566626),(1211,133605831172274),(1212,1878064824006098994),(1213,133603213631642),(1214,990912328638906398),(1215,423364756406353958),(1216,120410617757847),(1217,1116978479696191577),(1218,1121523865061097589),(1219,100949253964441708053258310),(1220,1094501167718318230),(1221,833262699832221838),(1222,134156727763095),(1223,119857237205085),(1224,1089984367642452046),(1225,1089950282781990928),(1226,8486321992267675230262),(1227,1058470170803527855),(1228,123159933321309),(1229,128653464543262),(1230,1657391190574424112),(1231,1657391190574424111),(1232,6510313560),(1234,486447590205538346),(1235,104576031423286146071388186),(1236,990912328639144093),(1237,981871586695684126),(1238,74961924229792541808378024),(1239,614089292400864661346956189867),(1240,118761685475478),(1241,9150679559526484951190),(1242,8634085116382599127127),(1243,1094503367748239538),(1244,1058472916629209118),(1245,128104850071694),(1246,1117019716348870822),(1248,1008921775722152029),(1249,7600878243190485016591),(1250,28723388447),(1251,13208386729564038815782),(1252,13208337187767973437478),(1253,129207985979598),(1255,1117025763930816617),(1256,1117021365884239977),(1257,1116991675178483832),(1258,1062225701984066208323351543830),(1259,1089988765688963158),(1260,13355924648408021327914),(1261,13651113095330339184727),(1262,136355684065397),(1263,9150675030637351862389),(1264,124806650757288),(1265,1116992770998689846),(1266,1693419988130259000),(1267,15772115119),(1268,133605830836379),(1269,1099011914909573335),(1270,990912328102273181),(1271,30226244885683271100669986),(1272,842269899086995622),(1273,986391133335805982),(1274,12550856874),(1275,7932924197298468274200),(1276,129207784317098),(1277,711647909250457630),(1278,120410617364555),(1279,118209849516210),(1280,1810527),(1281,8486430115490425069607),(1282,8486484121854260568154),(1283,963853886832238615),(1284,113260301639771),(1285,963872585443115031),(1286,963870386016215063),(1287,69518842685763405895426071),(1288,1008905284121591904),(1289,1035926881885814886),(1290,896331460222980056011221336171),(1291,127005942538415),(1292,9150620988537844391975),(1293,11437373169657520111647),(1294,6125535308259708666850682482212870),(1295,8966176086144348250290),(1296,1094498966815842487),(1297,1121529911972405426),(1298,136355885293753),(1300,8265069139324829949967),(1301,10551960991960700018710),(1302,1099011913835569335),(1316,68312204856963839812345942),(1318,74962366951658002385264726),(1319,1013427577728147551),(1321,1630397080600928330),(1322,11143175551486863466534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564117,get4 s2564117 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564117 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29240ef88490aed 0x594075865b0db6 0x1b7c1fe86a102d2 0x4040b2867309e2) (w 0x10ce20b86e502c2 0x1f1a11cc03d0471 0x201c0be80c106ba 0xdfc11c8157025e)) (q (w 0x3ac32d86db094a 0x1a8420b816102d2 0x5ac2f0824901fe 0x4040b2867302ba) (w 0x49c26185aa8493 0x8e44eb81570906 0x1b6c21b837f149a 0x5a40ae80eb0cb6))) (q (q (w 0x5ac2f081650ce6 0x10cc27c81610202 0x1b9412486df07fa 0x1e9c5274249882e) (w 0x129411c815907de 0x3ac32d86db06fe 0x594339816902ba 0x105c080816b0bc2)) (q (w 0x58420a8249078e 0x4062c4841e81d7 0xf140b0c0ff0f61 0x92621b89a48473) (w 0xd763f182510f8d 0x21121bfc2911165 0x840ac441782d6 0x10fe15288b08867)))) (q (q (q (w 0x27ba23cc067094d 0xadc14544c38542 0xb425942b78e4a 0x283432044d78062) (w 0x13e626b80d889b3 0xcd626e85550669 0x4fe09d813f0861 0x1e4226ec3bd08b1)) (q (w 0x61c4bb45138fe6 0x155607e86768a5f 0x18c2285c50b0841 0x6d430d457788d6) (w 0x13fe27f81768b03 0x12b625684cb0119 0xb1404684cd0a91 0x78c0f3830a811b))) (q (q (w 0x51c0ac80008997 0x13360ae802101d2 0xa2227fc0d509fd 0x10ec218454983fa) (w 0x196e101886a8877 0x19ce01780330959 0xfda2efc2a50bbd 0xc43ad46d9881e)) (q (w 0x1e2e0b681568e73 0x270c31c47a7825e 0x167449485fa8f63 0x212632e84ac8fe7) (w 0xbd450680650be9 0x5bc07e815890b3 0x25141ac830681fb 0x22c63a588ef0e9a))))) (q (q (q (q (w 0x23762f881b50bb5 0x1e42477c37d0bc5 0x12da488c8690f86 0x13dc4074929837a) (w 0x6bc0d544f781e2 0x24be0a781e101d2 0x1b5e36b806b0d19 0x203440f825b06c5)) (q (w 0x14e24a4c37b1232 0x5942d84977896e 0x269607889c89347 0x1b424dfc20307d9) (w 0x160431949c3886e 0x1a240da86d48b03 0x1efc0da89d29393 0x197435b87628f7f))) (q (q (w 0xdf437749cd8dd2 0x28be0108288944f 0x39a518c2bd10b9 0x3c44e3413b8276) (w 0x1aac4f286b09467 0x1a7c01a863a946b 0xc9403188b0946f 0x180419986d49163)) (q (w 0x28ee19986b09473 0x17f251ec5e901cd 0xc943064a3b9476 0x290612887ca947f) (w 0xc5a521c3ef0631 0x2916108880b0b52 0x84440585a90099 0xf7c522404d87be)))) (q (q (q (w 0x291e1ec83f0948b 0x23aa524c3fd0ea5 0x10dc4ce48eb80de 0x293621b85be9497) (w 0x1752527c62b01cd 0x26d43704a51854a 0x17f419286a094af 0x17cc192862294b3)) (q (w 0x21660c8885894b7 0x261a407c3a1101d 0x14c3954987873a 0xe5e1cb84f28e57) (w 0x10fa279c189143d 0xf4420543938726 0x10fe06989668817 0x1412424c6b71091))) (q (q (w 0xe9442d43998732 0x216e1ce89a68a0b 0x203a4b3c29d04f9 0x10dc37d49a7853a) (w 0x194c10186ec943f 0xa7c4074a5d8612 0x132e26586b494bf 0x298635083230d49)) (q (w 0x273a001c00309f9 0x24f227ec75311da 0x1202008c3e90022 0x1cec0248483010a) (w 0x21142cd8593098e 0xff45094049853e 0x10fa042c9df0906 0x13452244c7803a)))))) (q (q (q (q (q (w 0x274c1918a10809b 0x29843584845900e 0x274e0c189fe927b 0x27fa508c12f01cd) (w 0x1f44084a45830e 0x6143b588cc9023 0x60c03e88c88ed7 0x298e02d81ac94c3)) (q (w 0x33a532c3a70949 0xa6c31f40cf8072 0x15ae2b5837094cf 0xc6c191831301d5) (w 0x6bc1dd877494d3 0x6a4233846901d2 0x1dd61fe8463035a 0x1162535c2510951))) (q (q (w 0x137206ac0d501ae 0x16c2a944dd8582 0x27a602b89e88aa7 0x1b821b7c24b06dd) (w 0x1b1a536c64d0746 0x28265048643074a 0xc0a537c251044d 0x284217bc2f705f6)) (q (w 0xbee0ac815b023e 0x1802181c3b70089 0x3aa508c5f5074a 0xe7c3254a7181e6) (w 0xe7c3754a738dda 0xe743674a758c92 0xe741194a778dda 0xf1c29742339322)))) (q (q (q (w 0x94402888e29323 0x61c46448e39322 0x61c16c877494f3 0x3ac41683a30c96) (w 0x29ac53c803f0946 0x1dd647180451322 0x11416c809d1189 0x1dd63ba87e3118b)) (q (w 0xf1c48f88b90cf5 0xb4c41c80450a5e 0xe7c31b47758eea 0xe7c2fa46378cea) (w 0x1f453846758c0a 0x1d8441348e38eea 0xcfc23483bb03fa 0x118c23383190636))) (q (q (w 0x1140c382d70cf6 0x29e618682869323 0xaa415682c91139 0x238c4c88a7294f7) (w 0x139a471c77514e2 0xee402244e7866e 0x171427384628773 0x1140c382d70cf6)) (q (w 0x1dd453880450946 0x1cf4327477591c6 0xe8c32548e38c96 0x212c44549918dbe) (w 0x1d1c3b085ab0602 0x193c419886305ee 0x3ac41683a307fa 0x26443ba80450946))))) (q (q (q (q (w 0x1dd41e4857f14da 0x2272180c7e30f8e 0x255a165c8a10596 0x222c24081fd0572) (w 0x1ca4425873b0a96 0xff41de85bd0b86 0xa0e141836c8b87 0x1c2c383873d0e1d)) (q (w 0x8d412582cb0e06 0x20cc1d987fc9067 0x204410a831b067e 0x1dd4022807d05aa) (w 0xe7c37843b38602 0x20ce539873d11c6 0x152c50a83bd0bdd 0x5ac39488410c6e))) (q (q (w 0x7f42d5815d02ca 0x6fc14388730f66 0xd044198675046a 0x10dc5048a730636) (w 0x28544c947b3808a 0x1d040f0848302ba 0x1ca439985850b56 0x6bc1f5857b0ae6)) (q (w 0x23240d481fd01d2 0x1ecc4938819035a 0xb2c1548775086e 0x28241808a7500fa) (w 0x15ce53983fd008a 0x15ee377839f0c99 0x209a2b9c3b30ae6 0x1141d985730946)))) (q (q (q (w 0x247c3c982148767 0xf24022807d05aa 0x15ce1d983010eea 0x22a23d9c39f0bc5) (w 0x1e3431b815314c6 0x10d4251882707fa 0xa2c21581270042 0xb2c154824d0f3e)) (q (w 0x29cc5048a7500fa 0xf2402283b30ae6 0x248a180c3010eea 0xe9436843b38b86) (w 0x11ac1d945738c9a 0x1bc41cf864e8767 0x14d629a87608b87 0x1c1c4ee83bd0e7a))) (q (q (w 0x10dc212473d8e16 0x10961fe870713ba 0x1d8621b88531115 0x1e360b387b313f5) (w 0x1ff22d2c09d0b49 0xd44300426984d2 0x214e03f882e8f67 0xc0404e88bb0ad5)) (q (w 0x1ecc36a456b9402 0x1223d9c3a10d9e 0x1b1430183fd13ae 0x5ac3d986df0dca) (w 0x2fc060802111a2 0x11403c809d016a 0x214c2b583010eea 0x11425183010ad6))))))) (q (q (q (q (q (q (w 0x23222b5ca710093 0x1fc45d83b7124e 0x180c02c88a88c07 0xc042b5807f008a) (w 0x7f43af84828ad7 0x232c18b823307fa 0x1f5402284a3076e 0x154c0d681af01d2)) (q (w 0x29dc03f821500b6 0xc04024856b0faa 0xe8431040498eea 0x1f8c02280bb01d6) (w 0xc0603e882e8467 0xe8631d83a30d41 0x15ae3c881650f71 0xe82301c97d0f8d))) (q (q (w 0x3ac1d1860312a2 0x1a860b2814e8c07 0xe2c07583a30c29 0x180e3e380450c06) (w 0x17e22d4ca470b51 0x13bc39d814f045a 0x7841fd85110a2a 0x6bc1f886b101d2)) (q (w 0xa144a883cb035a 0xb6402d85530042 0x2fc060871f04a2 0x22ec3fe87a1016a) (w 0x128c0758079013a 0x28040248603008a 0x172a116c23314e2 0x1ddc1e5851580fa)))) (q (q (q (w 0xcfc19e88b90756 0x11440582111122 0x172e116804907be 0x18ea2fcc2d51101) (w 0x2042301c69f074a 0x1b96022822d076e 0x6b238fc165088d 0x16449387a90086)) (q (w 0x3041db831300fe 0x282403f8049008a 0x10e11685cb0dca 0x126310839d0c49) (w 0x1a22021c3b90085 0x8b60218639074a 0xe7630185f90fc5 0x22e21d2c7570fc5))) (q (q (w 0x109438145cb8496 0x1c0c39e870e884b 0x134022831b0b96 0x29e41b646038796) (w 0xe7402284a30c06 0x237c18687708c07 0x1d5a301c39d0c06 0x1a2a301c60305aa)) (q (w 0x1a2e02186390746 0xbf40b989f303ad 0xe8c1d081b50c9e 0x1a2c25180eb105a) (w 0x109217ec0450c06 0xf5c3878793009a 0x11418d833f1172 0x1c0c1fe8760884b))))) (q (q (q (q (w 0x1c2c38789dd0e0e 0x180e15c82c7055a 0x1e4c16383d70559 0xa0a163c2a90ee2) (w 0xf2c251804d0c06 0xaa41488425058e 0xa0e022839d05fa 0x208c15682cf1101)) (q (w 0xe74141804505fa 0x175a141c2830742 0x146a163c5e10746 0xe7c34642cf82d6) (w 0x20ca17ec0430c72 0xef42358a090a6a 0x27321cec5c314e6 0x23e447f821d06ae))) (q (q (w 0x1ca442083e7080a 0xb840da84830b56 0xff41de839d0766 0x28243e3804d14e6) (w 0x170c413846b05fa 0xd5e1e582830af6 0x1cec1f4895b0efd 0x163c2c987291096)) (q (w 0x29cc1fe83bd088a 0xd5c148804d086e 0x28243e3857b0796 0x170c413846b05fa) (w 0x93445c43578506 0x1143e88891073b 0x5560ae81548743 0xece351839f0c75)))) (q (q (q (w 0x1ccc3c8863713ce 0xff40da84830b6e 0x28243e383a114e6 0x209c23582fd14ea) (w 0xe8614183570b86 0x29d43e388b90089 0x1f1c4488a08880b 0xbf2212c283080a)) (q (w 0x4d41d9451b836a 0x10d43c68637085a 0x16cc41e84450896 0xff41e4851b0906) (w 0xac4154842514e6 0x170c23583570522 0x282402283a1104e 0xe7c2eb42838506))) (q (q (w 0x128c14143578bc6 0x11a449c4283808a 0xc6c2c3873b090a 0x1141a08a110372) (w 0xdb411a88f9045a 0x1d5c14182d306e2 0x23dc0fa85b50776 0xa0c16985731056)) (q (w 0x8b42e58756845b 0xb4c1b68839008a 0x31c30a422d8506 0xb1e0228741058e) (w 0xeec22d82d90b69 0xb1c288884111f2 0xe8c14187fd046a 0x1a2c41681b501d6)))))) (q (q (q (q (q (w 0x1362116c22d14da 0x128c11642c790b2 0x22e41d2422d808a 0xb4c41c8771123e) (w 0xe7e1168283008a 0x8b41cf835d0ff9 0xb5c02e88fc845b 0xfec1fb80e9033e)) (q (w 0x161c283873b090e 0xeec47c82110b16 0x1f4410885a9046a 0xb5c2da435d8636) (w 0x19d40dc835d078e 0xbf45048341066e 0x128c413857b0506 0xd7611687c7008a))) (q (q (w 0xf1c16b892708cd 0x1f1c504835d1122 0x11921aec22d0506 0x146c0ce848302e6) (w 0x166c2c985070e76 0x10dc41383fd088a 0x147c53983c70946 0x29ec45c82c900ba)) (q (w 0xd7414882a9055a 0x29d450480450af6 0xa0c11687c705fa 0x152c1dd85b486bb) (w 0xc3443985ab0e52 0xa1c0dc8a7303fa 0xcdc1ce86750fa2 0xa0c17e831b0682)))) (q (q (q (w 0x29d4251835d104e 0x8b402287c71412 0x2cc1c084668373 0xff428d831300a6) (w 0xa0c0dc889114e6 0x1143e384a3104e 0x8b4504828703fa 0x8b43e3828305ae)) (q (w 0x12f40848636861b 0x119c0fe82850852 0xb5c493805d0622 0xff4186824d0596) (w 0x6e428d889114e6 0x10c02284a3104e 0xa0c3e382fd14ea 0x6e61168a0906ba))) (q (q (w 0x114251851b104d 0xac41ab42fd845a 0x8b450480450372 0x209c1fe82fd059e) (w 0xb2428f8a730946 0xa4415482ad080a 0x1f1c5048a750372 0x6e60228283045a)) (q (w 0x1c1c04285ad1245 0x37c071870b0e1e 0xed40dc408581ca 0x2bc1b841b9808a) (w 0xe2c31581fa815f 0xc4a116c389070e 0x2be16a81b9015e 0xa0e022822d0606))))) (q (q (q (q (w 0x6e402280bb0091 0xd42141c2830093 0xa0c11942ad82d6 0xb3e03d84da8507) (w 0x1141db82fd8372 0x1ccc3a085d48607 0xff42bb84830b6e 0x224418186330c5a)) (q (w 0x2fc06083b70b3a 0x6e439a82830176 0xb2a181c0450086 0x22cc12682cb80f6) (w 0x75a186c1b9008a 0x9343e589270136 0xd4644883c90372 0xd440dc82cb0089))) (q (q (w 0xa2a165c2fd061a 0x2c60dc83730162 0x2c412585a503f5 0x3ac0798045117e) (w 0xbf60dc82830606 0xdc2186c2d90f41 0x27440983b500aa 0x1140dc8043118e)) (q (w 0xc0c07580f30506 0xbf41ec80df07ae 0xd9c41c808486a3 0xc340dc408586ee) (w 0x1cf41de82f6861b 0x214186870b13ba 0xd44381895907fa 0x1c3c3c987bf0e0e)))) (q (q (q (w 0xf5c06f80e303ee 0x3ac07982fd01ca 0x21602182830606 0xcf410582cb0b3d) (w 0x7cc0f7804501d6 0x12602480f3010a 0xcf402483b5015d 0x8cc057c045010a)) (q (w 0x188c156862c81e7 0x175402281b90176 0x1140dc80c10176 0x6e4462804883e7) (w 0x834474850e8467 0x3cc04281b90086 0x2ec0f985f28087 0x18cc02281b9017e))) (q (q (w 0x94411983cb0086 0x3cc02483b50162 0x1140dc80bb015e 0x1263f5871c8087) (w 0x10e02284a30085 0x11634484170bb5 0x182a021c3b90085 0x5ac2ee4085817e)) (q (w 0x1a4c030860a815f 0x1840d9896c8163 0x31c2fe85dd02d6 0xeba079c043018a) (w 0x2e42ee41b98086 0x2be05c80ae83e7 0x8ce02180f110a1 0x6de0db80ef033d)))))))) (q (q (q (q (q (q (q (w 0xa6c0e0c0430381 0xab6021880c8507 0x23e2165c29b0d8d 0x10c3a842f7847a) (w 0xc0e02183ac85fb 0xc362f580f10bb5 0xc5219ec04309e9 0x3fc36c43158572)) (q (w 0xd5e04a867086a3 0x1a24300892105e5 0x9fa1aec0430d92 0x1a3a1b3c0430536) (w 0x10c2894381924a 0xe7e02187d2873b 0x268a1d0c0430b61 0x268c37f43a38086))) (q (q (w 0x10c11f43a58086 0xeb606780b4847f 0x2b2054c0430151 0x10c18240ad8086) (w 0xebe02183b0860b 0x1e6a055c0430155 0x10c1b143b18086 0xd86021836086c7)) (q (w 0xc221afc04306bd 0x10c18543098086 0xc1e02183068617 0x1e921b2c04306c9) (w 0x10c13e43b38086 0x9fe021827e84fb 0xa0213dc04304f5 0x10c3a742818086)))) (q (q (q (w 0xee602187ba876b 0x23b21fbc0430e6d 0x10c39f44058086 0x10960218764882f) (w 0x128222dc0430ab9 0x10c48c44658086 0x1286021874a890b 0x234a25ec0431269)) (q (w 0x10c3a644d98086 0x144e02188bc89eb 0x228dc04312a9 0x10c2b840018086) (w 0x3e021800e8a6b 0x24ca2aec0430eb9 0x10c24745718086 0x15ce0218968891f))) (q (q (w 0x1db223bc04308ed 0x10c2df457b8086 0x92602182488b0f 0x25fa2bac0430ae9) (w 0x10c3fb458b8086 0x13de02184f68b27 0x2522266c0430999 0x10c458459b8086)) (q (w 0x13f602184fc8b3b 0x29322cfc0431491 0x10c52e45a58086 0x16b602189668b53) (w 0x132a2d8c0430ea5 0x10c48a44cb8086 0x16d602185cc8b67 0x28aa2dbc0430f01))))) (q (q (q (q (w 0x2241b240438086 0x170e12c84a08b7f 0x22e6c0c90c21 0x24ac32745e182ae) (w 0x18de4a283088c07 0xb1e50682c70c71 0x11d60f6847501cd 0xc2a33ac1590001)) (q (w 0xa4056468b8fde 0x1b9601380ac8db3 0x2242385c24b0fa1 0x1f44155873792c6) (w 0x1cf63a481b88557 0xcb619683310a51 0x6bc198ca170001 0x1d060bd89fe8e7f))) (q (q (w 0x163c0dc82630891 0x9fa3a4c2a10abe 0xdec0dc474b806a 0x634175474d8526) (w 0x10420c6c1a90626 0x1f04181422b8456 0xb7c42e42eb8a32 0x52e087814a85bf)) (q (w 0x64006810f10bd 0x2b4055814f029a 0x6e2006c7870982 0x45c2054411903a) (w 0x3ee0a580fa8817 0x36399800d03c1 0x52e39984c1125d 0x11920c6c18d092d)))) (q (q (q (w 0x207413f474f8f0e 0x286a3a8c29b075e 0x237a268c4d10976 0x1c9a117c22f0452) (w 0xdf41af416782ce 0xba6174828e8e4f 0xa740dc881d0b59 0x1d4e160823e8b5b)) (q (w 0x17c23abc2c106c9 0x2aa3aec6130192 0x1d7e13e85410f0e 0x24c23b0c0a70615) (w 0xb041b0476585fa 0x1db601083b486c3 0xed23bac2c10615 0x6bc3b2477780d6))) (q (q (w 0x1e061bb81b88eff 0x12823c6c83d0979 0x5ac2244793928a 0x1d9441e847e8f37) (w 0x4c43c5447f897a 0x1e863c9830a8f17 0x13d23d2c50708c9 0x12fc05547b380d6)) (q (w 0x1eee01a87b98942 0x12f23e3c9790909 0x230c25e47d38f8a 0x1f8e1be83028fab) (w 0x12f23acc0590eb1 0x131c20f47eb8b12 0x13340cf44c791f2 0x1fde3b384bc8fdf)))))) (q (q (q (q (q (w 0xa940dc480d87d2 0x207606482c69023 0x5a428384b10335 0xe52411c76508ca) (w 0xa442ae439582d6 0x20ae11e87d4904f 0xab2406c3bb1019 0x8f41b2482d86fa)) (q (w 0x1a3434486970582 0x20be056863886cb 0x14a2122c25b0489 0x14a2419c31d0642) (w 0x1ee214ac299052a 0x18dc25042998042 0x217a41cc2030c6f 0x21c0f08113000a))) (q (q (w 0xaec1824005815a 0xa341148266810f 0x1fac21141138516 0x108e0da86b084cf) (w 0xfda301c6030d31 0x1fa23f5c1b300c2 0xd4140484b80ca 0x5740b2867490a3)) (q (w 0x1ac345892a90b3 0x217614d85748d17 0x1b4436784dd0d89 0x1be242fc6c70da6) (w 0x15341834835906a 0x21ce1cf87ed1342 0x1dd2440c1651149 0x1e3422547758406)))) (q (q (q (w 0x16a62d486c68f1b 0x2142445c9ab0c89 0x192a021c04309a6 0x177c48b44d3806a) (w 0x227644582ac8bbf 0x4d421648a18c8a 0xac436681fa9153 0x88c20542b1856a)) (q (w 0x22940aa8000856b 0x40c43b41559102 0xa3c132828c9163 0x1456108851484cb) (w 0x28b445dc05912f5 0xff44068a20917b 0x22f2406c6cf0daa 0x1236074880d091a))) (q (q (w 0x1fe4406c39d0001 0x6bc0d1848d030a 0x123639581a88347 0x23320d1c1850346) (w 0x15aa0d1c1a30e56 0xfbc17481af0042 0x250405080010ed6 0x63c4f0897b10da)) (q (w 0x6a408d80e9117a 0x6a45108185035a 0x63e0d1872b030a 0xeba0d1c3230605) (w 0x60c0d343ef8646 0xb4c52183c6834f 0xacc158456b90f2 0x7160e288ea8563))))) (q (q (q (q (w 0xb7a134c27104d1 0x79c518427183ce 0xb7e23e8a648567 0x177227ec47d09f9) (w 0x2014000476b817a 0x22f60da8638900b 0x10ca45fc4cd1435 0x9bc145443382ba)) (q (w 0xa4437426f8e4a 0x1f4c52f4029947a 0xc941be86049187 0x1562462c3af0372) (w 0x18434648cb887a 0x6fc35848cd8c0a 0x1e9c00048d18bfa 0xb5c0c484668f4f))) (q (q (w 0x238e03084f491a7 0x1b2437d8a1f1055 0x13fc0d048e98dce 0x23b60b5847e91d7) (w 0x1a1247bc8bd0ca1 0x279432848ff8846 0x5ac2eb49158c96 0x24665148644922f)) (q (w 0x180436a8a390b71 0x11dc30045b98d9e 0x14260108508923f 0xc12490c37d0d8d) (w 0x6ec0f049238406 0xd4c29480d91286 0x229c1f64353866a 0x1ac32543ed873e)))) (q (q (q (w 0x194306492f8d2a 0x9740f2851a9263 0x1fc4fb425d84f6 0xb1c19488388a37) (w 0x26da499c5f50c82 0x14560c382d70a2a 0x21c634b88710e31 0x9f242dc5c310b5)) (q (w 0x1d42ed4935847a 0x128403584bf0d12 0x6cc302493989ea 0x18cc2bd862c9283) (w 0x254614f879a9293 0xf9a4aac1650891 0x16cc37f40118022 0x6fc2f949578daa))) (q (q (w 0x96c130841c92b3 0x45c08783e884b7 0x61c02887f8821f 0xb2419d831292b7) (w 0xb2616487e492cf 0x1f9635683bd0d55 0x15724b4c9950d2d 0x8bc0fd496d8646)) (q (w 0x14fc140422f8ee6 0x13ae275812c8ee7 0x1a2a44dc1891135 0x9c006468b8042) (w 0x20d447c497982c6 0x276c36d497d8df6 0xf541e786e90e12 0xf561918304879f))))))) (q (q (q (q (q (q (w 0x1c5a36dc8631229 0x1c4e389871b1496 0x218e250855d13a9 0x6ac0d6812302f1) (w 0x9343e5412387b2 0x6b64bc846482f3 0x225a3e5c8bb11cd 0x19ea45dc05500a2)) (q (w 0x2473ca45092a 0x24563c8861d10da 0x1444e08a5b1341 0x6a402a883b13a6) (w 0x187425186270306 0x9261de824892f3 0x26c39583ad1019 0x25e430d85f30366))) (q (q (w 0x270415643ad8946 0x2f452881d700b6 0x128c313809b075a 0x128c06643ad8c3a) (w 0x128c4a589c092ff 0x18742518627055a 0x9ac09387d49323 0x235c3eac62f086e)) (q (w 0x25fc01e828b046a 0x340d884f892ff 0x13e60b284650eca 0x18a427c897f0001) (w 0x25e430d861f0c2e 0xa6c31082910c2a 0x18744c884a30c4e 0x9641b1497f875a)))) (q (q (q (w 0xf414582350942 0xa4414d8a510c42 0x18a427c800101ee 0x128c313861f0c2e) (w 0x18944cc89790c36 0x18544bf80890142 0x3de30e84a3075a 0xd8e0ae81650bc1)) (q (w 0x21a40dc837f0c41 0x189c48a85190f82 0xdfe07b81af0946 0x73c08d80cf05f5) (w 0x3dc251862b149e 0x166c4a1832c819f 0x17cc31287651342 0x215c0e68089013e))) (q (q (w 0x185c314837f019e 0x6bc25186270c3e 0x238c2f9432d81ee 0x71c0e680890c36) (w 0x1db20e6c0f710ae 0x186c2f982fb00c2 0x293c0e481cf0236 0xcb430a81cd10da)) (q (w 0x3da0e6c0f70c56 0x73400081650efe 0x1ff44c741cd8c3a 0x7341bb84a30c4e) (w 0x73e0b58764839b 0xbee31285c30a79 0x8d425186270142 0x844c5432d839a))))) (q (q (q (q (w 0x2ac0ae8001149e 0x1e1c0f08791122a 0x119407b81af0e66 0x3dc30a832d10ae) (w 0xec1ca85d4865b 0x843ee86210f6e 0x67430d403b846a 0xec05a805d0306)) (q (w 0x189404f81d702e6 0x206c2ab883d0a7a 0x189c28885170a02 0x8d407b81af0946) (w 0x33c000403b839a 0x6bc01d8791122a 0xbea01dc32d01ee 0xcb401d8857013e))) (q (q (w 0x8d407b84a30c4e 0x16b42ea403b839a 0x440980390c42 0x270405a8021073a) (w 0x128c313805b00a6 0x75c0e68235035e 0x33e07b803b0112 0xbee01d80891099)) (q (w 0x140411b892701d5 0x5cc24a81af0a22 0x3dc01d808903ae 0xbec30d80cf0c2a) (w 0x44f387d48077 0x3dc0d7803b0f22 0x136a01dc1cd046a 0xec30e40b38166)))) (q (q (q (w 0x59423f855c8077 0x3de03b8754819f 0x18720e6c1fd0d15 0x16c4f482fb83ae) (w 0x119c0c4861c865b 0xc8c2da432d865a 0x78445f892a86ff 0xeb639987870a0e)) (q (w 0x4aa23fc03d0c41 0xe40cf861500ce 0x40c2ea861b0b02 0x3a430c816b06c6) (w 0x187c0aa88810aea 0x127a0aac1270076 0x14a4237842505c2 0x109617e85bd096e))) (q (q (w 0x6bc4ac87850b01 0x127e01d8633092b 0x163c22384070849 0x8844f7440785fa) (w 0x110c22d85b108de 0x18a40aa825b080e 0xec319861f0c2e 0xe7c25d82fd0b1e)) (q (w 0x162420f88f9003a 0x127c4828437097a 0x10dc1e382fd0b1e 0xeec01d8633082a) (w 0xa5423f4155865a 0x21644a186190baa 0x111c4cf844502d6 0xff430f86170c52)))))) (q (q (q (q (q (w 0xb8c24d803b0c66 0xec319859f13ca 0x125417e85ab0b1e 0xe7c45383e901d2) (w 0x18bc1e2862d07fa 0xeec01d863302aa 0x16417d4155865a 0x3ac0388a69124e)) (q (w 0xec31983231306 0x1cac4d8425b8636 0xbee493861d05f6 0x11941d680bf0c29) (w 0x17cc01d85810c36 0x189c17d86230652 0xec319831b04b6 0x6bc48a8a4e84b7))) (q (q (w 0x18744b7883b0236 0x71403782fd0a22 0x188c19485f304b6 0xec319831b05f6) (w 0x1e443e189128237 0x554202863084b7 0xbee08d803b0c66 0x1bc3aa85771291)) (q (w 0xbec0d789590b02 0x46c0aa803b0c66 0x160441d861c8237 0xec31981af12b2) (w 0xee08d8619073a 0x7ea08dc48b11e9 0x1ec47e415584ca 0x202c0aa426585ae)))) (q (q (q (w 0x28fc37c41558422 0x35c4ec866485f7 0x216c364432381a6 0x17640dc43298df6) (w 0x3a40da8822865b 0x1a043de83f30d32 0x15c40b283fb139e 0xf2c38486670aea)) (q (w 0x1b4a1d6c71b082a 0x116c50a846f052a 0x110c4a186810bde 0x199c0ae816502d6) (w 0xa4421b87090d82 0xfa60fe85c0852b 0x12f41da85890a15 0x162c09389f4880f))) (q (q (w 0x1a040b281a701d2 0x11dc0d786990d5e 0x18443408165073a 0x10960d9839c834f) (w 0x110e0af81bb0ec9 0x18c2237c4a30e35 0x9f223bc1a70186 0xdc411a83770822)) (q (w 0x1e041b6437586ea 0x1d7c26782350abe 0xdb61ba80890156 0x1c2436086670359) (w 0xdd634084770bde 0x18c2208c2350a79 0xdd432781a7016e 0x56407488ea834f))))) (q (q (q (q (w 0xed40108013004a 0xe7c25d81a70d82 0x9fe17f827e86eb 0x1d520c5c18b0ff1) (w 0x250c29c407380e6 0x45406c4477844a 0x112208ac7090cce 0x45417e858f093a)) (q (w 0x1c2415686c110ea 0x111624e8444822b 0xab417e858f022a 0x4541128444822b) (w 0xab42ae82fd0b1e 0x69c4f386ae822b 0x11fe16f871a888b 0x7ac21b89e70e2d))) (q (q (w 0x69c38486c10e92 0x88417e86af0b7a 0x11fc23e81150752 0x764529871688ff) (w 0x27b404c823511ae 0x26843788377093a 0x18c4357847f124a 0x11fe25e8589034e)) (q (w 0x1c5a24ac10312dd 0x8d40938421088a 0x17bc01e828b02ae 0xa6c15284410da6) (w 0x16240d3847f02ba 0x45608a8291097a 0x6fc34c80f70c21 0x3de0d781a7036a)))) (q (q (q (w 0x782154c2a90755 0x1c6c1d680f7052a 0x1b8c08a86fd0946 0xbf428884bd0b12) (w 0xe8207bc4450e2e 0x180c03581b50fde 0x1e1c05280f70d32 0x48a1d5c4650a0e)) (q (w 0x48e08187bd13e2 0x3a441181b30b99 0x841ba81590bde 0x1a64301806b0a4a) (w 0x1cac23287870246 0x1c2433380a50d5e 0x3dc0d381150dfa 0x1842091c4450796))) (q (q (w 0x1bf40d98375817e 0x1941ba4441822a 0x3a42328507033e 0x110407b81150dfa) (w 0x21da1bac1230c9e 0x69c1ba8159007e 0x11141e580f705ea 0x22c21bac1230c9e)) (q (w 0xdd434c81030f3a 0xbd40d381230c9e 0x3de22283cb01ee 0x45437e80bb0c61) (w 0x6bc50b81a68247 0x3de07b815d0eca 0x1bf407b83ab08dd 0x3de091864f022a))))))))) (q (q (q (q (q (q (q (q (w 0x45437e84a30759 0x279c38b8713052a 0x69c251871b0d5e 0xbf42c781150dfa) (w 0x3de07b84bd0b12 0x10dc20f812703b1 0x48e3e98986822b 0x17ca0d3c67b01ed)) (q (w 0x6bc4e94295818e 0x5ac1d085fb0eca 0x128c14a85d30c26 0x222407b42958bfa) (w 0xde41bd880886eb 0xe344b1804886f3 0x21e407b437b871e 0xeae449868e871b))) (q (q (w 0x3da14ac0610529 0xeec22883ad88ce 0xa5450344418572 0x111626280f6852b) (w 0x1bca228c46101ed 0x2d2230c71909c2 0x2243dc44678072 0x1944044829888df)) (q (w 0xa0214cc8d70136 0xa7c230447f847a 0x1b540eb805b04aa 0xa6401f809b0042) (w 0xa5214cc0390be2 0x1cb407b4461818a 0x13164c480f6893f 0x136e47b89170ec9)))) (q (q (q (w 0xb04270c46b0ae5 0x14062a586aa89f3 0x1942285c81701ed 0xb4c07b453d8ed2) (w 0x6060c080f685a7 0x3da22fc45f01ed 0xf1407b446388c6 0x6260c480f6878b)) (q (w 0x3da1e5c44d0795 0xb4407b42cd859a 0xb6616c80f685a3 0x3da16bc2d701ed) (w 0x11cc07b4185830a 0x61e0c380f688e7 0xf222abc8a301ed 0x21ec07b43c9889a))) (q (q (w 0x16063a180f68aef 0x3da2d6c5c501ed 0x21fc07b458d8b1a 0x170e38e80f68b83) (w 0x3da0f6c1ed01ed 0x50407b45c5923a 0x17362e880f68283 0x3da0bfc17f01ed)) (q (w 0x19c407b45d192e6 0x17be44780f68bb3 0x3da2f8c95301ed 0x11344ee460393d6) (w 0x184e22689de8c23 0x3da30bc90901ed 0x236c07b46198f1e 0x188e3d180f68c3f))))) (q (q (q (q (w 0x3da279c4f301ed 0x26cc07b41118222 0xefe1df80f68c4b 0x3da314c78501ed) (w 0x113427e42398472 0x14be29780f689fb 0x3da318ca4501ed 0x27a407b463394f6)) (q (w 0xd5e1ab80f68c9f 0x3da333c77901ed 0xb3c07b40498092 0x19c646780f6859f) (w 0x3da0c6c44d0319 0x11d407b467b9446 0x1a063ac80f688eb 0x3da345c88d01ed))) (q (q (w 0x63c07b469992f6 0x1abe226885e831f 0x3da2b5c56b01ed 0x240407b46838d06) (w 0x145628a80f68d83 0x3da369c8d301ed 0x11341e7426584ca 0x1b8e4c680f6879f)) (q (w 0x3da059c0b301ed 0xb2407b46f19136 0x1bf64b380f68593 0x3da384c95b01ed) (w 0x1f2c07b471391ce 0x113622688628e2f 0x3da08dc11b01ed 0x8943b140f786f6)))) (q (q (q (w 0x20f44aa844b04c6 0x59438686c30cd2 0x24dc46180ea84c7 0x1d540d585530df2) (w 0x1f6c01f80210bca 0x2d21bdc0790286 0x1792386c07911f6 0xe41bd81af039e)) (q (w 0xb4c12a437b8e1a 0x7f41b386fa8e1b 0x8418c8313076e 0x204c250853f0da2) (w 0x4d404d807b016a 0xd9e04d894b04d6 0x9aa1dbc46b0905 0x6241e583f302a6))) (q (q (w 0x204c4a5821503ae 0x1ec05a8367082a 0x26c4a542158136 0xa640da85b086cf) (w 0x2d4189831b0922 0x8541b3809b07f6 0x54c0e9421580f6 0x2d439a818312de)) (q (w 0x74e04d821500f6 0x67a107c09d041d 0xef408042158f4a 0x1b3c3688101897a) (w 0x20ac502841e8533 0x271a1b3c4bd0b12 0xad4223441f87fa 0x8442a42b58892)))))) (q (q (q (q (q (w 0x124615184c28893 0x130e35285b30d3d 0x10122d8c5b30d11 0x186a38dc69b0fe6) (w 0x11f420287f3018a 0xdbc344471d8636 0x176c47286d90112 0xc1c34682b9018e)) (q (w 0x128425f89450ca6 0x3ac50683910bf6 0x1a6c19f8349069a 0x186c18d86930e3a) (w 0x1e4c32943498c72 0x186c05d8348869b 0xdbe18d871a8693 0x131a1c8c2b908bd))) (q (q (w 0x279c34b8969086e 0x7840dd866b0d0a 0x17ec2ed81ad02d6 0x14442c480c5018e) (w 0x195434882fd097a 0x6ee05d86390d0e 0x1a6c202829f11d9 0x31c25187f30bb6)) (q (w 0x230222fc689018a 0x16ac06285fb0fe6 0x3ac251869b05fa 0x6ec1a4845f1122) (w 0x6ec1ab86848377 0xbf42c7844688bf 0x25da263c697086e 0x1152111c223022e)))) (q (q (q (w 0x3e40cd46538326 0x14c31140f9833a 0x1a4c327c38d0c9e 0x1ec409c866a8e37) (w 0x1a242b585970042 0xbbc0fd824b049e 0x187c23181fd0452 0x14402b86390632)) (q (w 0x8d404483bf013a 0xb4c349866706e2 0xbb42d9868e8273 0x1a4c09c831b0d12) (w 0x17403d882e8453 0x15a43c383690c46 0x1a4c176868f0606 0x8409c83770636))) (q (q (w 0x2ac04e863885df 0x8417785570112 0x15a43c387230226 0x1a4c176868f0606) (w 0x8a409c83770636 0x147c45d83c68227 0x44c30f871b05a6 0x1a2414181388227)) (q (w 0x117c30d41138226 0x44c114c68f0273 0xa0e06485da8227 0x92c30d838f0ff9) (w 0x1a3c18d882685df 0x26a434243698692 0x1a4c30d81fb05ce 0x1a3c18d89a106ee))))) (q (q (q (q (w 0x171c20e42e78692 0x1a5c34a89690202 0x17244048533086e 0x1a2434386910432) (w 0x8bc17383cb0d2e 0x16142ae825f0d12 0x26841c18693090a 0xd2434789250d1a)) (q (w 0xc6c2ae829b0636 0x15ca173c3490d1e 0x120215ec2bd05ca 0x25a415e89e30806) (w 0x97c34386550d2a 0x1a3c18d855d1342 0x1a6c1cf873b0692 0x3e160800e857b))) (q (q (w 0xa942ed80c3069d 0xd24347861b0aba 0x129c1bc42e58636 0x2ac346805f0116) (w 0x8431c822f076a 0xa3448185fb0796 0xb941088345009a 0x12fc15282a30bb6)) (q (w 0x12842ae836905ce 0x1954348831b1342 0xd2434786930d0e 0x2494346405f8d12) (w 0xb961a4868f0636 0xb9c349834506dd 0x17c11782bc86d3 0x30c2ed829d0d12)))) (q (q (q (w 0x1a4c1b480eb069e 0xc6c2ae82e50c36 0x17e17383490d1e 0x1a3402f82ef0b61) (w 0xd24347831b124a 0xa764dd80e680bf 0x20da15ec7970d91 0xb9604d826b02a6)) (q (w 0x1d941cd8941098d 0x22cc11a88951332 0x5c406080b90096 0x5f405a805d02ba) (w 0x4840fe809b0b06 0xfe41fd83d9053a 0xf2c01f815907e6 0x26c0ec404b85ca))) (q (q (w 0x12e0258121826a 0x3aa0b8c0790929 0x1f1a025c1710096 0x8f437941718582) (w 0xf2c025887685cf 0x12e000812105ca 0xea090c23504f5 0xf5c0f642e58176)) (q (w 0xef427c42ef87ba 0xf6c45487070693 0xd3e1eb83dd0c2e 0x11640d783e1090d) (w 0x232408381730356 0x1c3c1a6805d0cda 0xf5c1ee86170582 0x16843f6873b100e))))))) (q (q (q (q (q (q (w 0x37c0718a13073e 0x2184216410781ca 0x6ae1ed83d7005a 0x59c0a68035054d) (w 0x13b42a181ab025a 0x16dc13085290a42 0x1aec1e68707133a 0xc7c1938349074e)) (q (w 0xd3c0008165020e 0x185c25e883d0fae 0x21bc37583dd07ae 0x284c251870f05ca) (w 0x37c07280e3100e 0x22a453041078d52 0xf5c354810707b6 0x121c0df860a82cf))) (q (q (w 0x7f440c831b0682 0x59c38383bd0a96 0x41c251870f07fa 0x185c1cf88a70e76) (w 0x284c1eb83dd0d52 0x41e07280df01c6 0x19841e681ad0bd1 0xfa43a541678d76)) (q (w 0x59c1588035029e 0x40b281f90522 0x59e1eb83d90f7a 0xf5c01a87b5029d) (w 0x1d843ab41ab87b2 0x8d412b850b0582 0x53c09380210516 0x201c07481fd0b16)))) (q (q (q (w 0x1b342a883f307e2 0x1f5c3e281670356 0x121425e87ed103e 0x1ef40008165073e) (w 0xf5c172886f020e 0x37c1ed83d903ee 0x41e37580e301ca 0x286c0d784970f7d)) (q (w 0xe7c29384bb0636 0x39406f83d907ba 0x1544403869301c6 0x41c07180e501be) (w 0xf5c1ec83f301d2 0x67c06480b082cf 0x38c014839f0976 0x1a4c06f80a501ca))) (q (q (w 0x59c36684a30f7e 0x3a407180e501be 0xf5c1ec810707e6 0xa61ec83d711aa) (w 0x67c02e88990161 0x39406f84a30f7e 0x1efa058c69301c6 0x38c06f80e50946)) (q (w 0xa423f86cc82cf 0xa637587031016 0x202c01489cb0e0d 0x12f445387c51052) (w 0x1b7405881fd073e 0x1c3c0b387a51436 0xa608386930946 0x284c1f286110905))))) (q (q (q (q (w 0xb0418581fd07ea 0x38c06f83d701ca 0x1cec074870f07b2 0xf741eb81ed0fda) (w 0x38c403806b0dd6 0x59c1cf80df01ca 0xa408386930946 0xc6c30880b28163)) (q (w 0xfcc509859f13ca 0xf7406f83d701ca 0x1cec07483d901c6 0xa4058870f073e) (w 0xa608381670946 0x59c32488c10109 0x1c3c1cf873b0052 0x201c17781070946))) (q (q (w 0x21606f80e501c6 0x1aa40e983a30001 0x41c251870f0d26 0xa604280290c92) (w 0x75c15c81730f8d 0x18ac1c580991352 0x39406f86a90c26 0xf7430184a301c6)) (q (w 0x105a042c3d70052 0x2ec437806b102a 0x59c354862b0132 0x21440380290322) (w 0x21606f80e501c6 0x161431580990229 0x284c38383bd090a 0xf6c1ec87bd1152)))) (q (q (q (w 0xf5c1ee86170052 0x37c07280850d26 0x26a2058c80d01c6 0x6bc2a9862b0716) (w 0x21434980290162 0x6d41bf40298d52 0x250c4878538810b 0x1aec33083cd086e)) (q (w 0x151a058c0290dee 0x21742d9886908ee 0x1bdc35d8661079a 0x2ce17e858f0052) (w 0x1d942238117096d 0x19841e680b10a72 0xbf42c7890f0d76 0x2c601486f7086e))) (q (q (w 0x6e417182a106a5 0x243c05885a51342 0x10dc05986cd1016 0xbd435d8661079a) (w 0x74c43789c50f82 0x1bdc07180e501be 0xbf42c785110052 0xf6c1eb88a90e0e)) (q (w 0xa4252847d0d52 0x125c16f870e8163 0xf641ee89a10636 0xe740d780290dee) (w 0x111a059c0b10002 0xf3424e89550446 0xa437b86bb0cc2 0xbf42c7839d02ca)))))) (q (q (q (q (q (w 0x2c605980b10002 0x219c00f804f0145 0x2640fb80e30172 0x13e152879a803f) (w 0x201c192806310e5 0x7c43780990162 0x1bdc1be86eb0c56 0x37c35483770052)) (q (w 0x182a00fc0e501c6 0x13c51e801f0186 0x18ac17e858f093a 0x39407180290dee) (w 0x12443bf401f81be 0xc6c422831d092e 0xf341ee89a1055a 0x1bdc35d866107b2))) (q (q (w 0x38c05888070052 0x7e00f80df01ca 0x6e2014c0c50c29 0xba2031c5e511de) (w 0x23dc1ce40a38042 0x2ce08480008163 0xa9445288d90725 0xc3c19d877c81bf)) (q (w 0x20a435840e3803e 0x41e00f81fa81cb 0x1eba084c01f0689 0x7c45c4115803e) (w 0x59e00f834a822f 0x15da0cfc01f0ef9 0x7c07341ab803e 0x6fe00f896281cf)))) (q (q (q (w 0x253a0fbc01f0e45 0x7c3bd41f9803e 0x88e00f822683f7 0x1f3a113c01f1155) (w 0x7c3114257803e 0xa9e00f857c84c3 0x172a158c01f0c65 0x7c02442ef803e)) (q (w 0xaae00f82aa8093 0x4ea187c01f08e9 0x7c3c1413b803e 0x9be00f826e863f) (w 0x8ba193c01f14dd 0x7c07b422f803e 0xcee00f873681ef 0x193a107c01f041d))) (q (q (w 0x7c1764345803e 0x7e00f829c85db 0x1e8416e85bb0589 0x4c01982031072) (w 0x1d9214ec3b509ea 0x11bc0ec42c5832e 0xcf40a681270d3a 0xd263e98850867b)) (q (w 0xd2e35a806b0995 0xd3e0f381e909c1 0xd260f281e30691 0x1c9a1a9c8f30d6d) (w 0xe621b4c1e703ca 0xfb208ac11500ba 0x1af40f481e301e2 0x7a40f1886a86df))))) (q (q (q (q (w 0xe6e1d186c286ff 0xe9e25e858911f1 0x17fa1e6c1e903ca 0x1af4448834705e6) (w 0x229c359834b06fe 0x14441cf83490fda 0xd26337863d05fa 0x27c44384d5064d)) (q (w 0xda439086b70d66 0x11640b984a30d72 0x168426087c504b2 0xe7c23284bd0942) (w 0x79c0f481e503c6 0x1afc0b2839b0692 0x19ba1a4c66f079a 0x4cc073434b8746))) (q (q (w 0x103c22384350a16 0xda61e2817f07f6 0x3a406d841b0b15 0x1b0c1b4868b118e) (w 0x64417e858f0696 0x1afc1e2866f02ca 0x19bc1e6834906de 0x18f401a833c8693)) (q (w 0xd2e3fb854a867b 0x22421a4c3490d39 0xf14485433f867e 0x79c0f183d486d3) (w 0xdfe1d386be86df 0x1afa08bc2a9022d 0x279c34e42a991f2 0x7a40f2837f0692)))) (q (q (q (w 0x1a1c1e2852e8693 0x27c19e439b8692 0x1a740c7818503ae 0x19bc1a4868702ca) (w 0x13c41e2837e867b 0x7a40f2833d0946 0x1b0a19ec3490d0e 0x7a40f184a30696)) (q (w 0x200a19ec33d0d7a 0xc9436185ff030e 0x1fb402e830506de 0x79c0f1839f0f42) (w 0xd24343833d0d72 0xc0434343058d6a 0xd2e13a83050692 0x7a41a5839b0551))) (q (q (w 0x1ae4390853b0b0a 0x78e0f181e5067a 0x4561bb82910229 0x133c18d855f0605) (w 0x103401080ab034e 0x22404e863d022a 0x1a1c3b8889706ee 0xb4c19e86b90692)) (q (w 0x14540f186b3060a 0x1a1c18281e30d66 0x16fc34c41158692 0x79c0f28485103e) (w 0x45435b83490d0e 0x59c1b841158d3a 0x7dc3e84167849e 0x213434341e39122)))))))) (q (q (q (q (q (q (q (w 0xd4c34e80a10692 0x79635c81e703ca 0x1e1c0f084330159 0xcdc0cf41e78e66) (w 0x1b0a0cfc2111122 0x79408a84a3069e 0x10b40a9828c822b 0x17340f682530cfa)) (q (w 0x104c11881ef03e2 0xdd42c0811d0946 0x173208ec3c50a1e 0x38422241e583de) (w 0xf1438b8137030e 0x128c1ba811d0206 0x7a60c3858c81c3 0x142c3cf867d03d9))) (q (q (w 0x4740f484a301c2 0x83412940e1878a 0xf143cf8111020e 0x36c4d6411d81c2) (w 0xa1421e89f902ae 0x444285818704a6 0x16340f880e10f3e 0x36e25183c5023a)) (q (w 0x476106824d020d 0x128c0d582d70425 0x4742ac81ef02af 0x4762e080e1078a) (w 0x4dc073801f1159 0x128c0c38181135e 0x16342ac82850312 0x170408e81f103ea)))) (q (q (q (w 0x7e06d80e1078a 0x7c21381f50b99 0x55c070411d81b6 0x109c0f240e1823a) (w 0x11ea0abc0db003e 0x1c5c08280dd0946 0x7b4083815302f2 0x55c070826f078a)) (q (w 0x47406d801f084e 0x374207847a81c3 0x37418789bc81bb 0x47407081ed07e6) (w 0xf1406d801f027a 0xbc04580aa803f 0x376490835c81b7 0x3861f3831508b1))) (q (q (w 0x155a082c4d31405 0x2684352411d84a2 0x55e1388306827b 0x24ac0d0801309fd) (w 0x4543c385070a4a 0x7961ab86268303 0x3aa0f4c5451021 0x7b60fe82110a4e)) (q (w 0x6aa0f8c2d70625 0x6ae1e282d70592 0x6ac0f882d70235 0x6ae4e4839c8237) (w 0x34416286910019 0x11942828035029e 0x7c608a84bd0fae 0xa6c02280c9011d))))) (q (q (q (q (w 0xe8434a85b707fa 0x1f5c41e814f1432 0x1fcc0d58165097a 0x3243474045873a) (w 0x1a6c34a85b70536 0x1fca0fac7f302ca 0xb8413141f78192 0x20044ab829b10d2)) (q (w 0x7d41d181b103ee 0xe74022802b11ba 0x6ac25087c1097a 0xc40a38180808b) (w 0x1ac1da84650eca 0x2b439c80a8828f 0x2c2984181822a 0x13d43d083210026))) (q (q (w 0x454160834d076a 0x7de06085dc83eb 0x198a118c0bd0bbd 0x35e06880d7137e) (w 0x1b52129c2fb0dbd 0xc941d7426392da 0x36c23c837884df 0x15744d084bf052e)) (q (w 0x48a138c1150942 0x4541d48379043a 0xaa616e835e850b 0xb2644883470099) (w 0x1032182c7d30e95 0xf1c117877104da 0x1441c6861f098a 0xc2a02bc05900ae)))) (q (q (q (w 0x237a117c48f0332 0x46a0e6c327039a 0x1c4c512431580f6 0xb3c2d6818708c6) (w 0x139c23142cf85ae 0x1c418943378c62 0xd2608a855a867b 0x12ca1a5c1150a55)) (q (w 0x45425a434f822a 0xd7608a880886a7 0x129a1b7c1150a51 0x4542554375822a) (w 0xe6e08a84d886ff 0x257a0f5c11503d5 0x4543b743a7822a 0xf3608a875a8753))) (q (q (w 0x3b2095c1150255 0x45443a40ed822a 0xf5e08a8a1c87ab 0x135a1ecc1150a71) (w 0x45423c43db822a 0xf8608a84ac87bb 0x19ca1f2c11509fd 0x45400643e9822a)) (q (w 0x1608a8004801b 0x20ca19ac1150669 0x45401b43ed822a 0xfc608a8490806f) (w 0xa0d6c1150359 0x4544bb4003822a 0xde608a837887eb 0x56208ac1150539)))))) (q (q (q (q (q (w 0xa761d0800102ba 0x73449582910e79 0xfe61698370839b 0x2762201c37506b9) (w 0xac0a6440d8256 0x1fdc4e3441382c6 0x109e00684648837 0xfb20c2c1850919)) (q (w 0xbfc1cd842d8a26 0x1d940de84ae8867 0x117e3ba83e8888b 0x61c31283bb0f31) (w 0x248c234839088c7 0x153418143918e8e 0x14643f887c1060e 0xa6c1b6446f8a22))) (q (q (w 0x11d6074848e86db 0x11de10187730941 0x102a107c07b041d 0x157c0f08913044a) (w 0x62c3aa440b8a22 0xed401980028317 0xe25084bf01b6 0x15a2205c40b0895)) (q (w 0x814140444b801a 0x30c30e42058066 0x8741ba83788503 0xd6c13d827d0016) (w 0xcac1ae421d81b6 0x12fc06d83dd04e2 0x25c44b42718942 0xf6c06c409785aa)))) (q (q (q (w 0xd6e1bf852c84f7 0x38e0fd80e31121 0x5640ad811f0275 0x56618d8890823f) (w 0x109a1bfc03d0001 0x89c18c43db82ca 0x1eb411f4227862e 0x86c1d7442789ea)) (q (w 0xe141ec83ed0612 0x11ee044887288f3 0x123a23fc08b048d 0x99a240c0090016) (w 0xe6a243c0190036 0x4bc00042ff85fe 0x12361018252825f 0x11021a8c3510001))) (q (q (w 0x3c432d81a102e6 0x1a342e786948883 0x235c00044918d12 0x129e4f38000892f) (w 0x55a243c4870155 0x86c005801304be 0x13d41da89a1128a 0x113437384a10c6e)) (q (w 0x55e1a6865d0dd2 0x11e212fc2cd0d05 0x197437486e706a6 0x4c3e0813d06b2) (w 0xc2400584f5060e 0x4f61da84a1128a 0xde2166c00b006d 0x19b410d800f0a3a))))) (q (q (q (q (w 0x12844d0855d128a 0x86e4588000801f 0x1943f6834d0b51 0x11da183c491073e) (w 0xacc01780ab0036 0x1f1428982971246 0x157403487870fda 0x11941cf84bd1342)) (q (w 0x214bc2031072 0x30c30d42b3932e 0x1d5c08c80aa8613 0x128412c84bf0b36) (w 0x80c28983a68233 0x20421a6c8690536 0xd661ba803706f2 0x166c1f6806906a5))) (q (q (w 0x7d2007c00f03ea 0x192c33186ed125e 0xbfc216886886f3 0xdd41e8835c85ff) (w 0x203c1de803307ce 0xa6c1a685130482 0x35c434820305e2 0x34c06881508067)) (q (w 0x1ac0fa86a48483 0x121443280d50d0a 0xd9206ac0eb0582 0x47c3aa42f18a4a) (w 0x1ce0e58072869b 0x15b21b2c4d11255 0xeec1e183910696 0x62c1a64391928e)))) (q (q (q (w 0x174010818b8206 0x128425f84f50156 0x1a141cb8270869b 0x1f043a686a70d62) (w 0x1772138c6a50942 0x46c07543978192 0x3aa1d3c05d00d6 0x23fc202415982b2)) (q (w 0x31433c43e78d62 0x8c01283e4880b 0x1fe2216c3b5082e 0x40c0f3805d030e) (w 0x1a9449e87e283cf 0x1f603e818a889b 0x12463dd834d0001 0x12ae34f893f0d49))) (q (q (w 0x1a8a256c3dd095d 0xeec27844ab8956 0x1414001800108aa 0x210c3fc40038322) (w 0x29c1ed800109e2 0x1244235800300ba 0x1a7c358848510ca 0x1872001c6a70cae)) (q (w 0x23fc0e785dd018e 0x1a8c25580030967 0x5ac15283b28007 0x234451d80048767) (w 0x8407580e30bfa 0x9d41ef83b503ea 0x12fc26486570d4e 0x1623287330942))))))) (q (q (q (q (q (w 0xf6c000803d0315 0x22c002805d014e 0xecc2ee86570d4e 0x3aa002c6b105fa) (w 0x8401681fb001e 0x13d4055800100ba 0x128425f8005069a 0x195c353827507be)) (q (w 0xc6c448893c800b 0x1600286a4801f 0x17740d6873f039d 0x2092071c6570d4e) (w 0xf41e5818b8852 0x234225ac45d09e2 0x12d4000839d0192 0xc351800501c6))) (q (q (w 0x12d644880ea800b 0x1ac447f85b50d49 0x354448831b098f 0x14001827507be) (w 0x132e00784c68993 0x2140da81590b69 0x132437986e70d1a 0x45a001c0050006)) (q (w 0xa042c8910422 0x102a001c0050966 0x250c22240058536 0x23e41e0856f09be) (w 0xc8c35386ad047a 0x161434f801f07be 0xc25584850d62 0x3c49241178d46)))) (q (q (q (w 0x101a007c1170d4a 0x10dc452805d0522 0x6f40ef8755087e 0xd340f3808b035e) (w 0x163c35686a70286 0x23420acc46505fa 0x5940068027072e 0x11940ac8001073a)) (q (w 0x7c35386570d62 0x3e0018117001e 0x5661e883d3088d 0x8da007c00f0d45) (w 0xf40cf80eb0962 0x428381690bba 0x132c23283a1039e 0x1ac434288ff0746))) (q (q (w 0x45c00186a70cae 0xe140dc4003801e 0x59c153400f8526 0x40c584f0807b) (w 0x208bc021006a 0x224248416789e2 0x67e01a83da8317 0xf1408d80530719)) (q (w 0x6e61c5861c8237 0x1a7c0dc818b06e5 0xdc20c5c003094a 0x174044810314c6) (w 0xf6c1da84910002 0x195c34f81170372 0x62c00184a50d4e 0x1a14079861c822f))))) (q (q (q (q (w 0x3ce08b84a50d3e 0x13d408bc3e90769 0x195c34f868500d6 0x8b412b891a8317) (w 0x129407982510ffa 0xabc14340f38006 0x7e43fe41df841a 0xf441e9890c83cf)) (q (w 0xddc04483f884af 0x23f402e89a109ea 0xa1e44882d30636 0x3aa149c03506d9) (w 0x17404482af84c2 0x23fc28287bb028e 0x13d21a6c69f0d0a 0x3444ae438588f6))) (q (q (w 0x195c51b83da8717 0x1221c6c0a50d4e 0xbb61c3838905da 0x129430e80c701c5) (w 0x195c1f4869e870f 0x6ec23083b509ea 0x129400183550c3a 0x5dc07c41bb870e)) (q (w 0x5a425784e309f6 0x1a1447f834d0742 0xf7c35386570d62 0xe7c25d81bb0006) (w 0xfe40754177870e 0xd3617786668377 0xf9a1c4c3870d09 0x13407584a5080a)))) (q (q (q (w 0xe1c01d83cb02ee 0xbb41a6438781e6 0x4c01b42ed9122 0xed427a842d0012) (w 0x1a9c32b8823028e 0x3ac211806b04ea 0xc1c3838905da 0x1b9a001c177094a)) (q (w 0xd9c14c41778652 0x7a60b581e885db 0x1a92070c3bd01c1 0x31c2f5432994ca) (w 0x3a40d2434d839e 0x7f415c88290a06 0x3ac03b88af0626 0x6f421c80d90696))) (q (q (w 0x116c0d788ff11a2 0x16ac45385a10906 0xbf41cf83fd0636 0x1a9c32b86ab0af6) (w 0x1de00186b108d6 0x69614d821d10d1 0x452077c0ef0f55 0xaba0dec477014e)) (q (w 0x41a157c05d00d6 0x39a18fc31f1042 0x28a07ec78b01fa 0x1b02051c021042e) (w 0x244c434831b06ee 0xb5c19b81a68697 0x1ac416f86a5030e 0x1a780ee)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,136354945515551),(2,1020173817974235890584851447842),(6,130869909538296972991258638),(7,193520556695629),(8,59485062437019639940397353020015870024),(15,1058472921126355058),(20,123705662578718),(25,32705024521089354028465111324664097196192628801567),(27,23575750736071234615853062),(29,156),(30,581898317464849825274986209434),(33,2914918868504595914774),(34,1117019165250994223),(36,69823546729544850863652978),(37,69823362131476081516896302),(38,1117019716349255887),(39,202317388062737),(43,8486488680432690905202),(47,119309226369078),(49,12987516754064487088144),(57,9187518980838338584729),(58,1288072926217846801),(59,136351925035039),(62,1040449723704926350),(66,1058472921126330575),(67,465522895143708307142464802077541291606022),(70,4206263018957299736586),(71,8486511180284925698087),(75,1058466323385409693),(81,8634112174271495790607),(84,157232243359766),(85,157232243359758),(86,157232243326990),(87,102265252978737),(88,1116992773749596190),(89,1035927981263011886),(103,66526963695663),(106,4543789645776554062614966362030111),(107,1612415116274950179),(108,222108060024866),(109,1288079526508879883),(110,4543799555341497610360748660867119),(111,481938492549890065),(112,61484056442545548688442609629353795634),(113,1040433780786069535),(114,13208985751745121009702),(115,12081004712),(117,1753174),(118,463925740354985994),(119,11437526317883374059561),(121,1117021915707818015),(123,75264155662188648540119154),(124,767611684168065468537604784168),(125,6125540270296067348019052877791266),(126,8670793972343089799310),(128,517973337956999210),(130,569514684466311547505743290383),(131,14228750536),(132,119311441690777),(133,202324166148144),(135,1612345298024603689),(136,1058472919582457970),(137,986406528108871734),(138,282281462117727569246540783638),(139,3320769736332059828246),(140,19109802615014026643901939334496075782),(141,1058472920723677298),(142,8670956121173276180594),(143,833264898855452814),(144,1504313881341321286),(145,481935193277063238),(146,7416487435123968778406),(149,25291653201926),(150,163834346430474),(151,102815948431406),(156,15100985398),(157,98967926169768),(158,67707889516553286189309974),(159,129206173704365),(160,120960977182834),(163,4206249492763375951903),(165,15975704609030874193934),(170,69823399137573463825432678),(171,554663031952743786334015184918),(172,24696889392),(176,1121523315976298665),(179,1117019716348993582),(184,522480784801194034),(186,20535754803),(187,70730425570698803507068954),(188,8670987641972487307438),(191,1121520564580032626),(192,122414291183444772698447894),(194,102816686727282),(195,12282388594),(196,12550824050),(197,7600896327960624816159),(198,616564265231618840321659682931),(199,102816619053134),(207,450403396600741919),(209,1585333595798208599),(210,479173073694522140766168832452562491007003),(211,1117010917571616799),(213,1117005969499996207),(214,450385803542257681),(219,11437526317883373985814),(220,123709890977978),(221,990912324880449622),(222,2312449737668424247289652533518363),(223,136903762043084),(224,14831853648),(226,12282405017),(230,319901816720906870535434266008458533003278),(231,458769),(233,118210050777247),(239,1040445326933696657),(241,1040453024387555530),(242,123157852602464),(243,120410080870557),(244,53332488421393),(245,7707612789455434058513330266013768),(246,8523328116583991533599),(248,819698566112337951),(249,102265252978704),(250,2332729673507765141262236760924182),(251,123707541676048),(252,121510733349021),(253,1040449725315334286),(255,195170025144354),(258,12322888955435275247623),(259,12027664488512367419398),(260,12027736546106405347334),(263,127008291610783),(266,30790016876566),(267,70730646931632093518160014),(269,8523413693231168675886),(270,3724613747799689189566023328769629919654436891),(273,986402131404865678),(275,968387732626915470),(276,12214599734),(277,1049465171444301974),(278,123709890977992),(279,6936868843000473018281953585455155),(280,1008919576900214865),(281,463901001343385614),(283,11437373169657520209951),(284,9187537021625127215218),(287,50583642456090),(288,166029410197518),(290,12175256457150223441930),(291,262473514573395310948597170186),(292,63229100089386),(297,8486511197880870289497),(298,1053962723422486682),(299,202316918300751),(300,3514715),(301,436897547668619311),(302,55497419007054343473973257905663180870),(303,1121520566727778418),(304,986406526230118514),(305,9150512855415328997454),(306,1040449725315407986),(307,58830449360938),(308,15906595021),(309,1532074),(311,1585320400987488281),(312,5030592235064979752296159109177367),(313,1040418382992457758),(317,3689560505916911247375),(318,1504246261309063182),(319,100948589850123809736286222),(320,12483502225),(321,1013409981984587792),(322,960673812940915499691307376719),(323,69823546725036846612226079),(329,8080619713538147344415),(330,1013393482733314071),(331,2332732150294759442171193404440607),(332,70730646877534465519370282),(334,747675611589697582),(339,986399382491603098),(340,12765561280206480253002),(341,9187518998432672465041),(342,6510313552),(343,8080367521303252688919),(344,8302003222002040750194),(345,1058470170803527726),(346,111225603109568413039984674),(347,8265136754352538648718),(349,2028466291749516060052333485178886),(350,8265105228602035347534),(353,1121523315976626377),(354,30239791308823),(355,963870386419859479),(356,1040455773166624921),(357,981897974974726225),(358,23576673127328011293679626),(359,118209782210674),(360,14295916658),(361,120410953375858),(363,14430134386),(364,14698569842),(367,991329),(370,1843359),(371,9150566911256583331915),(372,1053962173465280654),(373,176478126571608),(374,579425459663894030720105799722),(375,8302021240799134081227),(376,57494912166266088324436146942078345242),(377,175925551816729),(379,1630361895557619791),(380,1058459725644046478),(381,8486511163792654278743),(382,413),(383,479173069921986524428723167602482100846615),(384,1035948325248549047),(385,193520556802136),(386,360331405596942367),(387,569518312129322200471960215577),(388,100065826971702),(389,1540278906820018198),(390,8486322008206566809616),(391,1121520563573293170),(394,1058472920454783090),(399,7933054828629254611086),(401,1630431714076123171),(403,1058466322848104590),(404,16644833466),(406,468427693735149616),(408,127005942538286),(410,297135835857889432578000748568),(413,1121523315238363340),(414,118761685926041),(415,1121523315909517519),(417,136903627759817),(418,124259512541298),(420,3948053617577990356998),(421,12987494234415069667407),(422,1035951619890266168),(423,222653386407942),(424,1121523314097201198),(425,224852409663494),(427,12550643826),(428,479134189942247728222914736001256807022598),(429,179772432924678),(430,1747451636638908488),(431,1558296054712647754),(432,12765664863547799822362),(433,11409670193),(434,3209985700643714883598),(436,71032915266509249380204658),(438,8080619713538147213326),(439,1837523629186318408),(442,213857293385734),(444,4665494005708967104870682232283214),(445,1008906933590286432),(447,113809185431598),(448,1008906378196746294),(450,8080110801832988893206),(453,166029410254883),(454,113262180294687),(456,4193041049794816045676497870112264395883733071),(457,193520556793873),(458,202317320953873),(459,123707541626896),(460,3579082725447916797974),(461,123624987840968476691021847),(462,458799),(463,420),(464,8120623152),(465,8120623151),(466,1117015859333095471),(467,8671010108833265868823),(468,490938543703916578),(469,8264961083723387428887),(470,124258908258418),(471,193520556769360),(472,193520556769297),(473,226507516289041),(474,2080555022),(475,1693419988063158328),(476,1771099121151404851214),(479,120960977428594),(480,194621209362531),(481,194621209395299),(482,129208120270962),(483,15705358563),(484,15436898419),(485,15705333875),(486,14942272545964605792262),(487,1666451723256750181),(490,1824012831176761416),(491,747746008644959174019825025030),(492,1837523630058872904),(493,450385803542257678),(494,14351814606019314769930),(496,405342659973038086),(497,12550840477),(498,62675585417222),(502,15052993577442018517068),(503,1585333595798167632),(504,3689785710090689847330),(506,3689785715037888118818),(507,252227969492369422),(508,990912328974418034),(513,30226244885683268952866822),(514,9150598472741214167127),(517,8357263916844940415671654897025058),(518,896300930824261719804348547078),(520,1558357078010716186),(521,1360130521329647633),(523,30790016974870),(525,517972787999858726),(527,13208413755560050876454),(530,3691372569),(531,7969961764346052993050),(535,8670987641972487217325),(537,55497297305169081291358455224223416343),(541,1058458625931321514),(542,15906472108),(543,450385254390497290),(544,7261870192064704909931283600498710),(545,3154452505),(546,1747463182584512546),(548,113812741693455),(549,106691393146004389497135118),(550,12987624843758777352283),(552,134155586650226),(555,9150625516330419536014),(558,1013423729169260689),(559,56826829551951518652840163652334174223),(561,108208011264811073905942598),(562,432),(563,788217356300238993),(567,97024377391585950889074710),(568,1675405039932162132),(569,136905641074802),(570,752164366870962246),(571,463918595677175822),(572,1010265470147019751397685649430),(575,17614299410440977953203345825040949275),(576,517972787932028935),(578,416),(579,10552019549200142417931),(582,569520125813064405312535650375),(583,517972787932479526),(586,1040434330542137494),(587,129205166882862),(588,120409073991839),(591,102815746965618),(592,428),(595,15772114990),(596,1035945575932575886),(597,123159933731002),(598,30225174812376516291387402),(599,213311967002658),(600,513465336524505122),(602,127008090218582),(603,224856839094306),(604,1117021357562339383),(605,3449143),(606,424),(607,3514655),(608,3547439),(609,123159128260696),(610,1035946125620854898),(611,1117015865373933656),(613,9150625515233055555766),(614,3288653839),(621,1116992773750390814),(622,111829881547431942942285874),(628,3186987),(629,222108462702602),(630,3350827),(631,3383599),(633,1058466321506164850),(634,2080587798),(635,255041945181199821217651351566),(637,3186995),(638,1035894442466934840),(640,13208904686953036529734),(642,43433863667734),(643,3547447),(644,10552181678238582693913),(646,3350841),(653,968374535332282392),(657,3318087),(658,1288077325875011610),(663,124259512279154),(666,486442091975933969),(670,9150296712870456139806),(671,3514703),(675,1657383493724545103),(676,936862535503691847),(679,124807925784691),(682,101167352111273),(683,986406529451376754),(686,6510280784),(690,3579064711049407315990),(691,972895731106570441),(696,7181500496),(698,7181303856),(703,129207784661199),(706,3416427),(707,7785513052),(708,3481963),(709,26391433527334),(713,463901001410535438),(714,127008023109787),(717,53332421484570),(718,436899197472727065),(719,66527366414392),(720,3449203),(721,247724370334785558),(722,7785504860),(727,129207382008015),(729,6510280783),(732,74961887246206007857758255),(737,986407080079966322),(738,120410080764018),(740,1121523315976560841),(744,124259512311922),(748,12550619250),(751,123159127916625),(752,96768432914478),(759,16376094834),(760,71032952232058840738758770),(764,120960977658043),(769,1099002568590942322),(780,102816619511922),(783,986407080079573106),(788,101167351930994),(809,111829918476946136319320103),(813,108202661326189092844003375),(819,990912328974811250),(824,842273747041992818),(826,96768164479022),(827,12349530278),(829,1121511768352768114),(831,3911160127231346622474),(832,1121499123700424818),(833,1121520566325100658),(837,1058473471284396146),(844,102816619380850),(848,166029410222094),(855,7505070978810781986970028349177906),(873,124259243876466),(875,8043744286519219970071),(876,1288072926217814033),(877,113648177664750485791768606),(881,134154512687218),(882,1288055334031769617),(888,1058448728514576498),(894,968391028141899890),(900,1040432130981847154),(901,8523382168583667310797),(902,8634062633025789968498),(907,124257364795506),(911,202317388120111),(914,113813011112078),(916,3383655),(919,1058459725644292241),(920,129207784538314),(921,3547457),(922,12215115830),(928,118209849516213),(930,1585320401054597151),(932,226505905512496),(934,1585320401255915597),(935,287),(936,436897547668733966),(937,517964540790104090),(939,12765664862997775466522),(942,1117016410699268112),(946,458800),(947,3481959),(949,102265252945936),(954,103367400792108542871592982),(955,47832447049742),(963,3547423),(964,11142297321521979711530),(966,6979977264),(968,21475295279),(970,114363101986887),(971,7896134288640320413774),(976,47834259308566),(979,842268247806033966),(980,968374535870169230),(981,1396182408629731366),(984,7600878300365559554063),(985,47832447049754),(992,3514721),(994,3481935),(995,63779392602162),(996,10537361498),(998,8486475169637500305608),(1003,3481903),(1004,208914994782300),(1006,1504255607157899278),(1007,927828394320977935),(1008,1914056233065988110),(1009,193520556793944),(1010,1053968769125081187),(1011,199018785882154),(1012,247725470450393110),(1013,247724369865023502),(1014,3449175),(1017,136351656902713),(1018,118761685827735),(1021,9150593984536427307062),(1022,14765744330),(1023,3416445),(1024,1117015865104793657),(1025,1121496924475826326),(1026,932341891298746414),(1032,193520556802065),(1033,932341340804694166),(1037,3383631),(1038,8301998703555718029335),(1041,4206308039558531694626),(1042,1040432130981970062),(1044,1612355193964904486),(1045,486447589735653418),(1046,6510305360),(1048,8633787858466026315806),(1050,8634112177563386011744),(1051,102815008768142),(1052,463919145969901590),(1054,3481969),(1055,927841585306673206),(1056,3383659),(1059,118207567044679),(1060,981834198602039302),(1061,391843407506825241),(1062,12550856858),(1063,8486484158686758821927),(1065,8486488680436113793183),(1070,58830382293040),(1076,193520556802127),(1077,13208332681418425950255),(1080,11807033228536776048688),(1081,8080367511959618904086),(1086,120410953302203),(1088,202317320814639),(1089,100615985512590),(1090,13355960682153647882282),(1093,1008926173902381086),(1096,127008090284239),(1098,120409074057375),(1099,1058466323049865370),(1102,8265123216608574701598),(1103,972895730905194646),(1104,1008926173902274590),(1106,202317320814640),(1107,3449191),(1111,972895730301067417),(1114,120410617782426),(1115,120407194779790),(1117,129207314800791),(1118,819742001720664094),(1122,12987489696179685089360),(1125,8670987648019868516524),(1126,8043600154838469697559),(1128,136351925338169),(1132,3023201),(1134,1116992772810154000),(1135,1058466322915647686),(1136,6715263390866586460175),(1138,1288077324264357913),(1140,8634085152673193787434),(1142,66526426824721),(1143,981863890114289680),(1144,12550619287),(1145,53332421525578),(1147,1116992773749678110),(1148,199018786078794),(1149,123155973890144),(1150,1040449725517127830),(1151,136351925583929),(1155,120407194804366),(1157,8523413693780991590574),(1159,1657384043413250121),(1160,436899746691874863),(1161,193520556769359),(1163,86871082672158),(1164,8265069173412978876431),(1167,927825091356975152),(1168,981897974974750798),(1170,6510305368),(1171,14497276083),(1172,1842038774759366690),(1173,1288077325875011598),(1174,8080642292014457733263),(1176,8486186877130685997079),(1177,529893348768790964247219265566),(1178,12322906976431257542670),(1180,7600878292671192621082),(1181,101167351980187),(1182,1117015867253014617),(1184,981868287690743863),(1185,224856839168034),(1186,3514711),(1190,1842029978868023330),(1192,202317387915281),(1198,166029410254886),(1200,213858098962442),(1202,114363101986891),(1204,8634112154473641828406),(1205,8670987648019868508330),(1208,129758144053347),(1210,164383699566626),(1214,109416420787301503696896074),(1216,120410617757847),(1218,1121523865061097589),(1219,12322906976431257542726),(1223,119857237205085),(1228,123159933321309),(1229,128653464543262),(1230,1657391190574424112),(1231,1657391190574424111),(1232,6510313560),(1234,108202698242195238399959087),(1235,100949106403997718168084494),(1242,8634085116382599127127),(1244,1058472916629209118),(1249,128656685768782),(1256,1117021365884239977),(1265,1116992770998689846),(1270,990912328102273181),(1278,120410617364555),(1279,118209849516210),(1285,963872585443115031),(1287,69518842685763405895426071),(1292,9150620988537844391975),(1293,11437373169657520111647),(1295,128657893728352),(1299,1053962166686457949),(1303,936862535504150543),(1305,108203104088588605979025455),(1306,13873068562593491091512),(1307,927843788423290895),(1309,1116994972370608217),(1312,8670987648569691291822),(1322,11143175551486863466534),(1323,8634085150470546735193),(1324,963872585040011353),(1329,116010759012502),(1330,2031713),(1331,927828391167139870),(1333,8671005662968670707854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564117 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208c06c80f50799 0x195c35586a302d2 0x1a141d081b50d4e 0xd9e062861c866f) (w 0x1a8c3428271052a 0x1ac419b84f50cae 0x9c600181a700ee 0xa44158882d0d49)) (q (w 0x1bf4083824d0516 0x1a8c34280610bfa 0x1a7c02e82270416 0x13d4055802104e2) (w 0x69c25084bf066e 0x89e35880770006 0x80c28083fd0721 0x16ac2c786a70d56))) (q (q (w 0x229c250894505fa 0x1dc20a80eb073e 0x9c63588003044e 0xac60d7862911a1) (w 0xd8c234842908a1 0x61c1588765146a 0x8417e85ab0952 0x3640b484448563)) (q (w 0x2b403483cd06ea 0x128425f80eb0562 0x1a8c04586570d4e 0x89c35882710d3e) (w 0x118a138c0770006 0x1741cf88a70406 0xac434f433789ea 0x12fc05586ab066e)))) (q (q (q (w 0x1dc13880eb0942 0xf92138c003044e 0x286c11b808b01ea 0x1a8c34288ff0a4a) (w 0xac603b80030d56 0xe7c25f84bb04e2 0x89e11380eb0942 0x11dc05384051071)) (q (w 0x8d422e4271847a 0x5ac21f85dd0842 0x267c4ce800102d2 0x22c138869f086e) (w 0x1a8c353858f0c3a 0x17f2138c2fd0d62 0x113413888e506ce 0x3ac35586a30d5a))) (q (q (w 0x128425f82fd0abe 0xc0d384850b0a 0x12c40ce41a7844e 0x3bc2574227836e) (w 0x89c03383dd07ca 0xc6c21340ef8116 0x1a92113c37d124a 0x1842fe8227018a)) (q (w 0x23fc30e80ef09ea 0x1ac435586a30d0a 0xe7c25d86a70cae 0x3be03b81a70006) (w 0x12ec07782b101d5 0x69c250839f097e 0xb7c0dc86a481df 0xf820d3c6b107f2))))) (q (q (q (q (w 0x6f408a801b00d2 0xb6444b41b986aa 0x9c61e3852e837b 0x3ac0dc869f037a) (w 0x1dc0778089034e 0x69e00186ab0cae 0x15e010805704c1 0x1aac19b8a6b0d3d)) (q (w 0x17402b80eb0042 0x13d425084bf0156 0x15c402383968373 0x1a9421b83fd133a) (w 0x282c0dc86ad05be 0x13d4055805d00ae 0x12842c784bf034e 0x294077807705fa))) (q (q (w 0x11e00186ab0d62 0x1a7c02e8657022d 0xd1413083c7023a 0x1dc07783550006) (w 0x6dc25840578112 0x1ac1cf84170976 0x1a9c03b805701d6 0xc35586b10cae)) (q (w 0x15e02388ff0d0a 0xe3c30e411789ea 0x17f4084824f0cce 0x45c02e80610c3e) (w 0x1dc0018345078e 0xe023868501de 0x15c00187b301d5 0x41a001c0470d0a)))) (q (q (q (w 0xc9a023c109113e 0x149449580890042 0x1304120800c80af 0x3be14d869e80ef) (w 0x1a8a08bc16903c1 0x69e0778169905a 0x1d0208bc1b1022d 0xc8401941b7838e)) (q (w 0xb541b6403381d6 0x28dc03e80008373 0x1a7c05281b90042 0xa0452c407d8956) (w 0x3bc03e80e30aba 0x38e1f6829680fb 0x14fc45383010065 0x12841cf82e10abe))) (q (q (w 0x3bc156855d05fa 0x1552019c3550d56 0xcc25541b98392 0xd2c019c69f00fa) (w 0x6f617e855f0956 0x80c08a82ff0b65 0x157c35386ab01de 0x35c250853f05fa)) (q (w 0x3ac08ac39f114e 0xcc03e8355037a 0xce352869f0956 0x1ac495845f0a49) (w 0x195c355869f0d0a 0x1f62508945097e 0x6f617e858f0815 0x153c0ad84291301)))))) (q (q (q (q (q (w 0xdb418983110042 0x32a0e4c2d50796 0x144038837103f2 0xb0c05282d50626) (w 0xc6c0e48000814b 0x32e34f84c3071a 0x32c261831b0149 0x3aa052c0030956)) (q (w 0xd5405280cb8316 0xcd2052c0330956 0x13d421a8061121e 0xf41b580890856) (w 0xbd417e858f0f9a 0xffc2b886ad0636 0xddc17083f50432 0x3c08b88690c3a))) (q (q (w 0x195c35584c301de 0x157c288847d0d4e 0x1a7c1e4868505fa 0xf403e80ea807b) (w 0xcc2558003014a 0x12402888b4807b 0xb4c30f86e308e6 0x18404485648093)) (q (w 0xd1c0df85fd116a 0xb4c07780490636 0xf401984ab0226 0x12ac1aa80cb0006) (w 0x1f8c16540498066 0x11242ae407d875e 0x17f2052c1ed076a 0x1840758891068e)))) (q (q (q (w 0xce40aa40cb80d6 0xed20aac3df1122 0xa840f5418b8196 0x78611386ec8393) (w 0x73615c83770399 0xddc35181150375 0x1a7c2d98869034a 0xbf42af86570d4e)) (q (w 0x224250853f097e 0x19c1ad8206822b 0xc41a441a580d6 0x3920f6c3b50377) (w 0xc6418981fd068e 0x229c35580f105ae 0x17f403580eb073e 0x18602e868500c2))) (q (q (w 0x3c401883e50341 0xd3c27540e58026 0x29c11980198032 0x6c3ee420780ce) (w 0x11a00dc02f0156 0x41c10581090fea 0x2a407280ac805f 0x16ba023c7870a0e)) (q (w 0x39646f82910382 0x1772084c3930619 0x175a0e0c6a30726 0x199a105c6430726) (w 0x866385824b04da 0x21a4101825704b9 0x8ce190831d0536 0x2272120ca3b0985))))) (q (q (q (q (w 0xb5419e425d94ce 0xd2c11980ea84c3 0xa0611985b284db 0x94401f82b70ff9) (w 0xac61a18154852f 0x116415c89fd04cd 0x2133c39f0b42 0x4d400041318262)) (q (w 0x1060a18040826b 0x209bc143026d 0x40c000415b82b6 0xe601c80008207) (w 0x20a9c1530001 0x3fc000403f807e 0x5be0b7800081ff 0x20b6c16d0001))) (q (q (w 0x1cbc00042b7885e 0xb7e0a1890a8587 0x2170c45d0001 0x209400042ff9026) (w 0x8e611c80008603 0x2186c1431481 0x1bc4000416182c2 0xcde38480008623)) (q (w 0x20bcc14302f1 0x119c0004339892a 0xd3e22b80008687 0x21adc37b0001) (w 0x50c1b441d383a6 0x1ce03980008287 0x208fc11f0001 0x3f40004297852e)))) (q (q (q (w 0x60dc800081fb 0x6e618d83250969 0x28ea1b1c0030c75 0x167c1b3c3b30ed6) (w 0x1ac435586a505fa 0x17f21b4c19111fe 0xda41b1436b8ed6 0x7de0b581f686d3)) (q (w 0xda41b6c0bb0c39 0x2c1ac436986c6 0x1a8c19082c10f42 0x4c010832702ae) (w 0x1494495806b0112 0x195c353863b0d4a 0x11943c382fd0abe 0x17f20abc0eb04ea))) (q (q (w 0x5433f40bd817a 0x195c35585930f12 0x6cc05f85fc86b3 0x59408b835886e3) (w 0x130417e85110d4e 0xb6c1f8435988ca 0xb0c1bf8169063e 0x73c30e85dd012e)) (q (w 0xdee35386570eca 0xc9c0b482a5006d 0x13d401080890026 0x195c0cb80f5076a) (w 0x261207ac2750d56 0xae41f587c707f6 0x17418b831303fa 0x229c23285070342))))))) (q (q (q (q (q (q (w 0xb6c19a4317873e 0xa84161831f124a 0x5a40e086a30546 0x13d40108089064e) (w 0x3d418b8195076a 0x6bc0d985fd068e 0xf40ab82f506f6 0x1a94353847d0c76)) (q (w 0x1aac1b484a10f82 0x2be057861c81eb 0x2dc30e41578eca 0x55c0d981698bfa) (w 0x9440f340f581ea 0x3d420a8358832b 0x187207ac3690946 0x15c0754097812e))) (q (q (w 0x15e25084bf012e 0x7ac1d482350551 0xa4415182a10516 0xdfc416892506fa) (w 0x11f402b81c10d46 0x964353865701ea 0x45c2de84a10f82 0x15e1b482fd0a22)) (q (w 0x69c292834b01d5 0x1f0402b869f022a 0x1a9431d84a1097e 0x9b42d9405781ea) (w 0xdcc01081cc812f 0x4561288327112e 0x11a0d3c94308f1 0x644355863b00c2)))) (q (q (q (w 0x128c02b846501ea 0x274193405786d2 0x25c34f4061807e 0x157c20a86a50d56) (w 0x128429f82fd0b1e 0x15c07a806106aa 0x7040d980bc80c3 0x157c02b86a502ae)) (q (w 0x10541ac806105fa 0x45202bc3690946 0x15a030c5250112 0x1daa04bc1910996) (w 0x1ac4263824111da 0x3cc31d86a501de 0x25e02b80970322 0x2f602b80f30c75))) (q (q (w 0x1ac4079c1f70741 0xa9a04bc097017a 0x25ac08840938126 0x62c01082b0817b) (w 0x3d604b80570956 0x6f4007894307d9 0x1a94261869f01de 0xbf42af86570d4e)) (q (w 0xf431d411187be 0xcec107803d8d4a 0x6f208ac057012e 0x62e34f80ef02ca) (w 0x18635280610c75 0x18404e8343052d 0x27623287871176 0x25c23e811100ad))))) (q (q (q (q (w 0x4dc218409d813a 0x62c352411184a2 0xf7c04e81110cae 0x3ac02b809708fa) (w 0x44621e8115013b 0x93c3fe81e30139 0x187204ec0570222 0x7bc04e803d0126)) (q (w 0x4441348111049e 0x2b401283cc8127 0x36431d80cb0732 0x1e1c2fe861d016e) (w 0x7a42b481b30362 0x17741be81c1054a 0x195c35386a50d46 0x352012c09700ae))) (q (q (w 0x644351863b01ea 0x27613a805707be 0x20b430e82a503e5 0x276352809d0d46) (w 0x182049c0930956 0xcec40280eb0e9e 0x15c128843b027e 0x1860498131012e)) (q (w 0x201419d80d50c75 0x1a8c012816d0586 0x25c02b83df0322 0x184049813104ea) (w 0x295424d865280c3 0x13042d084e9056a 0x11941cf84af0b1e 0xe740b281b105fa)))) (q (q (q (w 0xf7c20a86570d4e 0xeec04b847d00ae 0x186030809d061a 0x3bc01e80af0379) (w 0x11f432b86a50d3e 0x15c04b806107be 0x1d92030c0970946 0x1a0a049c37103ee)) (q (w 0xb0c083809d85a2 0x25c2e4857f004a 0x9602b8061078a 0xa84056c4b706dd) (w 0x20b418e83210362 0x50c075813d028e 0x1a9c35286a3004a 0xf142bf83a70cae))) (q (q (w 0x960c8805700c2 0x27418782b7020d 0x2be1e285c90472 0x18420a802504e5) (w 0x124352402580ae 0x18420a8273004a 0xea415a402580ae 0x6c4151858f063a)) (q (w 0xe7441682fd124a 0xf7c32b86a302ca 0x1a9402b809708fa 0x15fc057831501d6) (w 0x18402b8097078a 0x10cc0d34049804a 0xab42af853f128a 0xbf425085b3037a)))))) (q (q (q (q (q (w 0x1a9c32b847d07be 0x2be02b80970d4a 0x3bc057831501d5 0x9402486a50d3e) (w 0x25c251805700c2 0x2740bc8106804b 0x15e1bf80b28093 0x9241ca81270bba)) (q (w 0x64435586ad0d4a 0x18601282fd0b1e 0xf204bc34704c1 0xe4059406180c2) (w 0xe5412485dd024e 0x64435586ad0d4a 0x18401282fd0b1e 0x276251800280c3))) (q (q (w 0x18404980af8c76 0x84144869e80c3 0x7f411a82790522 0x21ac47c88810d42) (w 0x1aac3f286ad01e2 0x119426082fd0b1e 0x12142c2839f114e 0x17f2030c061004a)) (q (w 0xf416481550a12 0x1e1c03083cb0c76 0x32e352802508ca 0x1e8422783f50b49) (w 0xdc004800b0342 0x149405280130642 0x32c075806b1256 0xf41ca82750b92)))) (q (q (q (w 0x1e1c2c783cb0d4a 0x1a9c32b84650a0e 0xbf428881170d5a 0x18431d8003004a) (w 0xdaa004c63b013a 0x1a940ab83950366 0x1ab400482fd0b1e 0x260048093004a)) (q (w 0xad201ec0d30715 0x1e441d18093886e 0xf7c32b86ad02ca 0xbf42c7851100c2) (w 0x21c2004c0250012 0xd9c31d406182ca 0x1a9400186b1098e 0x3cc31d409d85fa))) (q (q (w 0x11c2001c0030d62 0x32e2d289a105c6 0xa8c2ae82250ae1 0x12dc2d380cb07ea) (w 0x195c352809d08fa 0x45c001809d8d4e 0x9435682fd0a22 0x45c04e84a30322)) (q (w 0x9435682fd0a22 0xad2001c1910012 0x5941ce82fd0b1e 0x7ac4d040098746) (w 0xa840d885bd07ea 0x15d41ce82fd0546 0x9621b83a302ca 0xac14f841904f9))))) (q (q (q (q (w 0x2242015c41312a2 0x8c243409d868e 0x12c2011c4650f0e 0x141c3b2819b02be) (w 0xc34240d588ca 0x3d6001873481e7 0x71c0bd89ff14b1 0x24941bf80fd038a)) (q (w 0xbf42af86a30382 0xca41e4857f01fb 0x42a083c6a501e6 0xdfc2f0828b02ba) (w 0xe5409382350bba 0x1f9421b824911f2 0x163c35686ab0d4a 0x41c242858505fa))) (q (q (w 0xca407e86a4820f 0x249448781c881fb 0x1a8c21b837d105a 0x1a9c35686ab0d4a) (w 0x42e17e85bd0b1e 0x44637783950bc5 0x22ec16c867b0351 0x3f408ac271030e)) (q (w 0x42c194810701e6 0x41c23e80f3022a 0x71c19840fd8652 0x418086750276) (w 0x298c47e41078206 0x5ac1fb805d1416 0x6bc0e5863b0bba 0x41c010837f0662)))) (q (q (q (w 0xca407e80f30206 0xfcc2498330822b 0x3d408a41318796 0x3f408a803f020e) (w 0xd8c25180fd8652 0x177446881ce822b 0x3f405fc0bf0182 0x3f607e84a3022a)) (q (w 0x1a9208ac21705d1 0x2fe1b18a65017e 0x23cc1ba82dd06b9 0x884148828b046a) (w 0x1a9c32b8925105a 0x84018802d026f 0x59417e83db0e92 0x1a9c31d86a50d46))) (q (q (w 0x3f41e4830d0cae 0x1f2408e8a6a8277 0xc401681370d46 0xf6c3a4861d0042) (w 0x18ec353865705fa 0x4ec35280fd02ca 0xc40538118823b 0x1a9435183db03ea)) (q (w 0x9d432b86a70c76 0x65401d40a781fa 0xab414888df041a 0x9443fe83770d4a) (w 0xaac0204119823a 0x3ac19d82b1049a 0x105405f80fd014e 0x10608c811d07be)))))))) (q (q (q (q (q (q (q (w 0x1041e285c90091 0x128c05f80fd023a 0x6ec1244041817e 0x1aac3f283db021e) (w 0xe7c45386a70d5a 0x130401e80fd073a 0x10431d80fd08ca 0x2fc23e810a8093)) (q (w 0x7ac18140a784e2 0xa843e087ff0217 0xcb42cc85910546 0x1d240854119888e) (w 0x3ca085c55f0b7a 0x1260248041014e 0x1ab40b280930739 0xbf42c783df08fa))) (q (q (w 0x3f423284c1007a 0x128c0208049017e 0x24ec4414041817e 0xe740a581af0042) (w 0x3f403c846502ca 0xcc020c04101e6 0x261c321403381e6 0x146c457861f03fa)) (q (w 0x14fc18d83330a7a 0x194414d84a10b66 0xce019863a8093 0xca03cc82d0d19) (w 0x214c03140a781ea 0x1d9430e816b0172 0x157c18d818d035e 0x1fc02082fd0aba)))) (q (q (q (w 0x1fc53280010456 0x1a7a05fc0a70066 0xc6418d81fd0ea2 0x41c53180210626) (w 0x299402080bf0206 0x2fe053803300fe 0xa6c2ef80b90c41 0x2fe0198041017e)) (q (w 0x3ce3cb80b70c41 0x8cc31680b705f5 0x157c2ae80f3105a 0x128429f82fd0b1e) (w 0x3be02080ee81eb 0x157407a807314b1 0x3ac019804101de 0x29c5328415017e))) (q (q (w 0x104079855c80e7 0x3ce05f803301de 0x3d442e894307b1 0x16cc43482570642) (w 0x229c079829b01ae 0xbf41cf855f0b1e 0xf2c05f80eb0436 0x29c019804100e6)) (q (w 0x1cc1ad868e80e7 0x1ea2039c0330006 0x6bc0a580211276 0x29c03f839d08ca) (w 0x1fe03981650066 0x1cc13182310b71 0x1fc07580330082 0x2fc49e85b2817f))))) (q (q (q (q (w 0x10434f40bf80fe 0x33c33481bc8083 0x10406bc29b02ca 0x2fe03980bf07be) (w 0xfb4200850d0385 0x16cc3c6826f037a 0x5641ce87490536 0x1040b282fd0b1e)) (q (w 0x11943e084c1007a 0x3ac05f847d0942 0x1a94039800300fe 0xc16780a68007) (w 0x9bc0b440038066 0x3ac17e80ef0abe 0xe35280330006 0xdb40014033815e))) (q (q (w 0x269c30640038066 0x1832019c6010ba6 0x10630086050eea 0x1712039c7fb1249) (w 0xf2403fc00304a2 0x29e00182510566 0xa057c4a70005 0x92438a40bf8622)) (q (w 0x274425c83b681df 0xbf42d586970e32 0x1be450f810081e7 0x3f6124862c81eb) (w 0xc0ee805b04a9 0x41e11a82228203 0x92c0fc81bf0acd 0xc43e85f905aa)))) (q (q (q (w 0x204424e804e823b 0xbf42c7855f0bda 0xe140618a56826f 0x1a5c08e80eb00d6) (w 0x30e09b862f0c9a 0x10dc01081070841 0x1e1c12486951256 0x3ac25e858908ca)) (q (w 0x41c124864a820f 0xc0938099023a 0x129405780c30076 0x3d607a86fa8187) (w 0x30e09380af0186 0xa08ec17d0005 0x4d400141338266 0x4ee0c48002826b))) (q (q (w 0xa050c0a10005 0x27c00140998132 0x4f60e88002813f 0xa048c0910005) (w 0x254001409b8136 0x4fe0ea8002812b 0xa0a5c1d90005 0x75c001415583b6)) (q (w 0x4be097800282af 0xa0aec49f0005 0x1744001416982fe 0x5b624c800282d7) (w 0xa0bcc84d0005 0x1764001417b84d6 0x5fe2f7800282fb 0xa0c4c8f10005)))))) (q (q (q (q (q (w 0xf8c001418b8c32 0x6462798002831b 0xa0cdc3bf0005 0xd5c00141a18f4e) (w 0x6a64f68002834f 0xa0ddc6710005 0x1a0400141bf892e 0x70e34c80028383)) (q (w 0xa0e2c5f90005 0x20dc001418f831e 0x72e44a80028393 0xa0e6c6d30005) (w 0xce400141d18e2e 0x74e0e9800283ab 0xa025c04b0005 0x21f400141838306))) (q (q (w 0x7660f2800283af 0x482001c1850005 0x18bc1fa81a90402 0x45c434829b06ee) (w 0x199436887110e0a 0x157c28886970df6 0x2bc25e87c505fa 0xddc0d441218186)) (q (w 0xa642108869046a 0xbf42af80fd086e 0x3d407ec4bd0b12 0x30c09380af0242) (w 0x5600a812a8187 0x24b2090c0990295 0x2ac1da808900ba 0x11943c380b30042)))) (q (q (q (w 0x1494044814a8257 0x48409580eb0c36 0x48606184650f0e 0x19341ca80570bad) (w 0xbf42c781210c8a 0x3f202bc0af0186 0x264313862f002a 0x11943c380ab000e)) (q (w 0x1854080808909ea 0x30c02b81010132 0x1f9c38c4015815e 0x30e1e3816a80af) (w 0x66a00ac015015e 0x2840ab40fd86ee 0x114a00ac0150306 0x1a52090c96913c6))) (q (q (w 0x1a52095c41f0f56 0x95c36541858492 0x1e641f80788337 0x15c36a82e70e31) (w 0x49c09a88e880af 0x76e09d813e8353 0x13d412c87570dad 0x24aa0eec0eb0942)) (q (w 0x11943c381e38146 0x166c1f683b083cb 0x1a432a803706a6 0x149405580170dae) (w 0x1e1c07581dd0152 0xf3c17e855f08ca 0x87200bc39f0b42 0xa6c2d988690646))))) (q (q (q (q (w 0xbf42af84650f0e 0x12f42c484a10a7e 0xde17e858f0336 0x2ac1da80671091) (w 0x49c00e80b30042 0x1bbc1de824911f2 0x11943c3868d0dda 0x7605784bd0b12)) (q (w 0x249418d892702ad 0x13ec1ae4069803a 0xc8418e81750476 0x25a41c084dd11f2) (w 0xf3c1bc81e50d2e 0x9d400e806901d6 0xe7c2d084bd0b12 0xdfc4b24069815e))) (q (q (w 0x82c4188291083a 0x192c450864d1336 0x12f42c482fd0abe 0x89c00b40a9815e) (w 0x2a400e80690112 0x2ca00ec275002a 0x11943c380ab0042 0x25430a4069826a)) (q (w 0x4d40ae808900d2 0x78c3464069803a 0x2a6232878701d6 0x1a5c150843703d5) (w 0xc840f2815d8d22 0x2a4416892506fa 0x73407584850ffe 0x7aa054c3c708fa)))) (q (q (q (w 0x268415082a30ffe 0x222c450899b090a 0x7403480a90c8e 0x76252847d002a) (w 0xe0c487896106b9 0x21a400d8249086e 0x1ba437686ef001e 0x157c23287870d8e)) (q (w 0x128429f82fd0b1e 0x6e4e18298801f 0x100400840698536 0xef4008c46d087e) (w 0x1b3c4e186d10b0e 0x2bc0cd80370542 0x12f43b382fd0b1e 0x2a6045837d105a))) (q (q (w 0xb320bac2f5044e 0x22c1af830b04ee 0xbc4160806b1256 0x1a4069817501d6) (w 0x20b41be82a50442 0x251412c807d001e 0x128403c87870abe 0x974057846505fa)) (q (w 0x1f620083f480d3 0x21a421b8547121e 0x1b1c32e86ed0dde 0xbf42c7819b0abe) (w 0xa844e181ea8117 0x20b41be82210536 0x11f40cd808b0fc6 0xbf42de858f0abe))))))) (q (q (q (q (q (q (w 0x5400e8069015e 0x90c21f401d894a 0x1bec37a80f512fa 0x12f42c486e703b2) (w 0x2bc2328733022e 0x7600e868f002a 0x19c26683cd0155 0x3e40ce87ab09ca)) (q (w 0x1a62838787036a 0x21a2045c1fd08e9 0x56a07cc6d1144e 0x8d4093828f0116) (w 0x44447c824906fe 0x22e37686ef077a 0xafc1f5894d06dd 0x7f433b88f301d2))) (q (q (w 0xa2c14681c7046a 0xa4415082a301ce 0x4dc156837f0342 0x19943888705144e) (w 0x162404587670002 0x2bc17e858f097a 0x6840db80e68223 0x4209bc00106fe)) (q (w 0x1f64121823b0546 0xdf447c882d0492 0x16243b382fd0b7a 0x179a008c3bd097a) (w 0x4dc00883d3009e 0xbf42c7827505ea 0x56e1bf8114809f 0x556093808902a9)))) (q (q (q (w 0xdf41248173047e 0xf3c00884dd0582 0xe7c2d08275009e 0x163c25e85890116) (w 0x4608880af05fa 0x11b41f882b50ec9 0xdf441684370fb2 0x44400886630e02)) (q (w 0x163c2de85890116 0x2bc23e82fd097a 0x39c0e386768023 0x6000812f02a6) (w 0x5400e80110949 0x73c087843e8023 0x56a027c4bd0ece 0x3d2045c0af026e))) (q (q (w 0x20d401186f5009e 0x22c2f286f90df6 0x2bc00a80110c8a 0x38a008c01d094a) (w 0x1d3410187750736 0x1bbc36886e10536 0x14fc2af86650e22 0x163c0cd84a1128a)) (q (w 0x243c054402385fa 0xbd44e1801b044e 0xef417b82fd0b1e 0x3e400784bd0b12) (w 0x782027c2fd0abe 0x3c02786cf006e 0x5541b0403784ba 0x1abc490801b02e6))))) (q (q (q (q (w 0x2c1ba404f8d8a 0x21a449a82850646 0xa6c2d9812301b6 0x16242d0819b009e) (w 0x157c2c7853f04b2 0xdc011800f0f0e 0xbf425084bd073e 0x4400a825d08ca)) (q (w 0x814206400b815e 0x162406d823d077a 0x128425e84bf0a7e 0x1be437386fb0d92) (w 0x2bc008800b0c8a 0x4d40c5400b802a 0x3c1e381d0801f 0x94a005c01d0016))) (q (q (w 0x21cc2c48a57110a 0x241c1d680eb097a 0x74c0598053024e 0x8d402e80a7078e) (w 0xbfc02a803f0446 0x6fa007c00b013e 0x55a008c00b013e 0x27c00ac25500b6)) (q (w 0x3e00780110016 0x1e84439848d0f2d 0x62417f401d81d6 0x8ba011c00b013e) (w 0x49c13382550572 0x1a3c04f8101106a 0x3ac36482030df6 0x74c25089450df2)))) (q (q (q (w 0x8c008809f02fa 0x452007c00f0016 0x460e9803f037e 0xab2011c325060d) (w 0xcc05b89990bbe 0x14fc05a80210072 0x3c00880230942 0xce00581d301d6)) (q (w 0xcc02e806d0081 0x12844a280eb0046 0x2c007801103a6 0x8e005809b02fa) (w 0x3c005809b0021 0x440d4814a8023 0x8c47d800f0046 0x2c04d81790016))) (q (q (w 0xbbc2b3822c8017 0x2c16a81d7038a 0x16ac45e86da801f 0x3cc07782fd020e) (w 0x5ec0538127001e 0x3c09a8014801f 0x440df81008023 0x2fc061400f801e)) (q (w 0x20a434d400f801e 0x92432640118d2a 0x92437740158c96 0x24ac09040238dda) (w 0x3ac08a82c10042 0xe7c2d084a1097e 0x6d41a6862c8067 0x12f43b38011083e)))))) (q (q (q (q (q (w 0x44074829c8023 0x3bc00582e903fa 0x4609380f3030a 0x1a418d83fd01c1) (w 0xe840da80d109fa 0x3cc07781850256 0x47402980e7021a 0x8c019815702e6)) (q (w 0x141c0978127002a 0x168425e876708ca 0x8e00780af073e 0x49c079843705d9) (w 0x5ec0078023015e 0x266c415400f82fa 0x8e326863f0c86 0x12fc075892b0271))) (q (q (w 0x61434b40338942 0xe6050800e806f 0x22405580210021 0x5409a84a1097e) (w 0x4d4093800f0072 0x17b412485ea8023 0x13d403a82950192 0x6c00a84a1097e)) (q (w 0x49c044800b006e 0x5ec09a8011001e 0x22405180aa8023 0x128425f83c7039a) (w 0x8d417084da802b 0x54326899b0842 0x2c25e85890072 0x2bc00781270022)))) (q (q (q (w 0x12fc05584da802b 0x2cc250802106fe 0x5600a800f0112 0x3ac49c881d09e9) (w 0x3c02884c48037 0x24ca008c0150022 0x192c328863f0052 0x22400a80110036)) (q (w 0x52a007c00b001e 0x128c0074011824e 0xb94005400f8016 0x25401d400b801e) (w 0x2e0bc800a801f 0x12fc055800709e9 0x3c00540078942 0xdfc01984da8017))) (q (q (w 0xf2c026834f0042 0x39c07f84a5026a 0x2c0ab812f023a 0x3ac1a08926802b) (w 0x6d420b8237052a 0x95402b80230272 0x141c2c484a500b6 0x5cc00a8465097a)) (q (w 0x4ec09a8157024e 0xd9200ac14b02ae 0x3c00a401b836a 0x4d40c1813e801f) (w 0x2c00781670796 0x5419b81c2802b 0xea007c00b001e 0xf2c0b080e7031a))))) (q (q (q (q (w 0x4bc005800f026a 0x37c2eb40158296 0x245c322864d0c86 0x185429281388047) (w 0x190c00b86e68067 0xcc07589990ea6 0x165407584a1097e 0x2c13a80950142)) (q (w 0xb2a00bc0150112 0x26640bb82ad044e 0x149407580890946 0x186c25084bf0c2a) (w 0x28404a80af0112 0x560078015002e 0x5e1bf816f0ce9 0x23ba019c01502f9))) (q (q (w 0x12fc03589210db2 0x23a42508079055a 0x332011c5df0046 0x3fc2518017034e) (w 0x5e005800f002a 0x84c011816f0249 0x19ec245831301d6 0x14402c817f0142)) (q (w 0x4f409380af0946 0x2c07f800f06a2 0x4bc0738015002e 0x540ed40178066) (w 0x7040194017802e 0x5600a800f002e 0x40dd81bf0261 0x40c33b81c7023e)))) (q (q (q (w 0x600a800b001e 0x54000805103a9 0x4bc0bd40018016 0x2c00081d30096) (w 0x6000809b02fa 0x2e4278109011d 0x25740a687890209 0x81c055400f82ca)) (q (w 0x5241eb4015876a 0x8e4ba8a54802f 0x1bb4019c3cd01b1 0x3c162857f09ea) (w 0x144408b858b0f12 0x5940ac83db0062 0x1f5c01e82fd0b1e 0xc400b800f897a))) (q (q (w 0xf408b815907b6 0x163c28883c902ca 0x5e25e87d705fa 0x8e0b281170045) (w 0x24c388403981e2 0xfc07883d6807f 0x45c0ac800d0062 0x11940b2839d007a)) (q (w 0x1f5c17e858f0a22 0x28bc31f400d897a 0x106c1e883488083 0x164c00a806702be) (w 0x34c25084bf076a 0x5240a28076802b 0x49c1e4800e8097 0x192a007c0010296))))))))) (q (q (q (q (q (q (q (q (w 0xe631a86470072 0x1f5c17e8511001e 0x3e20a8001097a 0x52c09380ed12b9) (w 0x1a5431c83db005a 0x1f5c00786550d22 0x7b2007c001097a 0x34c200819f034a)) (q (w 0x28cc10f83d10252 0x3c424784bd0ece 0x134016867e809b 0x6c44ae801502b2) (w 0x14440b28791007a 0x12f43eb82fd0b1e 0x6d401f401581e2 0x5433181650f22))) (q (q (w 0xfe17e858f0a22 0x25742c984810691 0x3c4519840102ca 0xfc323864b0c9a) (w 0xfe25e87670fae 0xa4411a8549091d 0xdc44088f90096 0x1a5c1ed80210f62)) (q (w 0x1a4434a863912d2 0x1624007803f0caa 0xbf425e84650b1e 0x1f8425e400f8002) (w 0x8419387b0807f 0x1104185404b8002 0xe400b8000809b 0x1f5c17e8511082a)))) (q (q (q (w 0x1cc200bc001097a 0xbe4347868d0822 0x1ec447081390afe 0x1a4431c83db0042) (w 0x128412c80170caa 0x3c04483c90002 0xe6010803e802f 0x59408b819707ad)) (q (w 0x198c380804f8f22 0x1f042c7828080a3 0x144402840538a7e 0x1c25e87d705fa) (w 0x5404484f50002 0x10200ac001001e 0x164c11a82790522 0x7f40b288f91102))) (q (q (w 0x193441880f1091e 0xbf42c780150c96 0x400b84bd0b12 0x52408783d6802b) (w 0x144401b879102ca 0x229c23284c105fa 0x1a4432a8969073e 0x18e400380ab0d2a)) (q (w 0x2242328787002a 0x1e000800f002e 0x3ac0fd86cb009d 0x8427a852500ba) (w 0xbf428880350062 0x1194260803d0f0e 0x5616f8000801f 0x423284c10d41))))) (q (q (q (q (w 0x5c0cb8790802f 0x41da82fd0a22 0xde162814e802f 0x4348865507b5) (w 0x13e53383ee8083 0x9ea028c77701d5 0x13042c7803d02b2 0xe7423282fd0362)) (q (w 0x1414000405582ca 0x1063d8804080af 0x7c202cc6390002 0x25c422a405b82ca) (w 0xfc0a78193024e 0x5941ce84350936 0x168423284c10012 0x5c31a803f873e))) (q (q (w 0x1a600383df0002 0x9ea00cc01902a1 0x1b2c1ce806d8362 0x403480350cb2) (w 0x31c002891880eb 0xf7c23e861502ca 0x431f86350fbe 0x417e80b10b1e)) (q (w 0x160348075000e 0xd432c89c30011 0x400383df002e 0x266c0044017800a) (w 0x4003806987be 0x1600b80050c6a 0xae422c81990031 0x3ac00a88fd0776)))) (q (q (q (w 0x1ac03380ab007a 0x12fc26085a100ba 0x1284232839f076a 0x14200bc4150002) (w 0x5600b83cb002a 0x1400a80550001 0x3943214015800e 0x2244322831b124a)) (q (w 0x1c9200bc0850422 0x185401f81950042 0x1c000863507be 0x660028251002a) (w 0x126c011819302e1 0x13043998009073a 0x190400c864308ca 0x141ef8001002e))) (q (q (w 0x5400386470c6a 0x18d40344005882a 0x400a8005000e 0x186a00ac059000b) (w 0x18e41ed804b0132 0x5e00086910caa 0x1d4c18e847f06bd 0x249416082210542)) (q (w 0x5c346882d06fa 0x96413a86910c72 0x5444880eb0942 0x1054002805f000e) (w 0x68a00bc0050452 0xa8c049840907ea 0x59444087910e3e 0x119439984a10f82)))))) (q (q (q (q (q (w 0x6621b82fd0b1e 0x1a4432a83df0d1e 0x1a5c02f889101d6 0x5400080170272) (w 0x211a002c005000e 0x14142d9830500ba 0x163c04940078536 0x1b4400ac2fd073a)) (q (w 0xec04a8178802f 0xf441e9871e807f 0x268427683ec8097 0x10e424e812d143e) (w 0x1b8415a80fb018e 0x594049862f0bda 0x1194260847d073a 0x417e858f0096))) (q (q (w 0x1601f800480a3 0x15604c81df054d 0x52c0e481270071 0x21a4313403982ca) (w 0x266425087c10c42 0x6cc2f940598122 0xe4000405f8f22 0x16002809b000a)) (q (w 0x6ac1ce80d71001 0x401cc04507be 0x534093816c80cf 0x11042fd40698982) (w 0x21cc15e8253064a 0x119428380eb003a 0x13200ec39f114e 0xac46e404d8406)))) (q (q (q (w 0x59403081ab0eca 0x130439984a10a7e 0x18617e858f08ca 0x1405580890385) (w 0x140c78001006a 0x6cc34440358e9e 0x15c0d540758c02 0x15e00289b90002)) (q (w 0x2042c39d0001 0x18e202dc07500b6 0x21402d85f50366 0x1d6023846480b7) (w 0x40d9804d0c19 0x13645387ed0976 0x85202dc03f00b5 0x109431c408b8366))) (q (q (w 0x6cc04240958bea 0xe0d780028143 0x5f2051c0050629 0x1e434740a7813e) (w 0x16c05184c48153 0x1ee02d807b000a 0x28e00283c502d5 0x2055c1cb00b5)) (q (w 0x1a3a00ec09f003a 0x5cc00e86070fd2 0x17402d80010156 0x7413f89128157) (w 0x15a42a080eb0536 0x76000816500d2 0x74303884b0d1d 0x3ac000815702e6))))) (q (q (q (q (w 0x2ac04f88b70042 0x11bc179401d80b6 0x180434482bd00ca 0x27c051801d0d92) (w 0x16c03d80eb0002 0x7bc20785f080d3 0x5a409988cb01ce 0x2ae1e280bd078a)) (q (w 0x1584399804d0f21 0x403c88c508ca 0x23c045404d8536 0x402686070d1e) (w 0x1e427b8930809b 0x2d401083ab0536 0x40b2804d00ba 0xaf406e404d80b6))) (q (q (w 0x164026405d8d92 0x1a4055805d009b 0x16c002807b01d6 0x18a02cc4a50002) (w 0x20f43e080b90056 0x289c4c784ef1036 0x244428885170a32 0x1c32015c29b0f22)) (q (w 0x20b44a0405d813e 0x181a015c29b0056 0xac48f4063884a 0x59439a805d00c6) (w 0x1402c800100b6 0x20f445286968057 0x9bc12d85630366 0x17614d8165064a)))) (q (q (q (w 0xa6c02e85f70379 0x5437d405d82ca 0x5a031c1650cbe 0x594031805d0cb2) (w 0xf7c00e804c802f 0x16423e805b002e 0x5e01580eb0002 0x196436480250da1)) (q (w 0x1439a80170d96 0x5e02c800100b6 0x5c00ec7f30109 0x23c0d980d4802f) (w 0x197c37a86070d1e 0x5a015c0050002 0x14053404d8946 0x11202ec05b00b3))) (q (q (w 0x5c0028001003e 0x182022c05d009a 0x402280170182 0x5e200bc04d00b6) (w 0x5e00b805b0136 0x5c13a818f0039 0x12c03b4045800a 0x13617e84650b1e)) (q (w 0x181402dc44b0fc5 0x1fac30386090bee 0xcec10c833f0002 0xc6c1588021000a) (w 0x16c347405d9122 0x17432a86910d1a 0xcfc13a818f0002 0x84002833b0432))))))) (q (q (q (q (q (q (w 0x16e448831b0562 0x222c32282eb05e5 0x59402d85f50c72 0xcec44882190636) (w 0x9d40c78001067e 0x15fa02dc005002e 0x17dc00a405d878a 0x26d40b280630372)) (q (w 0x51a030c0eb07be 0x1a600080050366 0x18403483850c0d 0x4002805d01d6) (w 0x220446c874480c3 0xddc420810a80ef 0x5ac1dd814111f2 0x15411a80770546))) (q (q (w 0x10dc29a861b0bb6 0x1a3c34b81650372 0x63c03086910bf6 0x1402e847d04ea) (w 0x16c16380950002 0x1400b8275031e 0x10dc00440558002 0x403485f70c1e)) (q (w 0x156251805480c3 0x10e4018802d0805 0xed44168221063a 0x17dc30289250012) (w 0x403486070c12 0x1a342ce868e80d3 0x26e400f80690bf6 0x15416380eb07be)))) (q (q (q (w 0x5c13a818f00b6 0xb40284055800a 0x2541da86e500c2 0x11942608787007a) (w 0x16c07582c700aa 0x5c13a818f0002 0x1fa028c3df000a 0x16e00b8055800a)) (q (w 0x182034c0050689 0x186002800100ea 0x1a3c1ff83d50195 0x4e438f80d90b4e) (w 0xbf4221858f096e 0x17ec34a8697086e 0x25403086550d22 0xf1c03480eb058e))) (q (q (w 0x9d40c7800100b6 0x14423e8005002e 0x109403a860c80b7 0xf5a030c0050002) (w 0x1304018802d01da 0x1a5423283b50886 0x18432a86910bf6 0x89a030c00102ca)) (q (w 0x6c41eb4077840e 0x20c1c04079941e 0xf403c85fb0272 0x163c26080310096) (w 0x11941ce804d119a 0x9d40c7806105fa 0x40b28005002e 0x9d40c78001012a))))) (q (q (q (q (w 0x16c0288005002e 0x12243454045808a 0x168c0b980e908a2 0xf1400081650fd2) (w 0xfb2028c065000a 0x249421c81b1096e 0x181c3028009073a 0x17402886090bee)) (q (w 0x1407583df0002 0x560b2801480a3 0x14405085f70c1e 0x994251847d07be) (w 0x63c02287350002 0x74002801704ea 0x1400b8275031e 0x2e4005802280a3))) (q (q (w 0x130402f804b007a 0x1194288855f0b1e 0x63c39a841505fa 0x144000800504ea) (w 0x128c00b804500aa 0x16602c804480ab 0x2c0b280110b15 0x17c04880b90176)) (q (w 0x14440028275031e 0x11402c82fd0abe 0x2e0288001002e 0xe041ff83d902b9) (w 0x4e438f84b70056 0x1a5c22184371102 0x2c2fd86950d1a 0x16f4260804b007a)))) (q (q (q (w 0x63c17e84650b1e 0x14000847d04ea 0x15400b805100b2 0x5c13a818f003a) (w 0x11c367400b800a 0x400284650a0a 0x1403a80008023 0x76002811a802f)) (q (w 0xae2bc872900a5 0x8a022c0970015 0x42023c7d70a22 0x104008c0eb00d6) (w 0x10605180450002 0x26941e1840103fd 0x192c31f802b0cb6 0x18d432386390c8a))) (q (q (w 0x11407580a30082 0x41aa8415000a 0x644002807f094a 0x44054402b800a) (w 0x12f407880468023 0x191c31c864b05fa 0xf140e640418c6a 0xf40564045800a)) (q (w 0x1f5c190831d0096 0x2940d8858f0e92 0x5941ce82fd097a 0x26e4000804780d6) (w 0x1402280ab01d6 0x3ec276812c80a3 0x1f5c150802d07da 0x24940b2839d07b6)))))) (q (q (q (q (q (w 0x1a4434684bd105a 0x105400080510caa 0x11407589b907be 0x1b41ed4051800a) (w 0x1a3c37a865f028e 0x26e402280eb00a2 0x11601580050002 0x213c028c18101b1)) (q (w 0x12c01e8023032e 0x14442c787d70362 0xbf425e839d097e 0x8e00084150942) (w 0xdf4213808902f9 0xd1c011868f0d1a 0x114002802b0016 0x11401580108047))) (q (q (w 0x14437640118046 0x12fc0d887010cc6 0x1ac2508147002e 0x23ca028c001000a) (w 0xc401682470576 0xa8c150804d063a 0x1a344168165124a 0x14432a86910d1e)) (q (w 0x8c075801104ea 0x4022802b082a 0x105400080450082 0x8e03580568023) (w 0x1400081430071 0x11600880668083 0x1141d180470dfd 0x26e402080eb0002)))) (q (q (q (w 0x1a32022c011000a 0x104022868f00e6 0x5a020c02b0022 0x19a437f86f300ee) (w 0x41d180010e2a 0x11402880ea808b 0xa84494836e808b 0x20b4197832b073a)) (q (w 0x1a3c346869b124a 0x402286550d22 0x400880410162 0x200a008c02b082a) (w 0x140c3800b00de 0x4600884a50057 0x4e401180418946 0x1400e80eb00ba))) (q (q (w 0xd04130401d8022 0x58c3ae40238016 0x18b4078801b0772 0x1ac06280c90fbe) (w 0x4e4000800b0102 0x7401180eb00fe 0x6e0208011000a 0xfdc1dc81b51431)) (q (w 0x762ea802702c6 0x1400582d70679 0x8e008800b0682 0x1ac06280c90039) (w 0x2c000802301d6 0x1400d801f0082 0x6e00881390022 0x3c406a84a311ed))))) (q (q (q (q (w 0x191c31c89b90c96 0x14000801b0c6a 0xc3b240118022 0x14000801102ca) (w 0x1407b83f88007 0xa4c00040118132 0x1404e82d30c42 0x11c310401b8016)) (q (w 0x6c075806b0a0a 0x287c004401b8002 0x400d80098cbe 0x148c06c401b87be) (w 0x1e84025803d0412 0x2342c787d70062 0xc8418e81b10026 0x13d417e84bd076a))) (q (q (w 0x142828873028e 0x404c83df06aa 0xf7c23e800100c6 0x3ac0028099055e) (w 0x18b2008c01b0022 0x1a4075806b002e 0x161a009c011078e 0x8d401780431386)) (q (w 0x22d40fe846906ee 0x170c30183f90aae 0x4005834705a6 0x6e00283c704be) (w 0x198c37c80190e21 0x6c07580170e02 0x40098099055e 0x460018011000a)))) (q (q (q (w 0x1a5c32a847d0029 0x561ef80010027 0xa8c38f807d0215 0x10dc17e85750b1e) (w 0x1a4432a847d02ca 0x400186970d1e 0x4400a80050d2a 0x196404940118006)) (q (w 0xe74003858f0da2 0x2c04e816505fa 0x1e00083df08fa 0xab4377824511f1) (w 0x14dc23c81810782 0xf425b80d90ade 0x1f5c25f802d0096 0x16142af858f0fda))) (q (q (w 0x128428283b50362 0x121417e839f097a 0x1c075806b028e 0xc00083df000a) (w 0x4400180010012 0x34000400787be 0x1e001800708fa 0xf7c00080030025)) (q (w 0xffc17e810a8013 0x5941be84370232 0x1a34348847d000a 0x2434b86950002) (w 0xc00880070d1e 0x191c31a8024800f 0x191431c80050002 0x1e00180070c9a)))))))) (q (q (q (q (w 0x1400082870071 0x141402381aa8013 0x400480eb00d6 0x3a004c001074a) (w 0x45c37980310066 0x12c28883a307b6 0x1f5c01e82fd0b1e 0x1c0048001097a)) (q (w 0x1fec07e89a08013 0x1c34780050226 0xb5c47e400d8012 0x3e005800500e2) (w 0xc40168795010d 0xe7c1ed87ed0042 0xa8400780eb0ff6 0x33c148883f0546))) (q (q (w 0x1a3c34d800d0d1a 0x1c00486550d22 0x12b400b40098002 0xf6c08b8715005a) (w 0x1444025803d0746 0x12f43eb82fd0b1e 0x2600380090002 0x1a440d683090bb5)) (q (w 0x2c00080090caa 0x2447b80848013 0x2601a8007800e 0x360028049031d) (w 0x157c006804f0c81 0x140c7827505fa 0x1914015864d0ca2 0xe00180070012)))) (q (q (w 0x9c0b180370dc9 0x12fc25e87d70baa 0x31406480010942 0xa0a002c0030016) (w 0x1432a8691035a 0xa400180010016 0x601f80030016 0x400580b70075)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h80 h95 h96 h123 h125 h126 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564117 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1752,(R u56 Z2654 56),Z3928⟩,⟨Z565,(R Z1984 u55 55),(R (R Z3092 u59 59) u64 64),Z4031⟩,⟨Z952,Z2181,Z3572,Z4141⟩,⟨(R u73 Z1271 73),(R u62 Z2337 62),Z3800,(R u73 Z1271 73)⟩⟩,⟨⟨Z300,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),(R Z3949 u14 14)⟩,⟨(R u73 Z663 73),(R u56 Z2025 56),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4054 u29 29)⟩,⟨(R u82 Z1009 82),Z2228,Z3633,(R u82 Z1009 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 Z2399 63),Z3837,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1868,(R u56 Z2875 56),Z3970⟩,⟨(R u80 Z812 80),Z2076,Z3339,Z4097⟩,⟨(R u82 Z1121 82),Z2256,Z3688,(R u82 Z1121 82)⟩,⟨Z1414,Z2512,Z3875,Z1414⟩⟩,⟨⟨Z518,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z4002⟩,⟨(R u82 Z910 82),(R u34 Z2128 34),Z3496,Z4119⟩,⟨(R u56 Z1189 56),(R Z2299 u61 61),Z3760,(R u56 Z1189 56)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2597,Z3907,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1769,(R u56 Z2665 56),Z3932⟩,⟨Z618,(R Z2006 u111 111),(R u128 Z3108 128),Z4038⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2195 u59 59),Z3579,Z4147⟩,⟨(R u73 Z1280 73),Z2357,Z3806,(R u73 Z1280 73)⟩⟩,⟨⟨Z309,(R u98 Z1827 98),Z2745,(R Z3953 u14 14)⟩,⟨(R (R Z747 u16 16) u31 31),Z2039,Z3318,(R Z4058 u29 29)⟩,⟨Z1039,Z2233,Z3641,Z1039⟩,⟨(R (R Z1390 u95 95) u123 123),Z2446,Z3854,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u16 16),Z1877,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3974⟩,⟨(R u80 Z821 80),Z2093,Z3437,Z4105⟩,⟨Z1141,Z2261,Z3706,Z1141⟩,⟨Z1429,(R (R Z2538 u81 81) u97 97),Z3882,Z1429⟩⟩,⟨⟨Z530,(R u98 Z1937 98),Z2965,Z4013⟩,⟨Z917,(R u98 Z2148 98),Z3517,Z4125⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2311,Z3764,(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3911,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1789,(R Z2696 u120 120),Z3937⟩,⟨Z647,Z2011,(R u128 Z3114 128),Z4042⟩,⟨(R u18 Z981 18),(R (R Z2217 u111 111) u123 123),Z3614,Z4153⟩,⟨Z1341,Z2370,Z3827,Z1341⟩⟩,⟨⟨Z317,(R u98 Z1837 98),(R (R Z2750 u119 119) u125 125),(R Z3958 u14 14)⟩,⟨(R u80 Z752 80),Z2046,Z3324,(R Z4063 u29 29)⟩,⟨Z1053,Z2241,Z3651,Z1053⟩,⟨(R u32 Z1399 32),(R (R Z2460 u16 16) u64 64),Z3861,(R u32 Z1399 32)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1892,Z2932,Z3979⟩,⟨(R u18 (R u1 Z833 1) 18),(R u73 Z2100 73),Z3463,Z4109⟩,⟨(R (R Z1155 u31 31) u55 55),Z2274,Z3721,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1490,(R u34 (R u18 Z2557 18) 34),Z3886,Z1490⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z1948 98),(R Z2989 u26 26),Z4022⟩,⟨Z935,(R u98 Z2160 98),Z3538,Z4130⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2325 u111 111) u125 125),Z3784,(R (R Z1234 u96 96) u120 120)⟩,⟨(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3916,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1799,Z2710,(R Z3943 u14 14)⟩,⟨Z654,(R u56 Z2017 56),(R u62 Z3194 62),Z4047⟩,⟨(R u82 Z997 82),(R (R Z2222 u111 111) u123 123),Z3618,Z4160⟩,⟨Z1355,(R u63 Z2392 63),Z3831,Z1355⟩⟩,⟨⟨Z334,Z1855,(R u62 (R u56 Z2767 56) 62),Z3964⟩,⟨(R u80 Z805 80),Z2064,Z3331,Z4085⟩,⟨(R (R Z1074 u69 69) u81 81),Z2252,Z3680,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1404,(R u128 (R u80 Z2481 80) 128),Z3866,Z1404⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1905,(R (R Z2938 u59 59) u61 61),Z3993⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R u73 Z2109 73),Z3488,Z4115⟩,⟨(R (R Z1180 u95 95) u119 119),Z2283,Z3735,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3900,(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z550 73),Z1971,(R Z3016 u126 126),Z4026⟩,⟨Z940,Z2172,Z3543,Z4135⟩,⟨Z1262,Z2330,Z3791,Z1262⟩,⟨(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3922,(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1763,Z2655,Z3929⟩,⟨Z575,Z1985,(R (R Z3093 u59 59) u64 64),Z4032⟩,⟨Z961,Z2183,Z3574,Z4142⟩,⟨(R u73 Z1273 73),(R u62 Z2341 62),Z3801,(R u73 Z1273 73)⟩⟩,⟨⟨Z302,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),(R Z3950 u14 14)⟩,⟨(R Z722 u94 94),(R u56 Z2028 56),(R u128 (R u127 Z3296 127) 128),(R Z4055 u29 29)⟩,⟨(R u82 Z1011 82),Z2229,Z3635,(R u82 Z1011 82)⟩,⟨Z1375,(R u63 Z2401 63),Z3847,Z1375⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1872,(R u56 Z2878 56),Z3971⟩,⟨(R u80 Z814 80),(R Z2086 u9 9),Z3341,Z4099⟩,⟨Z1129,Z2257,Z3691,Z1129⟩,⟨(R Z1418 u26 26),Z2513,Z3876,(R Z1418 u26 26)⟩⟩,⟨⟨Z519,(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125),Z4005⟩,⟨(R u82 Z912 82),(R u34 Z2131 34),Z3498,Z4121⟩,⟨(R u32 Z1190 32),(R Z2300 u61 61),Z3761,(R u32 Z1190 32)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2598,Z3908,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1777,Z2671,Z3933⟩,⟨Z633,(R (R Z2008 u111 111) u119 119),(R u128 Z3109 128),Z4039⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2196 u59 59),Z3582,Z4148⟩,⟨(R u82 Z1316 82),Z2359,Z3809,(R u82 Z1316 82)⟩⟩,⟨⟨Z310,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),(R Z3954 u14 14)⟩,⟨(R (R Z748 u16 16) u31 31),Z2041,Z3319,(R Z4059 u29 29)⟩,⟨(R (R Z1044 u22 22) u29 29),Z2235,Z3642,(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2456 u64 64),Z3858,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u80 Z399 80),Z1880,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3975⟩,⟨(R (R u80 Z826 80) u96 96),(R u73 Z2094 73),Z3445,Z4106⟩,⟨(R (R Z1151 u31 31) u55 55),Z2266,Z3716,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1430,(R (R Z2539 u81 81) u97 97),Z3883,Z1430⟩⟩,⟨⟨Z531,(R u98 Z1938 98),(R u62 Z2966 62),Z4017⟩,⟨Z922,(R u98 Z2151 98),Z3524,Z4126⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2320,Z3765,(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3912,(R u34 Z1720 34)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1794 u67 67) u97 97),(R Z2699 u120 120),Z3938⟩,⟨Z648,Z2013,(R u128 Z3115 128),Z4043⟩,⟨(R u18 Z982 18),(R (R Z2219 u111 111) u123 123),Z3615,Z4155⟩,⟨Z1343,(R u63 Z2385 63),Z3828,Z1343⟩⟩,⟨⟨Z318,(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),(R Z3959 u14 14)⟩,⟨(R u80 Z755 80),Z2052,Z3325,Z4079⟩,⟨Z1058,Z2242,Z3661,Z1058⟩,⟨(R u32 Z1400 32),(R u128 Z2473 128),Z3862,(R u32 Z1400 32)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1900 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z3464,Z4111⟩,⟨Z1167,Z2275,Z3722,Z1167⟩,⟨(R (R Z1494 u94 94) u95 95),(R u34 (R u18 Z2560 18) 34),Z3895,(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨Z544,(R u98 Z1950 98),Z2994,Z4023⟩,⟨Z936,(R u98 Z2163 98),Z3539,Z4131⟩,⟨Z1235,(R (R Z2326 u111 111) u125 125),Z3786,Z1235⟩,⟨(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),(R Z3918 u14 14),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u34 Z1800 34),Z2719,(R Z3944 u14 14)⟩,⟨(R u73 Z656 73),(R u56 Z2019 56),(R u62 (R u30 Z3195 30) 62),Z4048⟩,⟨(R u82 Z998 82),Z2223,Z3619,Z4165⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z2394 63),Z3832,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z335,Z1860,Z2789,(R Z3965 u29 29)⟩,⟨(R u80 Z807 80),Z2065,Z3333,Z4088⟩,⟨(R u82 Z1103 82),Z2253,Z3682,(R u82 Z1103 82)⟩,⟨(R u32 Z1411 32),Z2488,Z3868,(R u32 Z1411 32)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u34 Z1906 34),Z2946,Z3995⟩,⟨(R u82 Z906 82),Z2117,Z3489,Z4116⟩,⟨(R (R Z1181 u95 95) u119 119),Z2285,Z3739,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u98 (R u82 Z2586 82) 98),Z3901,(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u73 Z551 73),(R Z1979 u55 55),(R Z3017 u126 126),Z4027⟩,⟨Z941,Z2175,Z3553,Z4136⟩,⟨(R u73 Z1264 73),Z2331,Z3792,(R u73 Z1264 73)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3923,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1765,Z2656,Z3930⟩,⟨Z585,Z1997,(R (R Z3094 u59 59) u64 64),(R Z4034 u29 29)⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2191 u59 59),Z3575,Z4143⟩,⟨Z1274,(R u62 Z2343 62),Z3803,Z1274⟩⟩,⟨⟨Z305,(R u34 Z1813 34),Z2732,(R Z3951 u14 14)⟩,⟨Z724,(R u56 Z2031 56),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),(R Z4056 u29 29)⟩,⟨Z1021,Z2230,Z3637,Z1021⟩,⟨(R Z1388 u95 95),(R u63 Z2402 63),Z3848,(R Z1388 u95 95)⟩⟩,⟨⟨Z353,Z1874,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3972⟩,⟨(R u80 Z816 80),(R Z2089 u9 9),Z3385,Z4103⟩,⟨Z1130,Z2258,Z3697,Z1130⟩,⟨Z1423,Z2525,Z3880,Z1423⟩⟩,⟨⟨Z522,(R u98 Z1932 98),(R Z2962 u123 123),Z4007⟩,⟨(R u82 Z914 82),(R u34 Z2134 34),Z3505,Z4122⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2302 u61 61),Z3762,(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2604,Z3909,(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1778,Z2681,Z3934⟩,⟨(R (R (R Z643 u9 9) u14 14) u29 29),(R (R Z2009 u111 111) u119 119),(R u128 Z3110 128),Z4040⟩,⟨Z970,Z2198,Z3587,Z4149⟩,⟨(R u82 Z1323 82),Z2362,Z3823,(R u82 Z1323 82)⟩⟩,⟨⟨Z314,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),(R Z3955 u14 14)⟩,⟨(R (R Z749 u16 16) u31 31),Z2042,Z3321,(R Z4060 u29 29)⟩,⟨(R (R Z1048 u22 22) u29 29),Z2236,Z3644,(R (R Z1048 u22 22) u29 29)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2458 u16 16) u64 64),Z3859,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1881,Z2912,Z3976⟩,⟨(R (R u80 Z827 80) u96 96),Z2096,Z3449,Z4107⟩,⟨(R (R Z1153 u31 31) u55 55),Z2268,Z3718,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1436,Z2541,Z3884,Z1436⟩⟩,⟨⟨(R u73 Z539 73),(R u98 Z1942 98),(R u62 Z2971 62),(R Z4018 u29 29)⟩,⟨Z924,(R u98 Z2154 98),Z3525,Z4127⟩,⟨Z1211,(R (R Z2323 u111 111) u125 125),Z3773,Z1211⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3913,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1795 u67 67) u97 97),Z2700,(R Z3940 u14 14)⟩,⟨(R u73 Z650 73),(R u56 Z2014 56),(R u128 Z3116 128),Z4044⟩,⟨(R u18 Z983 18),(R Z2220 u123 123),Z3616,Z4156⟩,⟨Z1344,(R u63 Z2388 63),Z3829,Z1344⟩⟩,⟨⟨Z320,Z1852,Z2753,Z3961⟩,⟨(R (R Z776 u95 95) u111 111),Z2055,Z3327,Z4081⟩,⟨Z1064,Z2247,Z3665,Z1064⟩,⟨(R u32 Z1401 32),(R u128 (R u80 Z2477 80) 128),Z3863,(R u32 Z1401 32)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1901 u69 69) u97 97),(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),(R u73 Z2103 73),Z3465,Z4112⟩,⟨(R (R Z1177 u95 95) u119 119),Z2276,Z3726,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),(R Z3896 u14 14),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z545,Z1958,Z2995,Z4024⟩,⟨Z937,Z2170,Z3540,Z4133⟩,⟨(R (R (R Z1256 u9 9) u26 26) u29 29),(R (R Z2328 u111 111) u125 125),Z3787,(R (R (R Z1256 u9 9) u26 26) u29 29)⟩,⟨(R u98 Z1739 98),(R Z2644 u123 123),Z3919,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),(R (R Z3945 u14 14) u29 29)⟩,⟨(R u73 Z657 73),Z2020,(R u62 (R u30 Z3197 30) 62),(R Z4051 u29 29)⟩,⟨(R u82 Z1000 82),Z2224,Z3620,(R u82 Z1000 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 Z2396 63),Z3833,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z336,Z1866,(R (R Z2805 u120 120) u126 126),Z3967⟩,⟨(R u80 Z808 80),Z2067,Z3335,Z4091⟩,⟨(R u82 Z1109 82),Z2254,Z3684,(R u82 Z1109 82)⟩,⟨(R u32 Z1412 32),Z2499,Z3873,(R u32 Z1412 32)⟩⟩,⟨⟨Z512,(R u34 Z1910 34),Z2948,Z3997⟩,⟨(R u82 Z907 82),(R u34 Z2119 34),Z3493,Z4117⟩,⟨Z1182,Z2287,Z3756,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z3902 u29 29),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z554 73),(R Z1982 u55 55),Z3071,Z4028⟩,⟨Z948,Z2177,Z3559,Z4138⟩,⟨(R u73 Z1267 73),(R u62 Z2332 62),Z3794,(R u73 Z1267 73)⟩,⟨Z1746,(R u56 Z2652 56),(R Z3924 u29 29),Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1768,(R u56 Z2664 56),Z3931⟩,⟨(R Z590 u16 16),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4036⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2193 u59 59),Z3577,Z4144⟩,⟨(R u73 Z1277 73),Z2356,Z3805,(R u73 Z1277 73)⟩⟩,⟨⟨Z308,(R u98 Z1826 98),Z2736,(R Z3952 u14 14)⟩,⟨Z735,Z2033,Z3317,(R Z4057 u29 29)⟩,⟨Z1023,Z2231,Z3639,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),Z2435,Z3849,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z363,Z1875,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3973⟩,⟨(R u80 Z818 80),Z2091,Z3399,Z4104⟩,⟨Z1135,Z2259,Z3703,Z1135⟩,⟨Z1424,(R (R Z2537 u81 81) u97 97),Z3881,Z1424⟩⟩,⟨⟨Z529,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z2145 98),Z3506,Z4124⟩,⟨(R u56 Z1192 56),Z2307,Z3763,(R u56 Z1192 56)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3910,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1780,Z2682,Z3935⟩,⟨(R u73 Z645 73),(R (R Z2010 u111 111) u119 119),Z3112,Z4041⟩,⟨(R u18 Z972 18),Z2205,Z3613,Z4150⟩,⟨(R u82 Z1329 82),Z2364,Z3826,(R u82 Z1329 82)⟩⟩,⟨⟨Z315,(R u98 Z1836 98),(R Z2749 u119 119),(R Z3956 u14 14)⟩,⟨(R u80 Z751 80),Z2044,Z3323,(R Z4062 u29 29)⟩,⟨Z1051,Z2240,Z3649,Z1051⟩,⟨Z1394,(R (R Z2459 u16 16) u64 64),Z3860,Z1394⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1886,Z2922,Z3978⟩,⟨(R (R u80 Z829 80) u96 96),(R u73 Z2097 73),Z3460,Z4108⟩,⟨(R (R Z1154 u31 31) u55 55),Z2272,Z3719,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1440,(R u34 (R u18 Z2551 18) 34),Z3885,Z1440⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1943 98),(R u62 Z2977 62),Z4020⟩,⟨Z926,(R u98 Z2157 98),Z3536,Z4128⟩,⟨Z1214,(R Z2324 u111 111),Z3774,Z1214⟩,⟨(R u98 Z1735 98),Z2636,Z3915,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1796 u67 67) u97 97),Z2706,(R Z3941 u14 14)⟩,⟨(R u73 Z651 73),Z2016,(R Z3121 u123 123),Z4045⟩,⟨(R u18 Z985 18),(R (R Z2221 u111 111) u123 123),Z3617,Z4159⟩,⟨Z1349,(R u63 Z2390 63),Z3830,Z1349⟩⟩,⟨⟨Z323,Z1854,(R u62 (R u56 Z2755 56) 62),Z3963⟩,⟨(R u80 Z804 80),(R Z2063 u120 120),Z3328,Z4083⟩,⟨(R (R Z1070 u69 69) u81 81),Z2250,Z3670,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1403,(R u128 (R u80 Z2480 80) 128),Z3864,Z1403⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1903 u69 69) u97 97),(R (R Z2935 u59 59) u61 61),(R Z3985 u29 29)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u73 Z2106 73),Z3467,Z4114⟩,⟨(R (R Z1179 u95 95) u119 119),Z2278,Z3733,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3897,(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩,⟨⟨Z548,Z1962,Z3001,Z4025⟩,⟨Z938,Z2171,Z3542,Z4134⟩,⟨(R (R (R Z1260 u9 9) u26 26) u29 29),Z2329,Z3789,(R (R (R Z1260 u9 9) u26 26) u29 29)⟩,⟨(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3920,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),(R Z3947 u14 14)⟩,⟨Z660,(R u56 Z2021 56),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4053 u29 29)⟩,⟨(R u82 Z1007 82),Z2226,Z3632,(R u82 Z1007 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z2398 63),Z3835,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z346,Z1867,(R u56 Z2871 56),Z3969⟩,⟨(R u80 Z810 80),Z2070,Z3337,Z4093⟩,⟨(R u82 Z1115 82),Z2255,Z3686,(R u82 Z1115 82)⟩,⟨(R u32 Z1413 32),Z2511,Z3874,(R u32 Z1413 32)⟩⟩,⟨⟨Z517,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z3999⟩,⟨(R u82 Z909 82),(R u34 Z2122 34),Z3495,Z4118⟩,⟨(R u32 Z1187 32),(R Z2297 u61 61),Z3758,(R u32 Z1187 32)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z2594,Z3906,(R u32 (R u30 Z1617 30) 32)⟩⟩,⟨⟨Z557,(R Z1983 u55 55),Z3091,Z4029⟩,⟨Z950,Z2179,Z3560,Z4139⟩,⟨Z1268,(R u62 Z2335 62),Z3799,Z1268⟩,⟨Z1751,(R u56 Z2653 56),Z3926,Z1751⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
