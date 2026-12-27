import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2106565 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 6241853525) (lf 3440975) (lf 141841429446674)) (node (lf 106113677893785) (lf 53332555800657) (lf 85772107743256) (lf 106113677893785)) (node (lf 133053122240658) (lf 16175194287) (lf 131953878499386) (lf 133053122240658)) (node (lf 680003) (lf 14020088509751603462204) (lf 680003) (lf 680003))) (node (node (lf 3422724115) (lf 8191327264458147414166) (lf 3490145) (lf 3422724115)) (node (lf 7046766631) (lf 1612345848116297798) (lf 100066027552796) (lf 7046766631)) (node (lf 35737953558581) (lf 1990771) (lf 16643981379) (lf 35737953558581)) (node (lf 117661167575174) (lf 3350935) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 3691175955) (lf 119311441666201) (lf 3482023) (lf 3691175955)) (node (lf 1450155) (lf 108807751456828358694338600) (lf 16107044899) (lf 1450155)) (node (lf 1531963) (lf 66528306159669) (lf 16643981413) (lf 1531963)) (node (lf 1663115) (lf 3309861) (lf 1663115) (lf 1663115))) (node (node (lf 3959660571) (lf 120960373571738) (lf 3416479) (lf 3959660571)) (node (lf 16174686383) (lf 130857723248810) (lf 105565330604086) (lf 16174686383)) (node (lf 12685107357) (lf 1693419987324829752) (lf 12685107357) (lf 12685107357)) (node (lf 132505178579089) (lf 3408193) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 9799024774) (lf 14564368595) (lf 3277139) (lf 9799024774)) (node (lf 319523) (lf 193520556769360) (lf 102264782405656) (lf 319523)) (node (lf 4094074901) (lf 1974385) (lf 12885450816) (lf 4094074901)) (node (lf 1679561) (lf 139104597410012) (lf 1679561) (lf 1679561))) (node (node (lf 10403111059) (lf 1777753) (lf 3309923) (lf 10403111059)) (node (lf 1400875) (lf 128108608643239) (lf 10469769244) (lf 1400875)) (node (lf 35737953542169) (lf 64329148424243) (lf 126458199326806) (lf 35737953542169)) (node (lf 7047159881) (lf 3547567) (lf 7047159881) (lf 7047159881))) (node (node (lf 118207768879251) (lf 977398781112287384) (lf 3342709) (lf 118207768879251)) (node (lf 1941681) (lf 136905372803273) (lf 12483674170) (lf 1941681)) (node (lf 103916399583387) (lf 139104933028083) (lf 136354877866086) (lf 103916399583387)) (node (lf 6241787981) (lf 3309863) (lf 6241787981) (lf 6241787981))) (node (node (lf 12550643867) (lf 53332555767837) (lf 1425552) (lf 12550643867)) (node (lf 16174817457) (lf 1941613) (lf 12214640694) (lf 16174817457)) (node (lf 16980123837) (lf 136905573990584) (lf 16980123837) (lf 16980123837)) (node (lf 47834460741651) (lf 3522881) (lf 47834460741651) (lf 47834460741651)))) (node (node (node (lf 110511187435657) (lf 16443482325) (lf 3473751) (lf 110511187435657)) (node (lf 1315106070263562274) (lf 16309346531) (lf 10201333784) (lf 1315106070263562274)) (node (lf 1396146674501828630) (lf 1657386792259289136) (lf 133053792796736) (lf 1396146674501828630)) (node (lf 1630279) (lf 1139544861982818492) (lf 1630279) (lf 1630279))) (node (node (lf 117108525703317) (lf 53332287348761) (lf 3457383) (lf 117108525703317)) (node (lf 1433771) (lf 1071984270166999206) (lf 136349911810076) (lf 1433771)) (node (lf 66524816023593) (lf 134706483716275) (lf 138552827412566) (lf 66524816023593)) (node (lf 13490512009) (lf 3326235) (lf 13490512009) (lf 13490512009))) (node (node (lf 118209782145159) (lf 14832787659) (lf 3449251) (lf 118209782145159)) (node (lf 1071953480082866342) (lf 16040960227) (lf 1425504) (lf 1071953480082866342)) (node (lf 102816283967642) (lf 136355885498580) (lf 138554572243056) (lf 102816283967642)) (node (lf 663623) (lf 3359031) (lf 663623) (lf 663623))) (node (node (lf 33537051025429) (lf 16980353237) (lf 1179715) (lf 33537051025429)) (node (lf 63225878470707) (lf 16175177933) (lf 136351656640566) (lf 63225878470707)) (node (lf 175926223011888) (lf 942139) (lf 175926223011888) (lf 175926223011888)) (node (lf 16309199059) (lf 3260741) (lf 16309199059) (lf 16309199059)))) (node (node (node (lf 10537279629) (lf 1540279456911376406) (lf 3375457) (lf 10537279629)) (node (lf 127005875364007) (lf 893029) (lf 136349643374616) (lf 127005875364007)) (node (lf 101167352135830) (lf 8892402629997261095088) (lf 786499) (lf 101167352135830)) (node (lf 127008023060679) (lf 3187075) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 47830433718291) (lf 66526963769369) (lf 3342701) (lf 47830433718291)) (node (lf 102816082649227) (lf 66528037642343) (lf 12482723875) (lf 102816082649227)) (node (lf 136902151184537) (lf 134156727763122) (lf 16643981408) (lf 136902151184537)) (node (lf 15638143177) (lf 3490079) (lf 15638143177) (lf 15638143177))) (node (node (lf 7969714099905612644488) (lf 14161633435) (lf 3219847) (lf 7969714099905612644488)) (node (lf 1450033) (lf 15906463915) (lf 16241770610) (lf 1450033)) (node (lf 68723839311901) (lf 66527500640313) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223433) (lf 3522871) (lf 6510223433) (lf 6510223433))) (node (node (lf 8117414157133615890572) (lf 139103053717661) (lf 16107307120) (lf 8117414157133615890572)) (node (lf 133602945163411) (lf 1941709) (lf 117660227125306) (lf 133602945163411)) (node (lf 106115489988768) (lf 8389566525) (lf 106115489988768) (lf 106115489988768)) (node (lf 1089988771796639890) (lf 3244363) (lf 1089988771796639890) (lf 1089988771796639890))))) (node (node (node (node (lf 1138823) (lf 5973385237) (lf 3457359) (lf 1138823)) (node (lf 106113677893777) (lf 1585320401323098192) (lf 10200834072) (lf 106113677893777)) (node (lf 133053390676114) (lf 1958119) (lf 133053390143546) (lf 133053390676114)) (node (lf 811075) (lf 139104664527069) (lf 811075) (lf 811075))) (node (node (lf 5570224147) (lf 999917878962176150) (lf 3514795) (lf 5570224147)) (node (lf 3825606697) (lf 1612345848116297766) (lf 102265050841116) (lf 3825606697)) (node (lf 35737953558553) (lf 7852679267) (lf 16912449603) (lf 35737953558553)) (node (lf 126457260597382) (lf 3449251) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 5838659603) (lf 136903762043033) (lf 3506545) (lf 5838659603)) (node (lf 1548459) (lf 136905372803303) (lf 16643981347) (lf 1548459)) (node (lf 4094124059) (lf 68727597867093) (lf 16912449637) (lf 4094124059)) (node (lf 1679437) (lf 3326245) (lf 1679437) (lf 1679437))) (node (node (lf 3959644179) (lf 122059885199514) (lf 3383707) (lf 3959644179)) (node (lf 106114751783057) (lf 130857723052202) (lf 12214362166) (lf 106114751783057)) (node (lf 16980091067) (lf 136905641238713) (lf 16980091067) (lf 16980091067)) (node (lf 132505178546321) (lf 3440961) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 11208417415) (lf 16443416787) (lf 3342675) (lf 11208417415)) (node (lf 352291) (lf 1585320401323098192) (lf 105563317338136) (lf 352291)) (node (lf 7852236853) (lf 62129454063665) (lf 117660629778496) (lf 7852236853)) (node (lf 1745097) (lf 139104597409980) (lf 1745097) (lf 1745097))) (node (node (lf 12013723795) (lf 53332287348821) (lf 3342691) (lf 12013723795)) (node (lf 19998793762) (lf 131407143526567) (lf 10469810204) (lf 19998793762)) (node (lf 66524816023605) (lf 7718199347) (lf 131955757547606) (lf 66524816023605)) (node (lf 14027399367) (lf 3490073) (lf 14027399367) (lf 14027399367))) (node (node (lf 100615582834823) (lf 14967087315) (lf 3252619) (lf 100615582834823)) (node (lf 1941693) (lf 131957033582792) (lf 12886327360) (lf 1941693)) (node (lf 103366643826858) (lf 136905641320661) (lf 138553901154406) (lf 103366643826858)) (node (lf 7315628109) (lf 3326247) (lf 7315628109) (lf 7315628109))) (node (node (lf 12550627475) (lf 68725987057741) (lf 12214992950) (lf 12550627475)) (node (lf 16174686353) (lf 68727060930637) (lf 126456051843126) (lf 16174686353)) (node (lf 139101174472861) (lf 136904768684216) (lf 139101174472861) (lf 139101174472861)) (node (lf 63227757748243) (lf 3547567) (lf 63227757748243) (lf 63227757748243)))) (node (node (node (lf 11476885643) (lf 1761367) (lf 3490135) (lf 11476885643)) (node (lf 1368103) (lf 16242229475) (lf 126454038577176) (lf 1368103)) (node (lf 1396146674501730326) (lf 132506789224625) (lf 136352327729216) (lf 1396146674501730326)) (node (lf 5839069255) (lf 1958111) (lf 5839069255) (lf 5839069255))) (node (node (lf 116558702747794) (lf 66526426882073) (lf 3506535) (lf 116558702747794)) (node (lf 12550758539) (lf 1071984270166769830) (lf 138548935098396) (lf 12550758539)) (node (lf 66524816023577) (lf 134706483585203) (lf 15435874400) (lf 66524816023577)) (node (lf 14564335817) (lf 3391773) (lf 14564335817) (lf 14564335817))) (node (node (lf 963853893275631750) (lf 14967005387) (lf 3506553) (lf 963853893275631750)) (node (lf 130853696299178) (lf 16040960203) (lf 1425509) (lf 130853696299178)) (node (lf 1548349) (lf 138554908754132) (lf 136355683172466) (lf 1548349)) (node (lf 183623811153990) (lf 3424567) (lf 183623811153990) (lf 183623811153990))) (node (node (lf 51131384569883) (lf 16980353229) (lf 14362476630) (lf 51131384569883)) (node (lf 92487031319405306755432466) (lf 1974509) (lf 138550679928886) (lf 92487031319405306755432466)) (node (lf 175926222979120) (lf 207816020082746) (lf 175926222979120) (lf 175926222979120)) (node (lf 16309215443) (lf 3293509) (lf 16309215443) (lf 16309215443)))) (node (node (node (lf 792721505079361672) (lf 1540278906820018198) (lf 3408225) (lf 792721505079361672)) (node (lf 127005338427527) (lf 958565) (lf 138548666662936) (lf 127005338427527)) (node (lf 101167352037526) (lf 1085498367919390896) (lf 15435874371) (lf 101167352037526)) (node (lf 118210990497927) (lf 3227907) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 3691192343) (lf 136903762043093) (lf 3285391) (lf 3691192343)) (node (lf 12550791339) (lf 62129454243913) (lf 12885426211) (lf 12550791339)) (node (lf 105565532897432) (lf 133605831098546) (lf 16912449632) (lf 105565532897432)) (node (lf 1663051) (lf 3522847) (lf 1663051) (lf 1663051))) (node (node (lf 7969822186296669536392) (lf 122060556353738) (lf 3309947) (lf 7969822186296669536392)) (node (lf 62126769446953) (lf 16040878283) (lf 16644423800) (lf 62126769446953)) (node (lf 12953559227) (lf 1693419988130267224) (lf 12953559227) (lf 12953559227)) (node (lf 7584096337) (lf 3359035) (lf 7584096337) (lf 7584096337))) (node (node (lf 221207) (lf 139103053652125) (lf 16241524850) (lf 221207)) (node (lf 133603213598867) (lf 16980517101) (lf 12483035194) (lf 133603213598867)) (node (lf 106115221553312) (lf 8389501021) (lf 106115221553312) (lf 106115221553312)) (node (lf 1744981) (lf 3293515) (lf 1744981) (lf 1744981))))) (node (node (node (node (lf 1204359) (lf 6241820693) (lf 3490127) (lf 1204359)) (node (lf 106113677861009) (lf 193520556802136) (lf 11678187544) (lf 106113677861009)) (node (lf 7852171315) (lf 1958063) (lf 136351925076026) (lf 7852171315)) (node (lf 696397) (lf 139104664395965) (lf 696397) (lf 696397))) (node (node (lf 5570256915) (lf 999917878962077846) (lf 3539297) (lf 5570256915)) (node (lf 3288670217) (lf 1612345848116068390) (lf 10469531676) (lf 3288670217)) (node (lf 66524816023607) (lf 7852679251) (lf 14362083414) (lf 66524816023607)) (node (lf 1646665) (lf 3482023) (lf 1646665) (lf 1646665))) (node (node (lf 5838921751) (lf 136903762026649) (lf 3539313) (lf 5838921751)) (node (lf 1941675) (lf 132506789404873) (lf 16912449571) (lf 1941675)) (node (lf 3959840795) (lf 68727597867061) (lf 131956831289446) (lf 3959840795)) (node (lf 6241755211) (lf 3162407) (lf 6241755211) (lf 6241755211))) (node (node (lf 1270046982634954770) (lf 1810525) (lf 10201727000) (lf 1270046982634954770)) (node (lf 132504104607919) (lf 129757540335786) (lf 117659958689846) (lf 132504104607919)) (node (lf 139100906021021) (lf 136905574121688) (lf 139100906021021) (lf 139100906021021)) (node (lf 114912656949392) (lf 3473729) (lf 114912656949392) (lf 114912656949392)))) (node (node (node (lf 13355901063) (lf 14832836821) (lf 3359063) (lf 13355901063)) (node (lf 417827) (lf 1859683) (lf 10201096216) (lf 417827)) (node (lf 1499191) (lf 1657386792527921232) (lf 12885688384) (lf 1499191)) (node (lf 1745101) (lf 139104597278908) (lf 1745101) (lf 1745101))) (node (node (lf 12013756563) (lf 53332287348809) (lf 3359079) (lf 12013756563)) (node (lf 12550791339) (lf 127008828350631) (lf 131951865233436) (lf 12550791339)) (node (lf 66524279119897) (lf 13651113095330339110962) (lf 133055269191766) (lf 66524279119897)) (node (lf 14564270279) (lf 3522841) (lf 14564270279) (lf 14564270279))) (node (node (lf 118207768879239) (lf 14967087307) (lf 3375481) (lf 118207768879239)) (node (lf 1941645) (lf 136355080093896) (lf 1425475) (lf 1941645)) (node (lf 103366643826842) (lf 139104664576213) (lf 133057014022256) (lf 103366643826842)) (node (lf 14832738507) (lf 3309867) (lf 14832738507) (lf 14832738507))) (node (node (lf 12550627467) (lf 53332555702301) (lf 12483428410) (lf 12550627467)) (node (lf 132504104607889) (lf 1639378441399468108) (lf 131953610063926) (lf 132504104607889)) (node (lf 16980091037) (lf 1024115) (lf 16980091037) (lf 16980091037)) (node (lf 12470512450370236071954) (lf 3178821) (lf 12470512450370236071954) (lf 12470512450370236071954)))) (node (node (node (lf 13624369291) (lf 1540279456911474758) (lf 3539287) (lf 13624369291)) (node (lf 1324087979945549858) (lf 827491) (lf 131951596797976) (lf 1324087979945549858)) (node (lf 1396146124410372118) (lf 1085498367919587536) (lf 138551351017536) (lf 1396146124410372118)) (node (lf 6912811079) (lf 1949918) (lf 6912811079) (lf 6912811079))) (node (node (lf 1237015) (lf 66526963769429) (lf 3309929) (lf 1237015)) (node (lf 1532075) (lf 1071983720075411622) (lf 1425443) (lf 1532075)) (node (lf 106115288719513) (lf 134156727894226) (lf 16107044960) (lf 106115288719513)) (node (lf 15638077641) (lf 3359007) (lf 15638077641) (lf 15638077641))) (node (node (lf 10330573028832560988180) (lf 14967005339) (lf 3539321) (lf 10330573028832560988180)) (node (lf 130853696299174) (lf 15906660555) (lf 15436464230) (lf 130853696299174)) (node (lf 35738222026805) (lf 138555110105300) (lf 138554706460786) (lf 35738222026805)) (node (lf 1712209) (lf 3473719) (lf 1712209) (lf 1712209))) (node (node (lf 10478164998020038606868) (lf 14832738461) (lf 1179744) (lf 10478164998020038606868)) (node (lf 102816619585683) (lf 16980484301) (lf 105565599039546) (lf 102816619585683)) (node (lf 106115490054320) (lf 2072701) (lf 106115490054320) (lf 106115490054320)) (node (lf 14430134419) (lf 3342661) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 1204243) (lf 119311441748167) (lf 3440993) (lf 1204243)) (node (lf 127005875298439) (lf 1892455) (lf 10469269532) (lf 127005875298439)) (node (lf 100617260679318) (lf 1085498367650955440) (lf 16107044931) (lf 100617260679318)) (node (lf 127007083520135) (lf 3293443) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 5838675991) (lf 119311441764505) (lf 3375473) (lf 5838675991)) (node (lf 11745452171) (lf 62129454243881) (lf 14362001443) (lf 11745452171)) (node (lf 136351858475160) (lf 2007157) (lf 15435874405) (lf 136351858475160)) (node (lf 181424519471170) (lf 3178789) (lf 181424519471170) (lf 181424519471170))) (node (node (lf 1269787) (lf 122060556353690) (lf 3375485) (lf 1269787)) (node (lf 12953460911) (lf 15235375275) (lf 16912859260) (lf 12953460911)) (node (lf 106115557187741) (lf 1693419988130267192) (lf 106115557187741) (lf 106115557187741)) (node (lf 62128917192781) (lf 3350935) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 19193348118) (lf 1135028616360984732) (lf 16644178040) (lf 19193348118)) (node (lf 102266796662930) (lf 1974511) (lf 12483076154) (lf 102266796662930)) (node (lf 581699) (lf 8389369917) (lf 581699) (lf 581699)) (node (lf 6241820755) (lf 3342667) (lf 6241820755) (lf 6241820755))))) (node (node (node (node (lf 1204363) (lf 7852433429) (lf 3539279) (lf 1204363)) (node (lf 105563922071696) (lf 193520556802128) (lf 100065759117336) (lf 105563922071696)) (node (lf 7852204085) (lf 16040911023) (lf 138550948364346) (lf 7852204085)) (node (lf 11953940565911115726914) (lf 139104127525053) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12013707411) (lf 999917328870719638) (lf 3162467) (lf 12013707411)) (node (lf 7046832169) (lf 1612345298024710182) (lf 117658213859356) (lf 7046832169)) (node (lf 66524279136281) (lf 7852679219) (lf 14362124374) (lf 66524279136281)) (node (lf 5436416009) (lf 3514795) (lf 5436416009) (lf 5436416009))) (node (node (lf 100615582834835) (lf 136903761928345) (lf 3359091) (lf 100615582834835)) (node (lf 1548465) (lf 136904835915977) (lf 12215238710) (lf 1548465)) (node (lf 11584825526706189451290) (lf 112434676543674628493180980) (lf 133056342933606) (lf 11584825526706189451290)) (node (lf 7315497035) (lf 3211559) (lf 7315497035) (lf 7315497035))) (node (node (lf 10537361547) (lf 68725987057749) (lf 1179683) (lf 10537361547)) (node (lf 132503030849681) (lf 130857051963562) (lf 12214599734) (lf 132503030849681)) (node (lf 12953559197) (lf 136905574121656) (lf 12953559197) (lf 12953559197)) (node (lf 1728595) (lf 3506497) (lf 1728595) (lf 1728595)))) (node (node (node (lf 13356032135) (lf 16443449557) (lf 3424599) (lf 13356032135)) (node (lf 811043) (lf 13060808269526108487714) (lf 117657945423896) (lf 811043)) (node (lf 1396146674501828646) (lf 1657386792527724592) (lf 131954281152576) (lf 1396146674501828646)) (node (lf 14228750536) (lf 139104060407996) (lf 14228750536) (lf 14228750536))) (node (node (lf 14161436819) (lf 66526963769431) (lf 3424615) (lf 14161436819)) (node (lf 11745452171) (lf 1071984270166999238) (lf 133051376877596) (lf 11745452171)) (node (lf 35737953443865) (lf 134706483716307) (lf 136353804124246) (lf 35737953443865)) (node (lf 15638012103) (lf 3244315) (lf 15638012103) (lf 15638012103))) (node (node (lf 118209782145171) (lf 14967087259) (lf 3424633) (lf 118209782145171)) (node (lf 1071953480082866342) (lf 136355549880520) (lf 14362722390) (lf 1071953480082866342)) (node (lf 103366643761306) (lf 139104933028053) (lf 136355548954736) (lf 103366643761306)) (node (lf 14832771277) (lf 3326259) (lf 14832771277) (lf 14832771277))) (node (node (lf 837755303000948874) (lf 68725987057693) (lf 12886081600) (lf 837755303000948874)) (node (lf 1466419) (lf 16980517101) (lf 133053121708086) (lf 1466419)) (node (lf 175926223011896) (lf 1024059) (lf 175926223011896) (lf 175926223011896)) (node (lf 14430150867) (lf 3227973) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 13624500363) (lf 1540279456911474710) (lf 3318163) (lf 13624500363)) (node (lf 100617059360903) (lf 860261) (lf 133051108442136) (lf 100617059360903)) (node (lf 101167352135846) (lf 1085498367919587504) (lf 14362001475) (lf 101167352135846)) (node (lf 6912925767) (lf 3162371) (lf 6912925767) (lf 6912925767))) (node (node (lf 1677910035) (lf 66526963769417) (lf 3244397) (lf 1677910035)) (node (lf 1400971) (lf 1908841) (lf 12214255651) (lf 1400971)) (node (lf 136901614297241) (lf 134156727894194) (lf 16241279072) (lf 136901614297241)) (node (lf 14027399305) (lf 3440927) (lf 14027399305) (lf 14027399305))) (node (node (lf 10330573028832560988168) (lf 14966939803) (lf 3187075) (lf 10330573028832560988168)) (node (lf 130853629149350) (lf 15906660523) (lf 16107552880) (lf 130853629149350)) (node (lf 35738222026781) (lf 2039929) (lf 138555109113976) (lf 35738222026781)) (node (lf 7583965261) (lf 3506487) (lf 7583965261) (lf 7583965261))) (node (node (lf 8117414155484147122316) (lf 16980353181) (lf 15436218470) (lf 8117414155484147122316)) (node (lf 133603213631667) (lf 2072813) (lf 12482797626) (lf 133603213631667)) (node (lf 106115490054304) (lf 8389566557) (lf 106115490054304) (lf 106115490054304)) (node (lf 16309182611) (lf 3162443) (lf 16309182611) (lf 16309182611)))) (node (node (node (lf 1812111379) (lf 999917878962176198) (lf 3473761) (lf 1812111379)) (node (lf 100067236438150) (lf 57731273252903) (lf 11678220316) (lf 100067236438150)) (node (lf 1515577) (lf 1085497268139327664) (lf 16241279043) (lf 1515577)) (node (lf 127008023044231) (lf 3326211) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 47832447000599) (lf 136903762043081) (lf 3457393) (lf 47832447000599)) (node (lf 12550758539) (lf 66528037642281) (lf 15435874339) (lf 12550758539)) (node (lf 136352328261784) (lf 68727597867123) (lf 16241279077) (lf 136352328261784)) (node (lf 1679563) (lf 3195173) (lf 1679563) (lf 1679563))) (node (node (lf 1946378259) (lf 122060556288154) (lf 3391869) (lf 1946378259)) (node (lf 11879702673) (lf 130857723248842) (lf 102266795671606) (lf 11879702673)) (node (lf 139101174472891) (lf 1693419988130136120) (lf 139101174472891) (lf 139101174472891)) (node (lf 62128917192777) (lf 3375425) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 88521223381137) (lf 1827031) (lf 16912613500) (lf 88521223381137)) (node (lf 133053390700723) (lf 16175194343) (lf 126456320278586) (lf 133053390700723)) (node (lf 614467) (lf 68727329366109) (lf 614467) (lf 614467)) (node (lf 7852433491) (lf 3359055) (lf 7852433491) (lf 7852433491))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74a14cc29905d9 0x6cc0c7455983b6 0x1576231842c8ab7 0xf7c1dac4630769) (w 0x14cc15c85388abf 0xfa61d483e88ac3 0x113a2b1c05d0299 0x159e1f1856588a2)) (q (w 0x63a2b4c291055d 0x114420e456b8482 0xa242b7c44f0adb 0xd6a2b9c35f0ae3) (w 0xed420c45758572 0x15e6231844c8aef 0x11322bdc4630831 0xae42ba82a10aba))) (q (q (w 0xf6e23183da8afb 0xf422bfc3a50861 0x118c21e45818af2 0x16162b7835e8b07) (w 0x10da1d4c3a90775 0x61c17683ef0896 0xeee05d80d685db 0x10de02580970235)) (q (w 0x892197c32f05bd 0xd641884587809a 0x106421e81730512 0x3ec004435987be) (w 0x43e092810e81f7 0x158a2c1c5830859 0xbbc18a456382a6 0xb0c04c82b08b13)))) (q (q (q (w 0x108c210458b85fe 0xa1c2c7c3e70b1b 0x100e22084028b23 0xf4a202c4230809) (w 0x15dc14343a38746 0x8f611e856a87a7 0xf422b5c58f02e1 0x159c1af459388c6)) (q (w 0x165e2c983de8b2b 0x103a2ccc3a707ad 0x16761db859b88a2 0x118c206459f8432) (w 0xeda2d1c44d0b43 0x166c20045a58746 0x1394092852e8b4f 0x9cc0c745a98a16))) (q (q (w 0x16b62d084188b57 0xee222fc46108bd 0x49429c43a7874e 0x61a1dcc4e70a1a) (w 0xe841e145af87da 0xd241b443a18122 0x16c614882e08787 0x10642d9c46307fd)) (q (w 0x16de22884008b6b 0x16e604c83070565 0x13722ddc09901ad 0x35a2dec49f02b2) (w 0xb322dfc3930172 0x170618d8317036a 0x170e02380f50231 0x136a1d2c3a5087d))))) (q (q (q (q (w 0xb8a21fc4cf045e 0x111a2e2c0c30196 0x15bc145444788c6 0x171e05680d28517) (w 0xef42e4c457072d 0xd722e5c0910002 0x8e41af45cd856e 0xe641cb80008b9f)) (q (w 0x44c2c08360872f 0x48c09284988733 0x174609284ca8b03 0x49c1af45d3898e) (w 0xa2c09385ce8bab 0xbbc170428b8472 0x175e19e83888b9f 0x176619e81530719))) (q (q (w 0x16aa2edc2ef0711 0x177612d85ab84e2 0x165e0b785970221 0x177e11e80490441) (w 0x178606180c701a5 0x7e22f1c3510711 0xb1418a41f98416 0x179e15b82a08bcb)) (q (w 0x144a1fbc45707ed 0x7cc13145e9824e 0x17b6228842e8bd7 0x17be005800f044d) (w 0xffa2f8c20d031d 0xb3418a45798af2 0x17ce119835e859b 0x98a2fac2cb06c9)))) (q (q (q (w 0x17241f645f78382 0xd522e4c1870002 0x3dc08e45f9870a 0x17f607b81508bf7) (w 0xa122ffc20f0711 0x108c221456b8ad6 0x9cc0df825e8c03 0x161e11e85868c07)) (q (w 0x16c2302c2310509 0x167410b45b18606 0xb5419a460780fa 0x15dc14246098712) (w 0x174132807d0c17 0x7cc13f85eb04b6 0x98c0e6825c8c1b 0x98e01e807c839b))) (q (q (w 0xaca307c0f70675 0xcd2308c1b50356 0x5640b746138522 0x16562ca816e82b3) (w 0xcd415b833d06b5 0x16b41444615855e 0xc7230cc2190c2f 0x5cc1b080d9056e)) (q (w 0x15dc144461b8266 0x1876030807c8aef 0xae411c857106c1 0xf4118859e8ae3) (w 0xbd416f461f84c6 0x180630084208c43 0xaee15d81df0619 0x188e1a582f3059d)))))) (q (q (q (q (q (w 0xe4c312c1c105cd 0x2fc07e46278522 0x1c14886270676 0xa242da81d2800f) (w 0x16662cc84128c53 0x1694088462b8222 0x18b617985f48b4b 0xadc1b3811f0221)) (q (w 0x108c1eb84330542 0x131c317c2190826 0xfc242463181de 0x133c0cb8631048a) (w 0xa3431682290476 0x131c1a583350672 0x15b4142463189aa 0x11410c856d881e))) (q (q (w 0x9940cb843f0c67 0x9fc13084cf09a2 0x131c00384d50c62 0x15de2bb807c8c63) (w 0x18d61a5823b0c59 0x914242803f0c5d 0xce4077862d0452 0x18be26384d50696)) (q (w 0x11431bc59f00f9 0x133c21f805d0c73 0x133c0cb862f09a2 0xb9c14684c704fe) (w 0x13541c986310026 0x184c31a4007800e 0x2fc2fe462f8696 0x18d605b86268c63)))) (q (q (q (w 0x9c431dc36f09b9 0x18fe264863d84c2 0x1212320c0070c62 0x18b412284d10c3e) (w 0x13540cb805d0696 0x28404a46438c6a 0x108c21982a70542 0x102c0f682150826)) (q (w 0xe7c20b83dd0792 0x13340218001073a 0x65c02e8637096a 0xc84268843f099e) (w 0xb9c146810d03f6 0x18d426a83930026 0x9fc26786410c86 0x542003c1c1000e))) (q (q (w 0x18fc07d833b05ae 0x7ee1b784c88143 0xce41a684dd00d6 0x1c00480a1005a) (w 0xcec07d81fa8143 0xb5419a834d09ba 0x187a003c0070142 0x65c268826100ba)) (q (w 0x9141068485099e 0x13541a5862f0c5a 0xa14300830c8143 0x52a1e4c1db03f7) (w 0x183c07b82d70b8a 0xfd61fa81868c5b 0x1e2317c34d0c75 0xc403f85c5019a))))) (q (q (q (q (w 0x93c30f848508d2 0xe4c31e805d00de 0x18b426480050006 0x133c0cb8393098e) (w 0xc602e807c8007 0x98203cc2650509 0x10641db80790062 0x1034207846308a2)) (q (w 0x10fc00180450432 0x9fc26884cf032e 0xe26a80070142 0xcd4307862f0991) (w 0x9bc0ae849e80f3 0x11741af83810ba6 0x54c2068463089a 0x3f4022814f0432))) (q (q (w 0x65c21f8079098e 0x9fc12b84cf09a2 0xd2c1a684db09ba 0xb6419a833b067a) (w 0xba426a800305aa 0xac2001c007000a 0xcd431182af001e 0xe4c00380030522)) (q (w 0x1e2bd83d08007 0x1e619a82d10729 0x76c18685830541 0x108c20940a18572) (w 0xb460d1821e82bb 0xf4621283e902b1 0xf620bdc08502f5 0x3411143d987d6)))) (q (q (q (w 0xf44142400d843e 0x96c108807887a3 0xb4c1ca40798006 0x452001c00300f2) (w 0x34168407987b2 0xb4e0ed828685a3 0xc17cc2f9031d 0xc0f882f88007)) (q (w 0xbe6022807c8007 0x61c213845707d9 0x103615c82a087db 0xe521f7c3ef030d) (w 0x76c141440f8606 0xac400781a088bb 0xb3c157400f855e 0x188e1a483888b07))) (q (q (w 0x68c11380350c19 0x131a316c2d10452 0x183401a803b0bf6 0x18b41b785ef0992) (w 0x90c24282d10452 0x96c2d584dd05a2 0x9fc268818f037e 0x1141e980308487)) (q (w 0x6fc12d826503b6 0x133c26b818f039a 0x183612184d1098e 0x1374316c5ab0c45) (w 0x4dc02581188c5f 0x3dc004861f090a 0xdbc264806d00d6 0x63c0e6805d099e))))))) (q (q (q (q (q (q (w 0x135412184cf032e 0xc31784d10c1a 0x8642d682828487 0x18d605a84c88c1b) (w 0x63c0df82e306de 0x18bc12183930006 0xfcc0c342438006 0xa8420b819507e7)) (q (w 0xcd4048828d0782 0xcf41a183450146 0x110c2ba83610622 0x108421184530866) (w 0x6560ed82b90506 0x65413281bf04b5 0x133426882d10452 0x70c26a84d3096a))) (q (q (w 0x90c26d84d7031e 0xd161aa83348687 0x994268843f0329 0x13341a181bf04b6) (w 0x70c26a84d3096a 0x90c26d84d7031e 0x15d413285d68687 0x108620c844d0506)) (q (w 0xd0c26e81bf0bb9 0x8d41764343831e 0x10f4210830d046e 0x137415c84d3099a) (w 0x175e2b7835a8843 0xe2c132833d0506 0xdfc14145dd871e 0x10b423184190842)))) (q (q (q (w 0x76c15080a10afa 0xb7c21f828d032e 0x9fc26781bf09a2 0x136c15c83430726) (w 0x135400184d70486 0xe52121c18f0386 0x124242434385fa 0x12611482390446)) (q (w 0xc6a210c5b5050d 0x78423445b58182 0xbf40df82e30b6a 0x90e001818f0486) (w 0xb6c2fa820d04b5 0x9c431145b585fa 0xcd42da83948c5f 0x132a2dac2430696))) (q (q (w 0xf430c463b82d2 0x91431fc4850c7b 0x135c2fa81db0452 0x179a2fac4d5032e) (w 0x75421183150866 0xf410c86190826 0x104e1148245090a 0x131c2f3c0450221)) (q (w 0x3bc1b784c901ee 0xa84218844107aa 0xd941b482b7023e 0x13440cb85f50826) (w 0x18bc13f84dd099e 0xce414685b50726 0x1354001834b066a 0xd0c26b43d58486))))) (q (q (q (q (w 0x15642bc85748827 0xb340ea86288863 0x65c21884d705fa 0x6ec16884cf087e) (w 0xf5426d800304b6 0x844107833d09aa 0x7ea220c4d10486 0xb6c12d457985d6)) (q (w 0x90c1068335072a 0x10fc22e45b58882 0x106412d826509a2 0x65c150842d08c6) (w 0xb4426b84cf0572 0x136c26a82fd05b6 0x110419a828d07aa 0x9c41c442d18b6a))) (q (q (w 0xb46168839485b7 0x110626a840d09ad 0xae40ca81db0af1 0x2841bf857c832b) (w 0x10ba050c197032a 0x135c22085590b6e 0x28416d84dc832b 0x134c25a84cd09ae)) (q (w 0x10be26a8335051a 0x10b222ec38909b9 0xadc15082890af6 0x10b607584d5062e) (w 0x10bc16681d503ca 0x6340cb84d1087e 0x133c1c984db09aa 0xf541688335051a)))) (q (q (q (w 0xb7a217c0030486 0x284218828d0376 0x6ec31440a1832e 0x15ee1c9857985be) (w 0x7942bd828d0859 0x28426b82cd03aa 0x134c25a84cd032e 0x134421f839309aa)) (q (w 0x10bc19e834d09ba 0x63426d82d1099e 0x9fc1ea80030486 0x65c2ac40a185a2) (w 0x10fc15b835a8487 0x22168c4db001e 0x88c00683d58056 0x118c22682d104fe))) (q (q (w 0x135c0dd855907fe 0xffe00b85830322 0xc6c216c1d50511 0x113c22880c1083a) (w 0xe5413f843f05a2 0x1344107834b07fe 0x16c419d8335067a 0xc0c001829105be)) (q (w 0x6fc0c742d18142 0xc14882df05a2 0xc52050c0a10606 0x168c10a42d18586) (w 0xffe09985948697 0x17aa217c0270065 0x8442fc444f84fe 0x22e04580aa88a3)))))) (q (q (q (q (q (w 0x6f2055c29b068d 0xa5c16041bd82fe 0x23604680f28583 0x7b2044c0890129) (w 0x23c14740958302 0x3ce1ce8000811f 0x20f6c39f0001 0xef404840018736)) (q (w 0xd1e1df8090851f 0x61a048c3c10121 0x116c1b9418787e2 0xe6e23083b286e7) (w 0xeb21cec4230755 0x115c213439f87d6 0xeb622b83c48757 0x21a3c459068d))) (q (q (w 0x112c1f740018896 0x61e21d81868767 0x3ca1dec41707f5 0x105c1f940f3882e) (w 0xec61ee83b0877f 0xf3a1e0c3dd0795 0xf740f643c587ba 0xa540c1808e83db)) (q (w 0xa561a58574811f 0xd2e1af85a3042d 0xcea1e5c3d90221 0xe52105c3370416) (w 0x59c0bc43cf85fe 0x5cc2b3836082cf 0xc6c18a80d9056e 0xfae04982b287bb)))) (q (q (q (w 0x89a1f7c09d0011 0x6440e9419f833e 0xd2e01f834a87e3 0x87a1f9c2e905bd) (w 0x31417343f187e2 0x105e174830c87f7 0x10d21a5c1270695 0x17641af4423877e)) (q (w 0x16841f4844d02de 0xa40044427882a 0x2221ac223001a 0x96c12e8029002a) (w 0x7bc21dc223001a 0x177c02680088897 0x116617b838888af 0x11721a7c34f0711))) (q (q (w 0xc5222dc33d067e 0x1634144445d856e 0x118e0b784ca88c3 0x9e613c827b031d) (w 0x17fa13dc58d05a5 0x28c1ae42d3841a 0xaba15fc2bf0622 0x66417f8567858a)) (q (w 0x15f607681788af7 0xc522bdc2910af5 0xc5a0d5c1af0356 0x15a22c1c31b036a) (w 0x168e15b85698606 0xd122dac0ed0639 0xa4416f45b78522 0x2aa2f5c3030bbf))))) (q (q (q (q (w 0x17d61ad8361020e 0x12122fcc56909a9 0x7140e945ff807a 0x3ac0f2462f8392) (w 0x63417e8315062e 0xd6c15b85e30316 0x63626d8389067a 0x85410c80230129)) (q (w 0x2540f6840a83cb 0x8e10a82190046 0x190600182c50ad1 0xbbc1c780c30b61) (w 0x2840d281868c87 0x8540f281e70812 0x61e26c84cd09a6 0x6960c781f10141))) (q (q (w 0x11a2204c19d0011 0x75418d864581d6 0x114c2c682890c8f 0x99426e82ef031a) (w 0x10b418a4453887e 0xc341bf835a885b 0x6fc11e843486ff 0x9fc12d825d0382)) (q (w 0xbc40df82de8c93 0x178c107844a85e3 0x112e13f82ef0bb6 0xa22325c1bd03a5) (w 0xbf42c4464d83b6 0x67e028819e8b13 0xae418681cb05d9 0xe3c06182e08397)))) (q (q (q (w 0x72c26b82fd05de 0x99426d84cd09a6 0xbb614e829309ba 0x10ee13f81f30875) (w 0x177c327c1bf0349 0x19062b48641058a 0x6440f3856d0429 0x113c033827c8adb)) (q (w 0x194e13f83428ca3 0x163e0b7858f0509 0x16de2db818b0141 0x6642b481b9043d) (w 0x62c32846558142 0x7cc05081c10312 0x115e22b82208ca3 0x87c32481990b55))) (q (q (w 0x64c2e4464984fe 0x9b42bb86290086 0x174034849f04d2 0x99412d825d0376) (w 0x195e25a84cd09a6 0x17da32cc5c307dd 0x17de1b884c900da 0x47c15b86590565)) (q (w 0x43a32dc35f06b6 0xd8419382b707d6 0xfae26385d306be 0x197603681c104bd) (w 0xfae265830307d5 0x159410a83250ae9 0x197e20c841d0b42 0x1044191857f0881)))))))) (q (q (q (q (q (q (q (w 0x195c0f38215052a 0x135c0ed865f0506 0x103c26a81970686 0x132421f84cf09b6) (w 0x191a14ac4d906e2 0x114a323c2ef0726 0x114e26c836d0726 0x93432bc0b505c5)) (q (w 0x10742b2818d0cc3 0xbbc32384530506 0x13241b684dd087e 0xa541c984d906e2) (w 0x137417b845a831b 0x704130445386da 0x114c32d445b80da 0x53a323c3710992))) (q (q (w 0xc41c7826105b2 0x131c1f5804502be 0x116c1b684dd0c8e 0xff216cc3710992) (w 0x191e32583eb83da 0x64410a862f03d6 0x16cc2d0856505b2 0x106420e83a907b2)) (q (w 0x13341328289084a 0x46a331c1db096a 0x131c1af811f0cb2 0x85401a8045064a) (w 0x116c16c81910c1a 0xf641d483710992 0x159420c85a1084a 0xaba16cc283083a)))) (q (q (q (w 0xc340a782b705ae 0x18d21c3c2e9070e 0x13741c382e306e2 0x13641b884c906da) (w 0x464217805a8c6b 0xc94263835f023e 0x183410a8035008a 0x18d40c881ad0362)) (q (w 0x16ac13b824d049e 0xe942b282d904e2 0x106420f841d0b42 0x133c26d86630506) (w 0x13641b684dd087e 0x135c0ed82950726 0x4b4147405b831a 0x7ac1cb82bf06be))) (q (q (w 0xe942b28217064a 0x106420f841d0b42 0x4b60ed803d0512 0x54414680ef0659) (w 0x114c32d80bf05ce 0x8540228191098e 0x16842238565042e 0x9541448419083a)) (q (w 0x16c0f3824b04a6 0x135c0ed812d090a 0x12d426684d3031a 0x132421f84cf09b6) (w 0xa541c984d906e2 0x62c12685e280b7 0x135c17782cd05be 0xa4c1c981d503b6))))) (q (q (q (q (w 0x6361778578825b 0x63426b865f0511 0x13541498197025a 0x136c14a839300b6) (w 0xdb426e843f099e 0xc9410b405b89b2 0xc05f8408825b 0xc0c14885df05ce)) (q (w 0x70420481a4831b 0x7dc264818d037e 0x190c26e85b706de 0x177a0c6c3030c82) (w 0x6c6181829107f6 0x95604e819d0569 0xc0c14880f90012 0x15640c8861484e3))) (q (q (w 0x106420e85b30aca 0xb413081bb0512 0xa4419d81db0606 0x7040098260852b) (w 0xa5407e82710c4e 0x9c614880a10676 0x85418681910b45 0x106420f85a1074a)) (q (w 0x94c2ef82e90512 0x103c138829583ce 0x1e2138c1db0606 0x185415a84550126) (w 0x3ec263819d008a 0xcec307845b01de 0xa5418182910142 0x76c1818271081e)))) (q (q (q (w 0x133c26d818d09ae 0x6c203cc05b087e 0xac20c6c5b704a2 0xe520cec2b5035e) (w 0xcd41c185df049a 0x135a138c2910606 0x190417482b70792 0x9442b685df0ad2)) (q (w 0x1e4132818d04e2 0x16c21f84cf0606 0x132c2e9842680f3 0x47c2c28282831b) (w 0x135c19e811703b6 0x183c1e783390556 0x53214ac39501ee 0x10c2155c339070a))) (q (q (w 0xbf426b8609067a 0x135415fc1bb072a 0x135415f825a859b 0xe3c0638582857f) (w 0xb660ed84d705de 0x8c1fe81850379 0x106402185a103da 0xb6431482890c32)) (q (w 0x28415f8393065b 0x1334264836f09ba 0x13540cb8321096a 0xb340c58354857f) (w 0x136c07b83390142 0xb3431c84c6859b 0x65c12e825b00ba 0x16c03c82bf09aa)))))) (q (q (q (q (q (w 0xb3626d84cf087e 0x2840c5832d06a9 0x12d426680f70672 0xafc26a81970642) (w 0x133c21f805b00f2 0xcb6166839309b6 0xa3416a845d0541 0xe16050818b068a)) (q (w 0x57c1cbc2ef071d 0x135c0ea8385031a 0x9840dd824303a6 0xea4201857f0062) (w 0x11410c84150822 0xb341c9832d098e 0x16c21f84db057e 0x133c03c84d5032e))) (q (q (w 0x8540ff8574831b 0x10742d085650046 0x65c0ed82830832 0x1144034814c857f) (w 0x6240c5833904fa 0xdbc26480a101ee 0xafc20942cd89ba 0x1e426a8265065b)) (q (w 0x136c267843f0642 0x63402d84cd096a 0xf260ab856a870b 0x3641e480e90995) (w 0xf2617e82ef0b06 0x133c1668633098d 0x8621e7c265087e 0x3dc2d084c7008a)))) (q (q (q (w 0x132414282ab0832 0x16ac13b849f0792 0x135c1c2824f079e 0x13340c68265057e) (w 0xc8421f84db096a 0x1e426a819700b6 0xd5419b418d899e 0x3dc12f815105ba)) (q (w 0xe1613782848557 0x5ba1e7c069093e 0x132c2e9835f06f2 0x1684226841507d2) (w 0x3b417985828813 0x135c17e84690812 0x6ec0df8243034a 0x7c426d825f0556))) (q (q (w 0xf3c208840300b6 0x107426e836f0992 0x6340f382150b36 0x133c03c84d5032e) (w 0xadc21642ab887e 0xa3416b84410542 0x3dc1aa8151066e 0xb5e1c984d509b6)) (q (w 0x11a42e982b70b69 0xddc0ea835f06b6 0x166c20e82850512 0xe4c26d85a1089a) (w 0xae41bf82be8813 0xb5c20484d703b6 0xdbc26483cf0556 0x136c25a84cd09ba))))) (q (q (q (q (w 0x15fc02d81f10642 0x166c20e8411074a 0x79c10a85a1089a 0x13540cb843f031a) (w 0xb620f8c4cf00f2 0x90c0e984d705fa 0x97c30181bb034a 0xcbc2ed425f832e)) (q (w 0x192a155c2fd05de 0x23c3178429077a 0x135c22081db057e 0x133412f82590556) (w 0x15fc2018321096a 0x65c0f382150822 0xfcc186425989aa 0x11040ed82b9051a))) (q (q (w 0x94c26a82ab09ae 0x136c0f882590726 0x10441d2857f00b6 0x10fc0c681e7042a) (w 0x133c03c84d5032e 0x994125832c83e3 0x1e426a818d03e2 0x12d4266805b0642)) (q (w 0x16e21f84cf09b6 0x15dc0c88035044d 0x96c02e81bb0c52 0x110a03cc27f04ba) (w 0x178c174830d08c2 0x135c26a82b903b6 0x1e40f7840f09b6 0x9fc22584d703b6)))) (q (q (q (w 0x16c26c836d09ba 0x10f41768286831b 0x74c20185b3083e 0x2402682210322) (w 0x192403581bb09aa 0x135c0ed825d04b6 0x137413f865d0896 0x63c0cd822483e3)) (q (w 0x8a41b684dd05ea 0xdc4264865d0012 0x1342f184d904fe 0x7c40fa81ef0012) (w 0x8dc11a8239090a 0x132432e818d0452 0x13641b6837109ba 0x13602d827f09b6))) (q (q (w 0xd426b81db0aed 0x6cc0dc82270b12 0xdbc26e80a1035a 0xf3a0c6c05d0452) (w 0x1f426e83b50832 0x89c26b80350b12 0x6b40d981b903b6 0x10ec11480a100f2)) (q (w 0x9fc0f9825d00ba 0x10ec12e818d0992 0x16c13f804d03e6 0x1e60d5821e809b) (w 0xbf41e482ef0452 0x17d20c6c36f09ba 0x10e42248299030a 0xd8405181070742))))))) (q (q (q (q (q (q (w 0xe942b283110aea 0xa0c0fd841f083a 0xf4c03e41078572 0x88c01a806103df) (w 0x135c0ed81070452 0x9dc26a849f031a 0x13740f982710b56 0x134c1b8836f09b2)) (q (w 0x636132827f096a 0x7c60d981b90b11 0x222110c65300b5 0x17741d6815f0ba2) (w 0xa8c17480a3051e 0xd04188830d06c2 0x13542ba82b90646 0x137425a84d3081e))) (q (q (w 0x159426b81db06da 0x107c20e855d074a 0x76c051c2830832 0x124004415f89ae) (w 0x8e424284570336 0x9fc2fb815f0452 0x136413280a282bf 0x22051c4d703b6)) (q (w 0xba417280bf0b0e 0x135414982b9061a 0xa1c20f83a5081e 0x105c172422584ca) (w 0x135414980bf0572 0x8940cd81990012 0x1214143841f074a 0x7d412880a30472)))) (q (q (q (w 0x88426b81db02be 0xdb426e85ab04e6 0x1324132827f09b2 0x136c02d804d031a) (w 0x66c07d81508147 0x6cc0dc8314817f 0xb7416a80bf043e 0xd1413e8069089e)) (q (w 0xbf432881890316 0x57e0f9827f0142 0xbf417781f100f1 0x131c093811080f3) (w 0x16aa110c0ef01ee 0x7cc13f815f00f2 0x1214093857080f3 0x6540c8821f0482))) (q (q (w 0xa34034844f0376 0x62c26a834504fa 0x131c05086550312 0x7cc13f84db059a) (w 0x131a0afc4d703b6 0x15d414584d5052a 0x15941108339067a 0x1214212841d07b2)) (q (w 0x8a412080350506 0x76c132821f044e 0x12d426981068313 0x41e26b84d503b6) (w 0x1b40cac1c1089d 0x66408380490012 0xdd42d581890336 0x7cc03c84d702be))))) (q (q (q (q (w 0x63426480a30642 0x136c13f804d04ca 0x65c10a404980b6 0x16e05a814e809b) (w 0x1e60eb82eb0619 0x5ba051c0f7022d 0x12426841078bb2 0x57e1fd82de8093)) (q (w 0x192c0c4c3f70b5d 0x8b40cb81c5031b 0x66610081db0486 0x76c26b82c90b11) (w 0x108c160419b83aa 0x3b6076831a83af 0x10e0f580430435 0x7ae11f823b031d))) (q (q (w 0xa0a100c2290511 0x3a110c2670456 0x63a007c2af035a 0x156a112c247048a) (w 0xfc20e7c20d039e 0xdaa11dc1bb04a2 0x29c0eb42418272 0x29e186830f0352)) (q (w 0xe3a0d4c1bf0c41 0x103a0ebc2f702c6 0x103a122c3030cc2 0xe0c122425184fe) (w 0x75c2d582c706ca 0xb408042458092 0x1322080c14b029e 0xdb426e837103ae)))) (q (q (q (w 0xc3426b425389b2 0xb9212cc2b70592 0xd941c1825f816a 0x192c0e3825904e3) (w 0x10c0dd81ed07fa 0x12d4266819703a6 0x16842d9824509aa 0xa1c20f83a50832)) (q (w 0x99402485ab0336 0x964174825e8087 0x9fc11d82710092 0x16cc1d28043099e) (w 0x66c1438419083e 0xa4c12982650b56 0xdc426484d1048a 0x12426c836d09ba))) (q (q (w 0x103c1c386608087 0x65c01884d50606 0xf431e83a9074a 0x12142678425083e) (w 0x91c11f828309ae 0x16ac0cd81f1035a 0x10c11481d704ca 0xdb41b884dd0992)) (q (w 0xc626c804909a2 0xe3a021c16100b5 0x2820e3c2f702da 0xc0c0d6800f043a) (w 0x87a007c5690522 0x87605081af835e 0x8ee07b80b50295 0x8760f9827f0439)))))) (q (q (q (q (q (w 0x916163864f0361 0x18b2129c1f70675 0x3ac18f42598006 0x9c6300828684bf) (w 0x53213ec03b00f9 0x6bc2d5428b81ee 0x6be21d81f304fe 0x1240f9823f0141)) (q (w 0x76c325423f8062 0x10a417e83bd09ae 0xa84146808f05be 0x85420884030afe) (w 0x6fc2f584d5032e 0xc0d281e70386 0xadc0dc83210142 0x133c018822909a2))) (q (q (w 0x91c31f428d847e 0x62214ac2290142 0x7141bd864b0576 0x107412182830442) (w 0x10442cd8403074a 0x76c14a81e7042a 0x8a426884cd09a6 0xa3400784d5032e)) (q (w 0x8fc26780310092 0x28412385fe8313 0x8a410a821903ce 0x90e1798314838b) (w 0x166c20e820103aa 0x62426b82fd038a 0x12400784d5032e 0x8fc267803109a2)))) (q (q (q (w 0x8840114189851a 0x6260c484dc838b 0x8c1fe81850c95 0xe42d985a103da) (w 0xe6141860d0832 0x994100c2f70c45 0x3c26a81970072 0x91c0dc819b090a)) (q (w 0x133411f84cf04b2 0x8a42688321096a 0x3e01881890092 0xe60c881970bf1) (w 0x61c1fc822d0765 0x133426980390c96 0xa040c341898642 0x62619080390312))) (q (q (w 0x192c10a81e907d5 0xbac2d985a1030e 0x133414181fb0832 0x1e20cdc1db096a) (w 0x23a110c18d04e2 0x10f4150807907da 0x88420085b30bda 0x65c0cd822d0456)) (q (w 0x134c0ed824509aa 0xadc26e8321099a 0x195a03cc21d099e 0xbf40d28003037e) (w 0x6640e240038592 0x110c2d985a10b1a 0xdec0cb830d087a 0x9140ed807909aa))))) (q (q (q (q (w 0x874267800309ae 0x12d426684d3056e 0x13741b784c90642 0xcec16e80be8007) (w 0x87c21a80fb089e 0x9fc328800d0142 0x6f203cc43b03e6 0x8540c281e907d6)) (q (w 0x16cc2d085590046 0x2860ed82830832 0x4403f80190035 0x4e426584690b7a) (w 0xcf41c0836b01b2 0xe9422f830f06ca 0xa1c26e841f0836 0x6340e182eb034a))) (q (q (w 0x8ac11681db09a6 0xe40508231090a 0x133c26684b50642 0x13741b784c900f2) (w 0xc400784d10006 0x13440ed84210092 0x6617e82428023 0xbf41798645062d)) (q (w 0x3c001801109ae 0x46024803109a2 0x6ec15d81b109a9 0x100c1d28559031a) (w 0x6e0ed84cd09a6 0x47c09080a3098d 0xa9c0b780930742 0x29c04784cb057a)))) (q (q (q (w 0x10f42148241061a 0xfd41df84850bda 0x8b411884010b66 0xf9420881870312) (w 0x133426981db0036 0x13241908357096a 0x99c1bd837d06de 0x10ec267803904d6)) (q (w 0xc26e801104ca 0xc402484d1001e 0x1e630b81868037 0x101c12083e908c5) (w 0x8b4118818d090a 0x47c00c81d500f2 0xe400d84d706d6 0x99c135843b099e))) (q (q (w 0xc008826506fa 0xc8426684d309ba 0x3c26880490062 0xba4138830c8007) (w 0x54c0b7863a8023 0x109417483e90716 0x6608f828303f6 0x47c0a9859102dd)) (q (w 0x6c008838a8037 0x8c424281390996 0x76c0d784cf0032 0xd9415b836909a2) (w 0xc018800f0692 0xb2412c40118092 0xc4007834906ca 0x4426b80490006))))))))) (q (q (q (q (q (q (q (q (w 0x188c065838c801f 0xc1a4800f04ca 0x5d2001c0490062 0xeac147400f82b6) (w 0x3ac18d4011811e 0xd3c0c7401985e6 0x15bc142401b8b56 0xe606d83a08063)) (q (w 0x5da024c3290221 0xadc15940798106 0x20e036863080ff 0xbbc0f882d3031d) (w 0x29e2eb82888143 0x2fe1c481cf06c9 0xf4207dc0b9029d 0x4cc278412184de))) (q (q (w 0x5de05d815082b7 0x137a0c3c29105cd 0x2f4069418986de 0x8e4099858e831b) (w 0x554094816e8333 0x66e034814e8253 0x69610782090669 0x6920d7c0bb029d)) (q (w 0x38406941b18522 0x53c016814a8377 0xadc0498398837b 0x17020e1c2af056a) (w 0x3f419d41c581c2 0x88c0d681a281fb 0x7c60fa81a3844e 0x129a0fac0990235)))) (q (q (q (w 0x6e416541fb84ee 0x140403084ac8413 0x13ec1b7853a841f 0xbf417982e0843b) (w 0x8860f98334843f 0x8ae17080cb029d 0x8fe1c5821106a1 0x3241704241871e)) (q (w 0x25c025811c8487 0xcdc1058354823b 0x91618080ce8417 0x532018c03106bd) (w 0xac2123c1510186 0x8fc0eb42598522 0x35a11fc16305ee 0xc040e240d78162))) (q (q (w 0xbdc17041c585f6 0x53a133c3050162 0xc5a135c0ad0bc2 0xd241c5427185de) (w 0xa0e18283ba8503 0x352146c09b01a9 0x45c1ea83930016 0x16ac1c742958236)) (q (w 0xaae18285c68533 0x2c410f42af8192 0x74a159c0f90526 0x66a15ac2150b4e) (w 0xbfc2f2416582ca 0xb0c17f83168337 0xaf617e831a8577 0x15a215fc1e3031d))))) (q (q (q (q (w 0xd2a160c1b9035a 0x9941c742c38466 0x9e40b68390858f 0x8bc119849084f3) (w 0x126411885388597 0x8e424742cd8596 0xbc08142d38a4a 0xb4c297402f8666)) (q (w 0xc141ca42cd859a 0x125c118853685af 0x45c015810285b3 0xbf417841038236) (w 0xb4617f82d085bf 0xb6a165c2cb05a5 0xbf413842d3869a 0x636182818c84e3))) (q (q (w 0x16ea16dc2310c79 0x24c06a42e5860e 0xbb60cb854a85d7 0xbc618080990b81) (w 0xb3a057c0af0011 0x16e20cec2b1033a 0x2c406742b18322 0x152c15c8556859f)) (q (w 0xc36014814c85eb 0x32120c2ef0481 0x17c0f6431583e6 0xc0407380d280bf) (w 0x5860b0814e863f 0x542194c0f70295 0x462196c1190052 0x28e07b80a30016)))) (q (q (q (w 0x88c11381ad0be1 0x88e07a832c835b 0x45a113c30505cd 0xb7413041178132) (w 0x8e0cb802284c3 0x49c119803f0731 0xb9e078811085bb 0x113a0d0c27f0341)) (q (w 0x5d200bc013002e 0xbf42e7432d81d2 0xcb60b4832c865f 0x9c2199c34906cd) (w 0xec247433586c6 0xcd41c5433b808a 0xbbc0b480e9065a 0x121c01e84e481d3))) (q (q (w 0x6b412e432d8676 0x73613f81f3039a 0x14da12ec06104f9 0xf14224433586e2) (w 0xd0607b83388677 0x3b617e82ef01d9 0xa1a008c3710021 0xfd40e5c1dd0396)) (q (w 0xefa1a5c235046e 0xc8c04784290396 0xd841ae8235046e 0xf9c2b283a50b1a) (w 0xae40b783e307ca 0x11220e5c12b02aa 0x8d408580ab0072 0x8d60b7836106ba)))))) (q (q (q (q (q (w 0x12e04e804b0235 0xa8a04ec0990339 0xd2a044c2b90112 0x163404483610782) (w 0xf9c2ae8565074a 0xae41ef83e307ca 0x15741d68088846f 0x8d40aa844d051e)) (q (w 0xae406d823702de 0x10f41a5828882ab 0x224219855d0b1a 0x4ac01c828f075a) (w 0x13e206dc0db02aa 0x2040b3415586de 0x5b4298408181ba 0xa1c17482c682cf))) (q (q (w 0xf9c1d2858d061e 0xcf42e6423587ca 0xa3e0aa8166846f 0xe3a151c0c9071d) (w 0x55429882c785ee 0x14c4147827705d3 0x80c2e4428f82aa 0x7742b5804103be)) (q (w 0x145c292861d046a 0xf7c1da84bd0a4e 0xf841cd806100ea 0xa8c132815702e2) (w 0x36406380e10a56 0x142c0aa853109ca 0x1d627c828f094e 0xe5c17785830b55)))) (q (q (q (w 0x92c19c41dd8602 0x80e163839503bf 0x16a40b7827b07cd 0x99429282030692) (w 0x142c2538157058e 0xc142f04203860a 0x774101852a8497 0x13e414780750496)) (q (w 0x1f203ac1550a62 0x14b20eec3b5028a 0x9ee27c820386e2 0x59c163428f80ea) (w 0xf3404541678a62 0x51c30e804101e6 0x59c25380610083 0x5c41ef83b507b6))) (q (q (w 0x142c27284bd0a2e 0xbaa045c0ef01b2 0xf7c2c9810f060a 0x139429785a902de) (w 0xe320b3c0ef0a16 0x9ec0b3834902da 0x554147808b0a62 0xc14068416789f2)) (q (w 0x43c0a380930152 0x5bc1ef859307b6 0x142c272852f0b52 0x129c101820100c2) (w 0x22c077853102ce 0x22e27c8155051e 0xb401380cd00ed 0xe3c198802f01fa))))) (q (q (q (q (w 0x55c25380ff071a 0x13e4147808b02a6 0x9e28581550a62 0x3bc07880750a59) (w 0x102016c4e509f2 0x1841ef83b507b6 0xda41398224805f 0x47c2d482030692)) (q (w 0x129c017850b02de 0x139425e851704ee 0xbc0ab81fa805f 0x55c2cb402f8a16) (w 0xcb40918277094e 0xb4013802f091e 0x55429884e509f2 0x76c2b840278a16))) (q (q (w 0xea412e81fa805b 0x123c1668285084a 0xbe292826509ca 0xba4020c1690a61) (w 0x11ca03ac155004e 0x214239407781c6 0x1dc017816902f2 0x554298802700ea)) (q (w 0x554020402f89f2 0x76c0f74041804e 0xcb413b84a700c2 0x1dc02081750272) (w 0x3a429584f90a4a 0x1d41328027005e 0x14c2013c1550a62 0x133a017c4f906de)))) (q (q (q (w 0x18440cd4027804e 0xbf42e0404185fe 0xbbc15e407585de 0x22e05882e280ef) (w 0x2a606080c905c5 0x352066c1e1057d 0xbc412240d18132 0x9c17780e10162)) (q (w 0x1162078c02f0a56 0xf9c2c6828704ca 0x9e4253815702de 0xc6c2c1836303aa) (w 0x47c07082fb062e 0xb7c00d40fd89f2 0x15dc11483c30526 0xacc0308119006a))) (q (q (w 0x25c0b68009094e 0x160c0ea82950532 0x3840688077031a 0x9c27c834305de) (w 0x1494078852b01fa 0x80a078c02f0a16 0xf1c04440fd8522 0x4c409583470022)) (q (w 0x157422283e902e6 0x149c0ed83590622 0x9c08684f9097a 0x72c01c40118572) (w 0x76c06d808f0856 0x145c294801106e2 0x43427c84bd0a4e 0x272008c52f004e))))))) (q (q (q (q (q (q (w 0x149427c801101fa 0xdd41848027099e 0x133c078802f0a16 0xb8c12686228023) (w 0x8d2044c2f70162 0x364063817303b6 0x2241498099019e 0x47c17b80b105c2)) (q (w 0xcca047c027072a 0x13e410183c30412 0x2c4069409d8612 0x276047809c81b7) (w 0x26408180890729 0x9c292808f013a 0x142c26780f10022 0x30c1204011805e))) (q (q (w 0x22604982a4805f 0x23e16281e30639 0x460088305099d 0x58204ec12502dd) (w 0x1ac00440f180d2 0x3fe049828281fb 0x600083af00c9 0x91a081c0df01a5)) (q (w 0x3140a7410f81ee 0x54c02d412b8196 0x1941d8840a8263 0x86a012c025012a) (w 0xa032c17d0302 0x35400140958176 0x10e03480428273 0xaea0a3c0b50455)))) (q (q (q (w 0x18620aac0cb018e 0x55e0c9822d03b2 0x4420b0c1db08f1 0x6e41244007800e) (w 0x59e1b48367041a 0x56e2c0815b090d 0x5b62c085e90915 0x125a0bac0b5043d)) (q (w 0x4bc048417986da 0x4be0bc849a8123 0x31422c824f029d 0x58c02d40c582c6) (w 0xd240ef862280b7 0xe4c0e082e282f3 0x9b413483f4831b 0x66e13b81c68327))) (q (q (w 0xd6a0dcc36f08fd 0x1da0e3c29b052e 0xddc2ca40eb81d6 0xe4c0a341cb86fa) (w 0x6e60dc846c828f 0x620ecc36d0a05 0x168401140198726 0x49411783608047)) (q (w 0xbbc0da829883bf 0xe3a0dac27100ee 0xdbc27a41e1849a 0x7ee1b884f483df) (w 0x15520b4c1690481 0x141a104c37106de 0xe320ecc20903b2 0x65c2a2416782ce))))) (q (q (q (q (w 0x83613784b08413 0x14c200cc0190aa1 0x155a10fc49b0462 0x5ac03c420d841a) (w 0x3a6074816880f3 0x126a0b4c1a50689 0xc520b5c48906de 0xc0c0c341a584fe)) (q (w 0x23e17f808e830f 0x342015c02b0619 0x65c27f40d1860e 0x8ae1b884fa844b) (w 0x1222116c37108d9 0x19428b423586e2 0x91607a800880cb 0x92627c822f09f5))) (q (q (w 0xb8212ec2d70005 0x8bc298426f860a 0x7cc12d42798a76 0x9ee19a84fa84b7) (w 0x1412143c37109fd 0xa562a9828f86e2 0xa5411782030491 0x19c0ca420384f6)) (q (w 0x3d4035817680cf 0x5600a822681eb 0x53207ec06d01f9 0x1684026414d848a) (w 0x2f431241958832 0x94a113c305017b 0xbc197424981f2 0x3ee07d814c805f)))) (q (q (q (w 0x536176836f0449 0x7c205cc0b902a1 0xcc02c404f809e 0x1660b684e08067) (w 0x3520a8c1270385 0x39c047416d81ce 0x7c60ee83ca811f 0x34a112c4250832)) (q (w 0xca2129c17301b2 0xa009c28b0026 0x344001427b81a6 0xb3a0b8c17101b2) (w 0x9fc027428b81be 0x6ee18081ba809f 0x816102801f0b91 0xdc02a801f00f9))) (q (q (w 0xf7c08385f2803f 0x4cc1db83b50aca 0x2ac19d808c806f 0x65c1728546811b) (w 0x2ae20c85a10432 0x41e1c280f1095d 0x125c16c803d0156 0x41a14ac0bb0a6e)) (q (w 0x41e1ba81d90176 0x241a9821108b5 0xda421b85c303f2 0x8a41178553026e) (w 0x2f20fcc27f0a5a 0x170c0fa80090526 0x144214bc393086e 0xa5c08f813502b2)))))) (q (q (q (q (q (w 0xfa401a80f1095e 0x7e408384250156 0x9fc05d852d052a 0x8fa078c37503b2) (w 0xb941494107826e 0x10dc2e18009017a 0x2f605d8393020e 0x18141368269077d)) (q (w 0xb6401e80ab02ae 0x14b425780bd092e 0x14fc13f816506e6 0x50407885550a3e) (w 0x93c02d40ab8176 0x2ae0558536817b 0x33c13780990525 0x7641c980b105ee))) (q (q (w 0x31c0f040f18156 0x41e1c982f70152 0x2ae05581d901e2 0x6ea00ac2930029) (w 0x56c02c40f18162 0xc0407085c680b3 0x8cc01e8216826b 0x40e058810282b3)) (q (w 0xea40b7856304c5 0xaa4067416587d2 0xa220f0c3130377 0x10641b081730616) (w 0xedc1da856507be 0x62c0d9803283f3 0x2b406e80d28067 0x62e09d836a815b)))) (q (q (q (w 0x31c0548257035d 0x2ec06980270726 0x94a013c393004e 0xb5a0d9c0bb060a) (w 0xca013c4cf004e 0xa019c1b7010e 0x113430d408781c2 0xc940f241b787be)) (q (w 0x796205821503fe 0x8540c281e90c8d 0x10642d985a10046 0x172a0c2c1970512) (w 0x7c02a80a50212 0x22052c05702e6 0x2640de8329002a 0x92c05d809701f6))) (q (q (w 0x9741c980ac802b 0xc1400a83ba81f7 0x296052816e802b 0x426193832b0585) (w 0x6320b0c16108e9 0x2ce059806d0256 0x36a095c0bb04dd 0x178206ec0dd0726)) (q (w 0xbc4167418d8726 0x7a61178384837b 0x35a06ec0dd0005 0x86206bc099060e) (w 0x94e118824b807e 0x34a015c02b0011 0x8bc2ba41498292 0x7dc0f9805284d3))))) (q (q (q (q (w 0x12e427b800080a7 0x7c02a814300e2 0xfa41d4839f02de 0xf43038217082a) (w 0x45e08b800280e3 0x9620fbc27f04b5 0x1402742598606 0x96e183828c809f)) (q (w 0x4aa009c0130055 0xbfc0f0402b855e 0x81c010808c83c3 0x175402a8111020a) (w 0xe7c119803f024e 0x1684226841507b2 0x23611780308043 0x2e2038c23300e1))) (q (q (w 0x36406a406d80da 0x41606e825c8173 0x34a103c0db0005 0x37c23642438486) (w 0x86a136c393040e 0x13ba10dc1150b32 0x1932137c4df06e2 0x9b4001428d8832)) (q (w 0x41c103426d86e2 0x85a14ac1d90726 0x99c00142978656 0xa5420742998526) (w 0x13ca14ac1d90532 0x41400841898312 0x150c1b784fc8023 0xa6e0ed850e8533)))) (q (q (q (w 0xc05880a901a5 0x34e12e824d0726 0x6e2044c2b70111 0xe4c001820701be) (w 0xa54069820104ba 0x6560ca864c81a7 0x9ea103c2fd0631 0x8cc0db424d8726)) (q (w 0x164c0248216836f 0x3fc27a425d8b42 0x7c173800081ff 0xea41cf83d900fa) (w 0xcfc1c2835f08aa 0xa240ea85890a2a 0xec11c84bb0a12 0x44c17380fe84f7))) (q (q (w 0xa6a07fc03b07b2 0xa241b082b704f6 0x8e407f842508aa 0x122c02c84e10a26) (w 0x69e0d3820481ff 0x63a07fc0ff0005 0x8520d8c1b10582 0xb2c1ff4205845e)) (q (w 0xa560c8825284f7 0x672006c1690019 0x49c2d2409b8136 0x8620b4c03b04fa) (w 0x13620cec197045e 0xc040b6427d85ae 0xa6e093811282db 0x782119c2330495)))))))) (q (q (q (q (q (q (q (w 0x6d42e082670186 0x1364180827100ee 0x136407080d305de 0x1de1b785550282) (w 0x78626c80df08f5 0x1362125c1370231 0xa4c1b7855504ce 0xa8e101864c84e3)) (q (w 0x13bc06a809904e1 0x3560f084d905f2 0xed420c80d30545 0x14dc1c9821301aa) (w 0x1de28180770a9a 0x1de03b827f0a59 0x40206ac4d90176 0x2ac1c984d90bc2))) (q (q (w 0x1de03b80d509b2 0x1362055c1af03b1 0x66c05540d5831a 0x171c2818061095e) (w 0x1dc02e839309b2 0x41c2aa40ab81aa 0x3040a7850306de 0x1dc02e80d50156)) (q (w 0x264141407784fa 0x41406b84ca8157 0x34607080d08183 0x10ea03ec00100f9) (w 0x3ec00140d58362 0x3ee182826a81af 0x1ec02f81570325 0xe4c081846e80bf)))) (q (q (q (w 0xe4c09c407b8006 0x41e2d880768203 0x1da09cc1f300ed 0xa4403b414f866e) (w 0x6361a4807682af 0x1da0c9c34d00ed 0x3e403b40f781ee 0x66e190829281f3)) (q (w 0x1da0d8c60f00ed 0x15ec03b41e18bf6 0x84e169807683e7 0x1da11fc321047d) (w 0x69403b420b8416 0x8861108076834b 0x1da120c3210481 0xa0403b40a38146))) (q (q (w 0x8ee11d807684d7 0x1da138c34100ed 0x73403b4017802e 0x61e0c38076839b) (w 0x1da0bcc17900ed 0xc840ec427d8c26 0x3a619080e883b3 0xba124c24900ed)) (q (w 0xc84101402f8642 0x7de0fb80768407 0x1da140c5fd00ed 0x43c03b425984b2) (w 0x4e0098076821f 0x1da097c321025d 0x80403b405380a6 0xa4621d80768403))))) (q (q (q (q (w 0x1da137c32104dd 0x20c03b406780ce 0x3600680768107 0x18a203bc0d500ed) (w 0x6cc00140d583b6 0xa8e0ab802a8527 0xbec17e80870b05 0x31c03a40878b56)) (q (w 0x41c17d8087071e 0xbec043838f0186 0xb2405f820680eb 0x9ac13980c70036) (w 0x1d400dc201031a 0x66c197407585f6 0x2fe0f1825e810f 0x1d40cd817501a5))) (q (q (w 0x14005803282eb 0x73c070818b013e 0x5d416882bb0082 0x16ac16480bf021a) (w 0x1d4074827705f6 0x5540618086800b 0x1d417d8005071e 0x140cd802e800b)) (q (w 0x6ec170400b80ea 0xbfc17d83170186 0x1412080c70016 0x159a002c00300ea) (w 0x7fc026400b8356 0x63a011c5a10046 0xb7c17782130016 0xbbc00d400b82ae)))) (q (q (q (w 0xbe13c85568037 0xab410d80ef029d 0x82a019c0930322 0xfc14d404182ae) (w 0x1540d38056809b 0x9fc16b40558392 0x145c022806480af 0x21e07884cc80eb)) (q (w 0x27406c81530369 0x1da04ec12502e6 0xb7c110818f0422 0x148a03bc15703e6) (w 0xa0c2c484f706de 0xa8404981d5056e 0x100c2bf81d3054e 0x60c0bf817d0822))) (q (q (w 0x2fe0698520813f 0x30e0c0817d0409 0x100c070c5590a31 0x38620280e081d3) (w 0x34c290840d0866 0x146c0c1817f02fa 0x382078c0870a3a 0x21c28e817f02fa)) (q (w 0x3c414184cc81c3 0x38421982a70126 0x38628d817d0306 0x5f403a80e90821) (w 0x944043851d02fe 0xd4125407581c2 0x8bc032848d0a42 0x100415a859b0462)))))) (q (q (q (q (q (w 0x5fc0be855903b6 0x145c03a84e30302 0x146403a84e301ee 0xad411780be810f) (w 0x6040bf817d03b6 0x147428b80870a32 0x240e0815e810f 0x67c18181570492)) (q (w 0x1d4271813904fe 0x13dc30e84a4817f 0x2401a808300ce 0x13c09c827f0346) (w 0x352033c07509c6 0x5fc0be81a50452 0x35628e80870a32 0x101c1d48067010d))) (q (q (w 0x14740bf85190ab2 0x21c05f80d502fa 0x11c418f84cc80cf 0xf7200bc01700ce) (w 0x12340ea813305aa 0x243148521001a 0x8a40f580a1047a 0x1dc14881bf009e)) (q (w 0x9fc0bf817d05fa 0x142403380170272 0x146403a84e3020a 0x9d4037400d83ee) (w 0x1440e681e1035a 0x1d427180090bde 0x3400b813904fe 0x9240ab804e801b)))) (q (q (q (w 0x3603a84e3001a 0x22a00bc34300cd 0x162a028c39305e6 0x3e4004406f82ae) (w 0x123409b824b086e 0x8540328231006a 0x14428d81c1013e 0x13340c0817d00de)) (q (w 0x146403a84e3002e 0x5e006851700ce 0x19c068809f0a35 0x146400685170186) (w 0x36266807509c6 0x3600680170a41 0x5ca00bc0f50011 0x382028c3e90172))) (q (q (w 0x341b884f70156 0x36266807509c6 0x5e04b8227002d 0x80c13481ed03c9) (w 0x15740ae844d0456 0xae40cb82a50866 0x74027828f0022 0x5c25c800901a6)) (q (w 0x89c1b88093012e 0x76006829d0336 0xae40ca8325014d 0x8ac101804f83b6) (w 0x15c00880d3051e 0x93200ec01d0506 0x66c015405781be 0x5600a850080cb))))) (q (q (q (q (w 0x19e1b880ab08d9 0x19603380650459 0x2ec06780c90255 0x5200bc017060a) (w 0x761438371003a 0xbbc0de80e70459 0x5c06981d9003a 0xa2a00bc3050336)) (q (w 0x5c0328099060a 0xc9c00340178006 0x49c01d8031050a 0x46c19640078472) (w 0x8dc0a7401d806a 0x3bc049815704b2 0xe8c2b281110226 0x95c0d780d280cb))) (q (q (w 0xe4c06d80a9018e 0x2c2e040678006 0x90a037c39305de 0x1d61c981570162) (w 0x11dc233822f0309 0x9fc008800d08fa 0x11d4001807502c2 0x2c0dc4075845a)) (q (w 0x6e203bc393045a 0x1d40018077038a 0x8c4144407581a6 0x294079809080ef) (w 0x15dc06080630252 0x128c24e84a1007a 0xfa413f80110956 0xa24212839f0752)))) (q (q (q (w 0x17407d4063801a 0x61a045c2f9010f 0x143a048c40f04ae 0x82430f409781c6) (w 0x2862288260813f 0x292000c00d0001 0x340c240a5801a 0x1f6006807c814f)) (q (w 0x8a02fc00d00bd 0x3402a4023801a 0x1560348280801b 0xfa41d4839f0149) (w 0xc1408140a9884a 0x26e183809a8157 0x6200dc01b00dd 0x131405381d503b6))) (q (q (w 0x9fc008853b06e2 0x9fc13c847f0282 0x16840e882188033 0x75401e8557036e) (w 0x76c2a880d300df 0x87c08285150726 0x155a058c0110936 0xe7c052813301a6)) (q (w 0xa2421283e90752 0x126c10f803d0162 0x50400884c50a86 0x2ba052c1050a2a) (w 0xc42023c1f5008e 0x3641d2819100fe 0x76c080841f05b6 0x14203fc3930c9a))))))) (q (q (q (q (q (w 0x1dc17684250132 0x2be082851505b6 0x2bc0ed806f0029 0xe4c24d80a50266) (w 0x41428a85570a62 0xbd415881e480df 0xd840858039056e 0x150c2b9816f02e6)) (q (w 0x41428a8557098a 0x16fc0a185068073 0x45c01a83d50aee 0x10dc04c817103ea) (w 0x10742b28039023e 0x10941f484190b42 0x1bc29881db0c9a 0xbc08285150006))) (q (q (w 0xe613f853b00ce 0x152c134804f0045 0x106420e85650072 0x155c29884c50c9a) (w 0x14ec13f8067005e 0x6409a85068073 0x152c01c85510aae 0x154406880670006)) (q (w 0x115200cc0030072 0x70c0ef82a900a2 0x96c18e81a1056e 0x75423f80e7011e) (w 0x14c4022802f0726 0x13cc092853b04fe 0xe603385570032 0x106420e825d00c9)))) (q (q (q (w 0xe4027c2890ae6 0xbc2ab853b024a 0x64279804500ce 0x13a01cc27f0a62) (w 0x13e29884f3008a 0xc6c04280cb0af9 0x141a037c1d508fe 0x13c030811f001e)) (q (w 0x204259806f0aee 0x13cc022853b0726 0x5b2007c0e50a62 0xc7415b82dd0126) (w 0x49c02781d508fe 0x1454072800f0936 0x14ec29883930072 0x9fc033802f0aae))) (q (q (w 0x5ea007c01909e6 0x145424d847f01c6 0x13c08f8125024e 0xc007855103b6) (w 0x19c01785570a76 0x3e00c84f304fe 0x39c0b680890639 0x76c2bf85510006)) (q (w 0x1864208847f03aa 0x3c2a582ed033a 0xbc00c84f3008a 0x14c429d80670aae) (w 0x32007c39304fe 0x31c0a44019824e 0xc1405d814b02ee 0xe628380f70006))))) (q (q (q (w 0x3dc05180130231 0xe60a080388027 0x126092804906bd 0xe741d3801f00f9) (w 0xee01d85e707ae 0x25a000c01f0001 0x824119401f81ce 0x163403b404f892a)) (q (w 0x10641c2406f83aa 0x2060eb80d280fb 0x8ea042c0b30489 0x22612382570b8a) (w 0x23e13f80670599 0x21604280fd048d 0x66204bc36d001d 0x296132824f0262))) (q (w 0xc23980bb00ad 0x14c2057c27f0022 0x9fc008836d047e 0x98c04380028163) (w 0x166c09685f2810f 0xf8c14940b38aca 0x2ce04781330166 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5801462419664885660257522238578713),(1,174),(2,16980516919),(3,4464630033127347511321),(5,1139543212849684594),(6,46525008323715867382412655021611229206),(7,16913260668),(8,14362820694),(9,846779546632380530),(10,1080964527627829306),(11,1499251),(12,381136357553358569743388005309679308840982),(13,1139543211842601074),(14,963871486468358167),(15,797233351043711040),(16,849264348114804446113095409689),(17,124825907926790698598850594),(18,4206235996808101986331),(19,14362787926),(21,15168135343),(22,4464621029226963206169),(23,1135043459901522009),(24,4464634536726975152184),(25,4949479931739378680936744920473622),(27,86749762600709384632279065),(28,1135009922716500082),(29,1785067464219673320949038641807385),(32,1135043461042815090),(33,1532061),(35,69822255308818910507376774),(36,7626953570371634206016490975977494),(37,1040432681274515591),(38,11437526309087280939033),(39,846823530906563873359207784503),(40,15975952320762193911864),(41,950343094393421938),(42,842273747042017394),(43,122607291941009),(44,1116998272919207993),(45,16980074650),(47,30226724577598625403871259),(49,38385981816191906452793112953870319641),(50,127247965455200005283831830),(51,2040031),(54,102816284008587),(55,1932159145617317913),(56,56219515116004346255835161),(58,14966800528),(59,1585320400987488281),(60,1139516820946133137),(61,14966849600),(62,1855551772463661085),(63,571995701889117195141569503257),(64,16980582620),(65,102816619257970),(66,122608097353862),(67,157242712842265),(68,8781654584619269767282),(69,1288132309509922871),(70,4464634536726975143992),(71,14966521945),(72,127005002784882),(74,1532075),(75,16913260659),(77,9150666051479267565703),(78,11807055750379109621815),(79,72544035183608147294240793),(80,74962440743135703331070106),(81,842274297670066290),(82,67405768746635813393539097),(83,34458186325193663852445730),(84,874015894127888561545417007126),(85,1433745),(86,130854837248175),(87,1826902),(88,136354408063062),(89,4523440377132661012146585925263382),(94,139103188000955),(96,15503646784),(98,1139544862049951931),(102,132505379938449),(104,132506654793903),(105,2039994),(107,1581243),(110,1827009),(117,139104395853969),(118,1139543210836107409),(123,102816619585650),(124,100617327632498),(127,74960485185570016083058752),(130,193),(131,129757875617906),(132,4464630027627306311705),(135,102816619380850),(142,824256600088977543),(144,4612122915974116999197),(151,138548666589208),(163,124259780747418),(166,1135033562417520711),(168,4827785482278861670450123669446678),(171,15504007282),(172,1540297598853333017),(173,1116992773347090489),(178,130873119857255742324539417),(179,76473745668169972097417368),(180,544965794837250073),(181,138550948593688),(188,9335174027361587183730),(196,138550948839478),(198,139104933027954),(201,139104664330354),(204,4464548965583463874585),(205,15436898419),(206,12618117938603604238358),(212,139104194674893),(216,1017928977057505394),(217,1441254696840339512),(225,4827785482278861670450123736801302),(227,206716307021912),(229,4612231005115496538168),(236,16912957555),(238,227053110976534),(244,12987070844371909402653),(247,105565599539264),(248,15976740386917927280662),(252,86744892178375571109584952),(253,105565599457344),(257,1117010367815245913),(260,1080990361923018823),(261,1135043460707270770),(262,9298275991627162722397),(263,1080966175620202523),(265,139104060350578),(270,16912957536),(273,842274297670353043),(274,1589803107813351446),(277,12483190880),(281,12618117929805699014681),(282,102264782872600),(287,139104865443955),(291,12550815898),(292,124257096065138),(297,12618009843414642122777),(298,8781690634857973473415),(300,127558852329586),(305,157236001456153),(307,16980394159),(310,14966800499),(311,102266796138550),(312,1098993770350174322),(317,64683139704580399499280409),(318,134155922456690),(326,226506979418200),(327,136351925076083),(329,175934410334264),(330,12618469216075332902937),(331,12618090908758831423510),(332,16912957541),(337,127006143799410),(341,12550799535),(363,1818799),(365,436896997980028953),(370,127005875364010),(380,157236001693722),(406,117659959230487),(463,3547417),(465,3449143),(468,3547423),(474,3383583),(476,1116998272918749241),(492,3547447),(494,596759038729620380977033912376),(503,1040432130444902538),(531,103674724075314193145274424),(687,2629919),(688,1117019159009239136),(690,3449209),(697,4464634536726706651192),(699,436897547735482390),(717,3449175),(718,2810143),(719,1292581477405999126),(720,3383639),(726,2892119),(746,13872496542762075086873),(761,13872496542762007986201),(773,157786428899416),(780,3579064714900986707990),(789,1544765462205054998),(795,396364600662245398),(796,396364600662482970),(806,193521630584920)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2106565,get4 s2106565 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2106565 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x152404381970b3d 0xa5c08840b98a0a 0xedc02c83a30b36 0x14142788087020a) (w 0x2fe1b8832d004e 0x49c01d805f02d1 0x12e427e8109000e 0x1e1b8822b04de)) (q (w 0x41405980ff0a19 0x9c19680bf000e 0x1e13f808f002e 0xa1200bc0a900ed) (w 0x1bc1f3400d801a 0xe4c177809d07ba 0xee077803a80bf 0x1be17b80b7020d))) (q (q (w 0x17cc19e81e704e1 0x59420a845502b2 0xa03bc13301ee 0x2c12480090136) (w 0xe4c04dc15700de 0x153c073801a8153 0xb6c23e800303b6 0x14bc0548549032e)) (q (w 0x2ce003801b84fe 0x1414059836f001d 0x15604a80548167 0xed420c8285041a) (w 0x6c13f852f010e 0x6e003808f0166 0x98c0a180730049 0xc422a81fd0752)))) (q (q (q (w 0x9f419e835f04f6 0x96099807103ce 0xc6047827f0182 0x84c1ee80cd00e9) (w 0x5a039c39305de 0xb40ed853d097e 0x109a016c03d0266 0x27c107821904ee)) (q (w 0x25601e81330412 0x1cc018802d805a 0x1c00d80af0266 0xc6082807b011e) (w 0x72c0cc83790119 0x3c0f7808d8266 0x6c082808f0062 0x1dc03d4031815e))) (q (q (w 0x6c08280070062 0x9540c7401b815e 0x9240d481930012 0xe4c0ab806f04fa) (w 0x18413b84a88063 0x149410c8637084e 0xc4299409f84fe 0x1c40f3809f032e)) (q (w 0xf403b84fb043a 0x9fc2928007011e 0x6c28685390266 0x514315401b820a) (w 0xedc0c882f904a6 0xe4c0ab806502a2 0x1132018c127007e 0x70a01ec45503e2))))) (q (q (q (q (w 0x64142407182ae 0x10542d0839f0832 0x66129863905b6 0x94a038c39300e1) (w 0x82c0c880ef0c56 0x49c01f815700e2 0x1cc0ed8094807f 0x56c0c48017004a)) (q (w 0xcb40138007011e 0x13c427484b704fe 0x1e423540778036 0x76c2bb806100c6) (w 0x137c1c9800b09da 0x76c07684ec80c3 0x65c16d846b03aa 0x13ac09e806080c7))) (q (q (w 0x1c03b84e100c6 0x9fc013832d0312 0x153a030c08f0036 0x76c007847d01d6) (w 0x141400b836f03aa 0xb200bc5410986 0x3c02f827f004a 0x56c00b808f011a)) (q (w 0xcb40138007011e 0x5e030801b04fe 0x24c1ec81dd0229 0x193403f84250832) (w 0x3c1c9800b0a9e 0x3b42a7402586de 0xb6c23e81d503b6 0x3c0128549032e)))) (q (q (q (w 0x96289850506de 0xc403880210529 0x67427f402d824e 0x130400c40318042) (w 0x89432640198412 0xf40e380050032 0xdd4093802d0062 0x10541cf80008033)) (q (w 0x1074129863903d2 0x1c40328191076e 0x32000c36f024e 0x10542d0839f0832) (w 0x534129863905b6 0xa641b784b90002 0x940938019001e 0xcb4013808f002e))) (q (q (w 0x18400d800704fe 0x98c02e805a8003 0x294046800f006e 0x13c413f8027011e) (w 0x5e1518002801b 0xc0ed801f0555 0x13ac0cb82db08d6 0x4003800d002e)) (q (w 0x3613f801b004e 0x153a00bc0df0555 0x21c00583b5051a 0x661c98375005a) (w 0x10409084c30075 0x50400c800f007e 0x7e04580028033 0x8402f804f03f2)))))) (q (q (q (q (q (w 0x6405c808d001e 0x9c003808f02b6 0x50400d827f065a 0x1ea006c00d0002) (w 0x6000800d01ae 0x9f412c81e70065 0x1429a400d80e2 0xcf415b800d0ac2)) (q (w 0x87401e85d506c2 0x1629c812709f6 0x134119829f0a65 0xe8c2cd806506c2) (w 0x12006c1270aca 0x14e400683b7003e 0x23c196800109ce 0x9fc00d8027000e))) (q (q (w 0x411f82348003 0x166c0248216800b 0x4ba003c5650746 0x1252006c001000a) (w 0x11940ea81db01d6 0x6e0cb86190033 0xe4c00d809b0925 0x124413f848f011e)) (q (w 0x28411140218002 0x240d882710052 0x28c009811900a6 0x672009c08301ee) (w 0x72c24982850b5a 0x3dc009811f0082 0x23c010800f02d6 0x124413f848f0932)))) (q (q (q (w 0x1252010c00d0002 0x194005841d0c9a 0x7a005c01b0926 0x3c0b581cb0c16) (w 0x8424380590016 0x12640478393001a 0x122c248827f091e 0x1bc1f7400b8002)) (q (w 0x124c00c80a6801b 0x7408c80f9001a 0x123c241808f023e 0xcb401a80010922) (w 0x36002827f0016 0x23c039813f0025 0xcb4000848b0932 0x34002827f0016))) (q (q (w 0x106401185728033 0x6424a864d03b6 0x1400680a90926 0x123c24c8483011e) (w 0x2c19680010922 0x4097400584fe 0x47c009816a801b 0x413f832d001a)) (q (w 0x120402a816a8027 0x3c00680130242 0x1244005832d000a 0x4245827f011e) (w 0x4842534001820a 0x34c0004005823e 0x3605e80808017 0x4e04b800b0002))))) (q (q (q (q (w 0x40c680c502f1 0x9fc013801101ee 0x28c03480048033 0x6401c8085048e) (w 0x4407b808f0a4a 0x9fc285827f004e 0x3dc04440058026 0x2e00983930016)) (q (w 0x9fc0c6816302cd 0x1f425040118002 0x23c0438043076a 0xf7c09182928033) (w 0x6e04383b500f6 0x4ec008800f0032 0x4002800b01a6 0x6c27340118026))) (q (q (w 0x1400580d30022 0x3400740058002 0x12006c0d306da 0x2440a34005820a) (w 0x40698157016a 0xea400f40118026 0xcb410c80d3082a 0x124c0cb800b090e)) (q (w 0x123c000808f0022 0x11a000c00504fe 0x14408f82e50096 0x1604c80010726) (w 0x80c1b6823f005d 0x14212400b84fe 0x8fc00a822b0c9a 0xdc400180c101a2)))) (q (q (q (w 0x1402002c36d001e 0xf8c20e809d0c9a 0x9bc14781fb000e 0x15c235401186e2) (w 0x42009c0bb003e 0x461b6800f047e 0x44022823f04dd 0xf8a007c36d001e)) (q (w 0x13ec0d98045000e 0x14e428683b909ce 0x2c0018005001e 0x1600680b106e2) (w 0x9c009855f0365 0x99c0ec400784fe 0x140cd80030056 0xe4c056826c800b))) (q (q (w 0xa002c003000a 0x43a005c0750156 0x1b408e800900d6 0x4001800501ee) (w 0xc00282a28003 0x167400940058016 0x40138003033a 0x5c001400984fe)) (q (w 0x36005800108d6 0x5c23e800908ed 0x3402280050006 0x9fc0058001004e) (w 0x14341dc8006800b 0x2c0008003000a 0xc16b80dd00ce 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h7 h15 h16 h31 h39 h55 h59 h61 h64 h79 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2106565 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u34 Z2128 34),Z3683,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z815,Z2446,Z3918,Z815⟩,⟨(R (R Z1285 u81 81) u90 90),(R u127 Z2841 127),Z4061,(R (R Z1285 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3203 u64 64),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u1 Z414 1),Z2218,Z3762,(R u1 Z414 1)⟩,⟨(R u18 Z974 18),(R (R Z2615 u55 55) u59 59),Z3944,(R u18 Z974 18)⟩,⟨Z1395,Z2912,Z4099,Z1395⟩,⟨(R (R Z1794 u97 97) u103 103),Z3328,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R u15 Z524 15),Z2258,Z3830,(R u15 Z524 15)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2671,Z4009,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1447,Z2969,Z4149,Z1447⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3495,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩,⟨⟨(R u15 Z621 15),(R (R u109 Z2327 109) u125 125),Z3875,(R u15 Z621 15)⟩,⟨(R u86 Z1212 86),(R (R u117 Z2748 117) u125 125),Z4035,(R u86 Z1212 86)⟩,⟨(R u86 Z1534 86),(R (R Z3096 u59 59) u64 64),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2053,Z3615,Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z2145 98),Z3703,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3924,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1305 18),Z2859,Z4065,(R u18 Z1305 18)⟩,⟨(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2223,Z3773,(R u65 Z443 65)⟩,⟨Z1023,Z2624,(R Z3952 u112 112),Z1023⟩,⟨Z1406,Z2922,Z4118,Z1406⟩,⟨(R u34 Z1813 34),Z3339,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z542,(R Z2271 u112 112),Z3849,Z542⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2690,(R Z4018 u23 23),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1481,Z2992,Z4156,Z1481⟩,⟨(R u34 Z1916 34),Z3505,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R u109 Z654 109),Z2342,(R (R Z3900 u8 8) u23 23),(R u109 Z654 109)⟩,⟨(R u86 Z1223 86),Z2753,Z4042,(R u86 Z1223 86)⟩,⟨(R u86 Z1541 86),(R (R Z3120 u123 123) u128 128),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2068,Z3619,Z2068,Z2068⟩⟩⟩,⟨⟨⟨Z185,(R u98 Z2160 98),Z3721,Z185⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u117 Z2525 117),(R Z3931 u112 112),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2884 u55 55) u64 64),Z4076,(R (R Z1364 u31 31) u59 59)⟩,⟨Z1746,(R Z3229 u128 128),Z1746,Z1746⟩⟩,⟨⟨Z498,Z2230,Z3789,Z498⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z2642 u123 123),Z3959,(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1412,Z2947,Z4123,Z1412⟩,⟨(R u98 Z1829 98),Z3449,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z558,(R u109 Z2307 109),Z3861,Z558⟩,⟨(R Z1178 u71 71),(R u117 Z2727 117),(R (R Z4025 u23 23) u112 112),(R Z1178 u71 71)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3015 u90 90) u114 114),Z4164,(R (R Z1499 u95 95) u125 125)⟩,⟨(R u39 (R u7 Z1965 7) 39),Z3572,(R u39 (R u7 Z1965 7) 39),(R u39 (R u7 Z1965 7) 39)⟩⟩,⟨⟨Z677,(R u109 Z2361 109),(R Z3904 u8 8),Z677⟩,⟨Z1248,(R u117 Z2782 117),Z4048,Z1248⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2096 109),Z3637,(R u109 Z2096 109),(R u109 Z2096 109)⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z2195 u47 47) u59 59),Z3758,(R u86 Z287 86)⟩,⟨Z961,(R u34 (R u18 Z2560 18) 34),Z3938,Z961⟩,⟨(R (R Z1390 u95 95) u123 123),Z2908,(R Z4085 u112 112),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1780,Z3318,Z1780,Z1780⟩⟩,⟨⟨Z516,Z2242,Z3817,Z516⟩,⟨Z1063,Z2652,Z3985,Z1063⟩,⟨Z1439,(R (R Z2961 u123 123) u125 125),(R Z4139 u112 112),Z1439⟩,⟨(R u98 Z1839 98),Z3465,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z613,(R u109 Z2320 109),Z3868,Z613⟩,⟨Z1182,(R u117 Z2736 117),(R Z4031 u23 23),Z1182⟩,⟨Z1516,Z3091,Z1516,Z1516⟩,⟨(R u39 Z2016 39),Z3579,(R u39 Z2016 39),(R u39 Z2016 39)⟩⟩,⟨⟨Z723,Z2374,(R Z3914 u8 8),Z723⟩,⟨Z1277,(R u117 (R u86 Z2789 86) 117),Z4054,Z1277⟩,⟨(R (R Z1656 u95 95) u128 128),(R u61 Z3184 61),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨(R Z2114 u97 97),Z3665,(R Z2114 u97 97),(R Z2114 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z2132 34),Z3684,(R u65 Z24 65)⟩,⟨Z817,(R (R Z2456 u47 47) u64 64),Z3920,Z817⟩,⟨(R (R Z1286 u81 81) u90 90),(R u127 (R u117 Z2843 117) 127),Z4062,(R (R Z1286 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3220,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2219 u123 123),Z3763,(R u1 Z421 1)⟩,⟨(R u18 Z981 18),(R (R Z2616 u55 55) u59 59),Z3945,(R u18 Z981 18)⟩,⟨Z1400,(R u61 Z2917 61),Z4101,Z1400⟩,⟨(R (R Z1795 u97 97) u103 103),Z3333,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨(R u15 Z525 15),Z2259,Z3831,(R u15 Z525 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2678,Z4013,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u61 Z1457 61),Z2977,Z4151,(R u61 Z1457 61)⟩,⟨Z1905,Z3496,Z1905,Z1905⟩⟩,⟨⟨(R u15 Z630 15),(R (R u109 Z2328 109) u125 125),Z3881,(R u15 Z630 15)⟩,⟨Z1216,(R (R u117 Z2750 117) u125 125),Z4036,Z1216⟩,⟨(R u86 Z1535 86),Z3112,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2056,Z3616,Z2056,Z2056⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2151 98),Z3706,(R u65 Z128 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2461 u16 16) u64 64),Z3925,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1306 18),Z2878,Z4068,(R u18 Z1306 18)⟩,⟨(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2224,Z3774,(R u65 Z446 65)⟩,⟨(R (R (R (R Z1046 u5 5) u22 22) u23 23) u53 53),Z2633,Z3953,(R (R (R (R Z1046 u5 5) u22 22) u23 23) u53 53)⟩,⟨Z1407,(R u61 Z2931 61),Z4120,Z1407⟩,⟨(R u98 Z1826 98),Z3437,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z546,(R u109 Z2303 109),Z3854,Z546⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2696 u84 84) u114 114),(R Z4019 u23 23),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2994,Z4157,(R (R Z1495 u95 95) u125 125)⟩,⟨(R u34 Z1922 34),Z3506,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R u109 Z663 109),Z2343,(R Z3901 u8 8),(R u109 Z663 109)⟩,⟨(R u86 Z1224 86),Z2767,Z4044,(R u86 Z1224 86)⟩,⟨Z1542,(R (R Z3122 u123 123) u128 128),Z1542,Z1542⟩,⟨Z2080,Z3620,Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2170,Z3722,(R u65 Z237 65)⟩,⟨Z917,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3934,Z917⟩,⟨(R (R Z1366 u31 31) u59 59),Z2904,Z4077,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u39 Z1751 39),(R u127 Z3260 127),(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2233,Z3791,(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1057 86),(R Z2645 u123 123),Z3960,(R u86 Z1057 86)⟩,⟨Z1413,Z2948,(R Z4135 u112 112),Z1413⟩,⟨(R u98 Z1836 98),Z3452,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R Z560 u79 79),(R u109 Z2313 109),Z3863,(R Z560 u79 79)⟩,⟨(R (R Z1179 u71 71) u95 95),(R u117 Z2729 117),(R Z4026 u23 23),(R (R Z1179 u71 71) u95 95)⟩,⟨Z1500,(R (R Z3016 u90 90) u114 114),Z4165,Z1500⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3575,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩,⟨⟨Z681,(R u109 Z2363 109),(R Z3907 u8 8),Z681⟩,⟨Z1260,(R u117 (R u86 Z2783 86) 117),Z4049,Z1260⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2102 109),Z3639,(R u109 Z2102 109),(R u109 Z2102 109)⟩⟩⟩,⟨⟨⟨(R Z400 u71 71),(R (R Z2196 u47 47) u59 59),Z3759,(R Z400 u71 71)⟩,⟨Z962,(R u34 (R u18 Z2561 18) 34),Z3939,Z962⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2909 u128 128),Z4091,(R (R Z1392 u95 95) u123 123)⟩,⟨Z1781,Z3321,Z1781,Z1781⟩⟩,⟨⟨(R u15 Z518 15),Z2252,Z3823,(R u15 Z518 15)⟩,⟨(R u117 Z1064 117),Z2653,Z3987,(R u117 Z1064 117)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z2964 u123 123) u125 125),(R Z4140 u112 112),(R (R Z1441 u84 84) u90 90)⟩,⟨Z1852,Z3467,Z1852,Z1852⟩⟩,⟨⟨Z615,(R (R u109 Z2323 109) u125 125),Z3871,Z615⟩,⟨Z1200,(R u117 Z2738 117),(R Z4032 u23 23),Z1200⟩,⟨(R u86 Z1528 86),(R (R Z3092 u59 59) u64 64),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u39 Z2019 39),Z3589,(R u39 Z2019 39),(R u39 Z2019 39)⟩⟩,⟨⟨(R u15 (R u7 Z735 7) 15),Z2375,(R Z3915 u8 8),(R u15 (R u7 Z735 7) 15)⟩,⟨Z1280,(R u86 Z2794 86),(R Z4056 u112 112),Z1280⟩,⟨(R (R Z1657 u95 95) u128 128),(R u61 Z3185 61),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2117,Z3668,Z2117,Z2117⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z2135 34),Z3686,(R u65 Z25 65)⟩,⟨Z820,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3922 u23 23),Z820⟩,⟨(R u18 Z1297 18),(R u127 (R u117 Z2847 117) 127),Z4063,(R u18 Z1297 18)⟩,⟨(R u34 Z1723 34),Z3222,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u1 Z424 1),(R Z2221 u123 123),Z3764,(R u1 Z424 1)⟩,⟨(R u18 Z982 18),(R (R Z2619 u55 55) u59 59),Z3947,(R u18 Z982 18)⟩,⟨Z1401,(R u61 Z2918 61),(R Z4115 u112 112),Z1401⟩,⟨Z1799,Z3335,Z1799,Z1799⟩⟩,⟨⟨(R u15 Z531 15),Z2265,Z3832,(R u15 Z531 15)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2679,Z4015,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u61 Z1466 61),Z2978,Z4154,(R u61 Z1466 61)⟩,⟨(R u34 Z1910 34),Z3498,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z2329,(R Z3895 u8 8),(R (R Z643 u5 5) u45 45)⟩,⟨Z1217,(R (R u117 Z2751 117) u125 125),Z4039,Z1217⟩,⟨Z1536,(R (R Z3118 u123 123) u128 128),Z1536,Z1536⟩,⟨(R (R Z2059 u103 103) u112 112),Z3617,(R (R Z2059 u103 103) u112 112),(R (R Z2059 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2154 98),Z3716,(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2488,Z3926,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1341,(R (R Z2880 u55 55) u64 64),(R Z4070 u112 112),Z1341⟩,⟨(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2228,Z3784,(R u65 Z449 65)⟩,⟨(R u86 Z1051 86),Z2636,Z3957,(R u86 Z1051 86)⟩,⟨Z1410,(R Z2936 u59 59),Z4121,Z1410⟩,⟨(R u98 Z1827 98),Z3439,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z547,(R u109 Z2304 109),Z3858,Z547⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2697 u84 84) u114 114),(R Z4020 u23 23),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2997,Z4162,(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3524,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u109 Z664 109),Z2344,(R Z3902 u8 8),(R u109 Z664 109)⟩,⟨Z1228,(R (R Z2778 u22 22) u53 53),Z4046,Z1228⟩,⟨(R u86 Z1546 86),(R u63 (R u61 Z3125 61) 63),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2089 u45 45),Z3632,(R Z2089 u45 45),(R Z2089 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z2191 u47 47) u59 59),Z3724,(R u65 Z238 65)⟩,⟨(R (R Z938 u3 3) u23 23),(R u34 (R u18 Z2551 18) 34),Z3936,(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2906 u128 128),Z4078,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u39 Z1752 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩,⟨⟨Z512,Z2235,Z3799,Z512⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2646 u123 123),(R Z3981 u23 23),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1426,(R (R Z2959 u123 123) u125 125),(R Z4137 u112 112),Z1426⟩,⟨(R u98 Z1837 98),Z3460,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R Z588 u16 16),(R u109 Z2315 109),Z3864,(R Z588 u16 16)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u117 Z2732 117),(R Z4028 u23 23),(R (R Z1180 u71 71) u95 95)⟩,⟨Z1501,(R (R Z3017 u90 90) u114 114),Z4166,Z1501⟩,⟨Z2011,Z3577,Z2011,Z2011⟩⟩,⟨⟨(R Z694 u16 16),(R u109 Z2364 109),(R (R Z3909 u8 8) u112 112),(R Z694 u16 16)⟩,⟨Z1273,(R u117 Z2787 117),Z4050,Z1273⟩,⟨(R (R Z1654 u95 95) u128 128),Z3177,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u109 Z2103 109),Z3641,(R u109 Z2103 109),(R u109 Z2103 109)⟩⟩⟩,⟨⟨⟨Z406,Z2198,Z3760,Z406⟩,⟨Z963,Z2594,Z3941,Z963⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2910 u128 128),Z4095,(R (R Z1393 u95 95) u123 123)⟩,⟨Z1782,Z3325,Z1782,Z1782⟩⟩,⟨⟨(R u15 Z519 15),Z2253,Z3826,(R u15 Z519 15)⟩,⟨(R u117 Z1065 117),Z2654,Z3995,(R u117 Z1065 117)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2965,Z4141,(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R Z1877 u5 5) u45 45) u53 53),Z3488,(R (R (R Z1877 u5 5) u45 45) u53 53),(R (R (R Z1877 u5 5) u45 45) u53 53)⟩⟩,⟨⟨Z618,(R (R u109 Z2325 109) u125 125),Z3873,Z618⟩,⟨(R u86 Z1210 86),(R u117 Z2745 117),(R Z4033 u23 23),(R u86 Z1210 86)⟩,⟨Z1529,(R (R Z3093 u59 59) u64 64),Z1529,Z1529⟩,⟨Z2025,Z3613,Z2025,Z2025⟩⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R Z2381 u112 112),(R Z3916 u8 8),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u127 (R u117 Z2834 117) 127),Z4057,(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u61 Z3187 61),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨(R u34 Z2122 34),Z3670,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u34 Z2137 34),Z3688,(R u65 Z28 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3923,(R (R Z827 u79 79) u112 112)⟩,⟨(R u18 Z1303 18),(R u127 Z2850 127),Z4064,(R u18 Z1303 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3223,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2222 u123 123),Z3765,(R u65 Z440 65)⟩,⟨(R u18 Z983 18),(R (R Z2620 u55 55) u59 59),Z3950,(R u18 Z983 18)⟩,⟨Z1404,(R u61 Z2919 61),Z4116,Z1404⟩,⟨(R u34 Z1812 34),Z3337,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z541,Z2269,Z3833,Z541⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2681,(R Z4017 u23 23),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R Z1468 u31 31),Z2990,Z4155,(R Z1468 u31 31)⟩,⟨(R u34 Z1911 34),Z3500,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u109 Z653 109),Z2341,(R Z3898 u8 8),(R u109 Z653 109)⟩,⟨Z1218,(R (R u117 Z2752 117) u125 125),(R Z4041 u112 112),Z1218⟩,⟨(R u86 Z1540 86),(R (R Z3119 u123 123) u128 128),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2064,Z3618,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2157 98),Z3719,(R u65 Z130 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2513 u53 53),Z3929,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),Z4075,(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3227 u125 125) u128 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z452 65),Z2229,Z3787,(R u65 Z452 65)⟩,⟨(R u86 Z1052 86),(R Z2641 u123 123),Z3958,(R u86 Z1052 86)⟩,⟨Z1411,Z2946,Z4122,Z1411⟩,⟨(R u98 Z1828 98),Z3445,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z554,(R u109 Z2306 109),Z3860,Z554⟩,⟨(R Z1177 u95 95),(R (R Z2699 u84 84) u114 114),(R Z4023 u23 23),(R Z1177 u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3003,Z4163,(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z1942 98),Z3561,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R Z665 u79 79),Z2345,(R Z3903 u8 8),(R Z665 u79 79)⟩,⟨Z1235,(R u117 Z2781 117),Z4047,Z1235⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u61 Z3128 61) 63),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2091 109),Z3635,(R u109 Z2091 109),(R u109 Z2091 109)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z2193 u47 47) u59 59),Z3756,(R u65 Z239 65)⟩,⟨Z960,(R u34 (R u18 Z2557 18) 34),Z3937,Z960⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2907 u128 128),Z4081,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u39 Z1763 39),Z3317,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u15 Z513 15),Z2240,Z3813,(R u15 Z513 15)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2647,Z3983,(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1430,(R (R Z2960 u123 123) u125 125),(R Z4138 u112 112),Z1430⟩,⟨(R u98 Z1838 98),Z3463,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R Z590 u16 16),(R u109 Z2317 109),Z3866,(R Z590 u16 16)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u117 Z2733 117),(R Z4030 u23 23),(R (R Z1181 u71 71) u95 95)⟩,⟨Z1503,Z3071,Z4167,Z1503⟩,⟨(R u39 Z2014 39),Z3578,(R u39 Z2014 39),(R u39 Z2014 39)⟩⟩,⟨⟨Z722,(R u109 Z2365 109),(R Z3912 u8 8),Z722⟩,⟨Z1274,(R u117 (R u86 Z2788 86) 117),Z4051,Z1274⟩,⟨(R (R Z1655 u95 95) u128 128),(R u61 Z3183 61),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u109 Z2109 109),Z3661,(R u109 Z2109 109),(R u109 Z2109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z2217 u123 123),Z3761,(R u1 Z411 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z2604,(R Z3943 u23 23),(R (R Z964 u81 81) u84 84)⟩,⟨Z1394,(R Z2911 u128 128),Z4097,Z1394⟩,⟨Z1792,Z3327,Z1792,Z1792⟩⟩,⟨⟨Z522,Z2257,Z3829,Z522⟩,⟨(R u117 Z1069 117),Z2665,Z4005,(R u117 Z1069 117)⟩,⟨(R (R Z1446 u84 84) u90 90),Z2966,Z4147,(R (R Z1446 u84 84) u90 90)⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3489,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩,⟨⟨(R u15 Z619 15),(R (R u109 Z2326 109) u125 125),Z3874,(R u15 Z619 15)⟩,⟨(R u86 Z1211 86),(R (R u117 Z2747 117) u125 125),Z4034,(R u86 Z1211 86)⟩,⟨Z1530,(R (R Z3094 u59 59) u64 64),Z1530,Z1530⟩,⟨Z2028,Z3614,Z2028,Z2028⟩⟩,⟨⟨Z814,(R u127 (R u109 Z2420 109) 127),(R Z3917 u8 8),Z814⟩,⟨(R (R Z1283 u81 81) u90 90),(R u127 Z2837 127),Z4059,(R (R Z1283 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3194,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u34 Z2125 34),Z3680,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
