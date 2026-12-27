import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2541410 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106114751766673) (lf 729161) (lf 3473695)) (node (lf 95667109314694) (lf 66524279136297) (lf 1612345848116068390) (lf 3342691)) (node (lf 10805813403) (lf 1630279) (lf 132507057873101) (lf 105564793733166)) (node (lf 58827026554891) (lf 132505178546321) (lf 139104664576213) (lf 133057014022256))) (node (node (lf 11208351879) (lf 63225878454323) (lf 999920078253867210) (lf 3522863)) (node (lf 10403111059) (lf 1116998273120780456) (lf 1908841) (lf 3506545)) (node (lf 1417385) (lf 14564270279) (lf 16040911023) (lf 1523770)) (node (lf 1053944578930204810) (lf 133605361361107) (lf 136905574121688) (lf 1053944578930204810))) (node (node (lf 2885902347) (lf 837769598330101906) (lf 139103053766869) (lf 3522881)) (node (lf 5838659591) (lf 16980123835) (lf 132506789159081) (lf 3359103)) (node (lf 127005875314855) (lf 129206375243915) (lf 1085498367650955440) (lf 136352327729216)) (node (lf 26941189349391) (lf 14832836821) (lf 1958111) (lf 26941189349391))) (node (node (lf 95118293082253) (lf 1396146674501730326) (lf 193522637176920) (lf 3342675)) (node (lf 6107389979) (lf 1135012671697289372) (lf 131407411765419) (lf 131951059927056)) (node (lf 12416524455) (lf 14832738507) (lf 134156727894194) (lf 138552827412566)) (node (lf 62125695688749) (lf 122609976631447) (lf 3293443) (lf 62125695688749)))) (node (node (node (lf 9799024774) (lf 132504104607913) (lf 119311374647496) (lf 3227941)) (node (lf 7674566190327676371080) (lf 4362543145) (lf 128108608643239) (lf 3211625)) (node (lf 14832378013) (lf 1468229558448218118) (lf 130307900154029) (lf 136351119769646)) (node (lf 102816082665643) (lf 50033618231379) (lf 1117027414004367540) (lf 138554706460786))) (node (node (lf 13356032135) (lf 63225610002451) (lf 999919527894007962) (lf 3506487)) (node (lf 14161240211) (lf 172627285393450) (lf 66527500755017) (lf 3309941)) (node (lf 1368103) (lf 15638077641) (lf 62129722695729) (lf 128655343566906)) (node (lf 7315234829) (lf 133605361344659) (lf 136904768684216) (lf 7315234829))) (node (node (lf 10403045515) (lf 3825639475) (lf 139103053766813) (lf 3227973)) (node (lf 100065692762246) (lf 16980074669) (lf 1117024664621220008) (lf 3473791)) (node (lf 127005875298439) (lf 128656552321162) (lf 64329148555315) (lf 1884262)) (node (lf 1360113478899417102) (lf 48934106587159) (lf 1056893) (lf 1360113478899417102))) (node (node (lf 918828892453707914) (lf 101717107859607) (lf 63229100089443) (lf 3359067)) (node (lf 102814874558603) (lf 1441222253865271344) (lf 1071986469458493610) (lf 100066027552796)) (node (lf 11879653513) (lf 15906513101) (lf 68727597867123) (lf 133055537627226)) (node (lf 62126769446959) (lf 999917878962176150) (lf 3482023) (lf 62126769446959)))) (node (node (node (lf 4764852231) (lf 8855301943827497320616) (lf 1558296054712647754) (lf 3309863)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 131407143526599) (lf 3457387)) (node (lf 19193348118) (lf 117661167575174) (lf 1080994218401956012) (lf 117659958689846)) (node (lf 129205167038635) (lf 50033618214931) (lf 13872528070710125199448) (lf 129205167038635))) (node (node (lf 109960827576454) (lf 102816619602099) (lf 8389369947) (lf 3506491)) (node (lf 188435) (lf 12550824107) (lf 13282196226605859799080) (lf 3424633)) (node (lf 56628003266567) (lf 15638012041) (lf 13577380161132188991536) (lf 138550948364346)) (node (lf 1450157) (lf 5973385299) (lf 1711438235534524524) (lf 1450157))) (node (node (lf 13624369291) (lf 16443154611) (lf 995415378645057692) (lf 3211591)) (node (lf 1946378251) (lf 12953428125) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 1035927981128999046) (lf 6241755211) (lf 1666395641519816754) (lf 2031736)) (node (lf 131403519221927) (lf 1540279456911376406) (lf 8658034753) (lf 131403519221927))) (node (node (lf 3154239499) (lf 101167352037526) (lf 16242229475) (lf 3342685)) (node (lf 120409073868939) (lf 12953526449) (lf 68727060930667) (lf 117658213859356)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 68727597867093) (lf 131956831289446)) (node (lf 62126769446929) (lf 1777753) (lf 3244301) (lf 62126769446929)))) (node (node (node (lf 10134560903) (lf 8855301943827363070096) (lf 121510733439179) (lf 3326251)) (node (lf 5570224147) (lf 136902151184565) (lf 1071984270166999206) (lf 3285391)) (node (lf 10805805200) (lf 5973286983) (lf 16175194343) (lf 131953610063926)) (node (lf 129204361715851) (lf 12470512451469814947858) (lf 136905641238745) (lf 129204361715851))) (node (node (lf 2885787659) (lf 102816619585683) (lf 6241820701) (lf 3408193)) (node (lf 5838921751) (lf 102816283967642) (lf 136904835915977) (lf 3375485)) (node (lf 100617059377319) (lf 1486237360156401674) (lf 132507192074417) (lf 126456722931776)) (node (lf 1941677) (lf 7852433429) (lf 16980549853) (lf 1941677))) (node (node (lf 86321394720907) (lf 1499191) (lf 14967070935) (lf 3342667)) (node (lf 3959644179) (lf 16979959965) (lf 130307900334283) (lf 117657408552976)) (node (lf 3825606697) (lf 5436448781) (lf 134706483716275) (lf 128657222615126)) (node (lf 1071953480082833550) (lf 122610110881991) (lf 3162371) (lf 1071953480082833550))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 57731273482279) (lf 3440993)) (node (lf 981886983818403978) (lf 1679561) (lf 68726792478765) (lf 131951865233436)) (node (lf 58827026571307) (lf 7583965257) (lf 13724936103172250435636) (lf 131957099724906)) (node (lf 106114751783081) (lf 729175) (lf 3522845) (lf 106114751783081))))) (node (node (node (node (lf 1138823) (lf 132504104607917) (lf 991321) (lf 3490079)) (node (lf 1187857) (lf 8120639543) (lf 1612345298024710182) (lf 3424615)) (node (lf 121506840682651) (lf 56630687899719) (lf 132507057873069) (lf 1425454)) (node (lf 10994520702001000833034) (lf 131955422757064) (lf 139104664576181) (lf 136355548954736))) (node (node (lf 13355835527) (lf 63225475784723) (lf 999920078253867162) (lf 3162419)) (node (lf 12013723795) (lf 1116998273120764072) (lf 66528037642343) (lf 3391859)) (node (lf 1482921) (lf 15638012103) (lf 1080995317913796782) (lf 117660227125306)) (node (lf 1417261) (lf 133605361377491) (lf 136905574121656) (lf 1417261))) (node (node (lf 5033385995) (lf 1089971177462849682) (lf 121510733455517) (lf 3547567)) (node (lf 5838921751) (lf 12550840477) (lf 136904835670185) (lf 3383707)) (node (lf 127004935774343) (lf 129207314768011) (lf 1085497268139327664) (lf 138551351017536)) (node (lf 26941189316623) (lf 16443449557) (lf 1949918) (lf 26941189316623))) (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 193522637176912) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 1135009372759752860) (lf 129207851638955) (lf 133050571571216)) (node (lf 11342766217) (lf 15906480331) (lf 134156727763122) (lf 126458467762266)) (node (lf 35737416622121) (lf 118211661586583) (lf 3326211) (lf 35737416622121)))) (node (node (node (lf 1105927) (lf 132503030800529) (lf 136354006204616) (lf 3260709)) (node (lf 7674638247921714299016) (lf 66524816023593) (lf 131407277777095) (lf 3309929)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 139104396091597) (lf 102266795671606)) (node (lf 96218878664843) (lf 63228026200147) (lf 1135041812513849524) (lf 138555109113976))) (node (node (lf 7305658333200028598407) (lf 11289668611578937106450) (lf 1810525) (lf 3522871)) (node (lf 14161436819) (lf 172627285393434) (lf 66527500754985) (lf 3342709)) (node (lf 56628003282983) (lf 14027399305) (lf 62129722499121) (lf 131953878499386)) (node (lf 11879686315) (lf 981902380739747986) (lf 1121530463204868280) (lf 11879686315))) (node (node (lf 11476787339) (lf 7852204085) (lf 139103053717661) (lf 3293509)) (node (lf 117657878806662) (lf 16980074653) (lf 1925227) (lf 3506559)) (node (lf 819750800968704134) (lf 128657491845258) (lf 64329148424243) (lf 1917034)) (node (lf 1360113478899384334) (lf 47834326425623) (lf 8658067521) (lf 1360113478899384334))) (node (node (lf 1171471) (lf 100617327796375) (lf 194621209395299) (lf 3391835)) (node (lf 120407060603019) (lf 175930450911288) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 15637815465) (lf 15906611405) (lf 66528306159669) (lf 136354072559706)) (node (lf 62125695688721) (lf 972895731106496662) (lf 3514795) (lf 62125695688721)))) (node (node (node (lf 4764917767) (lf 8855234388183685070992) (lf 1558296054712647706) (lf 3162411)) (node (lf 1543675923) (lf 106115288719529) (lf 131407143526567) (lf 3178861)) (node (lf 19193348110) (lf 126457260597382) (lf 1135037413930401964) (lf 119858981978166)) (node (lf 129204227498123) (lf 63227757748243) (lf 13872528070710125199416) (lf 129204227498123))) (node (node (lf 109962438189190) (lf 100617462112403) (lf 6241869853) (lf 3522875)) (node (lf 188423) (lf 12550824091) (lf 136905372803303) (lf 3449251)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 1572928)) (node (lf 11879686285) (lf 6241820755) (lf 1711438235534524508) (lf 11879686285))) (node (node (lf 13624500363) (lf 1515701) (lf 1135028616763703452) (lf 3342663)) (node (lf 3959660571) (lf 16980123821) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 1384489) (lf 7315497035) (lf 1666395641519685682) (lf 2064508)) (node (lf 792729753094504590) (lf 1540278906820018198) (lf 1056881) (lf 792729753094504590))) (node (node (lf 3154239495) (lf 100617260679318) (lf 16242262243) (lf 3318163)) (node (lf 837755303000948874) (lf 106115221553312) (lf 62129722712141) (lf 119857237147676)) (node (lf 8560118009301034123400) (lf 1712209) (lf 68727597867061) (lf 133056342933606)) (node (lf 106114751783085) (lf 5973401685) (lf 3244303) (lf 106114751783085)))) (node (node (node (lf 11208302727) (lf 1466419) (lf 121510733439131) (lf 3359023)) (node (lf 3422773267) (lf 136902151184553) (lf 1044962122311188646) (lf 3375473)) (node (lf 12886220956) (lf 7047028807) (lf 16175194287) (lf 136351656640566)) (node (lf 129205167022219) (lf 12470512453668838203410) (lf 136905641238713) (lf 129205167022219))) (node (node (lf 1812062219) (lf 133603213631667) (lf 8389369933) (lf 3440961)) (node (lf 3691175955) (lf 12953542837) (lf 136904835915945) (lf 3391869)) (node (lf 96218610196615) (lf 1486246156249423882) (lf 1085498367919587536) (lf 128655746220096)) (node (lf 15906218125) (lf 14564368595) (lf 16980484317) (lf 15906218125))) (node (node (lf 95117487743115) (lf 31339772796967) (lf 14967062742) (lf 3162451)) (node (lf 6107127827) (lf 864793395117523100) (lf 130307900334251) (lf 119856431841296)) (node (lf 7046832169) (lf 7315628109) (lf 134706483585203) (lf 131955757547606)) (node (lf 1071952929991475342) (lf 122610110881943) (lf 3187075) (lf 1071952929991475342))) (node (node (lf 79174434898054) (lf 35737953558569) (lf 56631493189671) (lf 3490145)) (node (lf 981886983751221386) (lf 1745097) (lf 13429734148749316948012) (lf 133051376877596)) (node (lf 58827831877675) (lf 5436416017) (lf 139104933028083) (lf 133056611369066)) (node (lf 97318524493969) (lf 8120901719) (lf 3359007) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 132503030833297) (lf 136903762043093) (lf 3522847)) (node (lf 114909770817679) (lf 4362543157) (lf 131407277777123) (lf 3457383)) (node (lf 14832345243) (lf 56630687883271) (lf 139104127639757) (lf 119858445107246)) (node (lf 10994736874783114616842) (lf 114912656949392) (lf 139104933028053) (lf 138554572243056))) (node (node (lf 11208417415) (lf 32439284424723) (lf 999920078253801626) (lf 3309875)) (node (lf 14161207443) (lf 1531963) (lf 62129454243913) (lf 3424627)) (node (lf 1482925) (lf 13490512009) (lf 1974385) (lf 119859250413626)) (node (lf 3288703019) (lf 120410953375891) (lf 136905573990584) (lf 3288703019))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 139103053766861) (lf 3178821)) (node (lf 118209782145171) (lf 16980074677) (lf 1080992019110232232) (lf 3408255)) (node (lf 100617059360903) (lf 128657491853515) (lf 1990771) (lf 1753174)) (node (lf 25841409253391) (lf 16443482325) (lf 8658067577) (lf 25841409253391))) (node (node (lf 112711552966797) (lf 101717107957927) (lf 193522637144144) (lf 3424599)) (node (lf 102814874558611) (lf 1135012671294636188) (lf 1071986469458690250) (lf 136349106503696)) (node (lf 15637749927) (lf 13758980237) (lf 133605831098546) (lf 128657491050586)) (node (lf 62125695688745) (lf 122609976533143) (lf 3350935) (lf 62125695688745)))) (node (node (node (lf 1543626759) (lf 132504104607889) (lf 1794139) (lf 3309861)) (node (lf 7674638256168252850316) (lf 8120705081) (lf 131407277777063) (lf 3342697)) (node (lf 1812127759) (lf 118210990497927) (lf 139104396091565) (lf 105565330604086)) (node (lf 129204361732267) (lf 63227623530515) (lf 1135043461982617780) (lf 129204361732267))) (node (node (lf 110512261111943) (lf 11289920813158069854226) (lf 6241869909) (lf 3359035)) (node (lf 116560313360530) (lf 172627285327898) (lf 66528037642313) (lf 3252619)) (node (lf 56628540153895) (lf 15638143177) (lf 62129454063665) (lf 133053390143546)) (node (lf 1417387) (lf 1089988771796639890) (lf 2072701) (lf 1417387))) (node (node (lf 13624270987) (lf 12416622771) (lf 139103053652125) (lf 3342661)) (node (lf 1269787) (lf 12953493661) (lf 59930565173323) (lf 3539327)) (node (lf 1035927981531660455) (lf 1679437) (lf 63228563054643) (lf 1966192)) (node (lf 1360112928808026126) (lf 1540279456911474758) (lf 8658034801) (lf 1360112928808026126))) (node (node (lf 1140973575) (lf 101167352135846) (lf 133606435250403) (lf 3490139)) (node (lf 120409073885339) (lf 175930450911280) (lf 1071985919098699946) (lf 105563585773596)) (node (lf 12416524425) (lf 14832738445) (lf 68727329415253) (lf 138553095848026)) (node (lf 62126769446957) (lf 999917878962077846) (lf 3547567) (lf 62126769446957)))) (node (node (node (lf 4765048839) (lf 8855301943827497320592) (lf 1558296054712582170) (lf 3244331)) (node (lf 1812127763) (lf 136902151184567) (lf 131407143297191) (lf 3244397)) (node (lf 19193315342) (lf 1646665) (lf 1135039063399170220) (lf 126456051843126)) (node (lf 102816082649227) (lf 63228026183699) (lf 13872528070710125068344) (lf 102816082649227))) (node (node (lf 1138699) (lf 133602945179827) (lf 68725718605853) (lf 3350935)) (node (lf 450583) (lf 12550758555) (lf 132506789404873) (lf 3187075)) (node (lf 10847144907794660253702) (lf 1663051) (lf 13577380161131920359472) (lf 117660629778496)) (node (lf 15906250925) (lf 7852433491) (lf 1711438235534458972) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 1135028616763637916) (lf 3195211)) (node (lf 6107144219) (lf 16980123805) (lf 1630361895557480490) (lf 105562780467216)) (node (lf 3825541159) (lf 6241787981) (lf 1666395090623021106) (lf 119861129461846)) (node (lf 1071953480082866342) (lf 122610110882003) (lf 8657969217) (lf 1071953480082866342))) (node (node (lf 9961448974183116652550) (lf 1515577) (lf 1892455) (lf 3375457)) (node (lf 981870491076804746) (lf 696397) (lf 62129722712109) (lf 126454307012636)) (node (lf 1400875) (lf 7583965261) (lf 13724918087124272185396) (lf 136354877866086)) (node (lf 97318524526737) (lf 5973401673) (lf 3244315) (lf 97318524526737)))) (node (node (node (lf 13355786375) (lf 32439284441139) (lf 122610245066955) (lf 3408175)) (node (lf 5570256915) (lf 864792845495992488) (lf 1071984270166769830) (lf 3457393)) (node (lf 12886220944) (lf 5973352521) (lf 16040943847) (lf 138550679928886)) (node (lf 837765199746654346) (lf 120410953392339) (lf 136905641107641) (lf 837765199746654346))) (node (node (lf 2885804043) (lf 133602945163411) (lf 8389369885) (lf 3473729)) (node (lf 5838659603) (lf 12953542829) (lf 136905372803273) (lf 3416479)) (node (lf 127005338443943) (lf 129207314784459) (lf 1085498367919587504) (lf 131954281152576)) (node (lf 1433647) (lf 14832804051) (lf 139104597410012) (lf 1433647))) (node (node (lf 95118293049483) (lf 1396146674501828646) (lf 6241853521) (lf 3277139)) (node (lf 3959644171) (lf 1135012671697354924) (lf 131407411962059) (lf 126453501706256)) (node (lf 7046897705) (lf 7315496973) (lf 133605898215603) (lf 133055269191766)) (node (lf 1450033) (lf 119311441649815) (lf 3227907) (lf 1450033))) (node (node (lf 95667176464522) (lf 4362543159) (lf 1612345848116297798) (lf 3514795)) (node (lf 1279072873654468628) (lf 1745101) (lf 13429788193594314162220) (lf 136349911810076)) (node (lf 32438747488267) (lf 7583965201) (lf 136905641320661) (lf 136355146301546)) (node (lf 132503030849705) (lf 8120901717) (lf 3408159) (lf 132503030849705))))) (node (node (node (node (lf 1204363) (lf 106114751733905) (lf 136903762043081) (lf 3178789)) (node (lf 6493974569610265067656) (lf 66524816023605) (lf 128108608643271) (lf 3178857)) (node (lf 10805813389) (lf 1468220762355195910) (lf 139104127639725) (lf 131953073193006)) (node (lf 10994736881380184383498) (lf 1728595) (lf 139104933028021) (lf 136355683172466))) (node (node (lf 13355901063) (lf 63225878470707) (lf 990912328639266970) (lf 3424567)) (node (lf 12013756563) (lf 32439015923739) (lf 62129454243881) (lf 3277173)) (node (lf 12081004712) (lf 14564335817) (lf 62129722695761) (lf 126456320278586)) (node (lf 7315267629) (lf 133605092909203) (lf 1121530463204868280) (lf 7315267629))) (node (node (lf 13624254603) (lf 1482805) (lf 121510733389981) (lf 3195205)) (node (lf 118209782145159) (lf 12550774941) (lf 1117020816129196200) (lf 3441023)) (node (lf 127005875364007) (lf 119860459298954) (lf 64329148555347) (lf 1785946)) (node (lf 1360113478899417126) (lf 1761367) (lf 8658067569) (lf 1360113478899417126))) (node (node (lf 918828891648401546) (lf 101717107957911) (lf 1859683) (lf 3490135)) (node (lf 120407060603027) (lf 1581121) (lf 1071986469458690218) (lf 138548129792016)) (node (lf 12416589993) (lf 14832771277) (lf 2007157) (lf 131956025983066)) (node (lf 35737416622097) (lf 999917878962176198) (lf 3449251) (lf 35737416622097)))) (node (node (node (lf 2617368583) (lf 7084346957107568115856) (lf 51133398278171) (lf 3326245)) (node (lf 7674638256168252850312) (lf 106115288719541) (lf 128108608413863) (lf 3391851)) (node (lf 157231907782670) (lf 127008023044231) (lf 132507057627309) (lf 1490998)) (node (lf 102815948431499) (lf 63228026216531) (lf 2039929) (lf 102815948431499))) (node (node (lf 110512261177481) (lf 11289920815357093109778) (lf 6241869901) (lf 3391803)) (node (lf 1237015) (lf 1414162721943142426) (lf 66528037642281) (lf 3375481)) (node (lf 56628540203047) (lf 14564270217) (lf 13577380161132188991568) (lf 136351925076026)) (node (lf 15906218155) (lf 1089990970819895442) (lf 14020102025498824900700) (lf 15906218155))) (node (node (lf 11476885643) (lf 1482931) (lf 1135028616763703500) (lf 3162439)) (node (lf 1946378259) (lf 16980123829) (lf 59930564976683) (lf 95667175669776)) (node (lf 1035923583082487942) (lf 5436448843) (lf 1666395641519816786) (lf 1982578)) (node (lf 97318524510375) (lf 1540279456911474710) (lf 1056889) (lf 97318524510375))) (node (node (lf 3154255887) (lf 101167352135830) (lf 15705358563) (lf 3539291)) (node (lf 120409073868947) (lf 1441222253865271344) (lf 1941613) (lf 1277980)) (node (lf 15637881001) (lf 15906480269) (lf 68727329415221) (lf 128658296356966)) (node (lf 62126769446953) (lf 999917328870719638) (lf 3383707) (lf 62126769446953)))) (node (node (node (lf 9597689991) (lf 8855301943827497287824) (lf 1558295504352788506) (lf 3309867)) (node (lf 3422740499) (lf 136901614297257) (lf 1071984270166999238) (lf 3342701)) (node (lf 106113677893777) (lf 5436416071) (lf 16175194347) (lf 128655075131446)) (node (lf 129205167055019) (lf 12470404365078758055954) (lf 13872528070709319761976) (lf 129205167055019))) (node (node (lf 1006739467) (lf 133603213615283) (lf 8389369941) (lf 3375425)) (node (lf 712727) (lf 102816351084699) (lf 132506789404841) (lf 3219847)) (node (lf 10847144912192706764806) (lf 58829979607051) (lf 132507192074449) (lf 119859653066816)) (node (lf 1417357) (lf 7852499029) (lf 16980549869) (lf 1417357))) (node (node (lf 9887797121270329483274) (lf 2007221) (lf 1135028616360984732) (lf 3244363)) (node (lf 50031738724379) (lf 16980025501) (lf 131407546245323) (lf 1179664)) (node (lf 7046766631) (lf 7315529805) (lf 134706483716307) (lf 126458199326806)) (node (lf 1071953480082866318) (lf 119311441748119) (lf 1056833) (lf 1071953480082866318))) (node (node (lf 96216999387275) (lf 35737953558581) (lf 57731273482311) (lf 3408225)) (node (lf 981886983818403986) (lf 178126521466952) (lf 68726792478797) (lf 128653330300956)) (node (lf 32438747504683) (lf 5436448785) (lf 13724936101522781667380) (lf 138553901154406)) (node (lf 132503030849709) (lf 8120901719) (lf 3490077) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 63225610018867) (lf 120410684874907) (lf 3457327)) (node (lf 12013707411) (lf 1116998273120780468) (lf 1071983720075411622) (lf 3482023)) (node (lf 160532187676712) (lf 14027399367) (lf 16040943791) (lf 105565599039546)) (node (lf 1053937981860438154) (lf 133605092925651) (lf 136904835801273) (lf 1053937981860438154))) (node (node (lf 5033287691) (lf 133603213598867) (lf 105181121517887267174711324) (lf 3506497)) (node (lf 3691175943) (lf 12953542813) (lf 136905372803241) (lf 3539325)) (node (lf 100616656707719) (lf 120410282221707) (lf 1085498367919390896) (lf 133053792796736)) (node (lf 26941189349415) (lf 16443416787) (lf 3129472) (lf 26941189349415))) (node (node (lf 112711552835723) (lf 1396146674501828630) (lf 1585337443753328720) (lf 3293523)) (node (lf 6107127819) (lf 1135012671697354908) (lf 131407411962027) (lf 128652524994576)) (node (lf 11879653543) (lf 14027432139) (lf 134156727894226) (lf 136353804124246)) (node (lf 35737416622125) (lf 122609976631495) (lf 3260675) (lf 35737416622125))) (node (node (lf 95667176464518) (lf 66524816023607) (lf 1612345848116297766) (lf 3539297)) (node (lf 1279072873654468620) (lf 14228750536) (lf 139104396091627) (lf 138548935098396)) (node (lf 58827831894059) (lf 132505178579089) (lf 136905641320629) (lf 138554169589866)) (node (lf 132504104607919) (lf 729173) (lf 3440927) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c023c6c3a307cd 0x1b52380c1eb03e2 0x1b3e38086cf03d2 0x17ea36ac32705fd) (w 0x1c0631b85fb8d86 0x1b0c31b478f8222 0x1e4e38082ec8f23 0x4423cac4030f05)) (q (w 0x1dac397879781c2 0x19062f686408f33 0x180c17785eb0c7d 0x1e7635986b08f37) (w 0xc9c205479f8c76 0x186e361861a8f43 0x119435886b30cf1 0x1642358c5950cf3))) (q (q (w 0x38439347a38946 0x17ec33a47a58ec6 0x16fa3d4c1150f4f 0x1b022f7c5ef0d82) (w 0x16fc33a87ab8d86 0x18b23d7c4650f5b 0x17a4342462d8d86 0x9ba3d8c4830d0b)) (q (w 0x1eac35747b382c2 0x1e8c3dac5bf0f57 0x1ee613a826e8f6f 0x1b523ddc1650991) (w 0x17b430247bd86be 0x1efe0cb81da8c0b 0x13923e0c12f038d 0x186c34d47c38aae)))) (q (q (q (w 0x1f1e0f482ee8f8b 0x1f263b384330df1 0x16fa3e5c2a304dd 0x180c2f586cb8d96) (w 0x187c34f86008f9b 0x1f46057826e8f9f 0x44a3e9c37d08c9 0x5fc0e447d581c2)) (q (w 0x1f6611f80088faf 0x181c311c6b50c45 0x972116c11f045a 0x9542c647db84fe) (w 0x1f7e00d80328fbb 0x1f86014830b029d 0x13a23f1c31f0625 0x7dc28181d7009a))) (q (q (w 0x1f3c08947e5831a 0x1fa605a81148fcf 0x18da3f5c24d0481 0x13fc29d47ed8c5a) (w 0x1fc62bd85628fdf 0x1fce17687010229 0x1fd63a182bf0e61 0x1fd416a82cb0e3d)) (q (w 0x1aec35e86768feb 0x1fe625e85a08fef 0x18fc3fdc67d0cf5 0x189a3ffc4630ffb) (w 0x1e9c23145e78bce 0x1aec35e86388c4f 0x19a636186689003 0x1af431748038cea))))) (q (q (q (q (w 0x22403c5fd100b 0x1ae2404c0e501d2 0x1794326480b8cd2 0x16fa406c60f05ee) (w 0x51c0ea46c78d8e 0x20463fe82ec901f 0x72c409c5e90c3d 0x1c07b48158c7a)) (q (w 0x1e7c2ca40f781f2 0x205e10d82aa81f3 0x199240cc5eb0c51 0x1b0c33146658d66) (w 0x187c34f86c88cc7 0x206e0e5861f8b7e 0x9ca310c5ed0c41 0x111417f481d828e))) (q (q (w 0x20863318674903f 0x180a411c6bd0d75 0x59409345eb8bd6 0x20960f981268c07) (w 0x183a413c64505ed 0x16922f2c11f0bca 0x7e4412460f8af6 0x16a42bf8602904b)) (q (w 0x65400446038b4a 0x20ae0cb84e89053 0x19aa416c57b0ac1 0x15ec2d0482f8d7a) (w 0x175c2e787409063 0x4f425b849c9067 0x2094127826c906b 0x1e443604837828e)))) (q (q (q (w 0x76a3c8c5bf05da 0x128c2404839832a 0x1e6e3cd81149077 0x131a41ec7e30a81) (w 0x20fe29f853d0652 0x210639380d30de9 0x1e0a421c7cd0229 0x1502422c5d30b9e)) (q (w 0x1a72423c327065a 0x6e427448498bd2 0xda428a484b835a 0x213e0bf82ac909b) (w 0xa7e1508123053d 0x1a92150c81505dd 0xda428946a58d66 0xd2240ac5410a7a))) (q (q (w 0x2146211842906c2 0x214e2d9880105d5 0x2156389812f0ec5 0xaaa42bc6af0b2d) (w 0x6b40cf48598fda 0x1ad42ec485b8572 0x47c000860710bb 0x21860bc818110bf)) (q (w 0x1a8a431c4030b29 0x5fc0e646a38d7a 0x1df413f873a90cb 0x176c2ec800090cf) (w 0x176e2b385b08bb3 0x682434c5690aa5 0x1af430e486b8356 0x9f4175461d8c5e)))))) (q (q (q (q (q (w 0x21be1de845690db 0xb8a3f6c7ed0559 0x1c22438c1210246 0x18ca384c72f02fe) (w 0x15a42d945ed8bda 0x218e14188628c67 0x1ae2439c12f0905 0x21de15588758c5a)) (q (w 0x21e6027805109d9 0x21ee025804d09d9 0x139a42bc4a310ad 0x17a431e487d89fe) (w 0x21fe2b385bc8bd3 0x1a72440c17503b5 0x13fc2de45e98bd2 0x207e220881e9107))) (q (q (w 0x13bc43f48858842 0x3bc211487f8a9e 0x1a4634f8690910f 0x22260d681b103ad) (w 0x1622445c15f03ad 0xaaa446c5bd04ae 0x1af4347488f844e 0x22461df83ac8d1f)) (q (w 0xaa2449c32f02e5 0x1f140e448958bda 0x225e097825c8f8b 0x196a44cc1dd0a81) (w 0x1d4a32dc6450d6a 0xc8c0b9489b8ad2 0x79c370489d864a 0x1c1e0de81e90e0e)))) (q (q (q (w 0x1d0244fc4f10b69 0xc8418948a18506 0x22961f783e91147 0x14ca453c3a30851) (w 0x1acc34148a989e2 0x9401483ee8d07 0x22ae1e082fe8d67 0x131a456c3610845)) (q (w 0x22be29d853f02d6 0x22c61e1832f05fd 0x9ca459c1b105b5 0x48415148b58436) (w 0x13ac28e8470916f 0x22ee1de82fe9173 0x16842d482550b15 0x22fe1fd8594917b))) (q (q (w 0x85610b81210429 0x85e39c84690e75 0xa7243fc87f09a1 0x5bc26248c1849a) (w 0x53a461c5a10b4a 0x231e13788c582c2 0x94c17948c984e6 0x442e86449197)) (q (w 0x147c237464585ee 0x89442f485d8a42 0x95c2c6421d843a 0x119c2b042258b72) (w 0x9d425085a2919b 0x2346130847f119f 0x47a469c23b0571 0x6c4179480d901a))))) (q (q (q (q (w 0x235e0ee854291ab 0x16f246cc3c30b79 0x35c37848db8af6 0x130c2d048dd8eaa) (w 0xbe01782fe91bf 0x23862e485d70e85 0x1152408c81108c1 0x1a82229c45305fa)) (q (w 0x8ec13944558cfa 0x238e1e2855e8d43 0xbb21d0c3a10846 0x101c2d0485990b2) (w 0x5bc2d248e58986 0xc841f448e78b42 0x1e9c23048e987de 0x10a2476c11111d7))) (q (q (w 0x2dc08848ad915a 0x23c611d856491df 0x1652479c6bd0bf9 0x15a42cac5bf0f56) (w 0x23d63d684608f57 0x104447bc82f0d89 0x23e62e484310b7e 0x108c21080510691)) (q (w 0x23f60dc812691f7 0x162247fc5cb05d5 0xbaa2c4c2510ab6 0x144a07cc5d101f2) (w 0x159c2c8490186d6 0x82429e49038942 0x241e27884d0920b 0xc9600e83250065)))) (q (q (q (w 0x19aa484c4b30a81 0x10543cb866b91e6 0xe2432248f381c2 0x1b242df43898722) (w 0x240234fc69f0723 0x1b262a0853b036a 0x165a480c0d30221 0x19e625184030cf2)) (q (w 0x24404680170065 0x242e2188414802f 0x1182445c88b03b5 0x1962401c4131006) (w 0x419d85e30c6a 0x196628284e48677 0x158222ac4550cf5 0xde4297467b8476))) (q (q (w 0x2064333490d894a 0x1f34088481984be 0x244621988f4921f 0x23d2489c19b11a5) (w 0x57c0a749158856 0x246636285be922f 0x247635d891b8d7a 0x210a48fc0e1121d)) (q (w 0x10f447a492180d6 0x249621888f49247 0x1aee35d86bd0d89 0xbda35ec91d0b5d) (w 0x20042da464d8c9a 0x199e33e86668d8b 0x1aee2df86bb0b69 0x672493c19b0fb1))))))) (q (q (q (q (q (q (w 0x1b32494c241000e 0x24ae2df82af0bda 0x1b34315c6430c55 0xfa2496c5bf04be) (w 0x1a72497c3e7004e 0xf9a34ec52f0d3e 0x16a234fc92f0626 0x940a74931852e)) (q (w 0x24d6136826f1267 0x9b413781231265 0x24de28b85c29267 0x165a49cc0c30221) (w 0x128c23e47b58f6a 0x24f60b382709277 0x16a249fc29304d9 0x250625d849902c2))) (q (q (w 0x250e2bf82350ac1 0xbda4a2c51d0b85 0x19d423046498c92 0x125c3dd849e928f) (w 0x18be48d862e8f77 0xac4120491b855a 0x252e25985a09293 0xaba4a6c59d04dd)) (q (w 0x19d4231494f81c2 0x1b062df86c10d86 0xfc447a46c38862 0x254e0b284c492a3) (w 0x25562bf82350ac5 0xbda4abc0e10829 0x9442c6464b8c96 0x9c24acc55f0aca)))) (q (q (q (w 0x55c258495b8d66 0xbda0abc47d0906 0x19f4336465b8cb6 0x25761e084208cdb) (w 0x97a4afc0f10851 0x14c1a349618186 0xaaa4b1c4e709ca 0x23dc209462f8c5e)) (q (w 0x6b40ce48f78b7e 0x12cc29d49658562 0x25a6094847e92cf 0x9b24b5c27d05dd) (w 0x16924b6c26f004a 0x58c3ef496f852a 0x229e22c88a68fbf 0x1e8a112c3c50449))) (q (q (w 0x175c23247a38b9a 0x218e2e7886292e3 0x1f4a3f2c51b0fc9 0xbc441b47d38ba6) (w 0x20462eb881085e3 0x233cc5cf0cf1 0x178c00045e18bc2 0x17762ee80008bc7)) (q (w 0x47a000c5df0001 0x182408f45df8c0e 0x1826305811e8c0f 0xbda08fc60d023d) (w 0x1b342df42f78c8e 0x17de33e85f68b7f 0x193a2fcc6430bf1 0x1ad4309460b8d6a))))) (q (q (q (q (w 0x184e35b86548c1b 0x177217bc6b705ed 0x1ab430345dd8d5a 0x190e35686488c0f) (w 0x1822000c6990001 0x19cc32f46098d32 0x178633985e08c8f 0x1862324c6730c95)) (q (w 0x18d42f146198c6a 0x16261df85888bc7 0x1b0a31ac5c91249 0x131c2a0464b8b92) (w 0x193e28981b50242 0x158232ac2670fd5 0x197e2af83ab0156 0x14fa339c82f1231))) (q (q (w 0x12ac406467d86d6 0x29446446998952 0x2a442d46ad800a 0x17bc31b46b5800e) (w 0x14ce2f485328d6f 0x238a312c5e10c49 0xefc2b246c3877a 0x14642e146cd8ac2)) (q (w 0x14460dc8510906f 0x238e06080bd0bc5 0x15f44a54925822a 0x25d635b82ee92e7) (w 0xeaa362c6c505d9 0x14cc1764977814a 0xbbc3cf85968a67 0x25ee1c3856292f3)))) (q (q (q (w 0x86c466497d8436 0x25fe3398414919b 0x1ee2364c4b30d91 0x77436249818436) (w 0x12cc29d854109de 0x31406380088d8b 0x26160af826c9307 0xf3c06683870845)) (q (w 0x17ac33380b711de 0x8ec42d49878d96 0x262618783ee90b7 0x49a4c5c91d0b65) (w 0xbaa4c6c2990536 0x2bc48746b78d6e 0x13b40d78514931f 0x264e05c83ce9323))) (q (q (w 0x1f424cac0210011 0x159c2a749978436 0x266e27f89629333 0x84e17981b10425) (w 0xc224cec21b0aa1 0x4424cfc5e30ca6 0x14442de49a1819a 0x16f24d1c5850a23)) (q (w 0xe1c1f449a58b0a 0x9d42b385a4934f 0x17a429a49a98b66 0x10d420949ab85de) (w 0x2ac35649ad81aa 0x26be18083ee8d5b 0x13924d8c02307dd 0x196c1cc49b386c2)))))) (q (q (q (q (q (w 0x196e2f186528733 0x112e225844d05fd 0x2362226c5e50d2d 0x2941d746978782) (w 0x13ea46cc3ed07ce 0x12d424b44fb8d2a 0x125a4dac30b0a32 0xca429e49b78616)) (q (w 0x11b427249b98a7e 0x165c12585769377 0x16041cf855e8aef 0x15de2bb8590937b) (w 0xe6a4dfc5830ac1 0x27061e683d10132 0x270e280833d09c9 0xbca4e2c4590b85))) (q (q (w 0x1fba4e3c117041a 0x31c4c447ef8a2e 0xd6c1a884d09313 0x1ff63fe846086a3) (w 0x3ac45349c985d6 0x3c41a184249397 0x127c1918498939b 0xae4164819e939f)) (q (w 0x16343ee893293a3 0x274e21e84609267 0x145c27f87c31105 0x26ec1b089628f87) (w 0xc3c1f649d588da 0xae4127824293af 0x276e313811093b3 0x2776193832d0fdd)))) (q (q (q (w 0x277e21280a90759 0x236235ac0ab0d69 0x269a4f0c2fb0616 0x142c44649e3815e) (w 0x27961a48424911b 0xbaa4f3c23b04d9 0x110c17f49e984ea 0x159c2d14447888e)) (q (w 0x208c17585b304ea 0x118c33f86770c82 0x1b1625986c506e6 0x16f24f5c0290295) (w 0xcd443f49ed8a16 0x21fe2118425070e 0x27ae24c89eb092d 0x9cc138824d0489))) (q (q (w 0x1b2628c86c893df 0xbfa4f8c3f10b49 0x101417f49f3897a 0x12e44db49f5880e) (w 0x275e06389d6936f 0x1b561e083670da9 0x22f617d84bd1179 0xbfa4efc9df0841)) (q (w 0x39c21149f78a0a 0x161c14885a281cf 0x27ee2f0861093f3 0x22a32cc33d0cb1) (w 0x1a942a749fd80d6 0xa442d2454f8d8e 0x28061c383ea93ff 0x24c2501c2570b15))))) (q (q (q (q (w 0x59c2d44a058976 0x145c503c4bf0a7a 0xf6424b4a0989fe 0x25364a685609417) (w 0x15924ffc57f13fd 0x207c46d4a0d8752 0x143c1028542941f 0x284e29185c29423)) (q (w 0x108250ac0b50221 0x236a50bc36b06c6 0xbe42044a19888a 0xbe417e84089437) (w 0x116450b89f4943b 0xf5449b4a1f8746 0x15fc11b85629443 0x27d450f8a189447))) (q (q (w 0xbfc28588da9433 0x289611d8934943f 0x322513c10d0825 0x140417f4a298006) (w 0x12fc259814e9457 0x28be1fc8992945b 0xbfa4d1c9a305fd 0xc224d2c81f134a)) (q (w 0xc261e783cd0026 0x1942518c11905e5 0xb3c09342f785ee 0x1142519c2d30ca3) (w 0x7bc2f24a3585f6 0x4b423f41ef83da 0x30c08a412d8956 0x8b6124822c946f)))) (q (q (q (w 0xfa2455c3611155 0x157a51cc3a7018a 0xbfa51dc39f0afa 0x28f627f89dd0d2e) (w 0x193a51fc0c30f2d 0x93c120464f86c6 0x193e32788ae9483 0x22ea457c23f0571)) (q (w 0x192435448bb86c2 0x39e1d480e68d53 0x1eea521c3bb075d 0x2232522c497065a) (w 0xa5c2d1488d85fa 0x14b41774a478976 0x1e7431b84650b2e 0x1b2c36385ef0ff6))) (q (q (w 0x292622a85348a5b 0xf32525c38f079d 0x17bc42b4a4d871e 0x293e05c826090af) (w 0x1692528c21b04d9 0x1b542d04a538b0e 0xa6c2d44a558b7a 0x296624685c294af)) (q (w 0x168c52dc3c30b15 0x297e524846494bb 0x22530c0d70825 0x1c6a531c025014a) (w 0x65c15c4a65851a 0x10c43ff82ec94cf 0x29a620188f48fff 0x2726201828d1391)))))))) (q (q (q (q (q (q (q (w 0x29ae06c80dd0bc5 0x16ca536c28705d5 0x177a537c2eb0496 0xbb22efc1df03c6) (w 0x37c2f047ed8fda 0x10cc4084a7181b6 0x77c0f1811e94e7 0x29de12782b894eb)) (q (w 0x29e61e183bb0abd 0x1ffa53dc07903b1 0x7dc0eb4a7d83ce 0x2a061dd83aa94ff) (w 0x76a541c03f0675 0x25da435c1d910d6 0xd8c1a349778776 0x15da542c4ed09ce))) (q (q (w 0x175c36545778d52 0x2a1e16681268d53 0x128c4bc4a8985a2 0xcc400b497983d2) (w 0x542545c09102e2 0x11b44c84a8d82ca 0xcb417f49919376 0x8dc2bf85609377)) (q (w 0x2a4609e81d4951f 0xaf4549c2bb024d 0x2a5e0d8853e952b 0x19e08581b700cd) (w 0x227a54cc0d50225 0x108a427c84f10ea 0x159c2d34a9b903e 0xf9c53183ec8b4f)))) (q (q (q (w 0x2a761e0842294c7 0x2a7e09081f7107d 0x1f16454817f0f89 0x2a764568a9d05fd) (w 0xc861f783e90642 0x2a860d8824f05c9 0x22551ca4307d9 0x9441204aa58146)) (q (w 0x2292553c5650abe 0xe8c2b24aa9874a 0x157c12885649557 0x9042b24aad8746) (w 0x2762557c3a3155a 0x146c2e14ab1832a 0x2ad60a382709567 0x125c24f81650295))) (q (q (w 0xaa255cc30b156f 0xc2c17f461d8c3a 0x584122826e9577 0x2af64f7814f0246) (w 0x2afe098812b10bd 0xc1a560c43d109d 0x1a8c2a942f785ee 0x2b1631081c69587)) (q (w 0x25aa563c22704b9 0xc8c1f6496b83d2 0x17c402b4ac9865a 0x22c36b40578bba) (w 0x280e2dc8a028be3 0xfbc1f480231145 0x10941b584ea9147 0x6e428a4acb867a))))) (q (q (q (q (w 0x187630e81cc959b 0x257c1d683bd0849 0xaa40948a50959f 0x294631085ed038e) (w 0x28aa568c4b30931 0x4a445a4a2b908e 0x2b4e2348764916b 0x154256ac4f10b61)) (q (w 0x15ec33d4ad788d2 0x2b6e25e853a95b3 0x26ee3f589bb0b45 0xd84127894909d5) (w 0x13aa56ec5050b7a 0x10662de84190562 0x2b7e27685c10849 0x2b8626b841d0b85))) (q (q (w 0xac42dd82b315bd 0x168c3f5841915c2 0xbfc4fa832d0cbe 0x15842af80ab15ba) (w 0x49a20cca790af6 0x1fac1268add8592 0x2ac20c85a511ce 0x10662bd85610abe)) (q (w 0x2b7e273836309d9 0x1d1a570c06f0dad 0x210a571c7530c6a 0x7a43994ae5816a) (w 0x187e30f81cc95cf 0xcb426281231291 0x25262b0855f0156 0x2b8a40dc12f1035)))) (q (q (q (w 0x17041f884191596 0x29e419682ff15be 0x1e1449186f89597 0x25ae2ea896a95c7) (w 0x2ac09182b30481 0x13144a48acb0ac2 0x28ba4a4c32d0abe 0x1c3c3a280b91032)) (q (w 0x206644b87028173 0xe1c10d83a30171 0x157c4a485a304ea 0x174c36340b98ac2) (w 0x1d2440c85e70e9a 0xf542e1851f0e1e 0x168c13a80b90cbe 0x15842af821b1292))) (q (q (w 0x34c37740b994f2 0x34c37c48198e42 0x286c4c848978e56 0x14741ea865f083a) (w 0x29e42af8419128a 0x59c2d140b98172 0xbfc26188471293 0x13b45478191024e)) (q (w 0x197c4e1841d1376 0x2e449b851707aa 0x15842af80ab14f2 0x145c28184e68173) (w 0x26462ea8784883b 0xa724ddc1b909cd 0x93409387eb057a 0x157c05588e70b4a)))))) (q (q (q (q (q (w 0x14c205cc0b90ac2 0x22c5704a1b95ce 0x2b342734a2f80d6 0x22542df4acb95be) (w 0x60c2f08616959b 0x7540d681a08307 0x754024899495cf 0x1b343ee499583ae)) (q (w 0x146c0ea4ae98ac2 0x2bb60d682b895d7 0x752188c9cf0621 0x16f2577c16702c2) (w 0x162420d8af18372 0x143428d8a9e8837 0x2a7e28384e68b13 0x74a579c51f031a))) (q (q (w 0x1d3257ac16702c2 0x10cc37f4af786fa 0x21742b04af98862 0x2bf620186fc95f7) (w 0x170a57fc4030ed5 0xdf433c4b018a42 0x2c1627f853c9607 0x9ca583c3a71149)) (q (w 0x147c5424b09828a 0x2c3628e849c9617 0x2be4379843d0ed9 0x2c4644d874e961f) (w 0x2c4e28b851908dd 0x229a38ac4690e29 0x5840ec4b15809a 0x2c2e0cb8b0a962f)))) (q (q (q (w 0x25ea3dfc51f0f7d 0xcb4449497b8ace 0x2c6614d82f29127 0x2c6e1f4892f0191) (w 0x74a53dc13b14f5 0x940ec4b1d80f2 0x2c862e08b1f803e 0x2c8e138826d154a)) (q (w 0x168c2d2832d12a5 0xbec4a985a8964b 0x254e592858b0786 0x2c9e1a180eb0849) (w 0x682594c2fd0709 0x14c2595c1d90096 0x2cbe0f48b2d8946 0x14f2598c2571105))) (q (q (w 0x3ca599c4b30a32 0x14642634b3580a2 0x23d2263c53f0a86 0x59c2a14b378bae) (w 0x2cee1ed82709673 0xbfa59ec29b0b45 0x13c434e4b3f8702 0x27d4540469d8b8e)) (q (w 0x2d060bf84d29503 0xb825a1c16f04e1 0x1e2a16fc2df024a 0x9b2170c5c90b9e) (w 0x9f44ba4b45852a 0x1ec41c84b478bae 0x35c4bf47b188d2 0x2d2614a85a892ff))))) (q (q (q (q (w 0x9442ad80ab0489 0x2d3628f85c29697 0x2d3e1fc84030ebd 0x9b25a8c3f90e89) (w 0x2d2c1374b5384a2 0x7460e885c296ab 0x2d5e1f383230d3d 0x912025c04b03a9)) (q (w 0x2d66138826d0146 0x7620e8c1d104d9 0x172453e404b8096 0x168c1e18a2a94fb) (w 0x762515c5a9102a 0x20525adc16b02ca 0xa640934b5d897e 0xf9c19185a896bf))) (q (q (w 0xfc42d48b4e96c3 0x2d96101812696c7 0x25da388c0b70e21 0xf14501497787ae) (w 0x1e3622c878c9407 0x20aa4e1c5171385 0x14644b3482b8a3e 0x28461bf8a1092cf)) (q (w 0x22a241ac5191069 0x171431948a98b8e 0x227e2e3889e8c67 0x2c12548c5211521) (w 0x31c5844b058a2e 0x29b62e28a6c9613 0xbaa597c5cd165d 0x101c5b04b678bae)))) (q (q (q (w 0x213e2e3884e96c3 0x2d0a560c5d31581 0x4845ae4b4382ca 0x1ede2e687b696bb) (w 0x214a3d5c5c50f55 0x173c4e448538b96 0x29be2e58a6e9393 0x1b1250dc5d31435)) (q (w 0xc03f46c58a32 0x174c486407d80fa 0x24360038ab080ff 0x1ffa28ec51d13a9) (w 0x172c3c847ff8bae 0x2ac62e58acc93ab 0x1f124bcc5d512f1 0x175c36247c58b8e))) (q (q (w 0x17742f980748d8b 0x1b342c6856096d3 0x26c600f89b096d7 0x3ca5b6c14513dd) (w 0x108a5b7c003000a 0x11a423f4b718856 0x12c0d781a096e7 0xa3c09341a183aa)) (q (w 0xd7c1a34b758526 0x914002814e96ef 0x2dee127826e96f3 0x9c25bec31307d9) (w 0x208c44f4b7f803e 0x51c5924b818cee 0x2e160c580089707 0x26525c3cb8304e1))))))) (q (q (q (q (q (q (w 0x273c2644b89809e 0x128c3c544c98932 0x14c0ce4b8b8eee 0x15825c6c4e709ca) (w 0xc0c1c44b8f8926 0x168c128826e8713 0x74611a81d09723 0x2e4e2738adf0a29)) (q (w 0x2e563b984a30f0d 0x1d82188c311093d 0x3d25cbc75d0ad2 0x202c2d94b998142) (w 0xcc4019480b935a 0x2e6e1b780688663 0x11ba5cec23b15d1 0x8ec4f38b6b0282))) (q (q (w 0x28940af89e6973f 0x2e8e11881269743 0x1e025d2c3bf0b15 0x1daa5d3c7850ad2) (w 0x164a5d4c6fd086a 0xe8c2af4bab8946 0x24be1d1892e975b 0x33e06880cf0bc5)) (q (w 0x2eb2068c0b30bc5 0xb1c5d14baf8ace 0x22e42744bb18572 0x2ece05082b89173) (w 0x941374bb584de 0x9ba5dbc23b13ce 0x96012813f1746 0x16a25bfc02116fd)))) (q (q (q (w 0x162a5dcc329064e 0x22225ddc23b0462 0x76a5dec2b90092 0x6c40254bbf828a) (w 0x2ed611c8bb49783 0x2f0e5c981b509cd 0x2dc25e2c0c504dd 0x5045d14b71870e)) (q (w 0x32a5e3c26f04e2 0x24743194bc987b6 0x25ec2d94bcb8b8a 0x19b435c897b8826) (w 0x18ca5e6c6cb0bde 0x2d22319c4610fee 0x297625f87f794ba 0x2f3e2d18a5b0b51))) (q (q (w 0x14f212fc22704bd 0x49c14e82030372 0x127412a816104d2 0xf6c1f285a91296) (w 0x2d7a101c4b30a32 0x49a134c5a3167a 0x229a5afc291052e 0x1692027c04f00a6)) (q (w 0xa4c0934bd1853a 0x2f5622c874697a7 0x2f5e3a4812f0e1d 0x9b25ecc35f0a85) (w 0x34c3794bdb8466 0x2f7e08987d517bb 0x1bda5f0c2d3024d 0xaa4155817f01a6))))) (q (q (q (q (w 0x2f8e5ef85fd100a 0x4625f2c57b0b45 0x28cc1048b1905aa 0x2ee41bf82fe97cf) (w 0x8242db85850a86 0x2f9c2d18a33097e 0x2f725f3ca33097e 0x14644f54bdd81c2)) (q (w 0x21f628b887c97d3 0x2fa24c6c98d17cd 0x146c3814be78966 0x2636169898c97d3) (w 0x1baa5f5c5cf0f5d 0x2dc3914bed81aa 0x1c4605a871097df 0x1dd2562cac50b7d))) (q (q (w 0x12625f8c71b025e 0xe8c1904bf38a32 0xcb43c6432188b2 0x121c5ab4bf58646) (w 0xbfc45586c30f1a 0x108c45688a717ea 0xe425fac3a308b2 0x34c50a4bf78b8e)) (q (w 0x11fc2b388cc97f3 0x179c34185930fb6 0x64454f48cd8f3a 0x2fee0f482ec953f) (w 0xaa415580410309 0x2ff61b78514830b 0x2ffe0aa824b023d 0x178252bc4bb14ad)))) (q (q (q (w 0x1bc3cd4c0180e2 0x159c4f84c0383ce 0x1cf24f8c5b308c2 0x1dba367c7070d9e) (w 0x72c3eb8717025e 0x301613f89748e0f 0x202e21a85cb1015 0x67a603c23b0ac5)) (q (w 0x22da0cfc85d09be 0x1bc08948b7824a 0x10dc3244c0981c2 0x30361468b669817) (w 0x61a355c1ef0d55 0x10dc3264c0f807a 0x1aac2ba4c118876 0xd0c276424b8496))) (q (q (w 0x71c60781ca89db 0x1aae21d8c0a8aeb 0xbfa605c54516b1 0x3c09b43a18742) (w 0x179209bc1c70392 0x1652140c28104f2 0x4e40934c0f969e 0x2ef60ca8bbc9827)) (q (w 0x305616482c5024d 0x21ec60bc19903ad 0x306e34884d29833 0x304260ec43108c5) (w 0xa043264c1f8bc6 0x308621e86f08503 0x168a611c0dd0bb1 0x181c27d4c258966)))))) (q (q (q (q (q (w 0x181e06986f089f7 0x7f4613c1f7024d 0x1a6634c847e9853 0x30ae280833d09d1) (w 0xeae2b286cd0755 0x1b362da84cf0829 0x25ee411882f12f5 0x74a616c2d1024d)) (q (w 0xa642d24c2f8252 0xdf460e4c318afe 0x2fc2ec4c1d8b8e 0x3418e86449867) (w 0xd6401b83b90126 0x44423084630b66 0x1ae407f80fd0226 0x18b42fb85eb0ff6))) (q (q (w 0x34c21e82ab0c62 0x10c44ed40378b92 0x49a049c5c901c2 0xd6616b80fd85b2) (w 0x2a321dcc9b9103d 0x4a457545f78042 0x10cc5304a8d82ea 0x15e61da8578986b)) (q (w 0x2eaa61bc2270c5d 0x7a44ea4c398b9a 0x120c18d84b09877 0xdac17f4c3d88fe) (w 0x98a61fc53f108e 0x308a620c1cd021a 0x2ec6194c2381b2 0x1a342358c3c9867)))) (q (q (q (w 0x10c42d9446b8d02 0x2b360bf8acc8d03 0x1552621c5d70d6d 0x9a22bcc5510af2) (w 0x1cc60042698976 0x311605582409803 0x13fc623c5170a7d 0x312e600811e9893)) (q (w 0x1d6261fc3c1187d 0x11cc24d4759959a 0x3844bd4c4d961a 0x205e07088170862) (w 0x13a2627c4bf024d 0x27ca0dac1ab036a 0x143e29f85410a1e 0x143c4f9c37f167d))) (q (q (w 0x2cfe0bf82a88a1f 0x31461058205024d 0xab4154809b0459 0x7bc1108184845b) (w 0x2c7c55241858c32 0x51c55a826d0096 0x2c9412889528c33 0x265e4cb82aa963f)) (q (w 0x1552591c04b1645 0x270c4d24c5388d2 0x131419685a498ab 0x26fa4fcc9f90b0e) (w 0x113427e49bf846a 0x315e0f48790889b 0x9b262cc68d1879 0x14f262dc24f04a6))))) (q (q (q (q (w 0x4042114c5d82de 0x318609c8b5898bf 0x15a515ca2b0a79 0x2cc1ae80390352) (w 0x3fc15685b50162 0x17e42f688231202 0x34c33f86770c0a 0x1bec2b486fe8073)) (q (w 0x3fe13f86e880af 0x1daa0d4c625045d 0x1192117c78b0862 0x6b4172435d8f52) (w 0x17d407145f98572 0x1f3c0e640e38bba 0x178453a45f5822a 0x1ba61c38c068c4b))) (q (q (w 0x19d42fe882313e1 0x76438147cf8bf6 0x6a604d81a893e3 0x251a631c4bf0a81) (w 0x1bc3f9494787e2 0x319e2368ade98cb 0x28aa284c50909d1 0x6c45994c69897e)) (q (w 0x6442844c6b8372 0x31960f38c648a13 0x1d4a636c82f1359 0x31a2637c6ef087a) (w 0x2bdc36b4c698412 0x31ce259881498e3 0x9c263ac257024d 0x3544764c7782ca)))) (q (q (q (w 0x31e625d849c91db 0x1d1a63dc3c51775 0x31fe2308c7d8862 0x168c1e0832d0811) (w 0x10c44c54c818b4a 0x32160fa81d69907 0x2282532c27d14c9 0xf1c38848a184fa)) (q (w 0x32260c8841c990f 0x322e0fd813903b1 0x323609c893d03b1 0x104a647c57b0cbd) (w 0x49a648c66d0792 0x27aa649c57b11ce 0x30cc41349eb82be 0x1b2c648890e992b))) (q (q (w 0x10cc4764c9191ea 0x199c20783ce91db 0x103e36588f5121e 0x170425f820b0a79) (w 0x1b9413f86d0992f 0x326e32587369933 0x1b9e37384310db5 0x29d264ec5d90d25)) (q (w 0x4a40e64c9f8c92 0x32460708c909943 0x1f3c10d87d11201 0x328e10d862e8fa3) (w 0x2d62107c16b041d 0xc5c4e04ca58282 0x17ac0e087d49383 0x38436589d51236))))))))) (q (q (q (q (q (q (q (q (w 0x32a60af853c994f 0x18c417681c10559 0x12cc2d44cab8c7e 0x20bc1a78414995b) (w 0x32be21789190d82 0x3d2658cba31269 0x49a659c003000a 0x32d61618bb1031e)) (q (w 0x32de07880ef0011 0x32e6001800501f5 0x14ea65dc0e10e15 0x83e2e0853f041e) (w 0x16a4307816516b1 0x1c26384877c997b 0x32d600480e91969 0xd1c1f580030625))) (q (q (w 0x329e2e58ca6997f 0x169262bc5d518ad 0x58424c4cc19776 0x2a12661c5c102de) (w 0x13c43a64a858b82 0x3fc37e4cc58e96 0x331e13f875081ff 0x33263bf84310ec9)) (q (w 0x332e16e81b70215 0x170427381ad1719 0x158405587ea999b 0x31142b047eb8abe) (w 0x1fd43764c458abe 0x333e10d82628feb 0x109a668c57f0b45 0x249c56f4cd3870e)))) (q (q (q (w 0x33562ac85a2924f 0xe261e7838907a1 0x1bb24a7c17f129d 0xcdc20b4cd78866) (w 0x6ac0934cd981be 0x2dca66dc16b0357 0xaf40934cdd825e 0x25fe219897e99bf)) (q (w 0x33863948c090dbd 0x2a62604cc090dad 0x1582313c4330c4e 0x2a643a34ce384ae) (w 0x174c2e4878499cb 0x1c843eb874a99cf 0x33a63ea87308faf 0x225633f817f1129))) (q (q (w 0x1b5a30ec17f0c39 0x1baa675c74d03d6 0x1c8a672cbdf19ca 0xd0c00446078c0e) (w 0x3386670876499db 0x1cac3e8c7d1006d 0x1db2677c7850df2 0x1f4639286f30fa2)) (q (w 0x282e2e08a0b1281 0x103e1fc80b7081d 0x2dc678c819121d 0x2f82679c2c10e8a) (w 0x1d4267ac28f0526 0x24445ea4cf78806 0x244667b8cf30dde 0x86c39088190c5d))))) (q (q (q (q (w 0x28cc65e83db04de 0x244414a82c1059e 0x384397491199e6 0x100c3974cf38ed6) (w 0x33ee67b846099f3 0x244639982d51221 0xaaa529c29114a5 0x1eba46ec72311ba)) (q (w 0x10c43a94cfd98e2 0x1e2a680c46119ff 0x1eb467d4d038806 0x341e68184311a0b) (w 0x210a5eacbd50e89 0x116457f4d0995c2 0x30843b04d0b969e 0x23ba610cb0f08b2))) (q (q (w 0x10f437e48ef9032 0x343e63784609a1b 0x1eb46804d118f5a 0x2d446874d079a0e) (w 0x1f4658787d09a27 0x1c8437780390ea5 0x345e63884649a2b 0x346667d84311a05)) (q (w 0x1e2a68dc3f90ec1 0x34646804d0d9a1a 0x44405b8bd49a33 0x109c5c683489a3b) (w 0xeec00380a10a2a 0x116c0658c8105fa 0x309425c83db0812 0x25b44b785a30912)))) (q (q (q (w 0x95c62d826f126a 0xd262e08125049e 0x12263e884591a25 0x19fc30288ef17a9) (w 0x178a244c2d10912 0x19340388073012e 0xffc3ea80371202 0x1d4c39086ef0f9e)) (q (w 0xc7429f8cef06ea 0x1704230846306e6 0x212c3a547d195f2 0xab420a817f066a) (w 0x17b4334872101c2 0x2be43e8867f0cea 0xb440d881b90912 0x6f42e08349024e))) (q (q (w 0x12266858d0e8693 0x1eb42448af919f5 0x12223e8c2cd0913 0x1f44244c12705a2) (w 0x12221a4ca950692 0xd261a4828f052a 0x2c62244c20918c5 0x12223e8c207022e)) (q (w 0x17042328d1706e6 0x33b430e874a8913 0x187622c842717de 0x5d40bf8adf0ec9) (w 0x116c39282a913ea 0x156411e81090c3a 0x168c3fb8b191696 0x4fc0af821b1692)))))) (q (q (q (q (q (w 0x9c4137812902ca 0x347408a80cd015e 0xafc14981230b82 0x18142f687d115c2) (w 0xd243e884890cfe 0x1d1c22c8b508913 0xf6c63b44898912 0x1876149896f0b46)) (q (w 0x1814411868119d1 0x118a631c67f0cee 0x2d2425f8c7119fe 0x159c6318d0107e2) (w 0x1224206845b0c3a 0xafc1a487d115c2 0x13642ed855e8913 0xf3c1c384270c9e))) (q (q (w 0x17f42ff88230cca 0x2f543a980af022a 0x45c1388b5915c2 0x59425b84c10202) (w 0x14fc2a082f309de 0xa4c09185c10412 0x11941b982bf0692 0x122468584610856)) (q (w 0x193e08b82f28bb7 0x176c68b4c63840e 0x342c1a4829318c6 0x341c3a387ad0912) (w 0x279c3fb44898912 0xa4c091815f02d6 0x12243d68d128bb7 0x33be3a38c7788b2)))) (q (q (q (w 0x341e57c87cf0ea5 0x341c08880d50ddd 0x2d240b28271015e 0x2be4149846107e2) (w 0x341e1a48cef0912 0x344e41185b30ea5 0x18742b38d070cee 0x33bc2068af908b6)) (q (w 0x34121a4c3490912 0xd242448c77161e 0x122666287528693 0x1d2230ecc5b16b1) (w 0x1d4436b874d1606 0x1d4c66285b48cef 0x10c4475879695f3 0x24441a4873291d7))) (q (q (w 0x2c4c4a181268693 0x1cc06c8c1e9223 0x210c487837900e2 0x10ac4c34b038e9a) (w 0x23ac3a34c7791ea 0x31c41ae48eb8e42 0x2bc4328435d95c2 0x130c20446518af6)) (q (w 0x33be5f2860f14f2 0x22bc47884df10b5 0x32c00386ad0142 0x2edc2e1826f0282) (w 0x194242dc23b13ce 0x33c2328c57b1902 0xfe463b4d0785aa 0x1d1c173834918ef))))) (q (q (q (q (w 0xedc2bb4d17881e 0x1edc1bc83550f3a 0x2fac47a86c70946 0x145c27f8b8c8aef) (w 0x347600f86a0971b 0x1c8c01b82d10de1 0x284201bc1270ec2 0x28ec34f82ff0b32)) (q (w 0xbf447d4a1196c2 0x464508858d044a 0xe8c09388d505a2 0x86c11a8037175a) (w 0x24dc41b846f126a 0xcc5b08cfa844b 0xdcc2fd808b0cea 0x229405789db0222))) (q (q (w 0x2dbc100805b0092 0x10ac081811901e6 0x3ce2148421019a 0xd0c00480c712b5) (w 0xe8c09388d501e6 0xfbc01488a481e7 0x1e9c67d410384e2 0x1084066842b0222)) (q (w 0x256e24985648f4f 0x121466a4d1f968a 0x2d24245878c9a43 0x9c424a83ee9a47) (w 0xf761ee849a892b 0x2eb4691859904d6 0x126e1d18d1f1a42 0x10a24adc95b04d9)))) (q (q (q (w 0xf0422b47a78f4e 0x347e1f8835d022e 0x1e3418584910741 0xcfc02888fb1a3e) (w 0x49c55288d50f4e 0x2bc24d895b046a 0x1d141d18989092a 0xd240de85c30a46)) (q (w 0x206408843a185ce 0xbec1e1869e9a3f 0x1f741e284209a47 0x3496574856309ba) (w 0x111c53c84dd0841 0x22945b7830d0816 0x99c19083ef07d2 0xe8c2e189451a4a))) (q (q (w 0x124453c840a89bb 0x99c1f783e90616 0x348e69187dc9a4b 0x1f7417e83c511f5) (w 0x8f407987448fbb 0xe844a28935046a 0xb9c1a48d17044a 0xa5426e40f3837a)) (q (w 0x1444ae840a844b 0xfbc1f480090616 0x8f413389890642 0x1f742af856308de) (w 0xa543a283a3044a 0x345c173834901e6 0x108c1d1874481e7 0xbcc17181010212))))))) (q (q (q (q (q (q (w 0xa4c09081230412 0xe8668b8744844b 0xc4c2fd89470f19 0x3342158b610222) (w 0x33b445384210f4e 0x40c05780c7018a 0xa4c26ec3a3128a 0x2b846318818914f)) (q (w 0x19fc30281150222 0x144211842b19f6 0x2bc24d87a7154a 0x148c4c4849512b6) (w 0xe8c14981bd0b86 0xe841738349114e 0xb9c1a480f3044a 0x7ac3e240f39a2e))) (q (q (w 0x1312112c06f06fa 0xa544b785a3080e 0x1c843cb87468743 0x251e33f86050f8b) (w 0xd7408b8b0f08c2 0x13140578b4907e2 0xe845a58b610206 0x24d411a812711aa)) (q (w 0x251428b81bd052a 0x22a1d0c2e70692 0x4624aec201036e 0x23544ae8d2785a2) (w 0x6c1f687a1024e 0x31c5bf82710052 0x2c3c4a38cfa8037 0x251e09382d10f43)))) (q (q (q (w 0x6c0a78271015e 0x25140de8935046a 0xb9c1a485c30742 0x289c3a34d29873e) (w 0x19d4302866919ca 0x2c3c3d08cfb0cfe 0xa3c1688bd2944f 0xe1c6948a2717a7)) (q (w 0x345c3a285c30742 0x34a607982e70692 0x33e4681809315fd 0x1e8408b8c7106ba) (w 0x8d409380af11aa 0xd240de89350206 0x345467d4d2b85ce 0x8040458061161e))) (q (q (w 0xbf41c186770106 0xfa418683250816 0x99c45288a307de 0xa3c6918563024e) (w 0xe846948d2b04ea 0x3cc3a28517128a 0xb9c1a485c31a2e 0x53c001834a8403)) (q (w 0x14dc229827106e2 0x6dc0dc83d71502 0x2d2c4b785a305a2 0x170c41b8911126a) (w 0x2d221a5c3a7052a 0x9bc5a28977091a 0x12341384371852a 0x2d2c4b785a307ae))))) (q (q (q (q (w 0x170c1a5852306e2 0x284408c434b852a 0x24442af88d505a2 0xa542e188371626) (w 0x2d2424583e686e3 0xe842cc83dc8743 0x256c1358d210abe 0xd2c1b88523092a)) (q (w 0x1c921a5c5c3052a 0x17f439886eb18da 0x23ca1b8cce517c6 0x1c8402a8747066a) (w 0x2c3c07b837100d6 0x49c16881b7035a 0x53c0048271015e 0x24d410d82350036))) (q (q (w 0xe7c1d38387037a 0x1db457f8c7e8037 0x338c5b543719a32 0x30b21d0c26d0926) (w 0xe1c51383a1046a 0x6f468b87450696 0xd242e180f30402 0x33a43b643a185ce)) (q (w 0x289c5e983a087bb 0x345c3a2834b070e 0x8040de82e70692 0xa3c61643a181e6) (w 0xe1c51383a10036 0x345c3a282010696 0x6f4173834901e6 0x2bc11a89468037)))) (q (q (q (w 0x8041a5849512b6 0x6f40798d170e8a 0xb9c1a485c30036 0x16341e183e68743) (w 0x349457485630922 0xd2c2e183a1051e 0x3cc68b87450402 0x6c0de82e70692)) (q (w 0xbec53c869e8743 0x6c1d0846f12b2 0x1d140de82010696 0xb9c1a48d1701e6) (w 0x2b843d483708037 0x1d4c67b88ea8403 0x84e69382128697 0x21c41f887d106b9))) (q (q (w 0x318c3d043a194ae 0x20dc1d082018402 0x9c405782e70692 0x15921d0c2930282) (w 0xfc41eb835d1626 0xa4c090893f0c06 0x2bc17383490b86 0x2d2c4bb896e8917)) (q (w 0x82425f81728923 0xc41f383f106ba 0x9ac2488b610626 0xd2405780c70916) (w 0x168a245c29305ce 0x40c0b284919696 0x1f44245826f04e2 0xa4c173834910e2)))))) (q (q (q (q (q (w 0x193c43843a18742 0x2bc100448b840e 0x2f62100c3a10526 0x33ac49b834506c6) (w 0x72c0e6817500aa 0x1f41b8867f0c42 0x122c083810115c2 0x240de887105e6)) (q (w 0x4a40b2813f02be 0x8041378271047a 0xe8414982e70692 0x3cc68b87450036) (w 0x1cc4070876c8037 0x1df411286e481e7 0x33e468184030f2a 0x33e44808afc8403))) (q (q (w 0xe861b3844e844b 0x137c30289a111a5 0xf5c23088f10cfe 0x193e2e180af07e2) (w 0x19fc48986051341 0x193c5a48cfb0012 0x59406282bf161e 0x2514512885b114e)) (q (w 0x9bc0578bb713ce 0x193e11d82bd16ea 0x23c442d83a312ed 0x2e7c137846f1692) (w 0xa4c49f814102ca 0x8ec32782bb152a 0xb9c1a481bd0036 0xb9c1a489448037)))) (q (q (q (w 0x19de12782448c9f 0x1e861738349106d 0x1ea60578a8919e1 0x1fda42dcc6f19f5) (w 0x19da451c2951722 0x6f45168677800a 0x229c52c8b1e914f 0xa5413782711146)) (q (w 0x1d1a451c2e70692 0x19fc30287211812 0xd2449b48a786e2 0x29c42848d585ce) (w 0x91401b8007074a 0xb9c1a488a716f6 0x9bc10d8d171146 0x229e00d88d50f52))) (q (q (w 0xfbc24a848f0a79 0x1405581b9029e 0x93c122803705c6 0x86c453820d138e) (w 0xd240de826f04e2 0x345c00d87a905ce 0x2d3c3d5875c806f 0x2292106c7610ebe)) (q (w 0x9cc00280ab106e 0x1eac3a8475d93de 0xfb41f887530e9e 0x1d743d0814f0052) (w 0x6f401b8275041a 0x1ea445182e70692 0x83201bcd170036 0x2ac13a8945114a))))) (q (q (q (q (w 0x27bc1388273000a 0x1ea445182e70692 0x2572106cd170036 0x102c17e81270706) (w 0xfbc1f483250fc2 0x91400380ab0102 0x2e5c3db408184de 0x1d7c5a7875b0eae)) (q (w 0x1e143d58780864b 0x1d7e1478b7a8ebb 0x1e2c68680390df9 0x1eac3a947618e5e) (w 0xb4468787610e9e 0x9bc13a8cfd0106 0xfc43af8245024e 0x14014832507da))) (q (q (w 0x6f4106864f029e 0x1ea445182e70692 0x83601b8d170036 0xdc106820119f9) (w 0x80600d87a91146 0x9c40a4875f0101 0x6f43a282e70692 0x6c3d488a3006e)) (q (w 0x1eb442d464f9a2e 0x193c147812705a2 0x80400d87a91146 0x15c21e8b8a8403) (w 0x1b1c3ce85950b2e 0x15c3d186f48c9f 0x9c433b814e80af 0x1d7233bc1bd04de)))) (q (q (q (w 0x193e2308d0d0c9e 0x34c686884f0ef9 0x340c201879515fa 0xb443d6864f19f2) (w 0x19dc13a828f024e 0x228c01b820d0402 0x1d4a01bc01b0f52 0x118423287211606)) (q (w 0xffc32642018f5a 0x1d4a106c37506f2 0x193e3a68379183e 0x18840e680410225) (w 0x1c436585bf0bd6 0x1cb413a87aa8cef 0x4a406e82710e62 0x193c03886770226))) (q (q (w 0x23d405880b30bd6 0x1d4410086cb0f5e 0x193e0918ca48403 0x145c28983630849) (w 0x11941b985410a86 0x4541a585fb0cea 0x1ab408187448697 0x2b841a580af157a)) (q (w 0x345c1738349037a 0x404245864f0242 0x21c410482f30212 0x2d640b287f7027e) (w 0x6c01b81230526 0x8040578d088697 0x193c1a5848b12a6 0xa4c00d812316b2)))))))) (q (q (q (q (q (q (q (w 0x1ab41f44201806e 0x1bc42180af157a 0x5945b18b490dca 0x48c0de8b59027e) (w 0x122c1f882930c9e 0xdc10084030526 0xde00d82e70692 0x80614a82bd1961)) (q (w 0xda1a5cb110b29 0xafc08c4363952a 0x144e3ae87828917 0x1cb6149812314b9) (w 0x11823aec2bf1a21 0x1dec37d843d1702 0x1d7401b47618f12 0xfc452b8750806f))) (q (q (w 0xfc45ab8b508ebb 0x2d242d2858b077e 0x48c1f882e70692 0xd8c3ae8cf70526) (w 0x6e00d80370806 0x1c8a01bc0af19e1 0x253c3a543638eb2 0x16fc2f687210e8e)) (q (w 0xd241b181030746 0xd8e137821b05ce 0xd8a2c5c3a30205 0x28cc14982d5006e) (w 0xd242e18519126e 0x91201bc2c105ce 0x2bc6834363859e 0x108c08188dc8e47)))) (q (q (q (w 0x91435680a705aa 0x33d4137821b059e 0x16fc21585ed0e46 0xd240de87a111ea) (w 0x345c00d803705ce 0x33da01bc01b0582 0xde00d8037131a 0x9c42af849b12ed)) (q (w 0x12ec24684850ca2 0x12162bd8be50c1e 0x1e9c21180511549 0x31c05783a312b6) (w 0x1d1c47686ee8937 0x1184215849b0ca3 0xb5468f85fb0cea 0x170c24280af0e8a))) (q (q (w 0x2f82242c2e70692 0x9bc13882350282 0x3843a34485890a 0x33d4242449b8e42) (w 0x1d6621986ee890b 0x121600d8d170909 0x19442e184dd0a45 0xd240de874505aa)) (q (w 0x157a26ec0af05ce 0x1d762bd860f12ee 0xdc68b8cf509b9 0x1d1226ec4850036) (w 0x162e17383490b16 0x1d9a3bdc7cd0f89 0x1e8644b87c91006 0x1d1c377833b12fd))))) (q (q (q (q (w 0x1e845f583750e42 0x1dec05880b30ea2 0x4fc004803505aa 0x2d2c59282d3024e) (w 0x162c3a28103070e 0x345c0de85230996 0xb9c1a485c3006e 0x8d413884850036)) (q (w 0x121626e826f047a 0x12162428cf50035 0x33da26ec29519ed 0x121426e83f10c1e) (w 0x1c8c00d44858036 0x162e16a865089bb 0x170c24a848d0921 0x345c17383490e8a))) (q (q (w 0x123626e827104de 0xb3c09380810425 0x123413881490c9e 0x1d1426e8485037a) (w 0xdc17383490036 0x20600d8cf51a2e 0x109402480450115 0x58c0af800919da)) (q (w 0xdcc1b1826d126a 0x19d423084650856 0x162c16a8d1f0bf6 0x2bc06380c506ba) (w 0x1161738349037a 0x9bc08186ad06c5 0x6f41738349008a 0xb9c1a481bd1426)))) (q (q (q (w 0x912022c74519ea 0x5940a78935000a 0x2d242d2858716b2 0x1141f88cf7052a) (w 0xdc00d8d17037a 0x6c1608081090a 0xde25b88148037 0xaaa022c1210412)) (q (w 0x354392408181c2 0xa40a741038dd6 0x24d45bc8b588427 0x1b4c56686de86bb) (w 0x1de45d38ad686c7 0x15a456a44858f02 0x1dc43bb87730ede 0x24043cb86f2891b))) (q (q (w 0x1256234887e8923 0x7221c9c39301c5 0x66c00444dd8fce 0x193e1fc875a8b17) (w 0x1bc2356c89f0ecd 0xcac019472387f2 0xcc2195c087011a 0x6ec5cd433182e2)) (q (w 0x6ee0dd8bfc8ee7 0x1b3a3d0c459125d 0x170464646cf837a 0x1e9e25d8a0a8f47) (w 0x18623d4c5d50f8d 0x173459646198a42 0x1f1e2e08b228b9b 0x32f2396c98d0e59)))))) (q (q (q (q (q (w 0x173c35847c9852e 0x1f862e48c828d63 0x1f3a3f3c98d18d1 0x172434047cf8b92) (w 0x1f2609187c88d03 0x143a3fbc5d11809 0x172440b4205840a 0x200e17d8b288a1f)) (q (w 0x12163c184850ee1 0xeb41de82fd13c9 0x8c551481790a2 0x6bc093485b9362) (w 0x21c62a684d4835f 0x2e2a43fc0b71201 0x49a3d5c7b50f56 0x176e0d882bb0bb6))) (q (q (w 0x1d8a451c2bd16e9 0x1c0a453c6f501ae 0x2dfc06548d583f2 0x9c411c82b103a6) (w 0x1c0c09c8b5904da 0xa4c00d88d50246 0x237611c800891ab 0x23ae63884030f5d)) (q (w 0x1eae3da87ab1729 0x1d842b4887f0e61 0xc9457180570f6e 0x1b2c2f586af169e) (w 0x2a242f786b9091a 0x343435d4761952a 0x1df42788a890f16 0x1d863b0878b0f06)))) (q (q (q (w 0x147c15e81971725 0x17ac43f80568f6b 0x15e2f786cb0d5e 0x1be421e803908c1) (w 0x20c39080570f0a 0x2a245a7832511d6 0x11c43b087b50ea2 0x235400d87031602)) (q (w 0x15e30c87028073 0x20e00d8ab30e05 0x7e454a40398072 0x144e3d58512864b) (w 0x1c0c42e82bb16d5 0x1c0a3b0c5c30476 0x1c0c0e887ab904a 0x1b620e8c01b0072))) (q (q (w 0x23d43e986e7130e 0x45c08485ef0cea 0x1d9a36ccb4f1a22 0x1e143ad863518ee) (w 0x1b665a786d90eb7 0x74636c81d105e5 0x9d442b89230de9 0x23d20e8cb4f03a2)) (q (w 0x7465a781d11a1a 0xbcc0fc81f3150d 0x49c0d1811e8f6b 0x12bc25688f50d56) (w 0xa4c60785970ae6 0x1abc3da8275051e 0x7443a88b4f0bde 0x74636c801b0e06))))) (q (q (q (q (w 0x7443c585770eed 0x1d6c5a780390a8a 0x12c57341d1969e 0x74417881470a42) (w 0x6c3b08703169a 0x9b201cc0830072 0x5417b41d192d2 0x6c38142f188fe)) (q (w 0x2bc49081d2895b 0x304c13682710562 0x12b415e83250576 0x26bc24043259146) (w 0x914094826b0156 0x1bda122c24f16b2 0x1ca4093890105a2 0xc5c2b882f6895f))) (q (q (w 0x227c34e85b106aa 0x1bda17bc01109e2 0x1ca42578901059a 0x4e4240884305ee) (w 0x9bc13680af0252 0x18141e384a3048a 0x1a0c2f786b90b7e 0x4a434c42f78d8e)) (q (w 0x8842a7826d0766 0x13dc27c84690436 0x12143958bcb0b62 0xbdc3c08ba70ef2) (w 0x1ae43518683091a 0xbde2f789190d8e 0x1b1c341824503a1 0x1dfc3bb8b8b08d2)))) (q (q (q (w 0x20320e8c7890f0a 0x4a423f84a7094a 0x15b41a8817b0c3a 0x16c42da84d30ade) (w 0x11a435c86850d22 0x1df42f78bf709e2 0x1e1c3c187750e5e 0xc9425681d105ee)) (q (w 0x100c28941d18072 0x7463a881d104ea 0x1b9a122cb0f113d 0x1a74122811706fa) (w 0x159c5d6889f0946 0x17340ee82f30b62 0x1e5a122c03909e2 0x340c2bb42f7815e))) (q (q (w 0x24040698996891b 0x12962df85ed0c0a 0x1d92246c5450919 0x8d4556826f05ee) (w 0x129e394846f104a 0x45c36f84030fa5 0x129c17984a50dee 0x1c0c24682450e52)) (q (w 0x19d434d86b90036 0xe42df85ef0c0a 0x9160e8832508de 0x1d8a246c17f14a1) (w 0x16c42b38bad0862 0x13c42f786b9113e 0xe412287770ede 0x1d8a122c1d108de))))))) (q (q (q (q (q (q (w 0x16d421a85b1175e 0x12362468702894b 0x1d9a253c9971201 0x8d4556826f05ee) (w 0x1234395846f104a 0x16fc302877903ba 0x225c25342f78e56 0x16fc2f686050df2)) (q (w 0x2bdc5f544a78e56 0x129c08b87950dc2 0xe412282f705e6 0x215a122c1d1064a) (w 0xbde12282750806 0x1ae42528c2d0de9 0x1ddc3b784f10bde 0x744237803905ee))) (q (q (w 0xbde1228293051e 0x12965d683a30fb9 0x10d406b86cd1235 0x1de43c284a50ece) (w 0x246441785ef0d72 0x129416886f8894b 0xa4c17b872b024e 0x11bc01c8245051e)) (q (w 0x2ea2122c1d1064a 0xbde2da85b1175e 0x1b041d1842b18bd 0x1b9460e837d0ed6) (w 0x17bc33a8783022e 0x1ed40ee848c894b 0x1cbc2df84a505e6 0x17bc35c82f717a6)))) (q (q (q (w 0x1e0c3be84f10072 0x11bc0e882450f16 0x25f45304039864a 0x74631686690556) (w 0x3182122c39f0d3d 0x2d3425642f78246 0x2c0425640398072 0x25ea01cc039064b)) (q (w 0x34c1554435886a 0x12961f889a6891b 0xbda01cc0830071 0xb0401c40838526) (w 0x12be4c28934894f 0xc1a289cb2b03a9 0x10cc3b545718cb6 0x129c0418a328aef))) (q (q (w 0xaaa041c039095a 0xb542cbc7211032 0x17b409c893f0436 0x11bc4df8be10b7e) (w 0x129c2568b4d0106 0x2f1201cc3250072 0x265458a40838472 0x305a192c04f03ae)) (q (w 0xa344bc44a780ee 0x22c02c811a8b9b 0x58c0a74059811e 0x23c083808a82c7) (w 0x8ec46386a0811f 0x196e0758d10820f 0x23d43558a750f21 0x9cc05589ee8d33))))) (q (q (q (q (w 0xeac2dc84248d57 0xae423780530cf6 0x2bd44f346cd9226 0xb2402481270272) (w 0x8ec0ca82b9058a 0x1c11d86cc8db3 0xfdc1f487448d9b 0x58c04546e787e2)) (q (w 0x7bc3c84163922e 0x1edc14383b70c9a 0x2bc11241ef90ae 0xde40f78748844b) (w 0x100c5f588f506ea 0x13b20f7c0390e66 0x158a276c51f0332 0x335c39b475b873e))) (q (q (w 0x1d23bbc8f50ec3 0x177432685f306f6 0x1e0600680bd0bc6 0x1e1e2f786371819) (w 0x7be3a881ef0e99 0x104a3dac23d1419 0x1b2c33688f5094a 0x129e28f84a6894b)) (q (w 0x129648780af0949 0x1f4e05080a71191 0x17bc33a82cb1a01 0xbec1dd8b7c8fbb) (w 0xc0c322480d875e 0x292c52680c1017a 0x1d663ac8a6890ff 0x1d1c3ac84030fb9)))) (q (q (q (w 0x1f761c78c528eb3 0x2292463c0af0ef5 0x24dc0f7480d901a 0x2b343c3873a91ab) (w 0x1c8446388c90436 0x2acc01c87590e06 0x240c3f7475983de 0x1e7421583731106)) (q (w 0x231e36388f517d6 0x21f2475c8d50eb1 0x240e5c688f3835a 0x7f4488c13903a9) (w 0x191c4e049178a36 0x10dc5368a750d32 0xfdc3d788f513aa 0x1b2c33385ef0c6e))) (q (q (w 0x1a6649b873a886f 0x1a9434784950e75 0x1b1c48c88c70856 0x125639c873f11ea) (w 0x221dcc5bb0771 0xf341a18745074a 0x153c23484770e76 0x10ac2118425070e)) (q (w 0x1abc2b488f50b22 0x100c36586670bde 0xe9639c873f0e86 0x23ac1d2828d0695) (w 0x27521a5c4030072 0x13402981d703ba 0x1e1c24a43a58a36 0xe40f7834b11d6)))))) (q (q (q (q (q (w 0x1b9c22482248697 0x100c1a542258846 0x1d4c21b87328697 0xf363818745081a) (w 0x243a983a50e65 0xe8c1e6803903de 0xe421184250752 0xe96475834b0a8a)) (q (w 0xe941e6c42b14d1 0x274402786cc874b 0x10de11d88d3126e 0x2b840e581e706c5) (w 0x9bc09481630436 0x16fc310870304e2 0x11c39986b704ea 0xf3c0578425009a))) (q (q (w 0xe8c36586670e8a 0x108c1c38039086e 0x1ebc46383730012 0xea41d1874507ee) (w 0x23ac1a583a50846 0xe8c112404783de 0x23d42f583f70e8a 0x10dc023842b0d96)) (q (w 0x23ac1a583a503de 0xcca023c1ef1566 0x220b1c4c1005e 0x21fc37a422581e2) (w 0x10b421986fb0de2 0x195c19c84d48667 0x2f43c085dd10c2 0x243c08984390182)))) (q (q (q (w 0x1d94379875508d2 0x17ac19987630ed2 0x246434786cb0cce 0xcce47a87af06aa) (w 0xa1c199898f1019 0x3a43bb86b70516 0xe400480cd006a 0x21e40044287808e)) (q (w 0x11c0f782870a2e 0x1ee435b428788e2 0x28407280390eee 0x100c0238287014e) (w 0x2322050c047196e 0x263c55e40e58a36 0x11c3e98ab3019a 0x2860f78ab30142))) (q (q (w 0x29e05380a90ac9 0x2a63ac8225008d 0x8961fb865b0011 0x2bc072841b05b5) (w 0x3ac2108387079e 0x1994215800900a2 0x26fc1fb86c711ea 0x7bc0238759044a)) (q (w 0x170c23780a10072 0x1082054c0a90e8a 0xe8c0048051079a 0x11bc3ac80a70152) (w 0x11e46a80470142 0x143a050c6c3089d 0x260415540a9900a 0x39631f863105d6))))) (q (q (q (q (w 0xfb2075cb9d176d 0x94c09342258052 0xa2e002885a850f 0x1d6a199c1950571) (w 0xe9c2b2434b8b02 0x2b3a1d2c23d06c7 0x2aa21d4c00701e2 0x3c421243cd818a)) (q (w 0x201c087433f867e 0x106e41185b0821f 0xab221bc12f0fb5 0x6cc034443997ba) (w 0x125655d878c8367 0x169447388c10ac1 0x2fcc0af8b5c8a1f 0x1c3232bcbe70966))) (q (q (w 0x213c38c465b9142 0xd12366c71d0e2e 0x1ab43b246e786c2 0x20bc3a984130d5b) (w 0x104a378c6391046 0x1e5c33586f381c2 0x19ce33986f28cd7 0x1d423accca31799)) (q (w 0x2d43c7475b851a 0xbec227477790da 0x3843ac478185f2 0x187e097861e8eb3) (w 0x1e3603c823d0011 0x1474236836b0141 0x1d6621587588143 0x246462188231351)))) (q (q (q (w 0x19f61b3867c8f1f 0xe8636489730741 0x6d61b081b50cf9 0x23d23acc5c90eb1) (w 0x1d643a347b995fe 0x1f4e25f89308eb3 0x9023acc7590ea5 0x28c32a480d874e)) (q (w 0x216e03e8054909f 0x21b62e385cb0e79 0x2a2a43fc0a90bf9 0x157a460c36706da) (w 0x1f52463c5a1090e 0x231c1f348c98c0a 0x23ae1f8891491ab 0x1d42459c8b30a85))) (q (q (w 0x1e1e41987330f0e 0x245639b8aff166d 0x24be3a38c350ddd 0x240249fc42b1a09) (w 0xec437783990132 0x118c2308caf063a 0x20bc2f587fb0de6 0xe6607089190d96)) (q (w 0x11b41b589bd08a1 0xbe451a451d8a3a 0x2bc50086f2905f 0x2406365891f0cda) (w 0x224a3c2530539 0x275c58088c110b6 0x6b41b6811b053a 0x114412982db0362)))))))))) (q (q (q (q (q (w 0x239c46a83a7077a 0x15ec2d0860f0dce 0xa943ac878701ee 0x5c5708be281ef) (w 0xb6c08d87030362 0x9341b3836d1566 0x26f42b084510436 0x183c07b846f1186)) (q (w 0x1e1c417857b11ce 0x195207bc2a50eb2 0x11bc5ab8561074e 0x3dc22584b91592) (w 0x15ec2d0860f054a 0xb6a07bc7590f0e 0x22ec12985171096 0x15ec152882f1186))) (q (q (w 0x1cf232ac60f128a 0x19aa373c5d30bae 0x112c5648747015e 0x25145ab83870caa) (w 0x15ec2d0842b01ee 0x1fc207bc7590f0e 0xfaa32ac3e1109e 0x1bcc39b466b918e)) (q (w 0x19d4320866905d6 0x230463884630cfe 0xef422882db0362 0x27fc08d866b070e) (w 0x10ac25986e7128e 0x9d42bd88e70b42 0x19ae152860f0caa 0x93409381b10cf9)))) (q (q (q (w 0x230c4de856108a2 0x183c417866b08de 0x19ae2e0857b11ce 0x17a63d485e91435) (w 0x11bc2b0824d01f9 0x239c335844b0972 0x1e1c2bd85a10c1e 0x32fa07ec0f70eb2)) (q (w 0x49c42583611176 0x183c417851d04a6 0x14762e0857b11ce 0xc8c37389010e8d) (w 0x3f428e844b097a 0x183c2d080f70caa 0xa9421587870af6 0x173c3a840f78eb2))) (q (q (w 0x33840bf82ae81fb 0x104c33786050bda 0x157a157c2a501c2 0x170c2378afb101a) (w 0xe643a343239602 0x151421583c701fa 0xe663ac80f705aa 0xe642bd88e71465)) (q (w 0x1cca07bc75901ee 0x7a45394399966e 0x147639d86f70ef2 0x195607b80fd11d5) (w 0x1f7c08d8091055d 0x6c4559870304e2 0x22cc16d82410b3e 0x93c1c38977074e))))) (q (q (q (q (w 0x11bc416855f0436 0x101c152842b12ce 0xdac1b387590af6 0x19541e0845106da) (w 0x17b421c409181ee 0x1182157c17f0cfe 0xabc28e436d8dce 0x2044be84128873)) (q (w 0x19a433f85ed01c2 0xe1c497451d8cea 0x1c0c580846f0abe 0xdb433a86690872) (w 0x19542bd83f10122 0x246215875901ee 0x1474237896706d9 0xfc404883d50abe))) (q (q (w 0xf04228836b06ce 0x1d6407b86550af6 0x35c0e840918856 0xabe33a82af0dee) (w 0x118421cc5d30e99 0x2e1a157c2af0cd7 0x2c0414a846f0eba 0x15ec4c682cf0646)) (q (w 0x49c134846e8647 0x1c0c19183d50abe 0x263416782d3055e 0xfc4152842b0122) (w 0x3dc32a87590af6 0x101c3ac844b0e8e 0x158a048c0f70caa 0x212c093824f1442)))) (w 0x15ec3f78517097e 0x4d3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,62871522110316105037914252),(13,106115154051119),(18,6899911046515666509959),(23,954875282531164297),(27,623994626362167588360891498665),(28,1117014766332076160),(34,76171219038350535688724649),(35,74961887318280646809354361),(37,1071953480082833547),(39,1094495120404078731),(43,1040432681274703918),(44,62871226962398280093360264),(51,544755278406032920444406988938),(62,11678122127),(63,1657386792527913033),(64,172629432950834),(65,968376736571383955),(71,7674638254518985408648),(72,8966171583646313144379),(73,562999986569568278),(80,9298253517067185266906),(83,133605830647955),(84,1878134643665625147),(92,9187577560622870315190),(103,224852074258438),(104,224851671531530),(113,27202970889757340920266758),(114,129361814882706616601763866),(115,8966117539901095518355),(117,76171477315281164759916679),(121,1135026965348057115),(123,8966113035201755668539),(124,544999332492353592),(126,2031745),(127,9150404801458388541468),(129,981886983817609243),(131,73450729886136376067539078),(135,173174826385422),(143,222104838832168),(150,13208413748962376736809),(155,747804643539490373091471999016),(171,891425031574052344718489616454),(177,4888595568657767060404891605606545),(193,17531121683048928624328710),(194,67963150245879735727764341935806201900),(207,1076485117055426698),(208,71939831077705953421156518),(212,34456525915544701768908806),(213,98967926169768),(215,130304208887976),(217,918831641232777354),(218,8892402629446767059117),(221,138554573168781),(232,1022612225890252600466632581146),(247,9150666050929243381888),(256,75264118642582117221253288),(257,9187564043226113040535),(258,9187564047073665196177),(262,224307956097105),(263,596758433787095266784433242256),(265,1035937327380496551),(266,1080969475564880016),(267,8634112159971199967296),(270,17833685210871661313736710),(274,8191327264455261339783),(278,777460801234050365134383431720),(279,1135043460169924701),(290,73450730043780507719344328),(293,297140974715081595626671513649),(303,11437499272096421175318),(308,5132066197314572667333028580294858),(320,36573105438660073663946796),(323,12416549032),(325,73148203422956718444896391),(335,136352328261814),(336,38688024556625686398550030),(367,138551351525532),(368,16913465473),(376,7261360160768925175141195842125895),(379,8929061902373466005673),(388,103375185313602399407587400),(392,8781690634858845749382),(400,1094495120403939478),(402,601710798259604159010306146443),(405,53198934889708114599313542),(408,15637487750),(409,842270998598467723),(413,3911052058430999183366),(415,8191345281055344517259),(420,1004403330808021039),(421,1139544310817661106),(424,1630361895557636173),(428,16979919005),(430,599232499111769452597506064552),(433,1094498968694833299),(438,1585399023115403352),(440,1585405623944298624),(452,6936839127603273488371326264623110),(456,3473536),(457,2332699959924212464562009437978630),(460,12885655640),(464,5111783787710920992413178685767896),(466,1094498968694874259),(468,73148203427459771806474379),(469,8966135553199758000274),(476,9335137999663945965744),(486,69521425968616432762773638),(494,10552672637127211581454),(519,8590680151),(524,9335174031210683580598),(525,1878071421747232876),(526,1085496717980573866),(538,1032515441575166157706720682010),(539,93696215596106098189680687),(540,1966209),(547,121510733349021),(549,139103053611165),(550,37480832969660159670714408),(553,138553297944732),(554,3023201),(565,8276109519629990815796426610901030),(578,7505115550093248009750285254524978),(580,138554573144173),(581,106115422757008),(582,172627285393437),(584,1288149350664855574),(586,73450766923757856256327884),(589,14631256091),(594,8191322713021844512794),(595,1058442681200550027),(598,106115154428032),(599,8486331036855090684078),(611,74962293209714411527602344),(612,74962256325246109491724454),(622,216198623455821838),(630,1058470171944280203),(637,33853944816841031007174696),(644,8781708637711678005421),(647,75264635376617605148704950),(648,9335151511563212128460),(649,71939720181063231424790694),(654,13024500327944859377723),(662,4722911480552870125624),(665,4722875449006535221296),(679,576524531696156754),(696,3173164278885084381190),(698,747805852612901954708832616486),(699,1117012562409136157),(700,921139219441970303187357696050),(708,9335169526511208620205),(709,1058448728246075526),(714,576527280542253112),(715,172635809087538),(723,1121523865061097589),(735,3539072),(742,4464621029226359300143),(748,213856219643910),(749,9298280515572252205233),(750,218254266155014),(751,1747432393037717551),(752,222652312666118),(753,224851335921670),(754,224853617901608),(755,3449143),(756,58032608792108797467754543),(757,3514655),(758,3547451),(759,3383424),(760,7674638246272312606736),(762,211692274780913678),(763,1049465169229701263),(764,76169411027718040785748122),(765,3383583),(769,9187573042176412975271),(770,3547423),(771,963872585308356635),(772,220455571390504),(773,3187015),(774,3186987),(775,1139547611231617208),(777,3219787),(780,1040432681274704047),(781,3383599),(782,1089973376754573478),(783,4722830383870988599310),(784,3547439),(785,3186995),(786,19646963250823611354791942),(787,576510785451433998),(789,3547447),(790,3383611),(791,70372704010266),(793,4722929499351238279256),(794,8389353560),(800,3547457),(801,218258695880776),(802,3099395317538511470598),(803,3318099),(804,222656742391880),(805,8389353552),(806,224306009833544),(807,131955757547609),(808,981870489264390166),(810,9150679556780054995003),(811,5111783787106347402141422176354478),(812,9335124487216131956941),(813,1116998272918487097),(815,9003105606939157643476),(817,3383639),(818,3449175),(819,3514711),(820,3383643),(821,193530153369688),(822,3514715),(825,576511335945879611),(827,70371898605579),(828,544997684231667768),(829,1099011914909311159),(830,1085498366912733360),(832,208915598835803),(833,3449191),(834,3481959),(839,3416427),(840,3481963),(843,139104060383445),(844,1085489568872742976),(846,563012083009781840),(847,8486502191785355919560),(848,1094477526070509718),(849,3416435),(850,3449203),(852,3506241),(853,8929174493463661822102),(854,114856808354507320143347802),(856,544999332492476472),(857,999917328870465671),(858,1053958323832209555),(859,8590467128),(861,70377133670492),(862,576529479565672540),(864,8590688336),(865,133605831188693),(866,9187564043219535364161),(867,3440768),(868,76171514199766513923891408),(869,3506304),(870,5111761502067953406028900836171802),(871,1080969473349263407),(874,14832836817),(876,9335146978823103701131),(883,16107700353),(884,1099011912292032595),(888,794833676403340975669575827482),(889,1558296054712647739),(896,2629919),(899,747786514375139103323181146126),(900,9150639005139001606187),(904,14362787863),(906,8486321992267675230262),(913,117658213883932),(918,9187568552321285021865),(940,1135040711592984635),(941,16643530809),(942,76473745663672971553079447),(943,106115154485398),(944,981890282352779328),(953,130302598029450),(955,70373106704410),(957,119859250724886),(960,138553297944777),(963,2031808),(966,73448995856160250357997706),(967,9187451396604002271297),(968,8590467120),(969,157788509052976),(970,136355548889177),(971,157236270161942),(972,10552654622728702066710),(973,4722659247634971279374),(974,3449209),(975,3088705),(976,1094495120471548039),(977,8228072111824878878862),(978,1035947773545725979),(979,9187519004481060266153),(980,1441214007528063023),(981,106114953125934),(982,2891904),(983,8590655568),(984,4722884455657577693222),(985,824256599686439062),(986,1094498968963309715),(987,544999334170386520),(988,1117012562945998938),(989,74962256325246109491986630),(990,119311240405195),(991,1058448728514674830),(992,11142297321521979711530),(993,76473524293741835720483018),(994,157244794028054),(995,8228076619823022727334),(996,9335174016363987919017),(997,74960485190089013101658262),(998,2351232),(999,1292669994602045532),(1000,1121502421430018193),(1001,1121528812863414441),(1002,157236270161934),(1003,11142887365091176865806),(1004,1094477525801844870),(1005,11437526296992653131814),(1006,111829881547431942942285874),(1007,13423141001),(1008,8389558363),(1009,126457864577158),(1010,1085496714558021771),(1011,75264524673617020665036969),(1012,19193585678),(1013,9003105606937009922230),(1014,4722659249284238884890),(1015,1139543212648366288),(1016,1139547611231568050),(1017,576496489652731918),(1018,864759302471499804),(1019,66524816007216),(1020,1121530463808848073),(1021,3514721),(1022,176480206946392),(1023,562999986569617456),(1024,3121473),(1025,14295900304),(1026,3416379),(1027,2580767),(1028,102814874558598),(1029,4612208486017445404701),(1031,8781690611216795689130),(1032,50583440990256),(1033,3481903),(1034,76171219038350535755694252),(1035,599233709365912283561411625098),(1036,12483526683),(1037,4722830383871055749134),(1038,1040432131183337622),(1039,139103053766856),(1040,2892119),(1041,3416445),(1042,106114953126063),(1043,213310893555784),(1044,842269349062525062),(1045,1062978718233223343),(1046,1139547611231699122),(1047,121510666248348),(1048,1139547611231748312),(1049,16644571265),(1050,1085494517078286505),(1051,16175128798),(1052,8781492448434473517195),(1053,13208413754460270542886),(1054,72846562326922064265871494),(1055,74962293218737005958398120),(1056,1035930179346415643),(1057,8590114830),(1058,16644964481),(1059,1085498366644265136),(1060,3481969),(1061,130857655943341),(1062,1135039063399211180),(1063,102266997989527),(1064,8634076146023963771018),(1065,563013731270271032),(1066,8486484158686758821927),(1067,4722911480553876947000),(1068,4722659249284373151770),(1070,16040878255),(1071,1918659564040838266886),(1072,32340684347767820887670790),(1073,206716307144759),(1074,11142315338119445266446),(1075,9150639008432972570679),(1076,13651153631026661179442),(1077,71939720181062681064751242),(1078,131954281291901),(1079,1135028616293875868),(1080,109412029908191688335450154),(1081,13208332681418425950255),(1082,3121467),(1083,209460924923930),(1084,1071985919098314891),(1085,1071985919098216587),(1086,1139543212648317098),(1087,1292666692107460667),(1088,1071952929722843179),(1089,1139544862318485724),(1090,9335052420824927125704),(1091,8191345281055680061587),(1092,130853629173902),(1093,1071952929991499918),(1094,9335169527061703000269),(1095,1414193508872806426),(1096,1103514963975757970),(1097,8006792252681929171110),(1098,1589829496293703727),(1099,1080966175620202523),(1100,1085498367650955313),(1101,138546586230899),(1102,7416487435123968778406),(1103,1711436585461702748),(1104,136352327213111),(1105,106115422953655),(1106,8486502191235264069766),(1107,8486484144393913065499),(1108,13577366650333239574576),(1109,121510599155912),(1110,999919527894032538),(1111,1094477525197996179),(1112,134704738697353),(1114,100615380688935),(1115,136352328261805),(1116,1090000867967975594),(1118,9298280542513911234761),(1119,13872528070710125060152),(1121,9187577558973267247304),(1122,1035929630799093894),(1123,75264635376620353927921863),(1124,238050374803470),(1125,106115020226720),(1126,69955552220664109067963232467118645286),(1127,136905573081145),(1128,7261870236196289693586831184281622),(1129,1094477526070542490),(1131,1085497268139327537),(1132,73148203422957272563351750),(1133,1139547611231781084),(1134,842273747645841542),(1135,1121530462131003561),(1136,16913006721),(1137,224855966539786),(1138,1121530462063894697),(1139,136905573990569),(1140,999917328870744214),(1142,576510785988304918),(1143,157242646298711),(1144,1094498968359362743),(1145,1139543212648317101),(1146,8590688344),(1147,576511335945879578),(1148,68725584314442),(1149,8634076146574324023500),(1150,15906275496),(1151,175930249584696),(1153,9335137998015013798062),(1154,8892402629997260972201),(1155,13356005721448725102666),(1156,9187564047074940551344),(1157,1558314196654440474),(1158,8929066404873044705419),(1159,8590147606),(1160,8781474434586324058281),(1161,8966176068551893532811),(1162,1117012567240966234),(1163,1085468127255675049),(1164,3408000),(1165,70372703944730),(1166,3121280),(1167,70374851567638),(1168,9597616150),(1169,70377133506589),(1170,1842129483595890698),(1171,601710798849949524908637053062),(1172,56221766037669437796352171),(1173,576493191252230170),(1174,576491542320398358),(1176,1121523865061089449),(1177,623996742240588306150480822446),(1178,8486331036855090659496),(1179,16175161566),(1180,157236001693722),(1181,13208413754460270772294),(1182,824256049930616982),(1183,16644808832),(1184,9187550532427432263849),(1185,1121529913046130869),(1186,15772475614),(1188,1121530463204548777),(1189,1121530463808970968),(1190,75264598406563314047271062),(1192,14563672156),(1193,623997044361407791257462669479),(1194,1121529911972389045),(1195,1558296054712582203),(1196,9298276039463033012434),(1199,8191340772507713495179),(1200,1396163716999209010),(1201,8781713157805590659276),(1202,98417969029258),(1203,1121528814205984976),(1205,1441214007528054831),(1206,101167352135815),(1207,1121530462130938039),(1208,193519952724033),(1210,70373106712624),(1211,119861331779735),(1217,118209782145162),(1220,8523395679382683443335),(1221,70377133736028),(1222,139104932995265),(1224,1135039056150757441),(1225,1540279456911474743),(1226,8781442908838840983698),(1228,1666466560019808338),(1229,76473450493254742402875596),(1230,1666430276203339874),(1231,3763460089243790032902),(1233,76473745650166570851860680),(1234,9335174027361318961352),(1237,38689795660247138023440432),(1238,1558314196654506013),(1240,999917328870269063),(1241,8781713157805590683853),(1242,1085494518957662409),(1243,9187550532427432255689),(1244,1085498367919333552),(1245,1071985919098462378),(1246,1139544311555875029),(1249,1085496717980950733),(1250,15973703895),(1252,8120926273),(1253,8966104026352293486731),(1254,8670969634721742938251),(1255,1071983720075436198),(1257,1585337445967921181),(1258,8389140528),(1260,8929066404872709161106),(1261,576511335207223318),(1262,1139543212648243401),(1263,73148203431966121018425546),(1264,73148535482366097423524041),(1265,999917878961135639),(1267,1094477526137757862),(1268,175934276632641),(1269,589329584920792334981152489639),(1270,1139544862318362829),(1272,1071953479478657070),(1273,132505379938449),(1274,136903762043084),(1275,1139541013624946888),(1276,626472924366146514227314466984),(1277,162179173138438),(1278,7674638247921580048399),(1281,16443654365),(1282,1121523315305275561),(1283,9187564047075276161193),(1284,9335174030111171870889),(1287,9335174031210750632136),(1290,19193585690),(1291,1067475172176052429),(1292,9335174031209609765079),(1293,13577668391508340703279),(1294,14564376781),(1295,76473745663681218024734920),(1297,1121529911972421813),(1298,73450729886136926427529384),(1300,100065692762251),(1301,623997044324505297010300420268),(1303,7674638245172531814415),(1304,869295894964699280),(1305,16980123816),(1307,157236001693710),(1308,8966117537701804040339),(1309,1121529913046393045),(1310,1139543212648243404),(1311,1288079527045980215),(1312,102266796662930),(1313,1089990971155439762),(1314,74962256325246109492125894),(1315,1121530463137489065),(1316,13023977838920633810992),(1317,12618090910408166268950),(1318,12618090910408166268998),(1319,1396163716999208998),(1321,1139547609419407541),(1322,9335174031760506552529),(1325,1135041812513890484),(1327,4722875446808048959536),(1328,12765561280206010277917),(1329,8191327264457341853834),(1330,136351656190009),(1331,1058448728716075162),(1333,224854087524358),(1334,1441220608355999797),(1335,14020966716625669070901),(1336,222657211752454),(1337,409875948964806685),(1338,1819489987075645487),(1339,102816485294234),(1340,133605831155925),(1341,8781442908838773792903),(1342,4612095889978306191377),(1343,8892402596458196713614),(1345,3911052058430999224326),(1346,8670987650769452613770),(1348,12953387165),(1349,8597119583838905966732),(1350,1085464278963937319),(1351,1121529913046163637),(1352,1040428282691272873),(1353,106115422847144),(1354,12953542824),(1355,1085498367919390893),(1356,157236269916174),(1357,9335052420824927109274),(1358,8191340776356541169818),(1359,9335124487216131694765),(1360,1135012671227568284),(1362,98416425255046),(1363,8966135548799832473746),(1365,1094498968963571890),(1367,73450582456316567458594962),(1368,562985691509047338),(1369,16175055023),(1370,1040432681274695830),(1371,71939609680754869359984774),(1372,589329282504820461436558229638),(1375,31131758528153741401669642),(1376,37783101309035418944249882),(1377,1878064824006098994),(1378,576487143736950822),(1379,11437499272096421175334),(1381,9298240007917839073450),(1382,576519580135342127),(1384,9187564047074940698790),(1385,8634058074443668545626),(1387,13651113095330943262770),(1388,9335174031210079281335),(1389,9187564047075276095689),(1390,139100771745960),(1391,1071985919098724522),(1392,9664061455),(1394,8590385166),(1397,1085464278964977830),(1398,102816283992218),(1399,1071958427885191337),(1400,139104597278893),(1401,1139539913509036205),(1404,14020660535082456449116),(1405,1099011915781652655),(1408,15503966383),(1410,1139543212648366256),(1411,73450730043779953600913542),(1412,968374537145409671),(1413,8670987648018593210506),(1414,1058473471284658342),(1415,138553096110173),(1416,138554706436213),(1417,16175194339),(1419,8781483441785578791054),(1420,1121502421899878560),(1421,8191327264458147283090),(1422,6494042137350181625991),(1423,623997044361407791257462661287),(1424,1004399485672153223),(1426,9187577558973266985127),(1427,8670969634721742692491),(1431,111225640025577860217970735),(1432,1139543212648267957),(1433,1121528814205984944),(1434,914332989407846546),(1435,6174736449),(1436,8892393620597372297385),(1437,8228225256203448934566),(1438,1121530463204679849),(1439,1414189110826254383),(1440,13355929156955920621615),(1441,128105386942614),(1442,1121502422369714342),(1443,4362526768),(1445,134704335896755),(1446,15772401839),(1448,1753177),(1449,1103483076057931942),(1450,9039854957905986379926),(1451,8597218688323234226386),(1453,1071984816164249742),(1454,76171514199768713148104873),(1455,136901614297260),(1456,9187478466036227449016),(1457,127557711626329),(1458,1085473625149415592),(1459,21475369016),(1460,1697181528371671154694),(1461,9298276039463032750258),(1462,73146875099735434166681735),(1463,102265051635847),(1464,999919524135018579),(1465,13208386729564038815782),(1467,119860794843274),(1471,101167351849095),(1473,75264635363083714307678375),(1474,788225054022451334),(1475,75264635363083714307678358),(1476,8781442908837834277003),(1479,9003105614086855344295),(1481,76171182144862937689718954),(1484,981870491076845706),(1486,76171477315281164759933111),(1488,73450729886136926427553966),(1489,842273747646120104),(1490,1135041812513841332),(1493,113643749955257346237980728),(1494,1099011914909573335),(1496,6899906535768945041562),(1497,842270998262898835),(1498,842274297670353043),(1499,1094477526137757831),(1500,136903225057464),(1501,9298262511619103187123),(1502,8781492450084345192587),(1503,8781474434036232470663),(1504,1071952930192801931),(1505,76171182144862937689759914),(1506,968375087236792467),(1507,8523238036351483216022),(1508,1004422024049868934),(1509,68727597850716),(1511,9298280542513306992820),(1512,75264635255001721230229672),(1514,14966014038),(1515,126456051392551),(1517,828762948898177171),(1518,119857236893723),(1519,1288149350664855566),(1521,70730203930465924903460878),(1522,1139547611231748280),(1523,75264524642109965081100456),(1524,16175194158),(1525,8120893520),(1526,837755298705260571),(1527,117660226895895),(1528,9150620988537844391975),(1530,1094502817254269082),(1532,157234122645533),(1533,1441222257086570543),(1535,1819518574713471015),(1536,222654258888719),(1537,4722659247634904170513),(1539,1099011913835569335),(1541,6863017558368784269427),(1542,21475827777),(1544,224308761436232),(1545,824257699600760999),(1546,16980074664),(1548,8781708649254805168267),(1549,1914089222441812010),(1550,1585335795895197713),(1552,1135029712113606742),(1553,213858971246598),(1554,1121530463808970936),(1555,1085466478122492072),(1556,132503232192687),(1557,8892402629446632841386),(1559,792729753094307879),(1560,1121529912375124149),(1561,213858702778378),(1563,576523978181894170),(1564,13872496542763753201720),(1565,68727060570159),(1566,891425031574052344718489354278),(1567,8892402621749917253808),(1568,767614100285683728870908674075),(1569,532536),(1570,9003105606937009897652),(1571,1085497268340654256),(1572,1139543212648169648),(1573,1918673077040220094479),(1574,1089998668676251814),(1575,1121528814004240556),(1576,132503232192657),(1578,626472924403067052012930293960),(1579,7583834159),(1580,1010267275345448851108805279782),(1581,12282405030),(1582,8892402629994106716329),(1586,576496489585623057),(1587,8966189605742276354218),(1589,136905372786861),(1591,16912711773),(1592,16107307089),(1593,623997044324505298112966164652),(1594,16443080872),(1596,9187550532425552830630),(1597,9298262516566905512115),(1598,14630756445),(1600,1121530462466654392),(1602,8781438404139701903502),(1603,12214525975),(1604,1085496717980688557),(1605,8781474434036165386382),(1607,76473745663672971553325268),(1608,576511335945920571),(1609,9335174031209408135340),(1610,3099395317540994605066),(1611,9187564045974891733137),(1612,9150404794861318774800),(1613,981890280272298048),(1614,200662080110598),(1615,25390246441301327309316143),(1616,1360178899841269774),(1617,98414881103898),(1619,562999985562935343),(1620,8892402629997260775591),(1621,129359785358014605865205775),(1622,1121528813870317752),(1623,70374851715098),(1625,119857237680263),(1626,6899906534668695126150),(1627,120409073868934),(1628,119859250946183),(1629,837769592356388891),(1632,623997043402050974995499638963),(1633,1040455773703315625),(1634,131957099831405),(1635,136343804387383),(1636,1135035763588415581),(1637,5111711971772808855189187672096916),(1638,8707921672963121168558),(1639,1396214294466838550),(1640,1121529913448792245),(1641,990912328102002771),(1642,9187573050975391776947),(1644,1558304301049856011),(1645,128105185681579),(1646,108203104088588605979025455),(1647,106115422912680),(1649,133605830860978),(1650,1288149352678916110),(1651,16913399937),(1655,76473745663672971284644009),(1657,1117012566838542363),(1659,2031705),(1660,136351924822074),(1661,193530690535516),(1662,131951060058200),(1663,16912195675),(1665,138555109113945),(1666,16644046940),(1668,79173427519510),(1669,136354407858265),(1672,138548935131224),(1673,1878139591669481564),(1677,138552827412569),(1678,8965959893569615552647),(1679,157242646298646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541410,get4 s2541410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7465ee81d10ddd 0xfc4134851d06d9 0x81c58c42698af6 0x74433a866a855f) (w 0x15ec1f88269131a 0x11441b383610e8e 0x19543ac83c10856 0x101c225809101ee)) (q (w 0x2463ac80f70caa 0x1c8207bc91d15f1 0x89408341d18122 0x26b437742258d42) (w 0xc8e06a8a1484d3 0x1cda1b6c6fd0e36 0x1bba225c76d0b96 0x20045fd451d9532))) (q (q (w 0x1d342e385ae8cab 0x19a435c85af998a 0x1b7409786d08cd7 0xf04364840a8cdf) (w 0x48401b46c98f02 0x33dc1cc40378a32 0xd9c364471b8856 0x1a82364c3c1089e)) (q (w 0x20360a48759818e 0xe8638d86c90741 0x2a3c2278c290cf9 0x11bc361851b03a2) (w 0x6a2364c71b0742 0x120c30f8c410022 0xe1c47c84cd099e 0xfc42da8a6f0d3e)))) (q (q (q (w 0x18dc2f386831026 0xe4425288f51046 0x19dc48c85ef0d8e 0x1d2c3a4870f17ae) (w 0x151447087530e66 0x2d1c38744a58e06 0x14fc0ee8733099b 0x24421584a50b82)) (q (w 0x113c1b583670f02 0x1b241d0846f0d86 0x133e4bb894c894b 0x1f4c33bc2c7024d) (w 0x1b2611d88f1099e 0x1c6c0e88a8f094a 0x12961d0846f08a6 0x309a42dc42b1229))) (q (q (w 0x146c29d867d097e 0x327a459c36b06ce 0x2cdc20083ff14de 0x208c31b8737168e) (w 0x1c4a45dc9190bde 0x22cc38288bb0d92 0x216c547844f069a 0x12943b687250896)) (q (w 0x10ac1d0846f0d86 0x7421d0c4530122 0x114c1d0844b857e 0x1296572870e8743) (w 0x17243a946c395c2 0x1c1653282a08d93 0x134a42dc3e10d41 0x22ce3a9874b198a))))) (q (q (q (q (w 0x31e245dc2c30ced 0x25aa460c521027a 0x1ccc3a6870f0ffa 0x227a46ac3f10ffb) (w 0x133c47846558caa 0x26443a144cf8476 0xe8421580f710da 0x114c0488721057e)) (q (w 0xdac1b0882a81ef 0x20ae13f88cc8743 0x21b61de83c10d3d 0x301a466c2e1127d) (w 0x2b12475c3bd078a 0x1ccc3a68bd703d2 0x155c27588f982ea 0x2406470869f1186))) (q (q (w 0x24563b8812f0e31 0x238421588d51201 0x155c46148d58e06 0x24dc46a469f8d3e) (w 0xe841b0836b119a 0x284436844f03a2 0x114c22580f70f02 0x288c473867691ab)) (q (w 0x113c4fa83bd078a 0x1e3c39949018742 0x2f4248ec8e10ea6 0xef41e28a2311ce) (w 0x2476215891c925f 0x288c1078c97024d 0x1b541ea850906d6 0x24742e088ab13ea)))) (q (q (q (w 0x1c843c084531202 0x24407b88cd11aa 0x27d41e288c2841f 0x1c0a1e2c781089e) (w 0xd841d084e911f2 0x1c8410783c506d6 0x284466809111c2 0x112c46a85c101ee)) (q (w 0x145c0da409188a6 0x6d45af8ba0836b 0x6d61d085170cfa 0x28e4063858b09d5) (w 0x234a107c2250d3e 0x83c26784df020a 0xdac3c084530b86 0x113c0da83a106c2))) (q (q (w 0x2334050809111d6 0x20c2c540a181ee 0x13a42848b5f176e 0xdac1b080a10b82) (w 0x23340e888eb089e 0x23b2048c09101ee 0x1bbc3878cf7016a 0x1c6a050c8330e8e)) (q (w 0x3de04881d10582 0xe62082c0fd1a09 0x2acc58088c307e2 0x3dc417857b0856) (w 0xf0449741b58122 0x89637387fc841f 0x49c25f8b3917c9 0x239c1f882248733)))))) (q (q (q (q (q (w 0x3054112c7030af6 0xb1416483670732 0x10ac10784510b76 0x6d404880f703a2) (w 0x11bc4608224836b 0x239c1ea83d90abe 0xb241b381270732 0x83c22885bb058a)) (q (w 0x7440da857b0856 0x1fc2107c09101ee 0xac4473822587aa 0xb241b084e9024e) (w 0x15ec22885bb058a 0x239c56e43678b82 0xd9c1de83c11446 0x15ec0e8820f036a))) (q (q (w 0x744160809101ee 0x2440e882cb0122 0x4443808bfa836b 0x83e38187330e9a) (w 0x2d7c307897704dd 0x15ec11d8c070592 0x2440da80f703a2 0x3de58887508123)) (q (w 0x9cc58480c50011 0x746129826e836b 0x2f021b3c01f177d 0x199c1e843998b82) (w 0xef65eb82628743 0xf062bd87f9143d 0x239a1e2c2531925 0x840a8444b8afa)))) (q (q (q (w 0x2bac2fb81d6889f 0x1d1c1c7826888a3 0x2fb2267c7450ea6 0x73226fc1110f2e) (w 0x452284c81317ae 0x2a4a2c5c6290bd6 0x17de15e85bb8e5a 0x131234fc1291879)) (q (w 0x7c14546e79602 0xa2e26d8aee803f 0x1c6e1ff84010c99 0x15a3c0c2550539) (w 0x2fec175827503ba 0x2d4c2d2405785da 0x1c0408947f18522 0x8ce1198bc48ffb))) (q (q (w 0x44a419c42b113d 0x2c42f148ab81a6 0xf3622c83cc919b 0x2ec246ac51b14fd) (w 0x142c4fa48e181da 0xa5c3e9853d1456 0x32a475c121097e 0x191247cc003000e)) (q (w 0x71a480c3b3013a 0x1464484491d82aa 0x24be2868a969213 0x117a49fc64105d9) (w 0xda445c445f8f5a 0x251e0038b888f5b 0x222e28f81971115 0x24aa4a6c1dd0f21))))) (q (q (q (q (w 0x174c207494f82fe 0x257611c8bb292b7 0x25a607780a510a1 0x9ba374c5670dd1) (w 0x51c24f4973852e 0x1d7450c860e92f3 0x25ee2eb87328ebb 0x170425f89490a81)) (q (w 0x25f63338a4c9293 0x1fd607080d50fe9 0x169220bc38f082d 0x26062c3897f84a6) (w 0x1c0a4c2c665079d 0x327427e498783fa 0x26461b08346931f 0x1b9232dca650cb5))) (q (q (w 0x2d5c2d0499783ce 0x31524d3c94b1343 0x282423949a989fe 0x12fc41885191282) (w 0x26b616487209283 0x161c4a08c6b024d 0x206c38549af9296 0x210a383c7070e4e)) (q (w 0x137c39249bf92f6 0x310c3b044918922 0x25ec175876089bf 0x271e4bd86c09383) (w 0x258a4e8c3f90f5d 0x1ada4ebc4e506be 0x2b124f2c5a504ea 0xd4c22681e30256)))) (q (q (q (w 0x1a3c0bf8b4109aa 0x1a7c3e3412b9232 0x1b1c38186831566 0x6c416487210256) (w 0x1a34479874b08d2 0x9d414482850bca 0x14942d6858f0d6e 0x11c43a781a30e92)) (q (w 0x25ec39989e50af6 0x26bc3e98a53024e 0x154435286c68257 0xf2c1f587448d3f) (w 0x11f44968301015e 0x16842d284a104ea 0x159c1c386c70d06 0x1d2411385510aaa))) (q (q (w 0x4ac38786c70d4a 0x25d21e5c97b135e 0x1b0413a83731132 0x10ac40f84bd0b56) (w 0x49a2d5c73312f6 0x1e4244cc2c9140e 0x23ec25f835f11ae 0xb242e081270842)) (q (w 0x1c8426585b71132 0x153c1c385870796 0x1d3c399897b0ace 0xc045eb87b091af) (w 0x170428d88d90e06 0x226246cc74f0e92 0xe3c3a288d90b6e 0xf2c39088d70e8e))))))) (q (q (q (q (q (q (w 0x159c2a785850b0e 0x4ac3a789af12f6 0x27a42d243cb8b72 0x1ccc2f786370796) (w 0x15ec28743cb92f6 0x11a41e5450f8256 0x132c237850f0e9e 0x26421e5c9af0e92)) (q (w 0x139402988830b56 0x1d2c43e851709fe 0x253458240538796 0x161c0d68127097e) (w 0x25ec399887d00a6 0x183a029c3cb0e96 0x18dc029847113d2 0x25ec4d787330bde))) (q (q (w 0xa5c09c87c680a7 0x143e0f489aa8797 0x161e1fd80b7079d 0x16ae3a386730e41) (w 0x3212339c2d30ea5 0x20940ec4899831a 0x170463348d78b82 0x331435f85b091b3)) (q (w 0x199c1e946bf8ea6 0x106e20d891891e7 0x1d343a985c7198a 0x25364bd86ca91f7) (w 0x1cca4c8cc570e05 0x2b0c48c49ab85d6 0x95c1278562935f 0x17040c689ba93cb)))) (q (q (q (w 0x27be05a890e93d3 0x11824ffc1f10f21 0x14642a04a018862 0xa646684a07896e) (w 0x16843c085a88533 0x282634883908f03 0x106e27885c70835 0x113c0ea4a0b8ace)) (q (w 0x2ac121444f83ae 0x90e1be84628157 0x1652506c25b1879 0x296c6564a118506) (w 0x27cc2a04a13984a 0x289e4f985429443 0x8de11b8b1319c5 0x2641d8803f0c89))) (q (q (w 0x19b46578a6112ae 0x1b2c2f58113001a 0x23d418e80d3121e 0x5ec42f49578d82) (w 0x44c156803d001a 0x201436585eb121e 0xfd43264a2d9232 0x59c0d54a3587e6)) (q (w 0x11944108a4a8357 0x10f4360482187f2 0x25ec4ff443d8b92 0xe861d086ca93ff) (w 0x2a1251cc5690d79 0x2cd42114a5188da 0x6c40934a578842 0x76c03b821894b3))))) (q (q (q (q (w 0x25ec48742198096 0x29764bd891894b7 0x1c7a504ca0909a9 0x1caa530c72f04fe) (w 0xb82532c76701c2 0x20fa534c97b05a6 0x24aa537c1210a1a 0x7a40e3492b844e)) (q (w 0xa542ed82f294ff 0x2fe4403848c8bb7 0x7f45484807844e 0x1234069810e9503) (w 0x2a1e51e8052821f 0xf441e983b10735 0xbc193808a8737 0x1ad4428402f85fe))) (q (q (w 0x247a1d8c00701de 0x5ac3f743d3816a 0xcf445c46b59892 0x10a219ec77300d2) (w 0x30fa3b9c42510de 0x339c42147ef8daa 0x1cb4160806b015e 0x21be1188cdf0476)) (q (w 0x3302548c0af1085 0x2f3c26282fb065a 0x2baa54bc2310476 0x2a8e1188917184e) (w 0x80234fc4690d3d 0xac41b342018e5a 0x6ca1b3c5c111ba 0x46a044c0890596)))) (q (q (q (w 0x22610380890596 0xb0410a85b715b5 0x2dfc0b980890b82 0xcb42d18bb905f2) (w 0x8ec1968bcf15ba 0x99c1b3801904d6 0x2b72044c23111ba 0x16942d48bbb0986)) (q (w 0x8c417d82670112 0x170442689d68113 0x1d243ee87448367 0x81e3a3874f0e96) (w 0x240210aca5d0d46 0x1c42aa83d10606 0x1a3c351866506a2 0x1b1c47a8843121e))) (q (q (w 0x11a4160897b14ba 0x1d243a5875316a2 0x86c2068bd50e9e 0x2374063800b015e) (w 0x2374063845b0476 0x1cb6063845a8607 0x2741e747dd91ba 0x1b1c038866501c6)) (q (w 0x210c4878b511246 0x1f742068bd50d92 0x2bc15283030b5a 0x38e46e80c70016) (w 0x19940388393079d 0x248c3638843121e 0xcf42f843038b92 0xac4165816b18ca)))))) (q (q (q (q (q (w 0x16142e985a30692 0x49c17f874d0706 0x1d4c54f86591352 0x2f543a78b510606) (w 0x2bc11882a5081a 0x170400c8b7f0016 0x31c23882670112 0x116c07188dd0476)) (q (w 0x1d5a00cc8dd018e 0xc0a044c763081e 0x1c0a071c75507f2 0x320200cc3670032) (w 0x2004340430398f6 0xfc4688433d85da 0x1d3c2a885670b4a 0x1cb447086c70d4a))) (q (q (w 0x12cc0c882c919ce 0x12ec2338473024e 0x170400c849f189a 0x99c118823b0436) (w 0x6646e802704d6 0x2e941d683bb0b49 0x2bc673890e86cf 0x8c41b38423019a)) (q (w 0x31c181823b0472 0xe4e00c826711ba 0x3341c985f714b5 0x8ec18183670846) (w 0x31c05782310472 0xc0e00c826711ba 0x109444884d70b79 0x16e464043678846)))) (q (q (q (w 0x205a1b3c2b306ce 0x170c18183670566 0x31c13382390476 0xf3a181c8dd0032) (w 0x1b1c33288f516e2 0x38e071876886cf 0x38c500895b0c9d 0x38e4bd86cb0ff6)) (q (w 0x1e243b68d1b1495 0x25ec363866501c6 0x1cdc410873481c7 0x128429a81e90e7e) (w 0x25ec2328b630c9e 0x1b1c35282068727 0x1c41ba8388840f 0x1d345a887470e8a))) (q (q (w 0x85449b83931086 0x1b2c42486650ff6 0x25ec04483910d8e 0xb2407187448113) (w 0x2c057823b054a 0x12ec1188127018e 0x2c0448837189a 0x31c01380190606)) (q (w 0x2bc133826b11ba 0x81a044c21b0476 0x1c0c3df85c30a42 0x9ac10d897b0112) (w 0x2374063826716fe 0x6611d83030032 0x22641282b103a5 0xb04071cce70035))))) (q (q (q (q (w 0x8ec2fb8703040f 0x23745bf80190112 0x66118826704d6 0x1d3210ac35f0f59) (w 0x25ec399879103d2 0xe260908c148607 0x1b7c371869f0db9 0x25ec10589bf00de)) (q (w 0xdfc2a14393931a 0xcbc45880310a16 0xe4c381403182e6 0x168c2b3803103fa) (w 0xe2409384bf0fa6 0x2bc118823b0436 0x99c00c800304d6 0x5ce0ca8aa28063))) (q (q (w 0xc4197c51915a1 0xc6135823b08e6 0x11c41a08a3d1959 0x66c43e84ff1172) (w 0x99c00c823b0062 0xdfe4fa80ca8063 0x2bc08d8a8b1a11 0x804163870312f6)) (q (w 0x12fc093805f1426 0x2f242e185390a6e 0xc135817306fe 0xc45e782390032) (w 0x17e11882670476 0x1b7c3718ad70db9 0x1ac03781b7010e 0x25ec52e88430d46)))) (q (q (q (w 0x12f405780330236 0x10741008703097e 0x2a842d2856708e2 0xc10d805f1176) (w 0x2f3c25f8127031e 0x8c40188a130402 0x6413381730476 0x2b5c3b2403184d6)) (q (w 0x2b5c37b40338ed2 0xce01980d50df6 0xcc37a80d50ec5 0x25ec52e890f0d46) (w 0x25ec3c887328067 0x74c0ee82310112 0x17e1358019032a 0x17c035886f137d))) (q (q (w 0xefc1d7405f815e 0x17e02f8702810f 0x257a044c5d30035 0x25442d2417387ae) (w 0x8061f2849e831f 0x286a188c5c10622 0x331400d86011092 0x339c3a687530222)) (q (w 0x114c0b983a88713 0x148c25d8c151176 0xdac5e488b90b86 0x16942d1837f06c2) (w 0x32a0b9c0031406 0x30545d2436188b2 0x148c1bf8a050b4a 0x170c19f89cd0846)))))))) (q (q (q (q (q (q (q (w 0x169219fc00306c2 0x152043ca43010e 0x281409381b71242 0x170c05783450a46) (w 0xac40b9833f19ce 0xc402f81bd0566 0x8ec11c82310032 0x99c2d28bbb05fa)) (q (w 0x48410382e480ab 0x1544a28345952e 0x99c118803100be 0xbfc1a088b880ab) (w 0x16dc50284c30a46 0x170c02a8c150b0a 0x6f401880190476 0x16a42d282b100be))) (q (q (w 0x139c019405584ce 0x30542db8a0508e2 0xd12019c5670582 0xc13584730622) (w 0x169402a85c10066 0x8c40de8173067e 0x17c15882b30472 0x8ec057801904ce)) (q (w 0xd22188c0310436 0x5c3678ae10fe6 0xaf40d881b70236 0x2b2c2388a05024e) (w 0xbec17e83830622 0x17040198ce71776 0x2bc10d85a500aa 0xacc1588173067e)))) (q (q (q (w 0x64018805f037a 0x8ec11c823104ce 0x1be44768766802f 0x1ccc0f488108067) (w 0x5c1f880af0066 0x5cc19f8b0f19ce 0x17c0de82b30562 0x8ec11c80190062)) (q (w 0x17c103823104ce 0x25ec32840338062 0x5c1f880330582 0xac40b9833f015e) (w 0xc402f81bd0566 0x8e411882670032 0xafc18140178476 0x5e018805f002e))) (q (q (w 0x1ccc3a381e90679 0x2b2a00cc74d0ea6 0xcaa018c5c10336 0x2f3a019c00300b6) (w 0x2c7a02ac297097e 0x25ec1a4405b978e 0x15402d827080bf 0x8c411d8127052e)) (q (w 0x15ac4304055802e 0x5ce67384ac80b7 0x170409381f91221 0xaf415884ad0462) (w 0xb0402a82c105c2 0xaec609419b857a 0xbc03585f4840f 0xbe45da806902ea))))) (q (q (q (q (w 0x102406588f90232 0x168c1ed857d057e 0x5940af8bcf1262 0x176c3818a930246) (w 0x9bc057812912da 0x66c5a282bd040e 0x12b2017c2c1052a 0xbc10382c105c2)) (q (w 0x228c0cd826d057a 0x17044e28090805f 0x4e414987c680d3 0xb3c065c12703f2) (w 0x2324685411985a6 0x173c5f585bf19f2 0x4641708d048337 0x1c0c08c8cff0e06))) (q (q (w 0x1b2c2f587d48233 0xdcc29f8c708463 0xb4c36487cc8527 0x222403588aa8567) (w 0x11645f743118b82 0xc4454c81150e4a 0xc462e0888900d6 0x2f7c22c80b70c0d)) (q (w 0xc443758113022a 0xb442e0888900d6 0x1bba159c2b3005e 0x347c2fd867513a6) (w 0x181c487431187ee 0xcac18887528657 0xb34017875105c2 0xc463af80af059e)))) (q (q (q (w 0x23bc3a98c6f0f9d 0xbc18886c90656 0xb34167875f015e 0x342c319428f851e) (w 0x464170876d0ed2 0x30844f2896f0ea2 0xf1c22c83e107b6 0xb3c1668257051e)) (q (w 0x32a08cc75f037a 0x38a065c1190566 0x49c38185c10fce 0x1d32071c2950196) (w 0x1c0c071898d0112 0x172433940898196 0x22406587030036 0x2bc651826e8113))) (q (q (w 0x1c0c07e801a81c7 0x12b2044c0890196 0x263436441198196 0x464159c0fd051f) (w 0x2241678ce68233 0x10c464840898232 0x20745de8b988233 0x58414343118a42)) (q (w 0xf0c42384088657 0xcf628c8c25195a 0x49c1698b4d11f5 0x2e1c09c856704a2) (w 0xe414a827104de 0x74c035810e867f 0x43e057821b04d6 0x43c5a28a0b1705)))))) (q (q (q (q (q (w 0x1bbc0d68b4d0e96 0x7cc16982d10ea6 0x1c8419f8039052a 0x31d45c1410f8e9a) (w 0x43c01c82950272 0x168c19686e683e7 0x7e441287f104a2 0x7e601c8b45052a)) (q (w 0xe8c3a28b5106cd 0x31c404987470846 0xb8c08b81010212 0x1b1a049c7210ea6) (w 0xfc42af8387130a 0x1d74307857b0e8a 0x18745a6846f0126 0x7e4179861918b6))) (q (q (w 0xe414a810f03e6 0x144a049c33f015e 0x165a080c1270272 0x12b2084c5fd100a) (w 0xe2049c4390126 0x17143a8410f85c2 0xacc00d40398072 0x1a0200dc0930e06)) (q (w 0x243a0f9c6f30a96 0x2acc00d40e381c6 0x224256401b8126 0xb0400dc01b0196) (w 0x9b2065c1730127 0x32c15e8055040e 0xbc049810f052a 0x5c13840938036)))) (q (q (q (w 0x43e14a8b450197 0x32dc3a282b306cd 0x2c4c478897707ae 0x9bc05780250b82) (w 0x180c1f8898d00aa 0x6c04982bd021e 0xbc2e14055852a 0xaf42dd801b00aa)) (q (w 0x1d4c01c80930036 0x6c017801b0582 0xbe2db85428037 0x1d4c1638c6f10a5) (w 0x48449a82750592 0x6c3998ab3106e 0x170c58985610ace 0xd9c3a240398476))) (q (q (w 0x25dc1eb8b63196e 0x9bc25f87d3015e 0x303413a8751176e 0x25ec2f7863705d6) (w 0x23c411b8039024e 0x6c399823b1626 0x9c35040398b86 0x8468e40278052)) (q (w 0x24e0d6895c80ab 0x1d1a087c3fb01f1 0x23e4088804f14e2 0x6b41954173815e) (w 0x22fc3a041f991a6 0x17ec3ce863705d6 0x23c2103c97b0bfe 0x25740528093033e))))) (q (q (q (q (w 0x7e41394093800e 0x41a052c23b04de 0x294053885d0926 0x8ec002809304e6) (w 0x177405881108127 0x29fc2ba803d0c2a 0x68c31b85fb0c36 0x7a409382a105d2)) (q (w 0x132c3a6873304a6 0x1c0c462846f0016 0x6c4bd885d0926 0x4a42e18039054a) (w 0x9cc137816104ea 0x2e05280cd0476 0x107c083c4eb0a45 0x3ac2ce83ed0756))) (q (q (w 0x24c15a82c90372 0x52401388f1014a 0x5842b08255024e 0x170c11d827304de) (w 0x1d4c40586ee804f 0x3c416487470e66 0x9c004812701d2 0x170c04980390036)) (q (w 0xe1c1398161014a 0x158412a856711e2 0x9e11d826f0016 0xb243a3880b0ea5) (w 0x49c4048cb70dde 0x95401381450e66 0x23c42b083870ace 0x9bc05281610016)))) (q (q (q (w 0x2e11d801b04e6 0xbac65b8275176d 0x17ec21a86370e8e 0x1bbc3a981110bfa) (w 0x17e4066897b0e66 0x494164823b058e 0x53a013c0af0036 0x95c62d8afb171e)) (q (w 0x217410740eb8246 0x1b64083419f92f6 0xb940cf85610b6e 0x2bc00d80e900a2) (w 0x170c0758039004e 0x2c15a80cd0476 0x3a62e180930012 0x2448981950a45))) (q (q (w 0xe404980e911a6 0x184409b40e98b86 0x334469817502e6 0x186c3f9811100e6) (w 0x9d417486370bf6 0x7a40a9814113ce 0x1d3439981270012 0x3a423a85210e06)) (q (w 0x6c4bd825901d6 0x9c05780930476 0x24e01c85c30016 0x198c07c86e90b0d) (w 0xba43a8863707f6 0x49c3a281e9052e 0x6c4bd874d0e66 0x3a65db870304ea))))))) (q (q (q (q (q (q (w 0x159c14b810f0ea1 0x2bec39981270e8a 0x31c13a825301d2 0x6c0138093176e) (w 0x2c2e180390476 0x1ce434f873e8017 0x9b2013c97b0e76 0x289c36f40398196)) (q (w 0x24e0f481e70ef2 0x32e09f82970071 0x157a044c08912f5 0x263402940e98af6) (w 0x3ae2e489d280a7 0x2232022c5190089 0x141e640f9888a 0x43e2ea8bfa820f))) (q (q (w 0x280209bc5d30485 0x145c61541738b92 0x7e60448348833f 0x25a2023c5cf008d) (w 0x484019420f800e 0x8de14d87e68067 0x21b2121c5d314bd 0x171c32a425185f6)) (q (w 0xa5628d845084a7 0x2be2150c98d150d 0x172449142b399ce 0x58e17d816285d3) (w 0x15a195c2e70bd1 0x175c29640578baa 0xcfe2ea850e865b 0x20aa049c1dd0125)))) (q (q (q (w 0x339c00c43458ba2 0xd262eb878e8033 0xb9e173897b05d9 0xbb608a85fb0c6e) (w 0xd860cb851f03ad 0x8da023c58f008d 0x145c4cd42378242 0xe0e2e28a3886d7)) (q (w 0x27e21c9c5cb0d75 0x1c19243a98522 0x58e1c08162864b 0x44a1c0c5190cad) (w 0x1be03781e70f26 0xcca1d5c4bb08dd 0x4e4381433381e2 0x346c21e8722875b))) (q (q (w 0x17ac3e243af8f5e 0xf3615586310777 0x2bc1e68c650da5 0x33465c814f04e2) (w 0x25ec22c811d0216 0x6c0fc89350436 0x27443a2410b8e06 0x27cc17f867d0216)) (q (w 0x25ec2be85c3015a 0x6c429f8373036e 0xd7411e82df0372 0x31ac0908935024a) (w 0x25ec3d7423d8036 0xb7e1f8801b06e6 0x1cec38f889502e5 0x11921e6c7430e6e))))) (q (q (q (q (w 0x1d921ebc6310ff6 0x2cfc3bf86df14fa 0x79c218881087f7 0xfec39886d30e4a) (w 0xb7c29f43d787ae 0x16940dc81b105bf 0x346a11ec4bd047a 0x117c1f883eb0692)) (q (w 0x5c4bd8b0f010e 0x21e00d81f90472 0x25ec0438459075d 0xb1c51287030036) (w 0x48463580390426 0x14fc1b9823d0b86 0x48449a81b90362 0x2b343a5408798d6))) (q (q (w 0x1c0c00d897b0e42 0x48449a821b144a 0x8e6043851718d6 0x34441f883ed16a1) (w 0xe400b82c70426 0x21c2e0823906ba 0x24d4092801b12f6 0xf3200bcc6b0242)) (q (w 0x1b544f9842107ae 0x1ef41b983f112f6 0xf0c2a1821b0036 0x14f428b85c10b52) (w 0x156c38181b90362 0x2f3c51289350b46 0x4846358125002e 0x2c4c048865e802f)))) (q (q (q (w 0x1a5c25e87ef103e 0x15ec3078be511b6 0x49400b82c906ba 0x6e463581b10242) (w 0x6c428d82de802f 0x1ea043c0170372 0x9ac2b2421393e6 0x16942be82128473)) (q (w 0x8e41f5423d828a 0x8e41f08b548473 0x26fa11cc5a51566 0x2d2c13780af0036) (w 0x8e4559845b084e 0x13417f846f0cfa 0x1f8c11e89470fca 0x31ac04385a50afa))) (q (q (w 0x1ac57581451372 0x146c29f81ad11aa 0x1360d881b9002e 0x8ec5da8bbd0011) (w 0x2bac0a2851b009a 0x5e00b81b1035a 0x26aa026c11d00cd 0x21e4bd85ef0c6e)) (q (w 0x21a11cc84f0ac5 0x15f4463423d84ea 0x29940f487d685bf 0xd262fd861b0226) (w 0x2f7c2f5898301c9 0x17c044872117ba 0x253202fc4590036 0x11643908bdf0bd6)))))) (q (q (q (q (q (w 0x2a43a3435d8036 0x1c845ef85fd0ea6 0x2c2c43d888a879b 0xa2e145853c87af) (w 0x7dc29f8b7709d1 0xfee281818d0fca 0x142c3ec834b05fd 0xc2c18781a10096)) (q (w 0x20d409e853d006e 0xde2e084b703fa 0x2c2a0d0c87f0fa9 0x14544b1434b8062) (w 0x21ec5e181d68813 0x14fc66d853a883b 0x107e56f850113ae 0x1c4a210c02307d5))) (q (q (w 0x2d438e4427816a 0x1e2c431871c886b 0x1dac431871288a3 0x17bc35784510862) (w 0x17bc33a8cfb05c2 0x157c2b38a3b05c2 0x11464de8459073e 0x1cdc229c28d0b29)) (q (w 0x114c3a1445f9a16 0x8bc22f84311a06 0xb842f7867519f6 0x159c51d84510036) (w 0x26f422c839f0abe 0x1c0c42981f888a3 0xa3439744538ea6 0x124e22c83cc88bf)))) (q (q (q (w 0x19d433482690ea5 0x19dc58787b919f6 0xf7c24f8ab7027a 0x17044ac82e1070e) (w 0x9a611d845108b2 0x1262256c5c1124d 0x142c09384b71952 0x2ae226bc5c10592)) (q (w 0x12b409382ff07ae 0x114422c85c1153e 0x29141f544ad8476 0x144417f855b0616) (w 0x1c3a185c0690b82 0x13a63a884031422 0x1eec1ef855f0ace 0x1704422830b05f2))) (q (q (w 0xc2e11f823b0192 0xc2c4da84d705fd 0x9a61348451095a 0xc2e2af859907d5) (w 0xc2c1ea855b0b49 0x170424b82bd053a 0x8ec06487a7024e 0x6438144ad847e)) (q (w 0x123c1cc82bd09af 0x1e02275c5670966 0x157c07484eb057a 0x1f6425683d907be) (w 0x116413487a7024e 0xb1c37742698476 0x333c31485eb0646 0x4a422c80b50e8e))))) (q (q (q (q (w 0x8ec38785c1093e 0xc3c24f8143024e 0x104a0a1c2690b82 0x1d1c3a984310cd6) (w 0x3342b0856704d3 0x12cc22c838715da 0x17042b283df092e 0x64452844138592)) (q (w 0x163420985c110f2 0x5940938aed0592 0x15841ef8497093e 0x11642e081430aca) (w 0x12cc134414388a2 0x159c1c3849b105a 0x15941ef84970ac2 0x9a62e084590286))) (q (q (w 0xbfc13481ad11b1 0x5940938451136e 0x15941ef849f092e 0x6c3e542698b82) (w 0x10bc21682808827 0x1c3c3a885ab0b26 0x2114363879d0e8e 0xa062508315096a)) (q (w 0xdcc231865b1381 0x24bc16987fb0c82 0xb6453486cb0b7e 0x49c0d182810f76) (w 0x170424f849702ca 0x104c22c838707be 0xf7c24b849f02ca 0x9a45b583e10b82)))) (q (q (q (w 0x50c2b285610ace 0x1d4421889c884d3 0xf542d287530e8e 0x2d2c381826503f2) (w 0xe9c120849f028e 0x11640a1826907be 0x5040938af10b82 0xf7c5a58241093e)) (q (w 0x50c03485c1074e 0x10cc4e4424184d2 0x7e43a387510dde 0x203c140c4590e06) (w 0x15ec16c81ad0362 0xf9413844138b82 0x170424c849f0b36 0xf6424785a8895b))) (q (q (w 0xc2e1858496891f 0x12b41358265091e 0x9c2256c55f0b82 0x49c66181410402) (w 0x1704256858d0826 0x9042af826908a2 0x104e42284e88403 0x15ec2b38127096e)) (q (w 0x2f8c39044ad8932 0x27cc0ea870315c2 0x107c49781ad0362 0x12b409082d90992) (w 0x273c17f857b0436 0x80422884590b82 0x9042af82690286 0x24bc1098888895b))))))))) (q (q (q (q (q (q (q (q (w 0x32a2109c1270296 0xbfc2858213096e 0x15ec2568413136a 0x157c2b384510b82) (w 0x8045538007000a 0xc2a109c1430482 0x1ac249430b8b82 0xa742e0888905a2)) (q (w 0x7520a5c48f0296 0x12b60fa848f835a 0x12d62e0886b00f6 0x1d2c3a98ac10ddd) (w 0x1164390874d17ba 0x132416880188993 0x12d622c84b50e06 0x12cc25a81ad14a1))) (q (q (w 0x49c185814b0932 0x28c10989590f4e 0x8045538005000e 0x9a4120855f0ace) (w 0x114422c85c10286 0xbe40dc89628287 0x52e2e08121098a 0x1d1a100c98b0dfd)) (q (w 0x1424300421381aa 0x1ac10082130226 0xe9c1ef80090056 0xc4158856507c2) (w 0x1c0c6738b0f05c6 0x2e4c0ba85990c06 0x52c09381710b82 0x11640a180b90b36)))) (q (q (q (w 0x80667384a48173 0x22c03181bb12c5 0x2e4100806b15c2 0x6cc093817102d6) (w 0x11642e087030296 0xf4c39540b98286 0x113a0a5c7190ece 0x2f0a0b8c127031a)) (q (w 0x5c20ddc5c119b6 0x68439541718b82 0x1d4a0d0c7850ece 0x802109c7470c96) (w 0x6ec0b88b5b00d6 0x2e62e081430172 0x17041b7836509c9 0x1ac0458cfc8377))) (q (q (w 0x9040fd8cfc8483 0x63409381b30376 0x16a41f889f515be 0x90622c8ce70b82) (w 0x9a62e081ab1785 0x17041348b1702e1 0x6340b4812685c7 0x101c3ef8adf03b2)) (q (w 0xb8c2d4824113ea 0x50c10085c100d6 0x9a4517820082d3 0x10240dd81b302da) (w 0x6ce2e084590242 0xf542b282b11251 0x4845c981b30b52 0x5a60b487030b82))))) (q (q (q (q (w 0x49c4dd81ad024d 0x2e62e080b902d2 0xd2c0b4c9651509 0x2dac2c68c450062) (w 0x2e622884590172 0x6440d9c0cb024d 0x19ec54280091266 0xb720ddc0310476)) (q (w 0xe940dd82018036 0x116422881430172 0x6ee2e08acb035a 0xd2c120c9e905b9) (w 0x2e400d81bb08b2 0x170420e8a848173 0x9a600d82408377 0x159c22c834b188a))) (q (q (w 0x80462242e38172 0x17045c989650062 0x2e42b382e30ac2 0x17040c989ba8063) (w 0x158417181690062 0xc622c80b90ace 0x19ec00480cb0b19 0x58c36140b9874a)) (q (w 0xbfc4fa897b061a 0x67405c8703046e 0x140c0938451150a 0xc42e0841f12c6) (w 0x8fc2b240b988b2 0x188465040cb874e 0x1f4570867f0056 0xf541f0816306e2)))) (q (q (q (w 0x2564170802d061a 0x32c00480b905fe 0x1144542819d02ea 0x107c4b18503024e) (w 0xc438184590b82 0x6c48982dc8057 0x107c4b1850310f2 0xac2e0803108b2)) (q (w 0x2b8417084a4805b 0x8dc4bd84a480fb 0xf7c0b18ae100fa 0x114417f870307aa) (w 0x107c4b18503024e 0xb42e0803108b2 0xfac0b3883c80fb 0x1f44ac89f50b52))) (q (q (w 0xbfc260802d0192 0x11440158003000e 0x258c28181270286 0x116401885c1083e) (w 0x163411b82408057 0xac1eb8451188a 0x107c4b18503024e 0xb62e084590062)) (q (w 0xac01683d704d1 0x107c4b18503024e 0xae2e0803108b2 0xa5c3e9815f1675) (w 0xc62e08b5d005b 0x205203ec15f1279 0x25641f0807d1686 0xc609085c10062)))))) (q (q (q (q (q (w 0x16a4250849b0711 0xf6c1f0870312b2 0x279c1388101015e 0xc409084590b82) (w 0x1d4a05cc4510056 0x7e43908747194e 0xa5c5ce81010e06 0x1d32064c1210b82)) (q (w 0x7e40b4c7531876 0x4e40cec7030327 0xc6228802b0062 0x2e2100c85b11e1) (w 0x256413385a902d6 0x11441ed83e10aca 0x32413840b98062 0x116401880b900fa))) (q (q (w 0x8c00440318056 0x64c381804b03b2 0x157c4ac859d07d6 0x9c41d284510b82) (w 0x1e4026835c8173 0x76400480fb00d6 0x1a422c85c10096 0xbe4056819d0036)) (q (w 0xe940a184511186 0x80405c8b4b07aa 0xc400d82a304e6 0x332c02f404d84e2) (w 0x6c034811d15c2 0x3343fe82ea80bf 0x474570835d1996 0x123c38181f9040a)))) (q (q (q (w 0x13409382a3015a 0x22422880690b82 0x804018801b074a 0x3ea026c27104ea) (w 0x296402640498092 0x3ec033404d8062 0x18402e8065023a 0xbb40f481a080bb)) (q (w 0x2a9402c81f900d6 0x75419487030216 0x5c0d881ad098a 0x50c03485c100ba) (w 0x2bc100801b08b2 0xc409383a5015a 0x159413385a90662 0x11441f0895907b6))) (q (q (w 0x76a00bc04d018e 0x124202cc86b0316 0x159410d80170212 0x80402680af07c2) (w 0xf842b2401788b2 0x1bc4177404d84d6 0x1c840ee873317ba 0x240c588d503ae)) (q (w 0x9d4229801b028a 0x9bc09383870ace 0x2242e085650ac2 0x5c0268031074a) (w 0xd740358459161e 0x1694682405d8056 0x2c3c04483d51696 0x2162030c26508b2))))) (q (q (q (q (w 0x1c840ee873317ba 0x6c0a28b8503ae 0x19e102816880cb 0x19438181f915c2) (w 0x86c0308959024e 0x17041ae806b00ba 0xc41d2808908a2 0x222202ec459002e)) (q (w 0x22030cccb0092 0x18408e888900ee 0x17a030c01b028a 0x7e40018cb900ce) (w 0x49c0308703029e 0x50c03484590b82 0x2b402e80170062 0x5a202fc3a508a2))) (q (q (w 0x7e40d881b9107e 0x49c2e080610e06 0x1a402e80ad00be 0xe9422c814308a2) (w 0x53a02ec0170062 0x19dc07a8cb3177a 0x17411d80a5024e 0xe940188017009a)) (q (w 0x5e0a184590b82 0x17040a880211111 0x4840a18017029a 0xc62e080588043) (w 0x1ac57080598e06 0x17e213884280bb 0x17436087530862 0x1c72030c5c1040a)))) (q (q (q (w 0x1963b6873107a6 0x52c3608cc90d3a 0x84015845900c2 0x114400b8c450b1a) (w 0x29c02440618942 0x19e68985fc8093 0x3394035816900b1 0x25ec587873300ce)) (q (w 0x81402e83cc80b3 0x11642e0805900bb 0x16342b380210056 0x1662288017188a) (w 0x1d1a02ec5c100b9 0x235c38186cd07a6 0x124c3908bdd00d6 0x2c3c02c805d19ce))) (q (q (w 0x1634010802b08b2 0x1662288017188a 0x1c03d405d85a2 0x332c05680a5800a) (w 0x170425640b9823a 0x116401880490172 0x1144010802b00d2 0xd8a010c05d00b2)) (q (w 0x182018c0ad013e 0x6c40dc87810526 0x332c0538aa707aa 0x48403485c1023a) (w 0x16400b8c450b1a 0x1144018805d12f6 0xc410280188063 0x163402e80210e06))))))) (q (q (q (q (q (q (w 0x11642e08c450ace 0x46a010c01708a2 0xc601082bd058e 0x31c4046806b0949) (w 0x6dc4e383730a7e 0x2c3c15e897b1542 0x2bb40dc8031058e 0x8400b84590b82)) (q (w 0xc64f7870e8043 0x5c01080cd0d92 0x12632587468043 0x4541fe80df1929) (w 0x17ac03587510226 0xddc31a81d916ba 0x7f402486cb06f6 0x49c3a986c90dae))) (q (q (w 0x1262e087470e1e 0x2202cc5c915c9 0x7ec0ec804b00f2 0x18612481a880bb) (w 0x243c046c26304c2 0x1640388073016a 0x15142e485bf0c56 0x8dc1704059825e)) (q (w 0x1d2204fc97b19ce 0x1c3c02cc75300b2 0x32c152805d0e06 0x50c00b8021024e) (w 0x31c4109405d8b82 0x1c3c02c87030092 0x1164015814300ba 0x1261528021002e)))) (q (q (q (w 0xaca02cc5c1013d 0x31f43a9405d9046 0x246441182b3013f 0x57c40a80ad99ce) (w 0x12409385c102ca 0x126010802b08b2 0x208c2d7841b1991 0x11643a680651232)) (q (w 0x2b84383406599ce 0x7f410586210e06 0x1645ae85bf03ba 0x163403281270b82) (w 0x840248c450ace 0x50c228802b002e 0xa5451080a4802f 0x218a010c1fd03ae))) (q (q (w 0x3f43a886c70f3a 0x5c622857b0e1e 0x6c446d883e8057 0x1a42e081210a1a) (w 0x1e62024c0170286 0x17ac4f98ae10336 0xdcc00d8703129a 0x5940b78271015e)) (q (w 0x170429f853d107e 0x1e440cd899680cb 0x58c2a08ae106e6 0x49c1ea83df0982) (w 0x2242db855f05fe 0x194285870303f2 0x50c2e080490202 0x19600b845908a2))))) (q (q (q (q (w 0x1e440fc40a58056 0x77404481fd0e06 0xac02480a5024e 0x287c47281268057) (w 0x1a4024802b0af6 0x192015c01708a2 0x1241e0812700fa 0x157c62283d507c2)) (q (w 0x1144034802b0ace 0x30343c1402b802e 0x7e42df864118ae 0x1e5c39b40498112) (w 0x1b2c3c885eb0e3e 0x4040ee807d015e 0x2242e080490e06 0x2532024c1210036))) (q (q (w 0x116402440658776 0xf543e440498056 0x5c02480e9014b 0x2e647e88da8093) (w 0x33945ee85eb01c9 0x1ac02687210e66 0x6b414081d703aa 0x11642e082d90362)) (q (w 0x2e4093801b0112 0x12600b804900d2 0x1e0a026ca610e15 0x22638c873d04fe) (w 0x31142b3857b0825 0xae00b802b0092 0x1eda024c43312ad 0x1d243a6875119ee)))) (q (q (q (w 0x3260a18c450ace 0x1d3207ac41f06d5 0x1e8c38181f9165e 0x17bc03580af0d36) (w 0x215a07dc231123e 0x1cac38f845f19f2 0x6c422874701f6 0x426146867881f7)) (q (w 0x49c3a880fb0e91 0x3d44b184ef0a0e 0x1e8a07dc5c108b2 0x31c205855b0842) (w 0xd0409380091612 0x16f42728ccd035a 0x3ec17c8adf0a0a 0x114403480c9074a))) (q (q (w 0x5c01580f50286 0x2e2064c5c108b2 0x3240748419014a 0xae00b80690056) (w 0x3a405c83d511cd 0x29600b80690af6 0xb0416584590141 0x29401580170cf6)) (q (w 0x5c16080a08173 0xb2c052802b08b2 0x29601580a1802e 0x156c05287b30d41) (w 0x29601583e10172 0xac05288f10141 0x5e00b802b15ba 0xae2f7867506e1)))))) (q (q (q (q (q (w 0x2863d7864b1a15 0x3412052c68f1165 0x2c3c4bd829d031e 0x156460a823b08b2) (w 0x5c09382bd058e 0x21e32d80868173 0x1674137817109ad 0xc4c2b3858d07d6)) (q (w 0x14fc17c82fd0ac6 0x2ddc1a38b99074e 0x212c65980510012 0xaf416381b10372) (w 0xb2422c85c108da 0x5c09380b915da 0x63c2b3801880a3 0x2c3c4bd8703053a))) (q (q (w 0x6609384590592 0x158c2b380670225 0x2444483a700d6 0x3342e08019177a) (w 0x32cc1648b0f12f6 0x49c05c8aed08b2 0x11bc0938c6b058e 0x49c15e801700a2)) (q (w 0x19e05a870e8033 0x33400c82e10061 0x49c05c82c915da 0x1d44362874c8033) (w 0x1d2c3a989c904a6 0x2c3c188870303f2 0x2bb400c880d1012 0x49c05c82c908b2)))) (q (q (q (w 0x6600b805108de 0xf4a018c0a50bf9 0x1c8400d870f0d92 0x1fa438540518e8e) (w 0x29636582310bd6 0x14205cc3d30e41 0x49c169801908b2 0x3260dc88da80a3)) (q (w 0x2a63a980a90e41 0x1c3c24d87770e65 0x42e22c80fb92f6 0x2e63a380b90e1d) (w 0x116400c805101f5 0x2bc22c806481f7 0x22dc578855904de 0x1d1a032c0690192))) (q (q (w 0x11640328a5d0152 0x49c00c805101f6 0x1e341394019802e 0x170409c8c8b1306) (w 0x170453d40518032 0x2274189406583f6 0xfac449840a8153 0x7ec032829f0152)) (q (w 0x236c2de85811522 0x7540ec84db00d6 0x11b44bd80690b82 0x19400483a700a2) (w 0x640fd84a7002e 0x5845f280868153 0x129c02880a902ca 0x22ba054c01903f6))))) (q (q (q (q (w 0x17a07dc1971012 0x1c9202fc97b0462 0x11644bd805f014a 0x14409082e501f6) (w 0x7ec25380650012 0x42a02fc0a90032 0x14402f806b06c2 0x14600c81fb094e)) (q (w 0x311c2a084db0529 0x1014225405f8b82 0x19447289f680cb 0x64034857b11b6) (w 0xbac1a2863a814b 0x1b7464c81290946 0x7c40ea86d10dca 0x310a054c53303ba))) (q (q (w 0x1ccc4bd80a90112 0x11b42de84ef09b6 0xbac3cf8baa8113 0x1b9436e86e11932) (w 0x2a44ff874c8153 0x2242b3873312f6 0x11b403485c1014a 0x1d0a044c051002e)) (q (w 0x22410940a99936 0x33dc3d7408988b2 0x1ffc3a980a501f7 0x335208ec1f112f6) (w 0x2d7c1e5826d02d6 0x1daa0a1c1390242 0x1b720a5c7630212 0x52c08e86e50212)))) (q (q (q (w 0x42600b846d08b2 0x4243c1879517d5 0x2240a1873318e2 0x14400b801918e2) (w 0x1f1c26d8c5c8113 0x7f42e08139122e 0xf7413f88fe8213 0xfac3e1870f045e)) (q (w 0x1b0431b85eb07e2 0x11642f786cb0f5e 0x65c08ec97b00d2 0x1ac3998b210046) (w 0x12c0ec84e300f6 0x98a011c5c115d6 0x15741f580af0b16 0xf8408e407b8436))) (q (q (w 0x1c3c03d8a670ac6 0xe144ca806b064e 0x1364280802103ae 0x20f4054858d09b6) (w 0x59409d8b050a7a 0x11642e080230252 0x7f4084805f1006 0x5c23680190112)) (q (w 0xa2c515402180a2 0x5c2e084bf014a 0x8e00c81fd0242 0x17c01183730041) (w 0x6404481fd0212 0x340a010c01708da 0x10d2011c7af0142 0x220a028c4270c96)))))))) (q (q (q (q (q (q (w 0x279c13682dd0ab2 0x17e090816502de 0x234c404813f0eb1 0x14f417282dd09b6) (w 0x1a42e0805f160a 0x21c00c8121002e 0x1564441802280bf 0x59c236897b095e)) (q (w 0x2a4028879a8047 0x100c358405192f6 0x25ec399870517e2 0x14444185670cb6) (w 0x82c57080230cb6 0x1a422c805f03ba 0x1c0c00b846d0032 0x82c36140238042))) (q (q (w 0x2a441f540518032 0xbfc473831f0aae 0x27cc2808ae113ea 0x170402885410a7a) (w 0x84381801712f6 0x8c00c8065097e 0x14401688ea80a3 0x8e00c85c10046)) (q (w 0x170429f816b0a75 0x1d4c67b8634805b 0x12fc22c80518e8e 0x6401183730d6a) (w 0x1ee4bd802a80bf 0x59c03d89f50b51 0xb4280805f0a82 0x170401183730d6a)))) (q (q (q (w 0x1ada011c01908b2 0x1ccc4bd870f04fa 0x1d4467b85cc805b 0x2cea02fc7490e9a) (w 0x180a03dc8e7164a 0x15644b9826d07b6 0x48400b8b5f00f6 0x17c0fc407b8032)) (q (w 0xb403d80210e06 0x8600b846d0046 0xd24035808f15c1 0xda416d82eb0c6e) (w 0x25ec0b485110b7a 0x1fec67b84648047 0x15041b982eb0c7e 0x5bc0b681f90046))) (q (q (w 0x4043818275052e 0x9cc35082710ab2 0x1a422c85c100fa 0x11bc0a0897b0242) (w 0x8e00c80170042 0x13bc3a6875b0655 0x15640fc81690b7a 0x5bc025826d0e06)) (q (w 0x127425084b702d6 0xf6c1f28983140a 0x1a42e081410046 0x5c010846f0032) (w 0x23041ec85a88047 0x2e203dc4bb00bf 0x8c043407d88b2 0x26ac32086be8113))))) (q (q (q (q (w 0x159c418827512f6 0x1ec46083d911ce 0x11bc00c80890976 0x133203dc0170042) (w 0x1c0c3a6873303d2 0x3ea03dc02300f6 0x15041b989f300ca 0x9f460186d70416)) (q (w 0x1c0c3878733016a 0x8c03d84b7006e 0x17044bd802108de 0x3ea010c019002e) (w 0x11bc503837301fa 0x5c00c82370412 0xaa011c0210b82 0x842e0823708b2))) (q (q (w 0x28c2015c01900b2 0xb542c0816f13e6 0xac35a8883160a 0x8400c820900d2) (w 0x211403e40238046 0x294010801b0046 0x82015c0210582 0x211405c40378582)) (q (w 0x12ec2bd8b3c80cb 0xac237803700ca 0x6c00c801708b2 0x1f8200bc0230042) (w 0x18d41f888e70ace 0x5c02c84311a0a 0x11643a387530032 0x8944c04017802e)))) (q (q (q (w 0x279200cc017049e 0x8600b8c3107aa 0x48c0108a330f15 0x862e785c9002e) (w 0x8e00b82cf0ea5 0x1dea015c5ad00a1 0xf545118635084e 0x11640158c3107e2)) (q (w 0x860118021002e 0x23d42f5840306d9 0x25ec3dc897b0d96 0x8e22c8b0f0042) (w 0x1ee462187f511ed 0xe1c26f865b12f6 0x16b42c1824f0ac6 0x5c22c865b0046))) (q (q (w 0xf544bf40238042 0x8c00b857f0ac6 0xac126818e8057 0x5c2bf802112f6) (w 0x11640118019161e 0x86010810a8033 0x8400b82c30031 0x8d41f081d08033)) (q (w 0x5c4f280170032 0x662448530802f 0x272a010c60b0d0d 0x264c38740238686) (w 0xde0cc82188057 0x246a02ccbdd0205 0xa0c3a8406582fe 0x1ee65d871280d3)))))) (q (q (q (q (w 0x2c1a03ec2f108f9 0x22f2044c005002e 0xd5c268408f8a8a 0x55423f40a1869e) (w 0xda448440a582ba 0xf1430740a99666 0x4064e1841e81f7 0x1692022c04516c9)) (q (w 0x172435e41038fd6 0x1ca423487268213 0x47638a87168217 0x28f209dc17f0f81) (w 0x1a34258413f81f2 0x52e30b81868287 0x53622c83a31361 0xdaa07dc0c901f5))) (q (q (w 0x53e28b84ff1366 0xcbc599815f17cd 0x16fc0f3893e82a3 0x5960028b6c82c7) (w 0x2baa0b4c1e90485 0x5b60a2818903ee 0x2754360852b0725 0xfa411c85a482e3)) (q (w 0x62e00b839f0afa 0x5c17d84050489 0x15841d38a40831f 0xf9a0c9c57b01d2) (w 0x5c4fa82ff05be 0x67629089788337 0x68628d82bd1029 0x232c15e816f024d)))) (q (q (w 0x13bc35d416f85e6 0x2d6c17080850a7e 0xafc5878a95097e 0x16b40d0816f0916) (w 0x118a042c51b081a 0x7fc042416f9492 0x259c0e78214810b 0x220a0d0c5010152)) (w 0x93440e41b78772 0x746466871a839f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,133605562474679),(11,16309280983),(12,911200040096166672033479721008),(13,1581239),(15,8929224050653896237191),(16,2957639),(17,8966176086146227085451),(18,6899911046515666509959),(19,73148646198845036336513074),(21,1540331134025130066),(22,1573046),(23,9335156015712460996784),(24,10589566137372479602730),(25,6494033124651959435403),(27,4868367635366576983066464839057547),(28,1121499123901980838),(34,76171219020334485361557681),(35,1035949972367917177),(36,70374851567645),(37,1071953480082833547),(38,9150449853955188408377),(39,1094495120404078731),(40,16913465562),(41,139104932995288),(42,1094477526070321287),(43,1441278886633414721),(44,119859250954267),(45,2454461274771610029127131088437254),(46,1878139599186640988),(47,616564265785057208372462739625),(48,34456525938062699905761286),(50,576519580135317530),(51,1490967),(52,16643465271),(55,576496489585655825),(61,981886985562406939),(62,886396504000112936418603008072),(63,1657386792527913033),(64,172629432950834),(65,968376736571383955),(66,72846414577305448010981467),(67,16644571318),(68,1094501167717859475),(70,6287829244992428595538186706436102),(71,9298280541962477576307),(72,133605495619799),(73,584378429263391017159820189743),(79,16913219677),(80,1630361895557537869),(82,1612345298024603689),(83,133605830647955),(84,1121528813870227632),(85,1089987120515678387),(86,138554573144282),(92,119859251167360),(100,1139547611231649965),(101,1094498968694907027),(103,224852074258438),(104,224851671531530),(113,828762945340530714),(114,129361814882706616601763866),(115,8966117539901095518355),(116,1139547611231699154),(117,193522435817501),(121,1135026965348057115),(122,76473450493254742402875572),(123,138555110080629),(124,9335169527061702992077),(125,1139547611231650008),(126,2031745),(127,9150404801458388541468),(128,8892402629447102603444),(129,75264635376617605148655798),(130,2031708),(131,1035948325248360595),(132,68727262249052),(133,8634112156672665083962),(135,175929444278319),(140,576529477887778875),(142,8634112154473641828406),(143,222104838832168),(149,9335174030109896605879),(150,13208413748962376736809),(155,193521630543889),(157,91277847448039477437923375),(159,76473708765689471984951513),(161,15053083657681976754216),(165,14905446625006609326090),(166,1094495120403849351),(167,9335137998015014084826),(168,75264524664630714949877934),(171,891425031574052344718489616454),(177,70373106638865),(178,8929061901823173116039),(180,4169432583403486060591),(182,8892172917275381571719),(183,4722875446808317394992),(184,576529479364214849),(185,193522435842136),(193,17531121683048928624328710),(194,67963150245879735727764341935806201900),(197,9187573042178493685946),(199,1121529913314828501),(201,76473745663672971351769270),(205,75264598429080214484648136),(206,1040455772025577647),(207,1085496717511073962),(208,616567288468595178412621291687),(212,34456525915544701768908806),(213,101716906614955),(215,130304208887976),(217,9187320822455069933703),(218,7932924208295196278922),(219,76473561187231633413726384),(221,623994324019996187069093634218),(231,8523229028602338467990),(232,400862149821415430),(247,9150666050929243381888),(249,940939006552489657315124273203),(252,122607827943471),(257,9187564043226113040535),(259,10589548096577772118072),(262,224307956097105),(263,8634076146022420242579),(267,8634112159971199967296),(270,17833685210871661313736710),(278,777460801234050365134383431720),(280,70374851567630),(281,968375087236817043),(286,1573049),(293,297140974715081595626671513649),(296,1035949974918717653),(303,11437499272096421175318),(323,12416549032),(327,136905372475521),(332,1121529913448865973),(336,1139547611097555148),(343,1121502421430042769),(371,21475369008),(372,8389328925),(379,8929061902373466005673),(385,16107700271),(388,103375185313602399407587400),(400,1094495120403939478),(401,157236270129181),(402,73451025178174335816687755),(406,544997683224911928),(408,15637487750),(409,986391134678147211),(413,3911052058430999183366),(414,9187564043225508806832),(415,4169432579004432842799),(424,1630361895557636173),(428,16979919005),(435,67103463356140921245327382),(447,9187455941986816770182),(448,623997044324487282064853745838),(449,563016481593196636),(456,3473536),(460,1004398935782244491),(461,846853145309220564801958363154),(464,576509136654090262),(468,76473745650164369345388712),(469,1121524965713928361),(470,100616656707630),(471,1135024764311568464),(472,8634076146022420430995),(478,93700237342093039540494358),(489,70374851567671),(509,8892402629446565486765),(519,8590680151),(523,12765664862997775466522),(525,68727262290027),(531,119858981978135),(538,138550679928855),(539,93696215596106098189680687),(540,1966209),(542,8389263389),(547,121510733349021),(550,37480832969660159670714408),(554,3023201),(565,8276109519629990815796426610901030),(578,7505115550093248009750285254524978),(580,138554573144173),(582,172627285393437),(584,1288149352678916118),(586,73450766923757856256327884),(589,14631256091),(611,74962293209714411527602344),(615,12766281925974237085811),(622,216198623455821838),(630,1058470171944280203),(637,33853944816841031007174696),(648,9335151511563212128460),(654,157240632500238),(679,576524531696156754),(696,3173164278885084381190),(699,1117012562409136157),(700,921139219441970303187357696050),(708,9335169526511208620205),(723,1121523865061097589),(735,3539072),(748,213856219643910),(750,218254266155014),(751,1747432393037717551),(752,222652312666118),(753,224851335921670),(754,224853617901608),(755,3449143),(757,3514655),(758,3547451),(759,3383424),(765,3383583),(770,3547423),(772,220455571390504),(773,3187015),(774,3186987),(777,3219787),(780,1040432681274704047),(781,3383599),(783,4722830383870988599310),(784,3547439),(785,3186995),(786,19646963250823611354791942),(787,576510785451433998),(789,3547447),(790,3383611),(791,70372704010266),(794,8389353560),(800,3547457),(801,218258695880776),(802,3099395317538511470598),(803,3318099),(804,222656742391880),(805,8389353552),(806,224306009833544),(813,136352328237113),(818,3449175),(819,3514711),(820,3383643),(822,3514715),(823,8486322008206566809616),(827,102816418168989),(833,3449191),(834,3481959),(839,3416427),(840,3481963),(844,1085489568872742976),(849,3416435),(850,3449203),(852,3506241),(853,8929174493463661822102),(854,114856808354507320143347802),(857,999917328870465671),(864,8590688336),(867,3440768),(869,3506304),(874,14832836817),(896,2629919),(900,9150639005139001606187),(904,14362787863),(909,27381145676),(944,981890282352779328),(953,76170517976490847184847002),(955,70373106704410),(963,2031808),(968,8590467120),(971,157236270161942),(974,3449209),(975,3088705),(976,1094495120471548039),(977,8228072111824878878862),(978,1035947773545725979),(980,1441214007528063023),(981,106114953125934),(983,8590655568),(984,4722884455657577693222),(986,1094498968963309715),(992,11142297321521979711530),(994,157244794028054),(1000,1121502421430018193),(1002,157236270161934),(1004,1094477525801844870),(1005,11437526296992653131814),(1008,8389558363),(1012,19193585678),(1014,4722659249284238884890),(1019,66524816007216),(1020,1121530463808848073),(1021,3514721),(1026,3416379),(1027,63225878470685),(1028,102814874558598),(1031,8781690611216795689130),(1032,50583440990256),(1033,3481903),(1036,12483526683),(1037,4722830383871055749134),(1039,139103053766856),(1041,3416445),(1043,213310893555784),(1044,842269349062525062),(1046,1139547611231699122),(1047,121510666248348),(1048,1139547611231748312),(1049,1711489362825191531),(1051,16175128798),(1052,8781492448434473517195),(1053,13208413754460270542886),(1056,1035930179346415643),(1057,8590114830),(1060,3481969),(1063,102266997989527),(1064,8634076146023963771018),(1066,8486484158686758821927),(1070,16040878255),(1071,1918659564040838266886),(1072,32340684347767820887670790),(1074,11142315338119445266446),(1075,9150639008432972570679),(1076,13651153631026661179442),(1080,109412029908191688335450154),(1081,13208332681418425950255),(1082,3121467),(1083,209460924923930),(1086,1139543212648317098),(1088,1071952929722843179),(1090,9335052420824927125704),(1091,8191345281055680061587),(1095,1414193508872806426),(1099,1080966175620202523),(1100,8781708621217057087630),(1101,138546586230899),(1103,1711436585461702748),(1104,136352327213111),(1106,8486502191235264069766),(1107,8486484144393913065499),(1108,13577366650333239574576),(1110,999919527894032538),(1113,13356577748428912345130),(1114,100615380688935),(1121,9187577558973267247304),(1127,136905573081145),(1128,7261870236196289693586831184281622),(1133,1139547611231781084),(1134,842273747645841542),(1135,1121530462131003561),(1136,8080516178031825715357),(1137,224855966539786),(1139,136905573990569),(1140,999917328870744214),(1145,1932092074401251350),(1146,8590688344),(1147,576511335945879578),(1151,175930249584696),(1152,28110587807869520008265734),(1153,9335137998015013798062),(1154,8892402629997260972201),(1155,13356005721448725102666),(1156,1121528813870252208),(1157,1558314196654440474),(1158,8929066404873044705419),(1159,8590147606),(1162,8855473083357954695207),(1164,3408000),(1165,70372703944730),(1166,11142090152090762821673),(1167,70374851567638),(1170,1842129483595890698),(1173,4722884429266077171738),(1174,576491542320398358),(1175,1139543212849496237),(1179,16175161566),(1180,157236001693722),(1181,13208413754460270772294),(1183,238052857880624),(1184,9335174030110903435433),(1185,1121529913046130869),(1186,15772475614),(1188,9187577559522553233577),(1189,1121530463808970968),(1191,4722848400468722704410),(1193,623997044361407791257462669479),(1194,1121529911972389045),(1200,1396163716999209010),(1205,1441214007528054831),(1208,193519952724033),(1210,70373106712624),(1213,1572993),(1214,15827824379233628250182),(1217,118209782145162),(1219,132503030800430),(1220,8523395679382683443335),(1223,307042983687456023622700843014),(1224,11677868097),(1228,1666466560019808338),(1230,1666430276203339874),(1231,3763460089243790032902),(1232,75264635318068610969821394),(1233,76473745650166570851860680),(1234,9335174027361318961352),(1235,75264635367608206870896850),(1238,16979959866),(1239,576524531696025650),(1244,1085498367919333552),(1249,1085496717980950733),(1258,8389140528),(1260,8929066404872709161106),(1261,576511335207223318),(1262,1139543212648243401),(1263,73148203431966121018425546),(1264,73148535482366097423524041),(1265,999917878961135639),(1269,589329584920792334981152489639),(1270,1139544862318362829),(1272,1071953479478657070),(1273,132505379938449),(1274,136903762043084),(1277,162179173138438),(1278,7674638247921580048399),(1281,16443654365),(1282,1121523315305275561),(1284,576519582752784426),(1286,59822521210098784730594229708680224808),(1287,9335174031210750632136),(1290,19193585690),(1291,1067475172176052429),(1292,9335174031209609765079),(1294,14564376781),(1300,100065692762251),(1302,38689574096640875436392466),(1306,224306345467980),(1307,157236001693710),(1311,1288079527045980215),(1313,1089990971155439762),(1315,1121530463137489065),(1317,12618090910408166268950),(1318,12618090910408166268998),(1319,1396163716999208998),(1321,1139547609419407541),(1322,9335174031760506552529),(1323,67103500542408130997485714),(1326,3408064),(1329,8191327264457341853834),(1330,1080983769819512859),(1333,224854087524358),(1334,1441220608355999797),(1335,76473708761184222754242733),(1336,222657211752454),(1337,409875948964806685),(1338,1819489987075645487),(1339,102816485294234),(1340,133605831155925),(1343,11142342363015744405542),(1344,1085494515534741673),(1345,3911052058430999224326),(1348,12953387165),(1350,1085464278963937319),(1351,1121529913046163637),(1357,9335052420824927109274),(1358,8191340776356541169818),(1362,98416425255046),(1365,1094498968963571890),(1367,73450582456316567458594962),(1368,562985691509047338),(1369,16175055023),(1370,1040432681274695830),(1375,31131758528153741401669642),(1378,576487143736950822),(1379,11437499272096421175334),(1382,576519580135342127),(1385,8634058074443668545626),(1387,13651113095330943262770),(1388,9335174031210079281335),(1392,9664061455),(1400,139104597278893),(1401,1139539913509036205),(1405,1099011915781652655),(1408,15503966383),(1412,968374537145409671),(1414,1058473471284658342),(1415,138553096110173),(1417,16175194339),(1421,8191327264458147283090),(1422,6494042137350181625991),(1423,623997044361407791257462661287),(1426,9187577558973266985127),(1427,8670969634721742692491),(1432,1139543212648267957),(1433,1121528814205984944),(1443,4362526768),(1446,15772401839),(1448,1753177),(1451,8597218688323234226386),(1455,136901614297260),(1456,9187478466036227449016),(1459,21475369016),(1460,1697181528371671154694),(1463,102265051635847),(1465,13208386729564038815782),(1471,101167351849095),(1473,75264635363083714307678375),(1489,842273747646120104),(1490,1135041812513841332),(1494,1099011914909573335),(1496,6899906535768945041562),(1507,8523238036351483216022),(1509,68727597850716),(1514,14966014038),(1515,126456051392551),(1517,828762948898177171),(1522,1139547611231748280),(1523,75264524642109965081100456),(1524,16175194158),(1525,8120893520),(1528,9150620988537844391975),(1530,1094502817254269082),(1532,157234122645533),(1535,1819518574713471015),(1536,222654258888719),(1541,6863017558368784269427),(1544,224308761436232),(1546,16980074664),(1548,8781708649254805168267),(1549,1914089222441812010),(1550,1585335795895197713),(1553,213858971246598),(1559,792729753094307879),(1561,213858702778378),(1563,576523978181894170),(1564,13872496542763753201720),(1565,68727060570159),(1566,891425031574052344718489354278),(1568,767614100285683728870908674075),(1569,532536),(1571,1085497268340654256),(1573,1918673077040220094479),(1574,1089998668676251814),(1575,1121528814004240556),(1576,132503232192657),(1579,7583834159),(1580,1010267275345448851108805279782),(1589,136905372786861),(1591,16912711773),(1592,16107307089),(1593,623997044324505298112966164652),(1594,16443080872),(1603,12214525975),(1604,1085496717980688557),(1605,8781474434036165386382),(1607,76473745663672971553325268),(1608,576511335945920571),(1609,9335174031209408135340),(1621,129359785358014605865205775),(1622,1121528813870317752),(1623,70374851715098),(1626,6899906534668695126150),(1634,131957099831405),(1635,136343804387383),(1641,990912328102002771),(1644,1558304301049856011),(1646,108203104088588605979025455),(1655,76473745663672971284644009),(1657,1117012566838542363),(1659,2031705),(1679,157242646298646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57e0b5815f1619 0x1bb20eac01b0e65 0x20cc21241fb81ae 0x15520ffc907066a) (w 0x17643218223071a 0x13f422686930d2a 0x440d3815b0a52 0x734562831b007e)) (q (w 0x1a142df862116e6 0xd4c48c86a30722 0x2752100c4691412 0x213c2d4420583e2) (w 0x2b1c54682a88413 0x84e113862b0bda 0x856216842f104d 0x62e4fa818b05fd))) (q (q (w 0x89c56381bf0551 0x88e555874e8433 0x2182112c01b0e1d 0x11ca117c229043e) (w 0x6c25983810532 0x8e62b2874e846f 0x8fe1c384670a9a 0x72433781eb1229)) (q (w 0x27ac24c4241839a 0x916147897a8487 0x10e2126c09111b5 0x1bf207ec0fd048a) (w 0x40c3a7424581a6 0x93e07e85be8207 0x210a044c0890e9d 0x6340dd425381fa)))) (q (q (q (w 0x9962e088388377 0x1b2a133c5c1101d 0x2fe4377426981fa 0x17ac166870f0e42) (w 0x3f400d82bb0d96 0xa061d1874e84d7 0x1d3a11ac2350e9d 0x158c3a742838abe)) (q (w 0xa3e236874e8517 0x11ca149c7d90e9d 0x3f417742958a8a 0xa7607e84648533) (w 0x1d3a14fc0fd08c1 0x3f42c842a38af6 0xaee07e85928567 0x14c2163c0fd0a5d))) (q (q (w 0x3f42d842cd81fa 0xb4607e8462859f 0x1d3a16dc0fd0b65 0x3f429a423b8476) (w 0xb7e2a2847085bb 0x24b2170c0fd11e9 0x236c3a742e381fa 0xbb64aa874e85d7)) (q (w 0x1b1a177c0fd0bdd 0x3f448c42f181fa 0xc2e07e839085e7 0x2782186c0fd121d) (w 0x3f42da43118a8a 0xc7e50c874e8627 0x1d3a193c54513bd 0x39c3a7432994f2))))) (q (q (q (q (w 0xcae557874e81cf 0x1eba197cad90e9d 0x2a3c3a7434181fa 0xd162a2890c8687) (w 0x1ec21a3c5451405 0x15144a9434981fa 0xd7607e854e8697 0x1d3a1b0c82d0e9d)) (q (w 0x1e843a7436395f6 0xda65d6874e86cb 0x276a1b5c0fd0d81 0x2f943a7436d81fa) (w 0x13e027874e86df 0x18ba1b8ca0f0e9d 0x2fd43a7437781fa 0xc86190874e86f7))) (q (q (w 0x1e421c0c0fd1599 0x250c3a7438581fa 0xe362a28b1e8713 0x32421c8c0fd1589) (w 0x3f4655439381fa 0xe8e07e881a873f 0x246a1d2c0fd195d 0x3f420743a781fa)) (q (w 0xeee07e86268773 0x12121e0c0fd186d 0x33bc3a743c58a8a 0xbde2a282f68797) (w 0x1d3a0f7c0fd03dd 0x3f407243cd8f6a 0xf5607e891e81cb 0x7a07cc54501f1)))) (q (q (q (w 0x1514355401f8a8a 0xc96192874e87af 0x1dda053c0a70e9d 0x2443a743dd81fa) (w 0xf7e07e861e8123 0x23da1f0c4950e9d 0x151407b43fd81fa 0x100e07e893e81ef)) (q (w 0x25d2202c5451899 0x323c3a7440981fa 0x3a6074874e8817 0x2e92206c8310e9d) (w 0x3f4495440f8a8a 0x106607e8a2c8827 0x28221e9c0fd07a5 0x3f4024441d81fa))) (q (q (w 0xd9e07e83668093 0x4621d0c0fd0741 0x2c3a7411981fa 0x38e07e80e28017) (w 0xeba013c545004d 0x15144ec43af81fa 0x10862a28a42883f 0x1ba21cc0fd135d)) (q (w 0x1543a7406f81fa 0x326064874e80ab 0x253a225cc930e9d 0x3f4118444d81fa) (w 0x5e00b874e8463 0x1d3a05cc0fd0171 0x32c3a740238046 0x6607e80188197)))))) (q (q (q (q (q (w 0x58a0c9c1930e9d 0x3f4032416381fa 0x5be07e816e80cb 0x1d3a0b8c0fd02e1) (w 0x15140b2419b8336 0x3ee07d874e82cb 0x1d3a055c5450155 0x15140d0418f831e)) (q (w 0x4fe2a2813e8343 0x1fb20a6c14d0e9d 0x3f4100444f81fa 0x62e0c5874e81fb) (w 0x104a100c24d0e9d 0xbbc35c424d82ea 0x114e140885088a3 0x306a22fc27d1885))) (q (q (w 0xb3a230c30b08d2 0x21d416744638a92 0x11b62518b7288cb 0x1c2a091c1230751) (w 0xea6394872719ba 0x11c63868227004d 0x1ce439d8cdd0e19 0x1216113844c88e7)) (q (w 0xc32245c3f105c1 0x1994178448f8e22 0xfc20b44939496 0x8542ec80df0226) (w 0x3045f582e1062e 0x19b42f58493017a 0x331c5b3449584d2 0xb4c12786410e66)))) (q (q (q (w 0x12f452a8542893b 0xa8c22281b1134a 0x1276286849d0192 0x10ac02983f1053d) (w 0x1542252c2ef0cea 0x42c5b98c4304b6 0x1a0c393871f0e52 0x334a085c2f10d4a)) (q (w 0x89c1e08553019a 0x159c497835f0216 0x128416982f10d4a 0xb7c43e84bd134a) (w 0xb242868c6b035a 0x42e2528af1093a 0x154c06683871535 0x1c0c1d482270782))) (q (q (w 0x12f408585c10a36 0x1a0c2b382590942 0xb7c43e82f10d4a 0xb245788c6b035a) (w 0x24a085c49d094a 0x89c23882e70702 0x58c369409384b2 0x146c38180930e3e)) (q (w 0x42c2a1853d13e6 0xb7c43e824f0c82 0x6c40d685670b0a 0x12941648af118d6) (w 0x24e24e82d30a1a 0x42e38f804d1885 0x1c2439d84370edd 0x42c11382a90702))))) (q (q (q (q (w 0x1c0c127862b0bda 0x96416f85891206 0x127404982c905a6 0x9fc10c829884b7) (w 0x18ac32087030e12 0x86611385ed0552 0x127412781b10425 0x84c06980fe8427)) (q (w 0x96412783c10432 0x127404982d90592 0x84c40386ec8427 0x42c24e82d905a6) (w 0x24c16482d304b2 0x30c1038d1e8427 0x6dc2b382d90592 0x6c4109825b0a32))) (q (q (w 0x81e3a282d30126 0x81a10cc45907cd 0xbfc1df82191142 0x139c09f8487036e) (w 0x14644dc853d0426 0x3e40d881ad04b6 0x143424e82d30126 0x3e6342830a8127)) (q (w 0x1a9c3468a0d0af1 0x9dc13d86090bca 0x42e164810a827f 0x4fa0dbc8a70781) (w 0x35c0ba887d15a6 0x2d9c44782a904fe 0xb7c0d185ad0a4a 0x93c2f68641044e)))) (q (q (q (w 0x6dc17886a50d06 0x81e04982d9135a 0x81c39b80d70781 0x81e4d6809305a6) (w 0x9fc09f84690ded 0x1bb40d68c4310fa 0x1a0c35281b7040e 0x149416f89ad05e2)) (q (w 0xb4c16c81a30b5a 0x77459941ad8126 0x3fe621838501fe 0x1cda0dbc42b06d5) (w 0xaec13f81fb83f6 0x9140db8af10ace 0x223c29e83730942 0x143463581b1125e))) (q (q (w 0x17b40d6851905b2 0x24c178879d049e 0x10ac168420785a6 0x1fec15d85670b7a) (w 0x2d9c31d863f0f3a 0x1284397804d0e3e 0x1daa026c5190a7a 0x1e7c5b340d781ae)) (q (w 0x81c02642138576 0xb240d8892f06e6 0x9640d6851918d6 0x84a026c2d30a1a) (w 0x35c37e41ad84fe 0xb841f8810281af 0xdcc1b541039626 0x10ac15181030a7e))))))) (q (q (q (q (q (q (w 0x310a103c50d0192 0x7ec10380d704fe 0xb4c16c809304b2 0x310a06bc2a5009a) (w 0x145c032869910ce 0x162453787030b82 0x15dc07f41fb85a6 0x9641b58761035a)) (q (w 0x128416982d90126 0x146429f83730a7a 0x35e28680d703f6 0xa8c1528103125d) (w 0x14a07fc0c90856 0x35c06480ff0daa 0x35e0d8804d04b2 0x42a07fc1dd0709))) (q (q (w 0x35e06b82d304b2 0x35c16481b1040d 0x6da06bc04d04b2 0x6c409084c706e6) (w 0x16f416c8093105e 0x81c06b85670a1a 0x13412c82c90362 0x18f442482cc809b)) (q (w 0xc82049c10f03d2 0xcac11180a70146 0xa8c4ee87f8814f 0xc2206bc4ff06e2) (w 0x9540934103871e 0x7f40fb8cad1296 0x48647982688217 0x11820d6c451113d)))) (q (q (q (w 0x9d407141b789e2 0x7de13a8c4281c7 0x1c0a0b2c0c702c9 0x13bc16641fb9876) (w 0x84e1468c42840f 0xdf445484551839 0x40628b81008433 0x92a122c0b504a5)) (q (w 0x6b46218385076e 0x9401c41ad8836 0x112012c1250522 0x49a022cb33046e) (w 0x11044d142379502 0x96e0fe81d88497 0x342012c0250365 0x4f412d40d18162))) (q (q (w 0x2d4186413d8a42 0x5e00b845a8367 0x10220fac1f51639 0x1c0414c425b83e2) (w 0x944211427b8226 0x2d438c428d873a 0xb3648083ce8577 0x98c527803b00c1)) (q (w 0x18143158939146e 0xf2c1d5836e80c3 0xc26194840a85a7 0xec06d8011133d) (w 0x94c186812107ea 0x2342194c38f0926 0xaca195c0bf0266 0xc66254847d0632))))) (q (q (q (q (w 0x310a0a7c14f1661 0x53c07a40e381c6 0x2d9c0ac822c81eb 0x53e32085ed05ce) (w 0x98c5ff81330bc1 0x4aa116c0c312c2 0x147c44c412b8036 0xdbe22c845286bf)) (q (w 0xda146c4590519 0x146c1fd40378a3e 0xb44217871a86e3 0x8a4131437d92e2) (w 0xe761408422871f 0x2dca065c0cb014d 0x2bc45a40f981f2 0x1c6c0b943a98702))) (q (q (w 0x3f607e846082e7 0xeae05489f51295 0x32b21dbc5c11831 0xeaa054c0a913ea) (w 0x17a12ac0a904aa 0xa5202fc16702d6 0x27d420284970342 0x5c2e0810b07b2)) (q (w 0x2ad2085c4b308b2 0xdc4c14167839e 0x10cc16586ee82d7 0x11641e38bd5013e) (w 0x41424580528343 0x42c63941cf8342 0x1f2085c5c118d6 0x13bc25081090ada)))) (q (q (q (w 0xbc4341853f0a82 0xc7434880a101fe 0x192c170830b06e6 0x1704085874908d2) (w 0x6843a58459002e 0x73c3a980850e66 0x73c02883c717aa 0xa1c2d2405188b2)) (q (w 0x1f842b380f71292 0x192c31a837307e2 0x8da042c3710ea6 0x65c43e82df058a) (w 0x5c028808506e2 0x1461e38bd508b2 0x2bc0b383d30e1d 0x1c841e38bd507aa))) (q (q (w 0xe5419d408580a2 0x27c48583fd007e 0x286134866d0ea6 0xb7c09e8085024d) (w 0x1ac00680a101ea 0xdc411883d5074a 0x2f5400b85c10996 0x14424d8721078e)) (q (w 0xb5c093408588b2 0x2f5402480a18dde 0x3d60288721078e 0x1e8c0eb824d0e1d) (w 0x191207fc5c103fa 0xc7419b838b072a 0x192c31a890b07fa 0x19b41d28753013e)))))) (q (q (q (q (q (w 0xb6407a410984d2 0x2bc00680ff0212 0x8c41ea86ef00d6 0xf1c5ea80170092) (w 0x1164028849b0e42 0x99a024c0850e96 0x5aa028c18d0362 0x2d7c30c8ab500be)) (q (w 0xb7c0a382950036 0xda02fc459002e 0x2ad41f2898302be 0x51c14a801b0c32) (w 0xde22c801705be 0x9d4042ccf70659 0x14402f8751006e 0x116400b82df052a))) (q (q (w 0x6c39980490e9a 0x18dc02b874c806f 0x1ccc024805185de 0x6c11e405f8036) (w 0x16a41ed826e81eb 0x3e42a884a10436 0x159c579874b08d2 0x5c0948b830696)) (q (w 0x1d2417886a508b2 0xe460540ff824a 0x49422c801701fe 0x9c41cc898281ff) (w 0x1d2c57981ba8213 0x1d44084812908da 0x116400b80f501fe 0x12417886830e9a)))) (q (q (q (w 0x3d602f8749006e 0xedc27381dd040d 0x128c236874b0332 0x27c0b840ff8b82) (w 0x1d4409181098ea6 0x49c119800901fe 0x5c0948139028a 0xbbc34d874d08b2)) (q (w 0x1ccc02482f10d06 0x17c3a480370036 0x99424d403781ea 0x2a94129830d00d6) (w 0x9c413680af018e 0x1c8201bc459006e 0x1e40da88dd0462 0x17040ec804b00d6))) (q (q (w 0x96c36b83c717aa 0x9d420481dd0e9a 0x6c3998049006e 0xa4404287508097) (w 0x9d40258139024e 0x6c39980f5006e 0x1cca01bc0490e9a 0x12e13e8049857e)) (q (w 0x2d419182610dde 0x93c31582690bd6 0x1e61e9872080bf 0xdc387812900be) (w 0x12202fc3c717aa 0x7640ee8049968e 0x1fa4191806b0dde 0x17ac1e38bd50b82))))) (q (q (q (q (w 0x17c01b870f04d2 0x104c0358880810b 0x214390849b0faa 0x17ac01b870f00be) (w 0x116400b85c104d2 0x7e201bc3c717aa 0x17e1e9870f01c6 0x7740f489090e99)) (q (w 0x1c8424d805e810b 0x1c0c1e38bd508b2 0xb9c0fc405f806e 0x202207ac0370e06) (w 0x1bbc1f58bb1061e 0xefc1e18297035e 0x2a459983ab0776 0xdcc4f9820304aa))) (q (q (w 0x7a404286d70e9a 0xf1c5ea81dd03ce 0xa5c5d840ff83f2 0x33409481750072) (w 0x44c28e81cb0392 0x3d431b85fb0c36 0x1c0c1e38bd501fe 0x19da07ac05f006e)) (q (w 0x74207fc291052e 0xb4420a8111069e 0x17ec21980d5053e 0x18fc3fd86370cd2) (w 0x20240ba8bb08217 0x4a40a48141038e 0x186c38180ff0072 0x1d3407f80a8824b)))) (q (q (q (w 0x1bbc09281dd03d2 0xf1c5ea86370216 0x1c403981f900be 0x2a601b870301ea) (w 0x7743a681b91665 0xa4414c87a9024e 0x1c0c0fc8275052e 0x32d207fc0a9006e)) (q (w 0xe404181490282 0xca07fc05f01fe 0x1692019c11b0362 0xcc5e38c7507b6) (w 0x20c0a481410012 0x1ac00d805f0072 0xdc38180f515c2 0x9d45b3403381fe))) (q (q (w 0x1c0c0fc80a90066 0xe940e84033806e 0x1cc03882e1061a 0x1bbc28e843301aa) (w 0x1d4a041c2690bd6 0xe9406881730596 0xb2c04f40a9861a 0x151c16d875281a3)) (q (w 0x1d340ab841100a6 0x1c6c1838375069e 0x34417083f10802 0x178c345865306fa) (w 0x1c405480db14e2 0x1ae433a858f00e6 0x1a0c134866d05de 0x6e462740a985e2)))))))) (q (q (q (q (q (q (q (w 0xdf41b9853f0a82 0x37c2f1874d0586 0x2cc05881dd03d2 0x2a412984030226) (w 0x93c33a85eb0106 0xcc3a482ef04d2 0x2f5422c80170b82 0x1c0c0fc805f078e)) (q (w 0x84c3a84017806e 0xdc38181f9002e 0x9840e18048802f 0x94c025824f0c56) (w 0x5c38780b50106 0x2f5401b870300be 0x176410a4017878e 0x7640d581da8067))) (q (q (w 0x5c47482fe806f 0x12e0e987028093 0xff202fc50505d5 0x20e00b830d13c6) (w 0x28d41e883170539 0x170a054c43b1822 0x19d407540b3802e 0x441a440d18bf6)) (q (w 0x10c20e40db801e 0x5c3a240438082 0x3d60ac891c81d7 0x2d4207fc1890e05) (w 0x5b43814017802e 0x103425c881e8217 0x86c11f411b81f6 0x12544be41258242)))) (q (q (q (w 0xd5416641398d52 0x199c18b80110076 0xe84186825305c2 0x2dc09ec34104d2) (w 0x85200bc01701d6 0x293418b81030c16 0x9a417083410cce 0x40e1dc874481d7)) (q (w 0x44a09ac9fb0269 0x17ac1d284171506 0x28d20a0c2690cda 0x3ac19483a511c6) (w 0x5243368cd88293 0x321c09e414984d2 0x1c7451f873082b3 0x5c41b415f8eda))) (q (q (w 0x5ae00b8b4c82cf 0x1c0c0b6c0171565 0x62600b894482e7 0x1d320c6c017126d) (w 0x10b432441098212 0x5ac3814197823e 0x68600b85c28333 0xf5a0d5cbcb0ea5)) (q (w 0x21c422641af87c6 0x2a6c44280cd066a 0x6d600b838702fe 0xe720dcc0171601) (w 0xb84186842b019a 0x6e438141bb802e 0x7261908744838f 0x5c18680cd06cd))))) (q (q (q (q (w 0x74e61185de839f 0x293403883170065 0xb8413486670462 0x192019c7470682) (w 0x1c0a0ecc74b1032 0x10bc32641db985e 0x7be00b81ee83cf 0x19a441181f30101)) (q (w 0x7ce31b86390c5a 0x7e60bd84f909a5 0xddc04b82210831 0x30c0e441fd861a) (w 0x8d401b41c9815e 0x147c0a28b0904e2 0x43c3a64203818e 0x5360a68202840f))) (q (q (w 0x20a072c5eb01c9 0x20e218863507e2 0x29b46008a750709 0x115a101c2ef0c6e) (w 0x8c52b819f04a2 0x5c1408007009e 0x13cc1aa82c6800f 0xb740f886d6809f)) (q (w 0x67e25082ef0d36 0x14845298147006d 0x67e0cf874c83e3 0x16a413a825b0dad) (w 0x59c638874d033e 0xfc41a0419f8f0e 0x67e0b38c71033e 0x6bc03b898307d1)))) (q (q (q (w 0x302c0ce81f100ef 0x294c5a68147052a 0x1e43a3419d802e 0x1d2c0bf844e80f3) (w 0x1c0c0f487210936 0x1e4387819d0312 0x59c3a68787033e 0xe4c22e80ea80f3)) (q (w 0x1d1423a87470e42 0x137203cc07901d7 0x26240bf833113fa 0x8cc4a284210e96) (w 0xb640318211024e 0x2144fa8a730dde 0xdcc3a387210936 0x1c0c2cf83f10976))) (q (q (w 0x59c00b87870372 0x21605c8079033e 0x2ad438180330e41 0x30c06080bd0e1e) (w 0x2143a2813d015e 0x1e1c03c83f10b3e 0x176410a829e8067 0x1fec3cb80b103a2)) (q (w 0x18fc03880730bf6 0x1c8424d827b0c6e 0x1e61bc81e90f52 0x1d1c0ce87030e9a) (w 0x9d40cf81670f0e 0xc4417f834d0b52 0x1e1c01985a10b0a 0x65a019c0b9002e)))))) (q (q (q (q (q (w 0xa14227881102ee 0x1c8424d80790512 0x1d341ba837903d2 0x6e438183f10e8e) (w 0xce075803302ce 0x302c01b8077093d 0x14845a68147052a 0x17940f34037802e)) (q (w 0xffc144828502de 0xcfc0f481a30802 0x1d1c3a6812702d2 0x25c203bca53140a) (w 0x17ec3fd87c503a2 0x18dc31f807100e6 0x126c0f487a904f6 0x161417f834d0e9a))) (q (q (w 0x12842d485a104ea 0x1c0c00b831100ee 0x81a01bca53006e 0xfc44b8867f0c82) (w 0xdc0dc870300ef 0x126c0a48140806f 0x3041a083c90e8e 0x9a42f587c5017a)) (q (w 0x2e423a80370e8a 0x1e1c0b3819f0066 0x27c0f980568067 0x1d1c3a687210ea6) (w 0x1c841138080806f 0x1c3c3a3824f0bda 0x59c019803700af 0x24c46780788067)))) (q (q (q (w 0x80458084ef0e06 0xde00b83750546 0x10ac21980c90141 0xdc3a280798726) (w 0x291c3a387210e9a 0x1dc07d40378546 0x291c03c40778122 0x1dc3a287470546)) (q (w 0x6e438180370e42 0x1c8407083dc806f 0x42401b870f0e8e 0xce3c381670066) (w 0x1a0c62180a503f9 0x1d243a582f108d2 0x140425e818a806f 0x1de28b8c470a82))) (q (q (w 0x1e606e80d9157d 0x38a040c0c50111 0x2163a3872101c2 0x17e02f89f501f5) (w 0x49a044c30901f5 0x15a049c35f1916 0x20c3a94057810a 0x384048805f0107)) (q (w 0x1d1464383d480bf 0x15c3a3872100be 0x20a02fc0850f0e 0x1c84070846f0326) (w 0x17ac044815e8107 0x4641c982690856 0x11bc39080830e8a 0x1e1c02f80570e8e))))) (q (q (q (q (w 0x142019c0850066 0xc7c08d405182ce 0xbec20383e080af 0x23c17f405f85f2) (w 0xb7c4e1828d13ea 0x21614b82f68107 0x240c3a583a910c9 0x1c0c12786210e42)) (q (w 0x219411080788113 0x224041874b0702 0xe1408981df019a 0x17ac39082df04a6) (w 0x1c0c127862104d2 0x1e63c3874902da 0x27b423481b51331 0x101c4fa874b103e))) (q (q (w 0x1c0c39080531206 0xe9c11081d28107 0x1d4c4ea81c11562 0x1e403980830113) (w 0x1d2416f816d0e06 0x1a3c17886a50e42 0x94a03cc78714ba 0x43409e4083816e)) (q (w 0x14c48183f1006e 0x22439082df0f0e 0x5b4381808300e6 0x1c8401980790e8a) (w 0x86c0fb826e806f 0x2bc45283870aaa 0x5c17886a504a6 0x38c1ac881880a7)))) (q (q (q (w 0x1e63c380850e42 0x81407180d916d1 0x14c06d80790ea6 0xd4276874b08d2) (w 0xb7c0de81650012 0x41c3a687210e92 0xdc3a680331322 0x2a406d8184806b)) (q (w 0x37406c810d16d2 0x8140b880e303da 0x20c03c875313aa 0x1d241778675037a) (w 0x17b413486670e42 0x1d1401b874d049e 0x1d344c88051006a 0x11ba01ac051006e))) (q (q (w 0x24a01bc0e902d6 0x8c00440538a3e 0x88c4278b6080f3 0x111c063807908de) (w 0x108c19088ad08ae 0xa0401b818f0102 0x28742884037802e 0x1194155408581f6)) (q (w 0x108c10d8567019a 0x22600b82390506 0x22b4063837f0411 0x5c140832106f6) (w 0x1acc2ce8270811f 0xa8c18f89a68123 0x11ba049c0170502 0x31c1118009000e))))))) (q (q (q (q (q (q (w 0x24c0408321011e 0x77403b874a800f 0x18dc15682e702fe 0x1c842fe85fb100a) (w 0x18c628808a80ef 0xfbc0248b6f003a 0x44c057806b114a 0x1b5c4f980770222)) (q (w 0x1c0c00380cd00de 0xa04176818f02da 0xc7c4d04007802e 0x7600b82810546) (w 0x242fe802300b9 0x2bc063842b022a 0x33440c8321073a 0x21741924023802e))) (q (q (w 0x86c0ee87030446 0xaac173810f0012 0x3944028637018e 0x8c08985fd0bf6) (w 0x7ea011c7210e9a 0x743a980cd006e 0x2bc637836c806f 0x14c452807918e2)) (q (w 0x1ac0408281029a 0x21dc16d4049802e 0x2242b3821b0856 0x11bc66283690472) (w 0x14e00e87530502 0x22941f480910515 0x44415580af0436 0xe7c31b85eb0c5a)))) (q (q (q (w 0x14c0248703021e 0x1d3400e8023006e 0xa0404082ed000e 0x1e00b87210f0e) (w 0xb64093829705a5 0x35c23781d90712 0x1e1c0b687030e42 0x6fc492846a8047)) (q (w 0x53c0bf817d0382 0x1d4c4ea81e303be 0x14940b687030046 0x93c39082590b1e) (w 0xbc434182690bd6 0xcc01a80070e8a 0x8e3c380510e92 0x123437784490109))) (q (q (w 0x5ac2e183630436 0x1e1c4c880170546 0x75a01bc74d0e42 0x147c004817516fe) (w 0x9d4593814f01ce 0x7b42158c6f0e06 0x30ec47f874b03ba 0x1d4c0d689d502e2)) (q (w 0x17b4011874d006e 0x1c177824f0c6e 0x163c02880350e42 0x5c3c382590066) (w 0x8e00d80b8800f 0xb8a019c1550269 0x1f44544403580d2 0xde3cb84910db6))))) (q (q (q (q (w 0x1c8411380b50069 0x1261fb81ce806b 0x22b41f8844307c1 0x1d1414081bb073a) (w 0xc3406688190092 0xd405a8751002e 0xcc13140358046 0xce113825f01b2)) (q (w 0x3c01981c50551 0x94c18682630076 0x17b43908227016a 0x11d4178824f0bce) (w 0x5fc018811080a3 0x285c3a580cd008a 0x66c233828f115a 0xa04053805700be))) (q (q (w 0x1c8458087030036 0x2d440e74031802e 0x2d401880458e8a 0x1c3c011803500a2) (w 0x2f5c62040238036 0x5fc1128227090a 0x93c31082f10bce 0xc600d80230e96)) (q (w 0xd9a01ac0cd091d 0x334028c0c307f2 0x5c13485eb1272 0x7940f0821c80a7) (w 0x1d14029822480af 0x11bc3818031014e 0x192018c0230036 0x1c0c3a5801b00f6)))) (q (q (q (w 0x1cc02b40538062 0x4ec09783df1882 0x5fc3d280dd14ca 0x93c31082f10bce) (w 0x1d2c011805300ca 0x1182018c0310e06 0x15445ff84f502f6 0x3c2f0803308d2)) (q (w 0x2d4129825f04c6 0xbc435285e7037a 0x3e11380d901ba 0xe5c32e832b0001) (w 0x15441168567076a 0xf1423481f90aaa 0x89c00787710f0a 0xbc435286830bce))) (q (q (w 0x38401182f30d1e 0x1d12000c0d901ba 0x6c00080a700a2 0x894018874b08de) (w 0x600b80cd0046 0xbbc35c8c110d59 0xdc41d8cf2801f 0x4cc129806d0022)) (q (w 0x1fc0078a6b017e 0x1e9453280f309e2 0x1a6c3a580e10002 0x1a0c13485eb05de) (w 0x6011822505e2 0x17cc608813700e9 0x6ca007c5dd0bc6 0x2102000c2250002)))))) (q (q (q (q (q (w 0x1f2019c02305aa 0x5ec1ab8527045a 0x10ac26a84d106d6 0x10a42118315066a) (w 0x15441c383b51536 0x179c11384690aaa 0x1a3c17886a50d06 0x13a01bc01705e6)) (q (w 0xe6c21f835108ee 0x2da43308671026e 0xbbc34d867514d6 0xbcc34782690cce) (w 0x38406c80dd01a6 0x98c0928482809f 0x1a0c2f38133060a 0xfcc027405185e2))) (q (q (w 0x30c51b836700a2 0x6c01b80a70e8a 0x3742d682690bd6 0xde00b80cd01b2) (w 0xcc01b82d5112d 0xce01181bd08de 0x6cc01982d500b1 0xc43a582250002)) (q (w 0x2d41de400182d6 0x1c0c17885e7044e 0xc600d80230002 0xce15380570f81) (w 0x1cc1de87490e9a 0x33406e81c904a6 0x93c31082f10bce 0x6c21340378366)))) (q (q (q (w 0x1cc019404f81c2 0x2154027825304c6 0x38406e87a514ca 0x188417885e70036) (w 0xdc0d98023049e 0x4381801b0062 0x2acc000c2250046 0x89c1c04031802e)) (q (w 0x7241ef87628067 0x11201bc0cd021a 0xdc00d849b014e 0x8c0bf803301c2) (w 0x1c0c011846f00ca 0x24dc3a58031044a 0x15c2000c0170002 0x8e06180bf0176))) (q (q (w 0x94c1318073045d 0x232018c2f10bce 0xce01d812f00e6 0x1040d285e10295) (w 0x2fc08683df0746 0x439040378176 0x44401981148003 0x862019c6050c56)) (q (w 0x226c56b403b83d6 0xfb2027c7490ea2 0x5c2124051802e 0x15e00b842880a7) (w 0x1aca02cc01707d1 0x5c193405d802e 0x18e00b888680bf 0x298a032c0171539))))) (q (q (q (q (w 0x5c58d406d802e 0x1d600b88a480df 0x214203bc01716ad 0x5c0234079802e) (w 0x7e00b801e808f 0xec203dc017041d 0x5c3b9407d802e 0x2e00b800a8103)) (q (w 0x1c0a00bc01703fd 0x6543814085828a 0x22e1a287028113 0x2f9a046cb090e05) (w 0x6f403e408f837a 0x246199870280fb 0x90a049c1bd02a1 0x20a438140a1837a))) (q (q (w 0x2a60fa8702814f 0x25aa058c0010e65 0x169a05bc2ef0c6e 0xe1c24084390942) (w 0x2bc02880590602 0x1a0c127862b04c6 0xbec125405185e2 0x422f873280b3)) (q (w 0x5e40ef87c08173 0x5844fa833c817b 0x23c050850b1282 0x12cc28c84990126) (w 0x16617e8058811f 0x2c2049c0b90e1d 0x60008093000e 0x1e37782e90ea5)))) (q (q (q (w 0x2049c2a50001 0x21e04380a18582 0xc2c34884691165 0x2e63a580b18e92) (w 0xafc00040c182ea 0x2540218182818b 0x12c035811304a6 0x4a400a81dd034a)) (q (w 0x128c236893b0032 0x1814177869b08d2 0x24c1858685049e 0x1d443a680b10e92) (w 0x66404380c10e96 0x1d4c0db8748802b 0x2843a681750033 0x1e2043c1990e96))) (q (q (w 0x29dc15c808b0156 0x2ec007408b8002 0x1bd2006c00d0e1e 0x3403f8379087a) (w 0x19d400c803d09e2 0x10d415d82ef0d36 0x22c0668113061a 0x1d2c04380c50142)) (q (w 0x360cc824f0c0a 0x2007c2c50001 0xa4c000407f8322 0x2c60788000810f) (w 0x2060c0ef0001 0xadc00040c781da 0x34e16580008193 0x61a06bc2b90001))))))))) (q (q (q (q (q (q (q (w 0x24c11540d98126 0x38611d800081bb 0x2071c0ff0001 0xac400040898112) (w 0x39e164800081cb 0x2075c2b50001 0x18c00040ed857a 0x3be197800080c7)) (q (w 0x2078c3430001 0x24c0d440f39746 0x1ee03d800081f7 0x207fc8e10001) (w 0x2c000407d80fa 0x24604880008017 0x201cc0390001 0x32240004107883e))) (q (q (w 0x15602a80008213 0x2085c10b0001 0x29c000410d94ee 0x960128000814f) (w 0x2030c09300c1 0x24c01b4001982a 0xce0498032806f 0x237a049c1990e95)) (q (w 0x111440f85b913ea 0x1022029c0eb00a6 0x1c3c295811f04ee 0xfcc1b586490e66) (w 0x17c0ac842b07ea 0x49c0a980530e8a 0x13cc27a8335001e 0x5d42348461083a)))) (q (q (q (w 0x24c071800d0e92 0x1d3400a819900b2 0x3400c874c801b 0x6ca006c1750126) (w 0x1c3c0458015819a 0x26408e85548033 0x62029c0bb012e 0xdba006c199001a)) (q (w 0x1d4200cc2230192 0x1d1438780c30092 0x11bc04480190093 0xd8202cc199001a) (w 0x11ec3a4405f81ca 0x44030874b002e 0xe1c090874d0ea6 0x24e451b80cd00f2))) (q (q (w 0x181417786b90186 0x1c3c1858691049e 0x17c04480190e8a 0x340cc805908de) (w 0x30e4050865a8023 0xbbc35787490ea2 0x1d341b4801d0ace 0x39c225401788de)) (q (w 0x199c1c3802b07e2 0x12413480f101d2 0x66423780170e8a 0x1ac0ed4017801a) (w 0xdbc51483208033 0xae1f88006803b 0x31c058808706ca 0x11bc0658223003a))))) (q (q (q (q (w 0x7600b800d0332 0x1d441fb80c30279 0x98a024c7450e1e 0x18140618a370032) (w 0x1eac38780198c56 0xb9c39940598436 0x6b4386405f83ba 0x6438c871d0e2e)) (q (w 0x35c10d805900be 0x18dc3a280350b1e 0x124078824f05de 0x11bc0088017003a) (w 0x7bc006c00d0332 0xa5c1d680388023 0x2f6c12b8b24802f 0x9405381270522))) (q (q (w 0x34008801701c6 0x2a463883ae8033 0x94042808d0002 0x24406080170012) (w 0x6400b80ff01ae 0xe2000c00d0022 0x1ccc6218275071a 0x5c079801b01ce)) (q (w 0x600680110002 0x6c404280550095 0xe2404882e50012 0x407080ef079a) (w 0x4400b801901fe 0x3400d819908de 0x108402e400182e6 0x7c4f8802900da)))) (q (q (q (w 0x34c3774009800a 0x442006c74701aa 0x93c302800d00ce 0x1a1c0ab400d8002) (w 0x2b2008cc330046 0x5cc000800d0332 0x1d141fb8138801b 0x3ca00cc7470e66)) (q (w 0x2fa40468009130e 0x11c00c810b0006 0x40f787510036 0xe006800b001a) (w 0x48c00b80e7024d 0xc0cc8001015a 0x60e38173001a 0xc2c4098ae10481))) (q (q (w 0x31463781048007 0xfe409e40098142 0x2cc006c7450e22 0xbe401588c2802f) (w 0x6602b8081081e 0x239c2d4840f00ed 0x640068b0f0916 0xc3e8801709c2)) (q (w 0x403f81270536 0x2e400480a102ea 0x6aa001c1750142 0x133c03187510856) (w 0x28c03a82690cda 0x41c06b80050156 0x2600180a1018a 0x168c47384c300c9)))))) (q (q (q (q (q (w 0x133a006c063068e 0x1d400682690cda 0x1405580a30536 0x31408380d7024e) (w 0xc00480a101da 0x1d345eb8a7e8007 0x16399830b1026 0x2612980370225)) (q (w 0x405b80030e65 0x972001c74d0e1e 0xa006c21f04ee 0x15ac0134017831a) (w 0x14c05f8861043e 0x12ac1a480fd0062 0x1c3439d8473025e 0xc2c34287390e82))) (q (q (w 0x91200cc2f10d4a 0x45f887f70386 0x1f6c1148c00803b 0xd2200fc77d14ea) (w 0x1f0400f802381fa 0x34185881307be 0x218200fc2f10bce 0x2402980bf03c6)) (q (w 0x9a42f582530746 0xbc42f3800d0d4a 0x940e08384804b 0x30040e6401f803e) (w 0x8a453a80bf10c2 0x1f6c3fb815304c2 0x1dd43b7812704fe 0x13400e800d003e)))) (q (q (q (w 0x179c18588130b5a 0x64387800105e2 0xc05085ad002e 0x40415040198002) (w 0x30f46198686803b 0x3f40a980310302 0x4bc0268873024e 0x1ce4386873b042e)) (q (w 0xc2c34285ad0a4a 0x4bc011874a803f 0x11a405e813e804f 0x940e0874b0812) (w 0x163c292812f004e 0x1a9418586851026 0x962d6874905e2 0x10740988353131d))) (q (q (w 0xc2c40981cd08c2 0x7c012870e804f 0x28400c858f003a 0x6600182df0002) (w 0x2613485eb0011 0x1fdc2ef8c3304c1 0x179c399865b001a 0x972006c07105e2)) (q (w 0x47a00ec21f04f2 0x5e423485e1025a 0x2402980bf0302 0xc2c342825307be) (w 0x179c097801d0d4a 0x69c625401f85e2 0x4b443084610722 0x1d2c02784690452))))) (q (q (q (q (w 0x1a1400e801f00e6 0xbc435285e70616 0x316200ec001025e 0x2fc0ad81810bc6) (w 0x94c1d183df00a6 0x4bc23f82f10d4a 0x1d4200fc30b0d0a 0x217a00ec749003a)) (q (w 0x107406d84f9007e 0x2402012c3df08c2 0xa65e582cf06b6 0xa409880130691) (w 0x17ac12981130086 0x1a1418c86b904d2 0xa617786af0616 0x6400b801d0e1d))) (q (q (w 0x30f42778462802f 0x49c07a84bf120a 0x300406b868b02ea 0x293c131809b0436) (w 0x2cc3a280c31272 0x17ac097858f0a4a 0x204c17786b904d2 0xbc42f3830b0d0a)) (q (w 0x1d144fa80508057 0x97413182750186 0x417885e7025e 0xc1c0ae8a4e8063) (w 0x21cc23f8c3d0636 0x177c1c24035825e 0x145c01585d90e66 0x243a9807100e6)))) (q (q (q (w 0xc410f82290996 0x42400c87490002 0xb7c00180170202 0x24234801e8057) (w 0x29443080248013 0x984131809b0492 0xd2418d8011061a 0x1d2c3a9846919ba)) (q (w 0x4bc004807300e2 0xc2c342858f0a4a 0x1d2400082f10bce 0xc00b80190056) (w 0x56c2f181428007 0x3e40e580130636 0xc38740118692 0x1200bc26b0007))) (q (q (w 0x4001810d02ea 0x4bc1c84005802e 0x660c68004802f 0x1cea00fc0bb071d) (w 0xd4234826b05ce 0x1cc2f186530d1a 0x163c0978525003e 0xc00b83a3007a)) (q (w 0xc2c34282ef0c6e 0x43a482f10bce 0x5e0028019003a 0x1cc03886250e65) (w 0x1494123801f0012 0x9ac09782f10bce 0xc00e858f002e 0x43a48019000a))))))) (q (q (q (q (q (w 0xe3878003001e 0x1615780ed024d 0xe38780150005 0x1fda004c3030001) (w 0x1ccc3a8800d0386 0xc0008009011e 0x1c3c12280a1052a 0xa004c0030312)) (q (w 0x9ac002400d8312 0x33c106843c800b 0x45c3778007142a 0x1d4c62b8733000a) (w 0x91457080730e9a 0x413485eb0012 0x1ae407b82ce800f 0x1c3a9848905de))) (q (q (w 0xc0b3800d0012 0x1e0ea80038e1e 0x93c320810f0001 0x2600181d50e9a) (w 0x22006c02906b9 0xbc2d1401582ce 0x49c14b84bf0416 0x1b5c1b980e7001e)) (q (w 0x4ac1f881630682 0x4004800303aa 0xc6c0108306801f 0x70c1a48b73187a) (w 0x267200bc46900e6 0x4a455f82730ade 0x2bc04a80430022 0x78c00b82530226)))) (q (q (q (w 0x9a42f5846903be 0x1a94341824f0c42 0x184c344401185e2 0x107461e84f70672) (w 0x1c40e081c308c2 0x441e381030106 0x11a4341838503c6 0x1d243a5875305e2)) (q (w 0x6342c7852503aa 0xc0008015001e 0x3640e6400f8012 0x27404d88688023) (w 0x1a9418682530406 0x26421c401785e2 0x6340044019812e 0x4c02d8550803b))) (q (q (w 0x6fc06b83490436 0x77c0f1802702ea 0x100c06680950086 0x17ac12782530226) (w 0x11a417886a504d2 0x7040e180228027 0x1d443a58013070a 0x24292801d0e92)) (q (w 0x1c00780150002 0xecc27d83828027 0x374434839705ea 0x29d42ef86470c46) (w 0x29b420181df03c6 0x1834008401d8c82 0x100c0ef85df157e 0x11e415940118c42))))) (q (q (q (q (w 0x37443485510792 0x104311801d039a 0x100c00885df01be 0x188413485eb0226) (w 0xbc435282ef0d5e 0x64127864114da 0x11a40064011802e 0x80a006c5690022)) (q (w 0x3dc00680170032 0x4c2d687490ea2 0x40078015000e 0x24292800304b2) (w 0x93a003c00b0007 0x1d2405a80098066 0x1ec514400b8e1e 0x2a006c32106de))) (q (q (w 0x1d22005c0010006 0x1c01640098012 0x22007c0a1000f 0x624004c0010006) (w 0x1c00d870f016a 0x2605a80088023 0x44437783f101a1 0xa0406680c700de)) (q (w 0xc000800d00fa 0x1d4c00880070036 0x208c189400d801e 0x45c37783230bfa) (w 0x27c01d86d7000a 0x163a980010e8e 0x1c002800d0089 0x44007874b016a)))) (q (q (w 0x4400784890e9a 0x6c38781a10a32 0x6c3878009000e 0x15cc20d4005800e) (w 0xc34039807101f6 0x1d4c3a682e304a6 0x2d43a880690e96 0x140008011001e)) (q (w 0x6c387800302ce 0x1c00d800b000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h97 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3928 u39 39) u76 76) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2541410 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1222,(R u48 (R u12 Z2241 12) 48),Z3464⟩,⟨(R (R Z352 u79 79) u103 103),Z1403,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R u94 Z700 94),Z1746,Z2782,Z4019⟩,⟨Z1039,Z2056,Z2997,Z4162⟩⟩,⟨⟨(R u65 Z126 65),Z1242,(R Z2323 u125 125),Z3543⟩,⟨(R u65 Z443 65),(R Z1445 u76 76),Z2647,Z3831⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R u127 Z2850 127),(R (R Z4053 u39 39) u103 103)⟩,⟨(R Z1074 u81 81),Z2096,(R (R Z3118 u123 123) u128 128),(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1282 u81 81),Z2361,Z3619⟩,⟨(R u15 Z530 15),(R u94 Z1530 94),Z2692,Z3880⟩,⟨Z952,Z1888,(R Z2910 u128 128),Z4077⟩,⟨Z1132,(R u98 Z2154 98),(R u127 Z3260 127),Z1132⟩⟩,⟨⟨Z287,(R (R Z1366 u31 31) u59 59),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3706⟩,⟨(R u15 Z634 15),(R u94 Z1550 94),Z2742,Z3914⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4123⟩,⟨Z1186,Z2209,Z3325,Z1186⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1226,(R (R Z2271 u76 76) u112 112),Z3491⟩,⟨Z401,(R u12 Z1411 12),Z2624,Z3794⟩,⟨(R u94 Z713 94),(R (R Z1769 u33 33) u39 39),Z2789,Z4032⟩,⟨Z1051,Z2065,(R Z3015 u114 114),Z4166⟩⟩,⟨⟨(R u65 Z130 65),Z1251,(R Z2328 u125 125),Z3578⟩,⟨(R u65 Z450 65),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2655,Z3848⟩,⟨Z917,(R u98 Z1837 98),Z2872,Z4060⟩,⟨(R u18 Z1095 18),Z2109,(R (R Z3122 u123 123) u128 128),(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1290 18),Z2365,Z3635⟩,⟨(R (R Z559 u76 76) u79 79),(R u94 Z1535 94),(R Z2699 u114 114),Z3884⟩,⟨Z963,(R (R Z1901 u97 97) u103 103),Z2921,(R (R Z4108 u39 39) u103 103)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2174,(R u63 (R u48 Z3267 48) 63),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1375,Z2499,Z3733⟩,⟨Z652,(R (R Z1628 u30 30) u31 31),(R Z2750 u125 125),Z3944⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z2966,Z4130⟩,⟨Z1191,(R Z2219 u123 123),Z3335,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1230,(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z405,Z1424,Z2632,Z3806⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R Z2802 u114 114),Z4039⟩,⟨Z1058,Z2077,(R Z3092 u59 59),Z1058⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1262,(R u48 Z2332 48),Z3595⟩,⟨(R u15 (R u12 Z513 12) 15),(R u94 Z1478 94),(R Z2673 u50 50),Z3860⟩,⟨Z936,(R u98 Z1841 98),(R Z2881 u55 55),Z4064⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u34 Z2119 34),(R (R Z3199 u30 30) u61 61),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R Z2377 u112 112),Z3644⟩,⟨(R u15 Z620 15),(R u94 Z1540 94),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),(R (R Z4112 u39 39) u103 103)⟩,⟨Z1162,(R (R Z2195 u47 47) u59 59),(R u63 Z3271 63),Z1162⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1392 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3749⟩,⟨Z664,(R u94 Z1643 94),Z2755,Z3950⟩,⟨(R u82 Z1012 82),Z1955,Z2977,Z4154⟩,⟨Z1202,Z2223,Z3375,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1234,Z2307,Z3525⟩,⟨(R u1 Z421 1),Z1433,(R Z2642 u123 123),Z3823⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u34 Z1801 34),(R u127 Z2837 127),Z4046⟩,⟨Z1065,(R Z2088 u33 33),Z3111,Z1065⟩⟩,⟨⟨(R u1 Z200 1),Z1273,(R u48 Z2342 48),Z3615⟩,⟨(R u12 Z522 12),(R (R Z1499 u95 95) u125 125),Z2681,Z3873⟩,⟨Z948,(R (R Z1874 u33 33) u39 39),Z2892,Z4073⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u34 Z2137 34),(R u94 Z3222 94),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z275,Z1341,(R u127 Z2420 127),Z3670⟩,⟨(R u15 Z630 15),(R u94 Z1546 94),Z2732,Z3907⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z2947,Z4119⟩,⟨(R Z1180 u95 95),Z2201,Z3317,(R Z1180 u95 95)⟩⟩,⟨⟨Z332,Z1398,Z2598,Z3760⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),Z2762,Z3957⟩,⟨Z1027,(R u48 Z2028 48),(R Z2991 u50 50),Z4158⟩,⟨Z1213,(R u48 (R u12 Z2230 12) 48),Z3458,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1223,(R u48 (R u12 Z2242 12) 48),Z3465⟩,⟨Z353,(R u12 Z1404 12),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z701,Z1754,Z2783,(R (R Z4022 u39 39) u103 103)⟩,⟨(R Z1044 u17 17),(R (R Z2058 u103 103) u112 112),Z2998,Z4163⟩⟩,⟨⟨(R u65 Z127 65),Z1245,(R Z2325 u125 125),Z3553⟩,⟨(R u65 Z446 65),(R Z1446 u76 76),Z2652,Z3835⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R Z2855 u103 103),Z4054⟩,⟨Z1076,Z2102,(R (R Z3119 u123 123) u128 128),Z1076⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u81 81),Z2362,Z3620⟩,⟨(R u15 Z531 15),(R u94 Z1532 94),Z2693,Z3881⟩,⟨Z953,Z1898,(R Z2911 u128 128),Z4078⟩,⟨Z1135,(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1135⟩⟩,⟨⟨Z288,(R (R Z1367 u31 31) u59 59),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3716⟩,⟨Z643,(R u94 Z1551 94),Z2745,Z3915⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4127⟩,⟨Z1187,Z2211,Z3327,Z1187⟩⟩⟩,⟨⟨⟨Z88,Z1227,(R (R Z2275 u76 76) u112 112),Z3493⟩,⟨Z402,Z1412,Z2626,Z3799⟩,⟨Z719,Z1780,Z2793,Z4034⟩,⟨Z1052,Z2070,(R Z3016 u114 114),Z4167⟩⟩,⟨⟨Z139,(R Z1256 u17 17),Z2329,Z3579⟩,⟨(R u65 Z452 65),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2656,Z3849⟩,⟨Z924,(R u98 Z1838 98),Z2875,Z4061⟩,⟨(R u82 Z1103 82),(R Z2112 u97 97),(R Z3123 u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),Z2374,Z3639⟩,⟨(R (R Z560 u76 76) u79 79),(R u94 Z1536 94),Z2700,Z3885⟩,⟨(R Z964 u81 81),(R (R Z1904 u97 97) u103 103),Z2922,(R (R Z4109 u39 39) u103 103)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2185,(R u63 Z3268 63),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1381,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨Z653,(R (R (R Z1629 u16 16) u30 30) u31 31),(R Z2751 u125 125),Z3945⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z2969,Z4131⟩,⟨Z1192,(R Z2220 u123 123),Z3337,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1231,(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨(R u1 Z408 1),Z1425,Z2633,Z3810⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1795 u97 97) u103 103),(R Z2804 u114 114),Z4040⟩,⟨Z1059,Z2080,(R Z3093 u59 59),Z1059⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1264,(R u48 Z2333 48),Z3596⟩,⟨(R u15 (R u12 Z517 12) 15),(R u94 Z1479 94),Z2678,Z3861⟩,⟨Z937,Z1850,(R Z2883 u55 55),(R (R Z4067 u39 39) u103 103)⟩,⟨(R u82 Z1114 82),(R u34 Z2122 34),(R (R Z3200 u30 30) u61 61),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u94 (R u82 Z1325 82) 94),(R Z2378 u112 112),Z3651⟩,⟨(R u15 Z621 15),(R u94 Z1541 94),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z970,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),(R (R Z4113 u39 39) u103 103)⟩,⟨(R Z1176 u95 95),(R (R Z2196 u47 47) u59 59),(R u63 (R u48 Z3272 48) 63),(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1393 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨(R Z665 u79 79),(R (R Z1657 u95 95) u128 128),Z2756,Z3951⟩,⟨Z1021,Z2011,Z2978,Z4155⟩,⟨Z1210,(R u48 Z2224 48),Z3385,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1235,Z2309,Z3536⟩,⟨(R u1 Z423 1),Z1438,(R Z2644 u123 123),Z3826⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u34 Z1802 34),(R u127 Z2841 127),Z4048⟩,⟨Z1069,(R Z2089 u33 33),Z3112,Z1069⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R u48 Z2343 48),Z3616⟩,⟨(R u15 Z524 15),(R u94 Z1527 94),Z2682,Z3874⟩,⟨Z949,(R (R Z1875 u33 33) u39 39),(R Z2906 u128 128),Z4074⟩,⟨(R u82 Z1121 82),(R u98 Z2145 98),(R u94 Z3223 94),(R u82 Z1121 82)⟩⟩,⟨⟨Z276,Z1343,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3697⟩,⟨(R u15 Z631 15),(R u94 Z1547 94),Z2733,Z3908⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z2948,Z4120⟩,⟨(R Z1181 u95 95),Z2203,Z3318,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1399,Z2610,Z3762⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),(R Z2776 u50 50),Z3958⟩,⟨Z1032,(R u48 Z2029 48),Z2992,Z4159⟩,⟨Z1214,(R u12 Z2233 12),Z3460,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1224,Z2252,Z3467⟩,⟨Z388,(R u12 Z1406 12),Z2621,Z3789⟩,⟨(R u94 Z707 94),Z1766,Z2787,Z4024⟩,⟨(R Z1046 u17 17),(R (R Z2059 u103 103) u112 112),Z3003,Z4164⟩⟩,⟨⟨(R u65 Z128 65),Z1247,(R Z2326 u125 125),Z3560⟩,⟨(R u65 Z447 65),Z1447,Z2653,Z3837⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2859,Z4055⟩,⟨(R u18 Z1077 18),Z2103,(R (R Z3120 u123 123) u128 128),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),Z2363,Z3632⟩,⟨Z554,(R u94 Z1533 94),(R Z2696 u114 114),Z3882⟩,⟨Z960,(R (R Z1899 u97 97) u103 103),Z2912,(R (R Z4103 u39 39) u103 103)⟩,⟨Z1141,(R u98 Z2160 98),(R u63 Z3265 63),Z1141⟩⟩,⟨⟨Z293,Z1369,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3719⟩,⟨Z650,(R u94 Z1552 94),(R Z2747 u125 125),Z3916⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z4128⟩,⟨Z1189,Z2214,Z3328,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1228,Z2276,Z3495⟩,⟨Z403,(R u12 Z1413 12),Z2627,Z3800⟩,⟨(R u15 Z735 15),Z1781,Z2794,Z4035⟩,⟨Z1053,Z2074,(R Z3017 u114 114),Z1053⟩⟩,⟨⟨Z177,(R Z1259 u17 17),(R u48 Z2330 48),Z3589⟩,⟨(R (R Z509 u66 66) u76 76),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2664,Z3854⟩,⟨Z926,(R u98 Z1839 98),Z2878,Z4062⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2114 u97 97),Z3177,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),Z2375,Z3641⟩,⟨Z618,(R u94 Z1538 94),Z2706,Z3886⟩,⟨(R Z965 u81 81),Z1905,Z2932,(R (R Z4110 u39 39) u103 103)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),(R u63 Z3269 63),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1389 u95 95) u123 123),Z2525,Z3739⟩,⟨Z654,(R (R (R Z1630 u16 16) u30 30) u31 31),(R Z2752 u125 125),Z3946⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z2971,Z4132⟩,⟨Z1197,(R Z2221 u123 123),Z3339,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1232,(R (R Z2300 u47 47) u61 61),Z3521⟩,⟨(R u1 Z417 1),Z1427,Z2639,Z3813⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1799,(R Z2805 u114 114),Z4044⟩,⟨Z1063,Z2083,(R Z3094 u59 59),Z1063⟩⟩,⟨⟨Z194,Z1265,Z2339,Z3613⟩,⟨(R u15 (R u12 Z518 12) 15),(R u94 Z1481 94),Z2679,Z3866⟩,⟨(R Z940 u17 17),Z1852,(R Z2884 u55 55),Z4068⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),(R (R Z3201 u30 30) u61 61),(R u82 Z1115 82)⟩⟩,⟨⟨Z244,(R u82 Z1329 82),(R Z2379 u112 112),Z3663⟩,⟨(R u15 Z622 15),(R u94 Z1542 94),(R (R Z2726 u55 55) u61 61),Z3903⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z4114⟩,⟨(R Z1177 u95 95),Z2197,(R u63 Z3273 63),(R Z1177 u95 95)⟩⟩,⟨⟨(R Z323 u39 39),Z1394,Z2594,Z3758⟩,⟨(R Z666 u79 79),(R u34 Z1723 34),Z2757,Z3955⟩,⟨Z1023,(R u48 Z2025 48),(R Z2989 u50 50),Z4156⟩,⟨Z1211,(R u48 Z2228 48),Z3445,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1236,Z2313,Z3538⟩,⟨(R u1 Z424 1),(R Z1441 u76 76),(R Z2645 u123 123),Z3829⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u34 Z1810 34),(R u127 Z2843 127),Z4049⟩,⟨(R Z1070 u81 81),Z2091,Z3113,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R u48 Z2345 48),Z3617⟩,⟨(R u15 Z525 15),(R u94 Z1528 94),Z2690,Z3875⟩,⟨Z950,Z1886,(R Z2907 u128 128),Z4075⟩,⟨Z1129,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),Z1129⟩⟩,⟨⟨Z281,(R (R Z1363 u31 31) u59 59),(R u48 Z2446 48),Z3703⟩,⟨(R u15 Z632 15),(R u94 Z1548 94),Z2738,Z3912⟩,⟨(R u18 Z985 18),(R u34 Z1924 34),Z2958,Z4121⟩,⟨Z1182,Z2205,Z3321,Z1182⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u12 Z1400 12),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1739 98),(R Z2779 u50 50),Z3959⟩,⟨Z1037,(R u48 Z2031 48),Z2994,Z4160⟩,⟨Z1215,(R u48 Z2235 48),Z3462,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1225,Z2257,Z3488⟩,⟨Z400,Z1407,Z2623,Z3793⟩,⟨(R u94 Z711 94),(R (R Z1768 u33 33) u39 39),Z2788,Z4030⟩,⟨(R Z1048 u17 17),Z2064,Z3004,Z4165⟩⟩,⟨⟨(R u65 Z129 65),Z1248,(R Z2327 u125 125),Z3575⟩,⟨(R u65 Z449 65),Z1464,Z2654,Z3847⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),Z2871,Z4059⟩,⟨(R u18 Z1089 18),Z2106,(R Z3121 u123 123),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1288,Z2364,Z3633⟩,⟨Z558,(R u94 Z1534 94),(R Z2697 u114 114),Z3883⟩,⟨Z961,(R (R Z1900 u97 97) u103 103),Z2920,(R (R Z4104 u39 39) u103 103)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,(R u63 Z3266 63),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),Z1370,Z2488,Z3722⟩,⟨Z651,Z1606,(R Z2748 u125 125),Z3917⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z2965,Z4129⟩,⟨Z1190,(R Z2217 u123 123),Z3333,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1229,Z2283,Z3496⟩,⟨Z404,Z1421,Z2630,Z3803⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1792,Z2795,(R (R Z4038 u39 39) u103 103)⟩,⟨Z1057,Z2076,Z3071,Z1057⟩⟩,⟨⟨Z186,(R Z1260 u17 17),(R u48 Z2331 48),Z3591⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),Z2665,Z3858⟩,⟨Z935,(R u98 Z1840 98),(R Z2880 u55 55),Z4063⟩,⟨(R u82 Z1109 82),(R Z2115 u97 97),(R Z3198 u61 61),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u94 (R u82 Z1319 82) 94),(R Z2376 u112 112),Z3642⟩,⟨(R u15 Z619 15),(R u94 Z1539 94),Z2710,Z3900⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),(R (R Z4111 u39 39) u103 103)⟩,⟨Z1156,(R (R Z2193 u47 47) u59 59),(R u63 (R u48 Z3270 48) 63),Z1156⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1390 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3741⟩,⟨Z663,(R (R Z1631 u16 16) u31 31),Z2753,(R (R Z3949 u39 39) u103 103)⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z2972,Z4153⟩,⟨Z1200,(R Z2222 u123 123),Z3341,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1233,(R (R Z2302 u47 47) u61 61),Z3524⟩,⟨(R u1 Z420 1),Z1429,(R Z2641 u123 123),Z3817⟩,⟨Z817,(R u34 Z1800 34),(R u127 Z2834 127),Z4045⟩,⟨Z1064,(R Z2086 u33 33),(R Z3096 u59 59),Z1064⟩⟩,⟨⟨(R u1 Z195 1),Z1268,(R u48 Z2341 48),Z3614⟩,⟨(R u15 (R u12 Z519 12) 15),Z1490,Z2680,Z3868⟩,⟨(R Z941 u17 17),Z1872,Z2891,Z4069⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u34 Z2134 34),(R u94 Z3221 94),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R Z270 u2 2),(R u94 (R u82 Z1332 82) 94),(R Z2381 u112 112),Z3665⟩,⟨Z628,(R u94 Z1545 94),Z2729,(R (R Z3906 u39 39) u103 103)⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z2946,Z4118⟩,⟨(R Z1179 u95 95),Z2200,(R u63 (R u48 Z3274 48) 63),(R Z1179 u95 95)⟩⟩,⟨⟨Z329,Z1395,Z2597,Z3759⟩,⟨(R Z667 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2761,Z3956⟩,⟨Z1025,(R u48 Z2026 48),(R Z2990 u50 50),Z4157⟩,⟨Z1212,(R u48 Z2229 48),Z3456,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1239,Z2320,Z3540⟩,⟨(R u65 Z440 65),(R Z1443 u76 76),(R Z2646 u123 123),Z3830⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),(R u127 Z2847 127),Z4050⟩,⟨(R Z1072 u81 81),Z2093,Z3117,(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),Z1280,Z2354,Z3618⟩,⟨(R u15 Z529 15),(R u94 Z1529 94),Z2691,Z3879⟩,⟨Z951,Z1887,(R Z2909 u128 128),Z4076⟩,⟨Z1130,(R u98 Z2151 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1130⟩⟩,⟨⟨Z283,(R (R Z1364 u31 31) u59 59),(R u48 (R Z2456 u47 47) 48),Z3704⟩,⟨(R u15 Z633 15),(R u94 Z1549 94),Z2739,Z3913⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4122⟩,⟨Z1184,Z2207,Z3323,Z1184⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1401,(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,Z3960⟩,⟨Z1038,Z2053,Z2995,Z4161⟩,⟨Z1217,(R u48 (R u12 Z2236 12) 48),Z3463,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
