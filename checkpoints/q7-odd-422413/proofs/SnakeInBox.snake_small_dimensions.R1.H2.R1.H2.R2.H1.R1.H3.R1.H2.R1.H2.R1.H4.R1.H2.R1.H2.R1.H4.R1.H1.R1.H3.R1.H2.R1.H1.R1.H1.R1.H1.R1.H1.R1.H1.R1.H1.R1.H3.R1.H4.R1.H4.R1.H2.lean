import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 133603213631667) (lf 1071984270166999238) (lf 102264782405656)) (node (lf 96216999387275) (lf 846779546229620890) (lf 134706483716275) (lf 136351925076026)) (node (lf 102814874558611) (lf 15638077641) (lf 3244315) (lf 102814874558611)) (node (lf 32438747488267) (lf 5839052823) (lf 3359063) (lf 32438747488267))) (node (node (lf 9597689991) (lf 31339772698647) (lf 136355549880520) (lf 10469769244)) (node (lf 3422740499) (lf 139100906021021) (lf 16712114389) (lf 16643981379)) (node (lf 6936696433977169445004) (lf 14027432139) (lf 3211559) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 8120967241) (lf 3359079) (lf 7315365933))) (node (node (lf 1138699) (lf 31339772715033) (lf 13429734148748914294828) (lf 16912449571)) (node (lf 1237015) (lf 106115490054304) (lf 8389501021) (lf 16107044965)) (node (lf 105563922071696) (lf 6510223433) (lf 3473719) (lf 105563922071696)) (node (lf 35737416622125) (lf 122059885199514) (lf 3309941) (lf 35737416622125))) (node (node (lf 7453250302387237781643) (lf 136902151184537) (lf 1657386792527921200) (lf 117659958689846)) (node (lf 963870385950048390) (lf 98531217821732469624815622) (lf 3227907) (lf 963870385950048390)) (node (lf 127005338427527) (lf 16309199059) (lf 3195205) (lf 127005338427527)) (node (lf 132503030849681) (lf 6510321745) (lf 95667175669776) (lf 132503030849681)))) (node (node (node (lf 1204359) (lf 1548467) (lf 1908841) (lf 10201333784)) (node (lf 10035389090457605750796) (lf 35738222026781) (lf 134156727763122) (lf 12885688384)) (node (lf 12550643867) (lf 5167996939) (lf 3408159) (lf 12550643867)) (node (lf 12550791339) (lf 122060220809414) (lf 3539287) (lf 12550791339))) (node (node (lf 11208351879) (lf 1396146124410372118) (lf 15906660523) (lf 133051376877596)) (node (lf 10403094675) (lf 16980091037) (lf 1693419988130267192) (lf 126458199326806)) (node (lf 8117414155484147122316) (lf 15906513101) (lf 3375405) (lf 8117414155484147122316)) (node (lf 1360113478899417126) (lf 14967087307) (lf 3539303) (lf 1360113478899417126))) (node (node (lf 1812062219) (lf 66524816023593) (lf 16980484301) (lf 11677491246)) (node (lf 3691175955) (lf 614467) (lf 139104664527069) (lf 131956831289446)) (node (lf 811043) (lf 62128917192781) (lf 3359035) (lf 811043)) (node (lf 62125695688745) (lf 68725987057741) (lf 3424633) (lf 62125695688745))) (node (node (lf 112159850864778) (lf 4094124059) (lf 132507192074417) (lf 131953610063926)) (node (lf 720660063086346376) (lf 117661167575174) (lf 3326211) (lf 720660063086346376)) (node (lf 126455515504774) (lf 16309182611) (lf 3342661) (lf 126455515504774)) (node (lf 131954281685136) (lf 16309346531) (lf 9664225296) (lf 131954281685136)))) (node (node (node (lf 1543577607) (lf 1515669) (lf 108807751488355205353373736) (lf 136349643374616)) (node (lf 114909770817679) (lf 35738221912093) (lf 13724936101522781798484) (lf 133053792796736)) (node (lf 1286173) (lf 1679437) (lf 3522847) (lf 1286173)) (node (lf 3288703019) (lf 999917328870719638) (lf 3473761) (lf 3288703019))) (node (node (lf 13356032135) (lf 101167352135846) (lf 130857723248842) (lf 12214255651)) (node (lf 12013756563) (lf 175926223011896) (lf 16712007864) (lf 138552827412566)) (node (lf 19193348110) (lf 183623811153990) (lf 3457327) (lf 19193348110)) (node (lf 97318524510375) (lf 14832722075) (lf 3309933) (lf 97318524510375))) (node (node (lf 5033517067) (lf 12416639129) (lf 16175194343) (lf 126455514972206)) (node (lf 100615582834835) (lf 1679561) (lf 139104597409980) (lf 133057014022256)) (node (lf 56628003282983) (lf 132505178579089) (lf 3375425) (lf 56628003282983)) (node (lf 35737416605713) (lf 16980353237) (lf 3219847) (lf 35737416605713))) (node (node (lf 139279) (lf 11584825526706189451290) (lf 1085498367919390896) (lf 105565599039546)) (node (lf 828750302635262088) (lf 7047028807) (lf 3514795) (lf 828750302635262088)) (node (lf 7046766631) (lf 761941) (lf 3244363) (lf 7046766631)) (node (lf 11289920815357025861650) (lf 893029) (lf 126453501706256) (lf 11289920815357025861650)))) (node (node (node (lf 4764852231) (lf 2007189) (lf 136905372803273) (lf 102265050841116)) (node (lf 7674638247921714299016) (lf 106115557187741) (lf 139104664576213) (lf 786499)) (node (lf 10478164998020038606868) (lf 7315529805) (lf 3260709) (lf 10478164998020038606868)) (node (lf 4094042157) (lf 6510272537) (lf 3162467) (lf 4094042157))) (node (node (lf 110510650499207) (lf 1515577) (lf 130857051963562) (lf 786467)) (node (lf 86321931657363) (lf 106115557105825) (lf 942139) (lf 16241279072)) (node (lf 106113677893785) (lf 183623408467982) (lf 3277107) (lf 106113677893785)) (node (lf 1071953480082866318) (lf 122060556353738) (lf 3482023) (lf 1071953480082866318))) (node (node (lf 13624270987) (lf 136901614297241) (lf 16040911023) (lf 138550143057966)) (node (lf 118209782161559) (lf 5839069255) (lf 1958111) (lf 138554706460786)) (node (lf 56628003266567) (lf 1728595) (lf 3506497) (lf 56628003266567)) (node (lf 62125695639569) (lf 16980353181) (lf 3391869) (lf 62125695639569))) (node (node (lf 3154239499) (lf 102816351084699) (lf 7718330419) (lf 12483076154)) (node (lf 3959660571) (lf 598025) (lf 3457297) (lf 3959660571)) (node (lf 7046897705) (lf 16443416787) (lf 3457359) (lf 7046897705)) (node (lf 12550824083) (lf 1612345848116297766) (lf 138548129792016) (lf 12550824083))))) (node (node (node (node (lf 155659) (lf 133602945163411) (lf 1071984270166999206) (lf 105563317338136)) (node (lf 96216999387271) (lf 102816283967642) (lf 133605898215603) (lf 138550948364346)) (node (lf 10537361555) (lf 15638012041) (lf 3391773) (lf 10537361555)) (node (lf 10994466657705893576714) (lf 1540278906820018198) (lf 3424599) (lf 10994466657705893576714))) (node (node (lf 11208302727) (lf 1396146674501828646) (lf 16040960227) (lf 10469810204)) (node (lf 3422773267) (lf 12953559197) (lf 16980549845) (lf 16912449603)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 3162411) (lf 8117288054694580748428)) (node (lf 90673421238059478307651596) (lf 6510157849) (lf 3424615) (lf 90673421238059478307651596))) (node (node (lf 1006739467) (lf 66524279136297) (lf 13429788191944442740780) (lf 100067235512366)) (node (lf 1677910035) (lf 106115489988768) (lf 8389500989) (lf 16241279077)) (node (lf 319523) (lf 7584096337) (lf 3506487) (lf 319523)) (node (lf 26941189365777) (lf 1810525) (lf 3342709) (lf 26941189365777))) (node (node (lf 1155085) (lf 1531963) (lf 13577312604388730732592) (lf 12214599734)) (node (lf 1253401) (lf 127008023060679) (lf 3260675) (lf 1253401)) (node (lf 127005875298439) (lf 16309215443) (lf 3227973) (lf 127005875298439)) (node (lf 132504104607889) (lf 193520556802128) (lf 100065222246416) (lf 132504104607889)))) (node (node (node (lf 1204363) (lf 1466517) (lf 66528037642343) (lf 126454038577176)) (node (lf 10035389090457605750792) (lf 68723839311931) (lf 133605831098546) (lf 12885729344)) (node (lf 12550627475) (lf 1486229663507824650) (lf 3440927) (lf 12550627475)) (node (lf 11745452171) (lf 999917328870719638) (lf 3244381) (lf 11745452171))) (node (node (lf 13355835527) (lf 101717107957911) (lf 15906463915) (lf 136349911810076)) (node (lf 10403111059) (lf 1581121) (lf 16712106216) (lf 131955757547606)) (node (lf 8117414157133615890572) (lf 14027432077) (lf 3359023) (lf 8117414157133615890572)) (node (lf 1360113478899417102) (lf 14967087259) (lf 3309929) (lf 1360113478899417102))) (node (node (lf 2885804043) (lf 66524816023577) (lf 139104396091597) (lf 117659421818926)) (node (lf 5838659603) (lf 680003) (lf 139104664527037) (lf 133056342933606)) (node (lf 1315106069726691362) (lf 53331750395921) (lf 3391803) (lf 1315106069726691362)) (node (lf 35737416622097) (lf 53332555702301) (lf 3449251) (lf 35737416622097))) (node (node (lf 112160656171146) (lf 3959840811) (lf 132507057856689) (lf 133053121708086)) (node (lf 828750302635278484) (lf 126457260597382) (lf 3350935) (lf 828750302635278484)) (node (lf 126456052375686) (lf 1089988771796639890) (lf 3162439) (lf 126456052375686)) (node (lf 1466419) (lf 16242229475) (lf 117657408552976) (lf 1466419)))) (node (node (node (lf 2617319431) (lf 2007225) (lf 136905372803303) (lf 138548666662936)) (node (lf 97316510998665) (lf 68723839311917) (lf 139104933028083) (lf 136352327729216)) (node (lf 51129237069837) (lf 6241755211) (lf 3178789) (lf 51129237069837)) (node (lf 4094009387) (lf 6510272597) (lf 3490145) (lf 4094009387))) (node (node (lf 7305658333200028598407) (lf 101167352135830) (lf 130857723248810) (lf 12482723875)) (node (lf 14161240211) (lf 175926223011888) (lf 136905574121656) (lf 827488)) (node (lf 19193315342) (lf 1504246260973486094) (lf 3506479) (lf 19193315342)) (node (lf 97318524477583) (lf 14967005339) (lf 3285391) (lf 97318524477583))) (node (node (lf 10403029131) (lf 16711622839) (lf 16175194287) (lf 131953073193006)) (node (lf 118207768879251) (lf 1745097) (lf 139104597278908) (lf 136355548954736)) (node (lf 56628540153895) (lf 132505178546321) (lf 3408193) (lf 56628540153895)) (node (lf 62126769446957) (lf 14832803997) (lf 3244411) (lf 62126769446957))) (node (node (lf 3154255887) (lf 103916399648939) (lf 1085498367650955440) (lf 12482797626)) (node (lf 1269787) (lf 663625) (lf 3547567) (lf 1269787)) (node (lf 3825606697) (lf 696341) (lf 3342667) (lf 3825606697)) (node (lf 12550856883) (lf 958565) (lf 131951059927056) (lf 12550856883)))) (node (node (node (lf 2617434119) (lf 1098981675520901268) (lf 136355549880550) (lf 105563585773596)) (node (lf 7674638256168252850312) (lf 139101174472891) (lf 16980549875) (lf 15435874371)) (node (lf 10478164998020038606860) (lf 5436448781) (lf 3309861) (lf 10478164998020038606860)) (node (lf 3288702989) (lf 8120885273) (lf 3260771) (lf 3288702989))) (node (node (lf 110511187370119) (lf 35737953558569) (lf 1941613) (lf 16107044899)) (node (lf 10537345173) (lf 106115288670369) (lf 207816020082746) (lf 16643981408)) (node (lf 106113677893777) (lf 1712209) (lf 3309875) (lf 106113677893777)) (node (lf 1071953480082833550) (lf 122060556353690) (lf 3506545) (lf 1071953480082833550))) (node (node (lf 11476885643) (lf 12953526425) (lf 1974385) (lf 102266795671606)) (node (lf 118209782145171) (lf 6912811079) (lf 1949918) (lf 138555109113976)) (node (lf 88858040197222780681601030) (lf 63227757748243) (lf 3522881) (lf 88858040197222780681601030)) (node (lf 62126769446929) (lf 139103053652125) (lf 3416479) (lf 62126769446929))) (node (node (lf 3154239495) (lf 103366643826858) (lf 7718199347) (lf 126456320278586)) (node (lf 3959644179) (lf 7047028745) (lf 3490065) (lf 3959644179)) (node (lf 7046766601) (lf 16443482325) (lf 3490127) (lf 7046766601)) (node (lf 16308986035) (lf 1612345848116068390) (lf 85772107743256) (lf 16308986035))))) (node (node (node (node (lf 9518817198302440800262) (lf 133603213598867) (lf 1071984270166769830) (lf 10201096216)) (node (lf 79174434898054) (lf 1548349) (lf 134156727894226) (lf 12885450816)) (node (lf 102814874558603) (lf 1044949476249747592) (lf 3522845) (lf 102814874558603)) (node (lf 10994520700901422022666) (lf 122609976631495) (lf 3473751) (lf 10994520700901422022666))) (node (node (lf 13355786375) (lf 1396146674501828630) (lf 16040960203) (lf 126454307012636)) (node (lf 5570453523) (lf 16980123837) (lf 2039929) (lf 14362083414)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 3244331) (lf 8117414157133615939732)) (node (lf 1433647) (lf 8120967193) (lf 3457383) (lf 1433647))) (node (node (lf 1812045835) (lf 66524279136281) (lf 16980517101) (lf 102266258800686)) (node (lf 3691192343) (lf 106115221553312) (lf 8389369917) (lf 16643981413)) (node (lf 352291) (lf 6510223377) (lf 3522871) (lf 352291)) (node (lf 62125695688749) (lf 68725987057749) (lf 3252619) (lf 62125695688749))) (node (node (lf 86321394720907) (lf 4094124083) (lf 1657386792527724592) (lf 12214640694)) (node (lf 88520954929301) (lf 118210990497927) (lf 3285391) (lf 88520954929301)) (node (lf 100067236438150) (lf 14430134419) (lf 3260741) (lf 100067236438150)) (node (lf 105564995960976) (lf 1859683) (lf 102264245534736) (lf 105564995960976)))) (node (node (node (lf 9799024774) (lf 2007219) (lf 62129454243881) (lf 131951596797976)) (node (lf 79724190736521) (lf 33539064438813) (lf 2007157) (lf 126456722931776)) (node (lf 12550627467) (lf 1679563) (lf 3473695) (lf 12550627467)) (node (lf 12550758539) (lf 122060220809366) (lf 3318163) (lf 12550758539))) (node (node (lf 11208417415) (lf 100617327796375) (lf 16040878251) (lf 138548935098396)) (node (lf 12013723795) (lf 35738222010417) (lf 136905574121656) (lf 133055269191766)) (node (lf 1812127759) (lf 15906611405) (lf 3408175) (lf 1812127759)) (node (lf 1360113478899384334) (lf 14832787659) (lf 3342697) (lf 1360113478899384334))) (node (node (lf 5033287691) (lf 11511308765289750265880) (lf 138554573168844) (lf 11677728814)) (node (lf 3691175943) (lf 811075) (lf 139104127525053) (lf 136354877866086)) (node (lf 1368103) (lf 62128917192777) (lf 3522875) (lf 1368103)) (node (lf 62126769446959) (lf 68725987057693) (lf 3539321) (lf 62126769446959))) (node (node (lf 1171471) (lf 3959840795) (lf 1085498367919587536) (lf 136351656640566)) (node (lf 828746454143238280) (lf 126458200121478) (lf 3449251) (lf 828746454143238280)) (node (lf 3825541159) (lf 1744981) (lf 3211591) (lf 3825541159)) (node (lf 32439284424723) (lf 827491) (lf 9664462864) (lf 32439284424723)))) (node (node (node (lf 1543626759) (lf 1548437) (lf 132506789404873) (lf 95667980976156)) (node (lf 114910844559501) (lf 68723839311901) (lf 136905641320661) (lf 138551351017536)) (node (lf 51131384569883) (lf 7315497035) (lf 3195173) (lf 51131384569883)) (node (lf 3020251149) (lf 6510272585) (lf 3514795) (lf 3020251149))) (node (node (lf 9740205152083657170950) (lf 101167352037526) (lf 130857723052202) (lf 12885426211)) (node (lf 14161436819) (lf 175926222979120) (lf 1024115) (lf 15435874400)) (node (lf 157231907782670) (lf 183623811153934) (lf 3522863) (lf 157231907782670)) (node (lf 1071953480082866342) (lf 14966939803) (lf 3375473) (lf 1071953480082866342))) (node (node (lf 10403045515) (lf 106115288719513) (lf 1958119) (lf 133052584837166)) (node (lf 100615582834823) (lf 14228750536) (lf 139104060407996) (lf 138554572243056)) (node (lf 30239724199943) (lf 131955422757064) (lf 3440961) (lf 30239724199943)) (node (lf 35737416572945) (lf 16980353229) (lf 3309947) (lf 35737416572945))) (node (node (lf 3154239499) (lf 103916399648923) (lf 1990771) (lf 117660227125306)) (node (lf 1946378259) (lf 7047094345) (lf 3383707) (lf 1946378259)) (node (lf 7046832169) (lf 6241820693) (lf 3359055) (lf 7046832169)) (node (lf 12282388627) (lf 1892455) (lf 133050571571216) (lf 12282388627)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 131957033582792) (lf 10469531676)) (node (lf 1204243) (lf 12685107357) (lf 139104933028053) (lf 16107044931)) (node (lf 121506840682651) (lf 7315628109) (lf 3326245) (lf 121506840682651)) (node (lf 7315267629) (lf 8120967253) (lf 3309923) (lf 7315267629))) (node (node (lf 110511187435657) (lf 35737953558553) (lf 68727060930637) (lf 16241279011)) (node (lf 117108525703317) (lf 869298094524989600) (lf 2072701) (lf 16912449632)) (node (lf 106113677861009) (lf 6510223437) (lf 3359031) (lf 106113677861009)) (node (lf 1071952929991475342) (lf 122060556288154) (lf 3539313) (lf 1071952929991475342))) (node (node (lf 13624369291) (lf 16711688377) (lf 62129722499121) (lf 105565330604086)) (node (lf 118209782145159) (lf 6912925767) (lf 3162371) (lf 118209782145159)) (node (lf 100617059360903) (lf 12470512450370236071954) (lf 3547567) (lf 100617059360903)) (node (lf 106114751783057) (lf 1135028616360984732) (lf 3383707) (lf 106114751783057))) (node (node (lf 122887) (lf 103366643826842) (lf 63228563054643) (lf 131953878499386)) (node (lf 3959644171) (lf 14027399367) (lf 3178773) (lf 3959644171)) (node (lf 1400875) (lf 14832803989) (lf 3539279) (lf 1400875)) (node (lf 16308920467) (lf 1612345298024710182) (lf 95667712540696) (lf 16308920467))))) (node (node (node (node (lf 1138823) (lf 1515699) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 1187857) (lf 35738222026797) (lf 134156727894194) (lf 117660629778496)) (node (lf 10537361547) (lf 1663051) (lf 3359007) (lf 10537361547)) (node (lf 102816082649227) (lf 122609976533143) (lf 3490135) (lf 102816082649227))) (node (node (lf 10134610055) (lf 1396146674501730326) (lf 15906660555) (lf 131951865233436)) (node (lf 10134659219) (lf 139101174472861) (lf 8121032761) (lf 14362124374)) (node (lf 8117414157133615939724) (lf 14832771277) (lf 3309867) (lf 8117414157133615939724)) (node (lf 11142049619144025096206) (lf 14967087315) (lf 3506535) (lf 11142049619144025096206))) (node (node (lf 2885787659) (lf 35737953443865) (lf 16175177933) (lf 105564793733166)) (node (lf 5838675991) (lf 581699) (lf 14020088509751603462204) (lf 16912449637)) (node (lf 417827) (lf 7583965201) (lf 3211577) (lf 417827)) (node (lf 35737416622121) (lf 53332555767837) (lf 3375481) (lf 35737416622121))) (node (node (lf 112710479126669) (lf 4094124075) (lf 1657386792259289136) (lf 126456051843126)) (node (lf 6789122479188201341064) (lf 127008023044231) (lf 3293443) (lf 6789122479188201341064)) (node (lf 126456052433063) (lf 133605092909203) (lf 3293509) (lf 126456052433063)) (node (lf 131953275027600) (lf 13060808269526108487714) (lf 105562780467216) (lf 131953275027600)))) (node (node (node (lf 1105927) (lf 1548473) (lf 108807751456828358694338600) (lf 133051108442136)) (node (lf 97317584773263) (lf 68723570860061) (lf 13724918087124272316500) (lf 131954281152576)) (node (lf 837755303000948874) (lf 1663115) (lf 3490079) (lf 837755303000948874)) (node (lf 102266259726474) (lf 122060220711062) (lf 3375457) (lf 102266259726474))) (node (node (lf 13355901063) (lf 828762948696850582) (lf 15235375275) (lf 11677319203)) (node (lf 14161207443) (lf 1441187618913452080) (lf 16712106168) (lf 136353804124246)) (node (lf 19193348118) (lf 15906480269) (lf 3440943) (lf 19193348118)) (node (lf 1360112928808026126) (lf 14832787611) (lf 3244397) (lf 1360112928808026126))) (node (node (lf 2885902347) (lf 12953526455) (lf 1974511) (lf 11677769774)) (node (lf 5838921751) (lf 11953940565911115726914) (lf 139104597410012) (lf 138553901154406)) (node (lf 30239724216359) (lf 62128917192721) (lf 3350935) (lf 30239724216359)) (node (lf 62125695688721) (lf 12839492372788570325020) (lf 3187075) (lf 62125695688721))) (node (node (lf 3154255887) (lf 3959775259) (lf 1085498367919587504) (lf 138550679928886)) (node (lf 828750302635278472) (lf 1646665) (lf 3482023) (lf 828750302635278472)) (node (lf 2751782921) (lf 696403) (lf 3162443) (lf 2751782921)) (node (lf 63225878470707) (lf 860261) (lf 9664503824) (lf 63225878470707)))) (node (node (node (lf 2617368583) (lf 2007229) (lf 136904835915977) (lf 100066027552796)) (node (lf 97317584773257) (lf 12953559227) (lf 16712114419) (lf 14362001475)) (node (lf 10478020865789331144716) (lf 6241787981) (lf 3227941) (lf 10478020865789331144716)) (node (lf 7315234859) (lf 8120967255) (lf 3539297) (lf 7315234859))) (node (node (lf 84122371432583) (lf 100617260679318) (lf 129757540335786) (lf 14362001443)) (node (lf 1243039678253408274) (lf 106115557171377) (lf 1024059) (lf 16107044960)) (node (lf 88521223381137) (lf 183623811121166) (lf 3162419) (lf 88521223381137)) (node (lf 8781442908838841073806) (lf 14161633435) (lf 3457393) (lf 8781442908838841073806))) (node (node (lf 11476787339) (lf 136902151184567) (lf 1958063) (lf 136351119769646)) (node (lf 118207768879239) (lf 1630279) (lf 1139544861982818492) (lf 136355683172466)) (node (lf 56628540203047) (lf 114912656949392) (lf 3473729) (lf 56628540203047)) (node (lf 62126769446953) (lf 14832738461) (lf 3342715) (lf 62126769446953))) (node (node (lf 122891) (lf 103916399583387) (lf 7718330451) (lf 12483035194)) (node (lf 1946378251) (lf 860233) (lf 3178761) (lf 1946378251)) (node (lf 3825541129) (lf 14832804051) (lf 3440975) (lf 3825541129)) (node (lf 16308953267) (lf 1612345848116297798) (lf 136349106503696) (lf 16308953267)))) (node (node (node (lf 4765048839) (lf 31339772796951) (lf 136355080093896) (lf 117658213859356)) (node (lf 1812127763) (lf 16980091067) (lf 16980582645) (lf 16241279043)) (node (lf 121506840682645) (lf 6241755149) (lf 3162407) (lf 121506840682645)) (node (lf 4094009357) (lf 6510256153) (lf 3342691) (lf 4094009357))) (node (node (lf 109960827576454) (lf 66524816023607) (lf 68727060930605) (lf 16643981347)) (node (lf 954848893111279762) (lf 106115490054320) (lf 8389566525) (lf 15435874405)) (node (lf 88521156264080) (lf 7583965261) (lf 3424567) (lf 88521156264080)) (node (lf 1450033) (lf 120960373571738) (lf 3277173) (lf 1450033))) (node (node (lf 13624500363) (lf 16711622809) (lf 1657386792527921232) (lf 12214362166)) (node (lf 963853893275631750) (lf 6912794631) (lf 3187075) (lf 963853893275631750)) (node (lf 127005875364007) (lf 14430150867) (lf 3178821) (lf 127005875364007)) (node (lf 132504104607919) (lf 1827031) (lf 85771570872336) (lf 132504104607919))) (node (node (lf 385039) (lf 103366643761306) (lf 134706483716307) (lf 133053390143546)) (node (lf 10404224881745549475850) (lf 15638012103) (lf 3162395) (lf 10404224881745549475850)) (node (lf 32438747504683) (lf 1761367) (lf 3277139) (lf 32438747504683)) (node (lf 102816619585683) (lf 131407143526567) (lf 100065759117336) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b762f681cf0c99 0x1b7e0e781db0c8d 0x1b7c2f081cd0bcd 0x1b861a183308dbf) (w 0x1682371c06f0355 0xff42a886e58bba 0x1ba62ee85068dcf 0x1bb609786eb8aa2)) (q (w 0x1aea377c5cb0a5d 0x182a378c6b50816 0x17742a846f3874a 0x1adc1d2860c8deb) (w 0x13cc2ad46f78da6 0x168c2e5850a8ab7 0x1b3437986b48df3 0xad427885588de7))) (q (q (w 0x172c2e446fb8a1e 0x155625485550b93 0xfa420046fd856a 0x1c062ee852a8dff) (w 0x4cc381c6e90b1d 0x15262ee85488e0b 0x14aa383c4ef0b49 0x62413d46f58dea)) (q (w 0x1c2e2ee85b48e13 0x4c4288c4f30a21 0x158c2e285ae8e1b 0x13ea221c2cf0886) (w 0x6240de44fb8b2a 0x1c3e0be827e8b5f 0x14ac09881ab01e6 0x8ca27ac4f50a0e)))) (q (q (q (w 0x57411a45078402 0x73415a452b81aa 0x14c42dc850c8e23 0x1c5614486268e27) (w 0x119a38bc0d7071d 0x15442da82b5094e 0x1c6e102800c8e33 0x88a29bc5cf0a6d)) (q (w 0x1c2c2d0471d847e 0x1c7e38981308b43 0x99c1348721835e 0x1c9606281328e47) (w 0x11b2393c1390d11 0x124c2444729888a 0x1cb622284308e57 0x1cbe15986eb0265))) (q (q (w 0x164a398c4190955 0xf8c2ac87338b2a 0x1cde2dc85788e6b 0x14cc2bdc5950af5) (w 0x13b6276853e8e73 0x3239dc70307c5 0x152a39ec103020e 0x1cd4159454b8bb6)) (q (w 0x1d060af81b48e7f 0x14c23a1c3630711 0x155c0d6853189de 0x14f62ee853c8e8b) (w 0x1d2611387478aa2 0x89c2a1c4f10a85 0x172c2c1474b8a1e 0x16023a6c50b0b07))))) (q (q (q (q (w 0x13b428545818bba 0x119c27985bc8e9f 0x143c2a182288ea3 0x1d4e27985348a87) (w 0x1a1c330823f0d5d 0x1d5e0af82368eab 0x19b23acc3d505a9 0x198c330875b872e)) (q (w 0x17662ed85d88ebb 0x1aea278c4f10a1d 0x143e3318689047e 0x52c2a385d10a29) (w 0x1d7e14b86748a8f 0x14640f884e50a71 0x14662af82ce89cb 0x13ae0a584eb0a39))) (q (q (w 0x12ba28ec2cf0ad2 0x43413f47618926 0x1d9624b84ae8ec7 0x9ea3b3c29b04f9) (w 0x1dae13e876980b6 0xe323b6c7010b1d 0x62421a476f86ca 0x1dce0ef82be8ee3)) (q (w 0x10ca3bac4670c19 0x1d14159477787d2 0x17762ee85748ef3 0x104c36a477b8b1e) (w 0x124c255477d8d9e 0x1e0639b850c8eff 0x1e0e35584130d51 0x14fa3c2c44b08e1)))) (q (q (q (w 0x172c2bb453f8dde 0x57c22c84048ddf 0x1e260af81bc8f0f 0x1e2e14582890c59) (w 0x4ca3c6c40b07f5 0x151c126478f8df6 0x4ca2a3c6c5049b 0x107a3c8c1ad0e26)) (q (w 0x1e4e238846f0602 0x1e5606881ff0465 0x195a2dbc4ef0b6d 0xad23cbc64b072e) (w 0x7ac13d47998396 0x81c107827c8f37 0x1e7e2a882b08f3b 0x13723d0c53f035d))) (q (q (w 0x1428987a38b9e 0x154415947a58296 0x6ac37a82b28f4f 0x137c26e80048f53) (w 0x8f411f861089bb 0x1c3e142870e89bf 0xff2279c4f30a99 0x13bc2a0454d82ae)) (q (w 0x1eae11f82b489df 0x15d23d6c4450865 0x6240dc45758e16 0x1ebe22284ce8e17) (w 0x8923acc3d10eb1 0xe2a3a3c2b10e8e 0x83426947b181a6 0x1ed608583ba8f67)))))) (q (q (q (q (q (w 0x1ede26a8217099d 0xdaa277c4ef0b49 0x105423645a586f2 0x15be2e7856e8f73) (w 0x11923ddc29b09a5 0x72c2f947bd837e 0x1efe0d281cd0ca6 0xf02122c2450d25)) (q (w 0x172c2d147c186c6 0xa3e147861a8b97 0x1f0e01680310721 0x6a220fc41f08d9) (w 0x84c258453f8a7e 0x14f42da47c58956 0xfec27782268f8f 0x1f2620e84aa89df))) (q (q (w 0x6aa3e5c30f0781 0x1d4429a47cd8a62 0x1d460b482368a6b 0xb0a3e7c4ed0449) (w 0x157a3e8c2c5041e 0x1e8e16780050f46 0x1e923e9c2090581 0x80411b47d583da)) (q (w 0x1f6610082828faf 0x16ea3edc28509a9 0xd8c1c647dd8b2a 0xf5418683bc8fbf) (w 0x190c03785e28fc3 0x1396272814a8fc7 0x1f9625c83630da1 0x122a3bbc4550eed)))) (q (q (q (w 0x7d411947e78402 0xc0417e84048fd3 0x1fb61f484848fd7 0x1fbe112874f0265) (w 0xac23f8c20f095d 0x104c23947f3852a 0x4e416047f589b2 0x83410b827a8fef)) (q (w 0x1fee07c812e8ff3 0x10c23fec35f05a9 0x1f742c947ff8892 0x1f7610084868b27) (w 0x9fa400c30f0871 0x1d3c1124803850a 0x81c257474f825e 0x201e24a8489100b))) (q (q (w 0x1f62404c34308bd 0x12dc322480b831a 0x203e14c87f6901b 0xb3a2f0c0990bc1) (w 0x204619e85698ad2 0x1932409c1f70911 0x205e1ef88158f2e 0xf9421c4807900e)) (q (w 0x121421184da9033 0x117c2d083f69037 0x161a2d0c40b0686 0xbac1c445878b2a) (w 0x15162ae854485d7 0x16561c4802f0719 0x206a40ec259095d 0x206e40383b906f6))))) (q (q (q (q (w 0x201c40d842509b5 0x206e13c818e900f 0xbaa40fc4090961 0xbc11a42eb8b2a) (w 0xd0c23248218062 0x20961a183e29047 0x8c4119802d02d1 0x10e402d881a904f)) (q (w 0x12043e4481b8916 0x20a424b84889053 0x206c1f285a10cae 0xf7c325864d05ba) (w 0x10ec1dc83bf09b2 0x1944329832d064a 0x168640382d5088e 0x201e242820d0915))) (q (q (w 0x16862d0881b87d2 0x111c414c4970f91 0x20ae2d0836105aa 0x1e5a416c0cf025d) (w 0x168432683631056 0x16642e7855e9057 0x102c1fb455f859e 0x125c0fb8486905f)) (q (w 0x1fc63f884d29063 0x136a2b1c563059d 0x20d6415883388aa 0xe643b2825f0bf9) (w 0x16841b1864b0c9a 0x100c01882e8906f 0x100241cc40105d3 0xe143cb483b8842)))) (q (q (q (w 0x20dc41d85a1106a 0x193441583e908aa 0x20ae20984aa870b 0x111c41ac36105a9) (w 0x133a1c2c5a1070a 0x20de3ac85a18926 0xb3a409c4971025 0xbac40a45678ace)) (q (w 0x674221483b9052 0x20a440b883a8887 0xff40b88410902f 0x113c26d417187ee) (w 0x17f240bc8171053 0x20ee1d2838d01a6 0x124c244820909a1 0xcd43bd83e2907b))) (q (q (w 0x12240fd880c907f 0x1434098480d892e 0xcdc2bcc5790b72 0x203432c484180e2) (w 0xe5c326480d907a 0x195c40b83df0c96 0xf02406c385101a 0x113c20f4817821a)) (q (w 0x20f61e884ce883f 0x210e328882f0ca5 0x1b842d1c6ef0b45 0x9f2377c6531086) (w 0xb7437048438532 0x211e056800c908b 0xa0a406c81b1019 0x1c4098484981e6))))))) (q (q (q (q (q (q (w 0x213611e82b49097 0x213e119802d0461 0x1f02428c257095d 0x5140c147c187be) (w 0x12461f984908307 0xc2a170c2c705c1 0x5140c2430b8592 0x103e1f7840e830b)) (q (w 0x123a208c3ef0821 0x51c0f8448f87e6 0x56e0a1815a83e3 0xd72220c3f10881) (w 0x5241f3435d8596 0x151e31f854687cf 0x12273c4e70009 0x138400244e989d2))) (q (q (w 0x16271800489c3 0x52a271c5130295 0x145c0a545138a2a 0x52e28d814a8a2b) (w 0xb3a0d1c5290345 0x159416745178ac2 0x146e2e984ba859f 0x12ea294c5d50975)) (q (w 0x176c28144bb8bae 0x13e62dc84f88a07 0x1662282c55d0a09 0x173c2b5455d8b9e) (w 0x13fe2e784fe8ac3 0x148a28fc5cf0a3d 0x174428945238b9e 0x145e2e885168a27)))) (q (q (q (w 0x1452270c5c509c1 0x17142b145158b8a 0x15962d9859a8ac7 0xb3a002c5b30009) (w 0x163427342cf8b66 0x159e2c6856689cf 0xf9a274c54f09d1 0x1d421f3c3ed059a)) (q (w 0xaca1f6c009015e 0x139c29d454f8ab6 0x15ae2bc83388a77 0x13aa2c6c45109b5) (w 0x125441545998526 0x16ce2db84648b37 0x4ca2dcc4e90b3d 0x15e419a45c58a22))) (q (q (w 0x173e03883470af3 0xe422e8c29b09a9 0xb5c19845d385ce 0x175e21d87bc8bab) (w 0x134a2edc43b0861 0x17541c447bd86f2 0x20ae060838e8bab 0x32429c43b08bd)) (q (w 0x159c2d548558052 0x11042b385b090af 0x16c6055800c8883 0xeec055805d0019) (w 0x21661c685950772 0x1ec442dc0d70019 0x10fc21e851c8f63 0x21760f382c4887f))))) (q (q (q (q (w 0x1fca42fc20f09a5 0xc1c1dc48618472 0x3cc416486386b2 0xfb605a83ec90cb) (w 0x209200cc01905c1 0x1ccc1f148678e66 0x21ae20a840090d3 0xb0a436c20d04f9)) (q (w 0xbf423642c383c6 0xc04237486f85fe 0x64198487188e2 0x115437f4019866a) (w 0x21ce1f484308dff 0x126c243487588aa 0xcc243cc1f710ef 0x1eda18bc3170626))) (q (q (w 0xd84406487b888a 0x162c1e7487d85aa 0xf7c42c43cf8ac6 0x111c18684308b17) (w 0x21fe0f182c4888f 0xcdc198804d0615 0x1ca62278728809b 0x110a2e9c0dd0ba5)) (q (w 0x102c22f8467063a 0x110c43d86528887 0xf0c32b86490c9e 0xd8c42c48818cb2) (w 0x13ac2d6485987be 0x220e186887c8b5b 0x22163e0810707b9 0xe22443c3df1051)))) (q (q (q (w 0x2212444c80d05c6 0x203418782d105a6 0x1ec41c5488586c6 0x162c17187588f63) (w 0x1f7a2c5c3df0712 0x4343e5488b81b2 0x223625c86450f97 0x223e086830f0779)) (q (w 0xefa448c29f09a5 0x1342449c10d061e 0xec413e4895853e 0xe14168844c912f) (w 0x100a439c45510e6 0x9fa44cc40705fe 0x111426a489b8536 0x134244fc29b113b))) (q (q (w 0x85c24348a1854a 0x16d444083e29147 0xcc439b85dd0b22 0x3406b838b05ae) (w 0x162c08583070ca2 0x194c1a183bb0772 0x19641ef888f10f6 0x2206173838e8b17)) (q (w 0x2296141820904fd 0xb54453c2e5071d 0x3425a86590892 0xf7c25c8645111e) (w 0x3406b87b70caa 0x17f42c5836506be 0x223c1d0839d074a 0x12d425c86590c8a)))))) (q (q (q (q (q (w 0x1e5c1ef86570caa 0xe222c5c79710b2 0x22a6227844510de 0x4ba455c4b70cb2) (w 0x30407c88ad8e76 0x22ac3298343071a 0xd8c3ac83d90c2a 0x12e425b86550cb2)) (q (w 0x1e5a30ac3c307be 0x20ec00648ab910e 0xe942fe87b105ca 0x323d8c3df111a) (w 0x10ec21b818d0e2e 0x19441f5840b08be 0xf8c2c885b71066 0x214c21b488d8786))) (q (q (w 0x19441f5818d0816 0x223417282e3001a 0x17f41f185910b6e 0x1ec41b283ad074a) (w 0x1d6445586530686 0xf7c32a84b50cb2 0x162c30a86450786 0xa0a171c6570f2e)) (q (w 0x10bc1c482e50e36 0x201c1ee81090f82 0x203444282d105a6 0x1d623d8c36307be) (w 0xd8c1ef87b11152 0x1bbc16b83888f63 0xf9408487c1060e 0xb44169880707ba)))) (q (q (q (w 0xf7c32b880d1112 0xc3c3e043dd86c6 0x20ec006810d0ddf 0xf743ac838905ca) (w 0x191417183630f62 0x195c1ef858b0c2a 0x41413f42e38f2e 0xcfc21e845e87bb)) (q (w 0x10f618383bc867f 0x19322c5c2010461 0xf341f142e385c6 0x1e5e11c82b08c2b) (w 0x1ec61eb83d305a9 0x146241dc32d0899 0xc4c429c04d0ade 0xd0c422839505ba))) (q (q (w 0x1064394488586e2 0x222619d83430ca6 0xafa446c857081d 0xc40b248ab84ae) (w 0x8d2457c4030802 0x9fa458c237040e 0x32c1c148b3899a 0x37444040cb86b6)) (q (w 0x22d613082c486b7 0x1f1245bc5730615 0xeb42ea48b98826 0x112416a43ad860e) (w 0x98425845d589aa 0x22f608183ba9177 0x5c62b385ab02e1 0x22422d5c30d0ffd))))) (q (q (q (q (w 0xf7c41947ff893e 0x1d6420b87c49123 0x10da3e2c2e30ffe 0x1f8422484d504ee) (w 0xf7c26d48bf861a 0x19143ff82e29183 0x195425a86590972 0x106422f86529187)) (q (w 0x127c25548c58812 0x13418a88c5118f 0x1dc03e84e90ae6 0xb7419883370196) (w 0x1f14328862f0c92 0x16dc2c785810bba 0x1d6444483e30b22 0x1782026c3c305c6))) (q (q (w 0x634036807100d6 0x30421b81bf0266 0x194c1c7843b08ce 0xbfc1818301118a) (w 0x231c17184090832 0x13432583df075a 0x164428885dd0b6e 0x22241f185970b1e)) (q (w 0xf0c3ac83d507b2 0x19343e283eb1186 0x12d432c84b90c8a 0x22fa026c2e30caa) (w 0xfaa065c5ab09b2 0xeb626d830388aa 0x7fc11b45918196 0x18be19d87f48bc3)))) (q (q (q (w 0x9f2322c253095d 0x222614e87c583e6 0x203445fc2ff0711 0x191624b86449187) (w 0x230e1b183df1185 0x21ce20b888310e5 0x20da441c3690915 0x164c1f14385870a)) (q (w 0x231e21d84d0918b 0x9f2464c0c5025d 0x22fc3ac48cb8402 0x22fe42c836307be) (w 0x233624b81fb0911 0xcfa467c3c310bd 0xf9a468c853118a 0x16d41fb833f0abe))) (q (q (w 0x23442bb85dd0b96 0x194416e83950726 0x193c22d834310e6 0x102432c84750c92) (w 0x12ba19fc8c30c96 0x11fc2fe855f84be 0x21f440684470732 0x230c3258419089e)) (q (w 0x16d42ee8884901b 0xcfc32884c108be 0x203432988730686 0x193c20488c30c96) (w 0x12aa19fc6590c92 0x134326833f092e 0x231422f433f85c6 0x83c268464f8876)))))))) (q (q (q (q (q (q (q (w 0xa1439a82b08ca3 0x193c26846598472 0x17f413086470cb2 0xd0c45f864b0732) (w 0x12ac20484af0c9a 0xb8c19f804d0926 0x12ac20c83848bfb 0xb8c19f804d0926)) (q (w 0x12bc46785fd0ca6 0xb8c026833f0926 0xb8e1008826809b 0xcfe1f3855d09c5) (w 0xe16169849d0f91 0x11922fec41302d1 0x75c275464f8b26 0x33c099465383a6))) (q (q (w 0x1cd609d82c08cb3 0x17062b385c1091d 0x202a3e4c25b0581 0x36c1c6480d821a) (w 0xd84242487386ce 0x138c05184dc90fb 0x22f61b488bc910b 0x119a225c44b0f6d)) (q (w 0x127c25748bf8b26 0x231624d84d29187 0xdaa467c49b09a1 0xfa424340b5816a) (w 0xb4057800c91a3 0x23560c6827e91a7 0x147246bc18704fd 0x5cc0cd831b06e6)))) (q (q (q (w 0x6aa46cc11b0232 0x92c33648db82fa 0x237e2cb83e291bb 0x10e2470c1890505) (w 0x12dc32d48e387d2 0x2040c581b891cb 0x23a637a81aa91cf 0x138a475c39d0a39)) (q (w 0x1e12476c1c1038e 0x71c0a5478586a2 0x42413f48ef8382 0x23ce0c4827e91e3) (w 0x134a47ac3eb0871 0x2cc1dc48f78412 0x7ec13d48f9877a 0x816102827c91f7))) (q (q (w 0x121a47ec2a30581 0x9ea47fc1fb092e 0x1ae2480c27f0162 0x12dc25a86770402) (w 0x24163ac83ba9207 0x6b2483c14d0359 0xc841ab45358a6a 0x242e11e87469213)) (q (w 0xad2486c22d0505 0xd8c40347498e92 0x24460c987a4921f 0x1d22489c15f0469) (w 0xa241594749847a 0x245e14b827e922b 0x187a48cc1570359 0x5a4458491b87b2))))) (q (q (q (q (w 0x247e0e785e4923b 0x6a2426c1cd1099 0xbfc1c746f58dea 0x154429e82229243) (w 0xef419684369247 0xac2034925861a 0xddc1de49278052 0x1e921bbc81706d6)) (q (w 0x1ad23d2c17f0302 0x1ef4482481782ae 0x100a1e8c2d307a2 0xa4c28e47bd8826) (w 0x24ae40284869253 0xc9421c492d8926 0xb7419b43258866 0x24c61a18466925f))) (q (q (w 0x198a499c34708cd 0x7343c74817902e 0x19f407c8626926b 0x24e625b86bc926f) (w 0x33c3f7493b8cee 0x24fe1b18484927b 0x10ca4a0c3430669 0x6f2192c325089a)) (q (w 0x149a4a1c4570316 0x15442a494589ce 0x240442ac1b9036a 0x84c243494784fe) (w 0x252e22981b49293 0x101a4a6c34507c5 0xb74343494f87d2 0x83c13d49518d1a)))) (q (q (q (w 0x11142374953840e 0xd9e1b3838c92ab 0x10124abc15d046d 0x124c268495988aa) (w 0x257614b82c092b7 0x16ba4afc1fb0e11 0x62421c45af88ae 0x249c0b081ba92c3)) (q (w 0xabe49182ae924f 0x248e013802d0375 0x8d4118884709b2 0x25963ac84d492c7) (w 0x259e18781070779 0x4e17c80130069 0x85c3fc805b04f9 0x102c23042f9841a))) (q (q (w 0xa844784969839a 0x25ae14d82be91e3 0x11ba3dcc4510f71 0x11c2237c41308a2) (w 0x113c438496d889e 0x43e02e810e92df 0x134244ac49f1129 0xd4c16a4971888a)) (q (w 0x25d608483ba92e7 0x6b24bbc3df0719 0x252411947398e72 0x25ee1f4892c92f3) (w 0x12c24bec3c309a9 0xe6c304497f84ae 0xe6435d439b872e 0x181a4c0c39b0c22)))))) (q (q (q (q (q (w 0x1abc4c1c6a5074a 0xbaa4c3c981130b 0x136a4c4c38905fe 0xe6435c498b88ae) (w 0x15c0da498d8c1e 0xcbc03440578376 0x4ac26a8053131f 0x12c44c34053824a)) (q (w 0x9fc0c388468257 0xb64446499184fa 0xb0216cc3ef058e 0x1fe214cc2610532) (w 0xd0c334488d8312 0x128625082d49327 0x1cfa4cac0bb01e1 0x97c4ca473f8512))) (q (q (w 0x1d0e1ef8742932f 0x1dc2223c44f088d 0xe6c4c1477188ae 0x4e0b780128737) (w 0x20f20b7c1390531 0x113c4aa42998932 0x255606e8956907b 0xb621f9c3f30b81)) (q (w 0xfc421f42d985ba 0x32e1ea80ca887f 0x1e222c8c3d50b21 0xfa417445c188b2) (w 0x7c0ad42e98dfe 0x56e15282be803f 0xafa37fc3450bf1 0xb741fd4789849e)))) (q (q (q (w 0x1b40a681ba92af 0x266616e86ce9307 0x266e229815f0f25 0x108620188990841) (w 0x2676367840b0db5 0x10c44cfc05f031d 0x21d24d0c4330863 0x103a43ac777133e)) (q (w 0xffc243440f8b5a 0x16b61a385ec890f 0x267e365840b0dad 0x9f24d1c189128d) (w 0x36411949a58156 0x25261008948934f 0x23ca4d4c3470be9 0x115c4a349ab8212))) (q (q (w 0xd8c2ca49ad8312 0x3dc07a84e8935f 0x26ce08483bc9363 0x324dac3eb0865) (w 0x6e24dbc7950a56 0xa0a4dcc45303c2 0x20c0de49bb83e6 0x10d41818436937b)) (q (w 0x26fe100827a8607 0x8ca4e0c0ab0505 0x270e100858b005a 0x9ea24ec49d095d) (w 0x115c21c49c583fe 0x27260c6800c938f 0x8c24e5c0db0465 0x42c42a49cd82be))))) (q (q (q (q (w 0x274614f827c939f 0x17e02d805f0f81 0x1472493c4d9124d 0xf8c18f819f02ee) (w 0x22404582b3056a 0xe4c27c85510b1e 0xc7e28686e9072a 0x274e03883451096)) (q (w 0x8c24eac20f0465 0x35409f49d783ea 0x127c4b849d9846a 0x277622787ac93b7) (w 0x10424edc2a513b5 0xd4416a441190ae 0x22be22888ae90af 0x13424efc29b04f5))) (q (q (w 0x31430349e18536 0x55c27749e3819e 0x17fc063866089df 0x1db40d549e393c6) (w 0x279615282c08edb 0x1b324f3c1570f21 0x1f7a4f4c66d02ae 0xbfc3a149eb87be)) (q (w 0x27b617e874285ff 0x1c16412807f0e09 0x1a242f681cb0565 0x27c603f833893df) (w 0x33c11349f385ba 0x6a4025891093eb 0x1bac41649f7835a 0x3cc08486210fe6)))) (q (q (q (w 0xff4183881893f3 0xaca4fdc2dd13e6 0x1fc0d649fd839a 0x280611e82b093ff) (w 0x280e04f81ed0451 0x1ae2502c2570461 0x12dc25c86bd0936 0x32504c677140f)) (q (w 0xb410b82f9134a 0x83410982310466 0x1e42506ca091417 0x1fc0994a0f80fe) (w 0x284e25c86b89423 0x6ac0be827b1411 0x1fc099850d0a62 0x8341ef86a5019e))) (q (q (w 0x6fc50686630c9a 0x282610b8213057e 0x1af41ef89f90d49 0x9f434486630936) (w 0x281c33b820d042e 0x27e65068a090a1e 0x21ec03f89350d6d 0x193425a86bd0756)) (q (w 0x85c13e8a090d12 0x143c4fc86b9041a 0x281c33b8a09141a 0x27e625a86b8926b) (w 0x127c24b8a078d7a 0x1bc3c74935926a 0x33c3524a158396 0x198c49a8a1787be))))))) (q (q (q (q (q (q (w 0xf642694935941a 0x2866358861f141b 0x1b7e3df86df0d1d 0x24c23dfc3c50acd) (w 0x23c2498c5570b6e 0xa1c19f48f18312 0x110c1f1433f8972 0xe741d085690692)) (q (w 0xf241e285689437 0x162c17c88d2878b 0x25243ee87e70a0e 0x1efe1e487be8a0f) (w 0x1f760b180d50469 0x324a4c15f0841 0x7e413e4a1d821a 0x288612184ea943f))) (q (q (w 0x32511c07f0355 0x13041f141018202 0x1ccc2ab85b708ca 0x55c4ff4a258ab2) (w 0x1d8e0c6876293ff 0xfe2513c0d501d5 0x7e205882f003e 0x1b9439985b51435)) (q (w 0x138c28f801f0b4e 0x75c0e681d30ca6 0x286e1e6861e8a3f 0xe841f1833d11d5) (w 0x1372475c5590e66 0x12dc33a4a2981fa 0x28b607c861e9457 0x8a2517c1db1265)))) (q (q (q (w 0x114c26d4a31829a 0xa8c12d87f69467 0x181c4f1890a946b 0x33426e490b8cc2) (w 0xd4c2cd82d4946f 0x1ac22cdc7f506a2 0x126c4b847f58552 0xf8c21d897c9473)) (q (w 0x15642db873308ca 0xd3c352497d8aae 0xaa41ec88c49477 0x1aa251eca2b0d62) (w 0x117c20588d191a2 0xac42ab85b70686 0x117e34386af0eaa 0x50251fc39d0ad1))) (q (q (w 0x3040764a4183c2 0xacc2a886e90ff6 0x85452081e9012e 0x187c3438289041e) (w 0x1e8a04bc1bf0cea 0x334021834d06e6 0x4c44be83490192 0x1a9c34b86a50ff6)) (q (w 0x46c2a886e90c6e 0x154c28180f90232 0x23141e182890566 0x25c52081198d56) (w 0x1a1c51586b10cc2 0x6fc33a8a3d0c3e 0x1fec06080ea812f 0xa2415985510dd2))))) (q (q (q (q (w 0x25c0df820f042a 0x19d43438a3d0c3e 0x25c51c8118812f 0x28ac3588661037e) (w 0x19d451e861f0d0e 0x10ec2af845e812f 0xa2451586b1099e 0x1aac34386750c3e)) (q (w 0x28ac24d86b08233 0xdce1a1873e869b 0x137409880430235 0x32406685110a0a) (w 0xd0c1f188ad0b2e 0xdcc0eb81d309c6 0xa2431b86a70d2e 0x1d62021c66101f2))) (q (q (w 0xe9c24441d390e2 0x11140e9887a88bf 0x74e51586b108a6 0xd3408c83c30085) (w 0x1a1c35281d30d56 0x4c2021c6750c3e 0x28f402141198dd2 0xe943574043812e)) (q (w 0x25e35286070926 0x74e374826d025d 0x4bc28582650f9d 0x2802282c269069b) (w 0x3e446486e90aa2 0x181c51e861f0512 0x1a1c33086750086 0x1f3e15488c48087)))) (q (q (q (w 0x11ba51ec4b90d59 0x28f433a4a41888a 0x2312522c0431487 0x28f43fac6b10fea) (w 0x45c1ba80b6918b 0x149c0c181950236 0x12c26e84e709fa 0x1fec09880c9019a)) (q (w 0x231430f80f904e2 0x154c37485490a06 0x18dc34b82b30aa2 0x38c34381a50cc2) (w 0x1fd2025c1eb037e 0x6da05bca431456 0x1b40a6817d08ae 0x1524098871d04e2))) (q (q (w 0xac42a886e90a7a 0x1a1c33086af0eaa 0x124c47b411781f2 0x2dc30f8a3d022e) (w 0x291402581eb0d62 0x1eca025c6751456 0x1ac4522804b050a 0x10c356404b9456)) (q (w 0x198433a81eb03de 0x1ac404b84d28087 0x12c343890b050a 0x19d451e8a2b0086) (w 0x32406689448097 0x65402387fb0306 0x152428182710236 0x3e42a885530dd2)))))) (q (q (q (q (q (w 0x1d543b08a3c808f 0x11c34382b10472 0x18dc34b83d90c3e 0x11e1e181a50cc2) (w 0x1a1c02382891235 0x1ac433a80430096 0x124c26940439456 0x12e07c884a808f)) (q (w 0x165c28883d90c3e 0x21c44b2409787c6 0x134c24d8a3c816f 0xa943584117854a) (w 0x1ac408b80428307 0x12a08bc6751456 0x28d42cb861f0a22 0xd3c1e1898707c6))) (q (q (w 0x17ac0ef86ab0d4a 0x1444425419583ba 0xafa0dbc3e30b2e 0x6544c382a504b6) (w 0x28ac3588043022e 0x28ac0c141958cea 0xd3c04b41838086 0x1aac1e181dd0bd6)) (q (w 0x22b204bc6a513b6 0xf6430f80f90686 0x60c15f826113c6 0x1aac33a86a5012e) (w 0xf0c021819513b6 0x10e51586b1022e 0x25e33a84b70d61 0x22ba08bc3e707f9)))) (q (q (q (w 0x60e1f4887508d6 0x88a0cac2210265 0xfe20f7c243029e 0x167c27183e702ea) (w 0x1d403d84e909ba 0x5d60ab81a9035e 0x28da07dc0fb1451 0xf9c1fc43758192)) (q (w 0x149e12e82c089fb 0x9ac0ba81c10351 0x14f4372871d03da 0xac425c85510e02) (w 0x1a5c357875502ae 0x198434386370d4e 0x192c03f872082eb 0x1526136826b0086))) (q (q (w 0x10c325866102ae 0x106441b47218cea 0x7343558445107a 0x8e43b047b3837e) (w 0x1ab439087b3055e 0x19d40ab81750972 0x25c021864b0cc2 0x152433a41758d0e)) (q (w 0x154429e86610e3a 0x1a1c3aa86af0562 0xb5424c887c855f 0xabc2a4c14d1132) (w 0x1ab422a83e90b56 0x1aa404b86750972 0x25ec35642af82ea 0x5d435482af0972))))) (q (q (q (q (w 0x1c720bac0970cea 0xabe0ab89690f8e 0x22640a6853f0e39 0xabc354845507d2) (w 0x112435582d5039a 0x135424c843b088a 0x99c35683d909a6 0x198435784b904ca)) (q (w 0xa1404b80430c96 0x19d40ba82890c3e 0x124c35642af8d0e 0xa2415784b91432) (w 0x19d43438175050a 0x1ee20bac097097a 0x1aaa157c4510fd6 0xa6442b453f88c2))) (q (q (w 0x113c38ec47110e2 0x70c35585eb088a 0x1e4a390c1bf038a 0x7243558445089e) (w 0x6fc39080790faa 0x1a5c0d781a9002a 0x55c1fa86370d4e 0xf9c00e85b88f67)) (q (w 0x28e200ec3f907f6 0x16e620586ab054a 0xe742b285bf0921 0x12461fc84a907ce) (w 0x89a2dfc5c90b96 0x12422e4c1570f66 0x150429e87070b8e 0x16fc29785c90923)))) (q (q (q (w 0x55c35686af097a 0x1c8403d87d48b7f 0x1a5c0d781a900f2 0x1abc12186370d4e) (w 0x139c03c81348b8f 0xfec1f3859d05be 0x14cc2e584f107f2 0x18dc34b85c70a5e)) (q (w 0x87c13681ed02ae 0x1ab42dc826b0b7e 0x25c35281750972 0x1abc33a80430c96) (w 0x124411142df8cc2 0x55c35284bd07f7 0x16e4021864b0cc2 0x1abc33a84b90d5a))) (q (q (w 0x124616f809702ea 0x13cc114812d04e1 0xf9c1fc85a90a8a 0x6a43908a210b3e) (w 0x1ab431b86a7035e 0x3f400e412d82ae 0x172c13882291406 0x14b4297854b09da)) (q (w 0x55c31b8697025a 0x15141ba8228803b 0x167c1f383f90b52 0x6040bf8a2109c6) (w 0xb7c2488243003a 0x1a9c34b81570b72 0x10c32586610c6e 0x1ab43578175012e))))))))) (q (q (q (q (q (q (q (q (w 0x21da00ec6750972 0x25c35483e903d6 0x3f633a84b90d5a 0x138a096c07f0c95) (w 0x15f4288813506ea 0xc1c35581c91282 0x60413788e30f5a 0x6b40d7872102fa)) (q (w 0x1a9431b86a70d2e 0x12e435683e908aa 0x10ec03181a28303 0x4e439084d5024e) (w 0x187c27182a707b2 0x9c407980f901f6 0x1e9431b86a70d2e 0x8a406689e30192))) (q (q (w 0x1c042a584ed03de 0x3f40c0852d0a5e 0x198431b86a70d2e 0x4b435780970c96) (w 0x1ab400e86a902ea 0x152402186750972 0x1aa422a83e90b56 0x19d425c86ad003a)) (q (w 0x9743b0401d812e 0x7425c86ad00c7 0x760ba80970cea 0x3ee0cc817f0351) (w 0x3f623a85b909f9 0x1d6416a849909a5 0x16d444e853e824f 0x3ec30f870107b2)))) (q (q (q (w 0xa140cc81a1051a 0x32400a84e681f7 0x15140d7822900f2 0x167c07e85a90ea6) (w 0xfec1218a210296 0x1a5c0ab85b901f6 0x12f433086370d4e 0x226409340158d5a)) (q (w 0x16ac0968723029a 0x54354845507d2 0x1a9404b80430c96 0x99c132828502ea) (w 0x19d425c86ad003a 0x5403186ae802b 0x19d40ba84b90d5a 0x11144b64015812e))) (q (q (w 0x10e38981aa803b 0x8d2031c35112e5 0x15440608701120e 0x209a07dc2b30e5e) (w 0x248c42340fd83ee 0x57c489823100ae 0x5d603f80fa824f 0x19420bfc20d095d)) (q (w 0x126c22f41818426 0x21ec51e81a383ee 0x7be00a86751052 0x1aaa138c05712c5) (w 0x520f7c09703de 0xfa451e428d84a6 0xcfc290801e85bf 0xacc12482870a26))))) (q (q (q (q (w 0x1b942de855b056a 0x1a9c1a1871908ce 0x5410e86750c6e 0x194c2cf401f8816) (w 0x7c25c851f07ce 0x18dc35386970d52 0x1abc00a821d0cea 0x7c16f8948803f)) (q (w 0x5432586a50cea 0x25c34384bd08b6 0xa34461401f83de 0x7e04b801f03df) (w 0xa3600a8251130d 0x1d64060803d01d9 0x181c2a886e90ff6 0x8541d282b30c3e))) (q (q (w 0x126c26882850552 0x10c43d642df8cea 0x7940df82df07d6 0x694352887b0f26) (w 0x1114343828d0d5e 0x21e2146c01f012e 0xd4c3dc42df87d2 0x19d416f8a3c867f)) (q (w 0xa361468097002a 0x1a9414289310565 0x102c00f8687039a 0xf641b9861e86a3) (w 0xdce35284d50786 0xfee15982671445 0x25a42de855b0ea6 0x7341a883730876)))) (q (q (q (w 0x1aac35786a90cea 0xa3400f8687012e 0x28f416f8014803f 0x7e04b8675003e) (w 0xa3620a835308e5 0x7e00f81ef012d 0x96416fc4170961 0x16f42ad83fa86a3)) (q (w 0x102c38c84670e02 0x73422a86a90d5e 0x1aac1a184570c96 0x1a9433a81ef089e) (w 0x7e00f80970d0e 0x7be104820f0461 0x4cc0a680c10469 0x104c0ef882686a7))) (q (q (w 0x72c371437384ae 0x8fc15843fb8d2a 0x117e34a866f0863 0x7c2248c23f0c2d) (w 0x1c432c44f38a76 0x62414e827e89fb 0x4a228fc1090a27 0x7440a54521931e)) (q (w 0x74615882b30476 0xa4c27581d5063d 0xf8c1e287bf03a2 0x1964374858f0aa2) (w 0x5020eac34503a3 0x72c3d5451f8a3e 0xacc38781aa8a5b 0xd2c11d89288a77)))))) (q (q (q (q (q (w 0x33c0e8878f0e5e 0x1a4c36d81cb00de 0x1d7435086c50c7e 0x1341cb83950726) (w 0x69a1a5c37f0a3e 0x9fc11a817d029a 0x4cc14280f30182 0x1d4c28882b30262)) (q (w 0x574138451f8ab6 0x61c08289ba84e3 0xf72138c271001a 0x79414e89b7030e) (w 0x14fe25a869087bb 0xcdc1c084c50e5d 0x15f42cb834507c6 0x1340e5806f0a3e))) (q (q (w 0x1a4c36d83dd04e2 0x5041a58795072e 0x19644c189f484e3 0xe0614e827c8697) (w 0x17da1eec1091111 0x9c61388549872e 0x18fc36286a103a9 0x1e74374886483ab)) (q (w 0x8e40df82b50aa2 0x1bc38588148a97 0x1d740ea806d0a96 0x7561bf8397072a) (w 0x7542cec3970db5 0x16ae1cb869283ab 0x9442a4827103aa 0x1b438541d584e2)))) (q (q (q (w 0x7e447042718cb2 0x1c2c0418081001a 0x12d41a483f28b73 0x176439984c707c6) (w 0x1b4c2a98559087e 0x1a840df81e10566 0x16e40ea43498c7e 0x66c18d851c887f)) (q (w 0xf8c21f80f30236 0x140c2a8858f0566 0xd2413885090dd2 0x18fc36286a10476) (w 0x1b6c14a83cd0cda 0xe5c3158393072a 0x1b4a0cdc1d5026e 0xd2c0f08271904a))) (q (q (w 0x1564374853d0e66 0xf340cd87f30aa2 0xe5c36d862b0cda 0x3fa0cdc1d5026e) (w 0x1e3a1a4c4e10a02 0x1fc32c443f80fe 0x131c25a848e8a03 0x13ac2b385c30632)) (q (w 0x123e0e0823b11de 0x163c15983e30fe6 0x142437485d90aa2 0xa541ca83930a02) (w 0x1b6c315866d079a 0xe5c35086c50c7e 0x4dc2d5819b009a 0x7cc470419b83aa))))) (q (q (q (q (w 0x147408689b68a3b 0x154e38981ae8a3b 0x16fe0be85b98266 0x8cc141814d0182) (w 0x3544e445c38462 0x7cc2e3c2330506 0x270c00645c98f2a 0x7cc2e14651821a)) (q (w 0x23d2385c04d00fe 0x8cc11a827902c6 0xed400689c301aa 0x58e3ca85c9021a) (w 0x66a2e4c4b50dad 0xd2c40a416382c6 0xdfc33685010a96 0x14f412886930472))) (q (q (w 0x18ac3f985510dd2 0x8e41cb86930db6 0x58e0ea813702c6 0x1bc0a685af1029) (w 0x14f432c89f500da 0xa1415885510dd2 0x24f20cdc37f04fa 0x7ac0cd41d580e2)) (q (w 0x198c287810903aa 0x240c1c0419b8d12 0xd2e375813083ab 0x1af40cd810903a9) (w 0x66e0a081630bda 0x1429c84b503e1 0x894024801701ea 0x14f432c882d13ea)))) (q (q (q (w 0x33c3f985510dd2 0x18e413186630a1e 0x1af434486210d32 0x7563ca85c6800b) (w 0xe0612886bd1206 0x1e5411980d51439 0x94435e89030a97 0x4dc00283818702)) (q (w 0x178a0b1c1630336 0xb2c1c1419b868a 0x50c11445c7858e 0x624026470f828e) (w 0x51c05184f28e43 0x1f8c0e587a889e7 0x5f42f18189009a 0x1e9603f87208e47))) (q (q (w 0x1323d5c7230cb2 0x17be2f781890396 0x67422e83190881 0x1c8218cc4c707c6) (w 0x1c3c27544418382 0x123418c83c50882 0x17bc1ca8393095e 0x171c15982b102e6)) (q (w 0x13b42c185510b1e 0x142428586e90bb2 0xa1439180cf0f56 0x4dc0bf828304fa) (w 0x58c12f810902c6 0x1024517877c8883 0x16dc39b892f0962 0x1bfc03886590a1a))))))) (q (q (q (q (q (q (w 0x19bc09b85f902c6 0xf740b1825f0882 0x1106037872e87bb 0xfc626383f10631) (w 0x12ba22ec2dd0a99 0xe4c24744c78ff2 0x17642a887f30566 0x1424374804d0682)) (q (w 0x33c4168189115a 0x18f436183cd052a 0x12d4314866b0d3e 0x12941d988cd098e) (w 0xf761ee80f302c6 0x2094247c77d0961 0xe4c16e81708bdf 0x20942f78341067a))) (q (q (w 0x1b1c35184a5115a 0x1c3e1f486ce82e3 0xe0a294c5670a51 0x17bc0b882dd08ee) (w 0x7340ab848e82e3 0x13403f81af0356 0x12bc3fc817d0312 0x19bc416850d0a62)) (q (w 0x97c079816307ba 0xab43e643dd82c6 0x4cc3f784778a1a 0x5f40c4804d00fe) (w 0xc62247c28504fe 0xd0419e839307e6 0x15442c782b307c6 0xc6628486e90bb2)))) (q (q (q (w 0xe541c983f307e1 0x46c2e382b30636 0x17642c185510b1e 0x142428586e90a06) (w 0xa54067882d115a 0x12bc24683f08237 0x171c15983950726 0x17642c185510b1e)) (q (w 0xc6e284850b0dd2 0x26f21a0c1891149 0x1d9431443f18312 0x123a1f9c3cd096a) (w 0x123e142827d03d6 0x1fc3f784770cb1 0x85c2574477819e 0x17be0bf85d984fa))) (q (q (w 0x17ba390c8ef0e5d 0xf760b183dd04be 0x322ecc2590bb1 0x4340f9823301aa) (w 0x7cc2ec47238f2a 0x1eae12c854a8bb3 0x10e400687dd07d5 0x80413c810d076a)) (q (w 0x176412c87950f56 0x19621eec16307ba 0x1c41f185d98e06 0x3cc47047ab868a) (w 0x1ece1d988cc8f5b 0x1a443e3c25f0ec9 0xf7434a8163096a 0xbe617c800c87bb))))) (q (q (q (q (w 0x28c2220c1cb0881 0x62414181b503d6 0x142c0df804d09da 0x123c32c872f0882) (w 0x285c0a0810900e2 0xf7433186890bda 0xb742ae8116891f 0x166c35a88ed02ae)) (q (w 0x6fc0e685cb0d6e 0x1fc32c872f0a16 0x33c14a86390d66 0x7ec35c41178d72) (w 0xa0a3e6c6bd096a 0x1340c487cd0f66 0x188425a86b9022e 0x58c331848f026e))) (q (q (w 0x123e1ee86bd0d12 0x240c0ea86510d71 0x1e541ee86bd096a 0x58e247816304b2) (w 0x75613f82b90371 0x18aa1eec94d0a91 0xf342ce448f872e 0x17ca1eec3dd091e)) (q (w 0x17c22cec3450686 0x22ec2ce8413068a 0x9840bf45f387c6 0x22ec20489568f67) (w 0x172c2c785f302ae 0x17ce32c850b0dd2 0x3cc3eac29704f9 0xf8c2cb85111096)))) (q (q (q (w 0x1fc2f985e30336 0x167414b87728337 0x21222f9c26107c6 0x1f8e32c882d0f4a) (w 0x178c3d6c7ad1095 0x17cc2cb85110fc6 0x13aa0cdc19b009a 0x2024233819d03b2)) (q (w 0x24bc45d84090efa 0x15a428685b70e6e 0xf2c03883950cb2 0x19bc2fc86ff078e) (w 0x1a8c36386410c5a 0x4e43d9819b07e6 0x1320cdc261027a 0x1fc3d280f303aa))) (q (q (w 0x67632c882d00da 0x75633784fd0bf1 0x165c288819d0eb9 0x4e40cd837f07ba) (w 0x58c0f9819b827a 0x35417c8850833b 0x9543ca819d0466 0x320cec1630336)) (q (w 0x3cc0268283030e 0x1444099812f00fe 0x8cc06083dd0b2e 0x6740f9823301aa) (w 0x9543ca813d0272 0x252a0c3c1630336 0x66e0ef877304e6 0xb5c1c183591035)))))) (q (q (q (q (q (w 0x1ada0cec3e9080e 0x24bc02685ad0336 0x27e20cdc14d02ae 0x5340cd86b5033a) (w 0x13b42c187370452 0x1c432c850b0a1a 0x198c06785ed0d7a 0x20620cdc25b03d6)) (q (w 0x6bc1fe830702fa 0x6760ab82dd13e6 0x6240ef89cf077d 0x13435b830706b2) (w 0x6742d683390706 0x1c4067892f05ba 0xecc3ea41d98bda 0x76435a83e90916))) (q (q (w 0x160c2e585310e6e 0x1c432c850b0a1a 0x198c35e89f90bda 0x58c09e81870336) (w 0x76648186bc8337 0x342a5818d0505 0x9543ca823301aa 0x58c0c3819b03b2)) (q (w 0x66e1d5879c82c7 0x1f32139c5c90db5 0x12244fc42f9830e 0xe9c1d5827d042e) (w 0x58c0c386bd05f2 0x61e4f18a1082c7 0xbe626f88dd0bfd 0x91626f82450c05)))) (q (q (q (w 0x28421dfc4b50c1d 0xefc30943f3818e 0x137e24f855e880f 0x156c28f82390f31) (w 0x111436944fd8396 0x172612882328a97 0x9ea2f9c1cd0d6d 0x137c0b147a591b6)) (q (w 0x16dc41147b389b2 0x1f360e682b30aae 0x1f5626a83ab04f9 0x1ea23b6c76d07c5) (w 0x134a3f1c1cb00e6 0xf64150810910da 0x1406280866c8feb 0xd0c2d9c5b30a19))) (q (q (w 0x20563698501039a 0x7341a1897d0e21 0x10ec1cb88149033 0x21260268815888a) (w 0x1c1439783c30fb5 0x1b4c03f80cf039a 0x27a23edc3970cda 0x7ac3ac8229067e)) (q (w 0xa7c33687d509aa 0x1404067850b09da 0x21243ed83970cda 0x14062d5804d067f) (w 0xa143edc4450fa9 0x1ba435b85510562 0x1e3c32c81eb039a 0x143c03f80cf0fde))))) (q (q (q (q (w 0x50428086890cc6 0x13640b187b30fea 0x7344114501809a 0x1fbe18784348f67) (w 0x16dc40fc81f08cd 0x7341a182b30aae 0x212626c87ee9047 0x1f1242bc7630019)) (q (w 0x213c00647238e46 0x170e03f85c28f8b 0x13640b1829f0e45 0x21960f9884e8e47) (w 0x14023b1c763001a 0x140628082510e46 0x1c8e3d985931049 0x164e41285931011))) (q (q (w 0x20261a188bf1049 0x202243ac2950e5d 0x1b7c3b6487d839a 0x1a923b6c04d0b3a) (w 0xa74436489987be 0x1e640ca81ac90db 0x72c2ad87530a22 0x1e6625a86ac832b)) (q (w 0x97c35884af092e 0x22fe28088bb87be 0x13a22b3c56711dd 0x13141e287e300a2) (w 0x33419a83a107c6 0x28542be85970192 0x1d5403f8195068a 0x198435885eb0d5e)))) (q (q (q (w 0x1a9c31b86a50d0e 0x1e8a462c3df0d2e 0x3d407b80cd067a 0x1ccc098813307c6) (w 0x15641ce83a10dd2 0x1fc3f983cd0aa2 0x1ac435787550c3e 0x1a9c31b86870cc2)) (q (w 0x22641ef87a38d2e 0x140445f88c5026e 0x65446f4899809a 0x1fd40a04195868a) (w 0x1542462c899117f 0x1d4c4fb44f589ea 0x165c06480cd0442 0x8861a183e30e0a))) (q (q (w 0x1354098843b0b65 0xacc11083c3022a 0x1fc40c897d0476 0xad2110c1cd0686) (w 0xcf451f44f589ea 0xe841f189b10b67 0x156437487330262 0x136405b48198aa2)) (q (w 0x13d405bc1bf088a 0x1a9c34b82210d56 0x13403f86610c6e 0x209418e830a91b7) (w 0x15a246ec7b31282 0xf8a46fc3cb078e 0x26c446f85b38b66 0x4cc09883a1019a)))))))) (q (q (q (q (q (q (q (w 0x15442ac86e90e66 0x1fc46d82850562 0x198435787550c3e 0x1a9c31b86a50d0e) (w 0xf7c46dc04d0d2e 0x2264462813709be 0xf0c1f148998a02 0x1ac43228798918b)) (q (w 0xf7c44c850109be 0x5f42cc87e291eb 0x1cc27a827f0492 0xf8c1e2829d0396) (w 0x42427e85970742 0xd1431b86a70d2e 0x1a1c0a080730d4a 0x22fc35843c58bd6))) (q (q (w 0x23d43578899078a 0x5a21e2c501009a 0x1f5c4bc800f07d2 0x21d415980c11032) (w 0xf3414a804d00fe 0x19442e144fd8402 0x23ac3f982390f2a 0x80427e81c1038e)) (q (w 0x1ac41e684b50d5a 0x1abc31b86a70d2e 0xe842d944fd809a 0x92428f84eb0b2e) (w 0xa1414884f50472 0x6c0d6451f80fe 0x1cbc2a888190e02 0x147e03f851f0566)))) (q (q (q (w 0x1340e680b70d55 0x1a9c34b851f053e 0x13409b861f0c6e 0x13ac1d088de816f) (w 0xa1414884f50492 0x13a446f424980fe 0xe8404f80f70036 0x1ba43808131035a)) (q (w 0x924159872f0aa2 0xa7c44e424980fe 0xf0c12481cd0d56 0x4dc30f84fd016e) (w 0x1a9434386af078a 0x226434b86a70c6e 0xf7c47a8501009a 0x9260678440816f))) (q (q (w 0x198c2f686770516 0xe540e843c58d7a 0x19e42f28683068a 0x74632d86330ce6) (w 0x17e41fd82670881 0x196428684b70a62 0x19ba1fdc07f019e 0x7441fd84fd896e)) (q (w 0x74600f83c500fe 0xd1418fc1cb063d 0x19cc33c85e50cb2 0x1fc32d86770c66) (w 0xfee13381aa878b 0x17c2280c1cb0882 0x14042fa819d12f6 0x12e42e585310e6e))))) (q (q (q (q (w 0x33c32c850b0a1a 0x19a228fc07f09b2 0x1ebc142843b0f9a 0x19ac24980470b42) (w 0x16661ec851f0972 0xf142cc851f0cc5 0x74400f81410a3f 0x24ba0a0c0b7009a)) (q (w 0x21822ccc1570e72 0x4cc374831b0aa2 0x33c03f83cd052a 0xc6e32d86830c32) (w 0x1df4367828d05d1 0x14c439b86d5033a 0x6fc0e686d90b96 0x12dc25c850b0a1a))) (q (q (w 0x33c03f86590e5e 0x13f43c585a189b2 0x104c258431b8636 0x55c11c867b09fb) (w 0x19ea2d9c7910f1e 0x237c0ab83e30c5e 0x71c15684eb13ea 0x88433e85b3037e)) (q (w 0x19cc31982850522 0x13b406783950cf2 0x1964374858f0a16 0xe4c408422180fe) (w 0x71c27588df07c6 0x163c110872f0382 0x33c32c83950dd2 0x19cc33c861900fe)))) (q (q (q (w 0x11da110c65b0c66 0x672132c26704ca 0x14c428585cb09b2 0x1fc32c850d0e6e) (w 0x16ce3b086ca855b 0x16cc4bd8a410da1 0x73411c82ad0b67 0x99439782b1037e)) (q (w 0x196425c86e90aa2 0x24ba156c0cf00fe 0x12e42d9801d0676 0x6fc0e682390cd2) (w 0x154415985b38562 0x4c428686e90e6e 0x185c03f828901f2 0x13418d8221055a))) (q (q (w 0xa242d045c3826e 0x198c33b8621055a 0x50409b804d0b86 0x10c20a0c0b7003e) (w 0x154428085f704ca 0x196428686e90a62 0xf143ae807f019e 0x50405b804d003e)) (q (w 0x14061cb8680878b 0x1ba436d855108bd 0x1e2c03f8659096e 0x1c7436b445f8a02) (w 0x8fc2d0c6d30a96 0x15440df81cd0562 0x12e413286e90e5e 0x140422f807f0cb2)))))) (q (q (q (q (q (w 0x1e7a22fc0cf09b2 0x1fc49e850503a6 0x33c22f850f0cee 0xf1409b801f0eba) (w 0x50605b804d0282 0x74e4bd819d0d19 0x1a442e585310e6e 0x12e4285850d0d2a)) (q (w 0x197426c8659096e 0x19c402685ab00e6 0x504344801f0bce 0x74c34843c5816e) (w 0x1fc25b84b90d2a 0x14c428585cb09b2 0x3e4416850d0e6e 0x4dc30d85ab0cba))) (q (q (w 0x5043448671078a 0x50605b801f009a 0x74e41184c510f9 0x209c240844705a9) (w 0x74c33e84130832 0x12c42578409092a 0x74e25a867f009a 0x9640e984df0d05)) (q (w 0x9320e9c0b70282 0xad40d6829102da 0x93629985590566 0x19042fc826913a5) (w 0x3ec14586a30d8e 0x17e21e2c07f04b2 0xf140e5845f896e 0x12063c58174878b)))) (q (q (q (w 0x3f2174c35105d1 0x1df4174435187ea 0x12e436c83510d9e 0x4dc24081cd096e) (w 0x13412c84d9078a 0x7c0a081d309be 0x1d8435c41d3816e 0x96425b86bd0972)) (q (w 0x2dc0e986770282 0x1544137811883a7 0x7a08cc2b30f52 0x14c41fd42e98a02) (w 0x9a409843518a1a 0xd4603f8351078b 0x1fc1a8825101f5 0x14160e5854887f7))) (q (q (w 0x74c174801f07f6 0xfee05b804d0282 0xd461a8807f0231 0x1c72247c289091d) (w 0x151c1584549888a 0x3e409886e90aa2 0x123c03f83970c56 0x4dc1a881c1038e)) (q (w 0x13407182e907f6 0x50410e80b7003e 0x1c4c42541d383a6 0x17b413382690356) (w 0x1fc1448621026e 0x1ae208cc07f0232 0x12dc25c86bd0a92 0x7340e586b70bda))))) (q (q (q (q (w 0x74c33b8119037e 0x46605b804d09b2 0x12c20e9c29905a9 0x964118884f0bfa) (w 0x1a543b0869085d3 0x50412c84b70972 0x16ac05b81190ce2 0x2dc08c8689003e)) (q (w 0x53411c8234816f 0x154408cc1ad056a 0x50628686e90a62 0x3ea05bc3df016d) (w 0x138a07dc06f0396 0x207a0bbc4dd02ee 0x21b425743e187c2 0x7cc41343fb84be))) (q (q (w 0x4060828100891f 0x2742082c20b01cd 0x4241fd454783e6 0x19b412485f687f7) (w 0x152611f893c8493 0x1b6c12484c50329 0x1fc1cb866d0bee 0x72c14e84f4832b)) (q (w 0xfec0ca85eb0eaa 0x6563fa804d00fe 0x265401b80e101d5 0xa7405d827d03f2) (w 0x1efc18c40eb8212 0x18fc36d88ef096a 0x171c158823f0d8a 0x142c37485830aa2)))) (q (q (q (w 0x33c32c83950e5e 0x3ac0ca431980fe 0x2224084879d016e 0x1b1c18f40eb8212) (w 0x17e437f86a30c82 0xf3408d419580fe 0x233425a86290cd6 0x6aa08dc0f3094a)) (q (w 0x5f41e583c70ace 0xe5436c827b02e2 0x1b1c06788cd02fe 0x19bc31686a30c82) (w 0x160c1d983ab0ffe 0x1434298850b0b96 0x3cc09886e90b1e 0x9dc263417180fe))) (q (q (w 0xecc08d804d02e2 0xf34314411b81d6 0x97c08d85ee82e3 0x46c26f88ba8237) (w 0x13440a84d48237 0x9262188248863f 0xeac1248285063d 0x1ba42c783dd0aa2)) (q (w 0x13403f80f30262 0xa5436d42498eba 0xcfc1cb83190c56 0x92418cc75d009a) (w 0x14ea124c11b01d6 0x1ba429885510a0a 0x13403f86590a1a 0x3ac12483190eba))))))) (q (q (q (q (q (q (w 0x236c3d142498236 0x3ac026811b0492 0x8d4011810481d7 0x3ea082c0d5109e) (w 0x1e5450e411b852a 0x1c2c05b8251020a 0x3ae075825101d6 0x19f2124c7990d61)) (q (w 0x265a18cc6d5096e 0x12ba18fc00d006e 0xcfe4cb803d0942 0xaa419f83db09a5) (w 0x12c21edc25f093e 0xc7a1fdc2d50832 0x3ac0e881070206 0x48a18fc0b7009a))) (q (q (w 0x19c19f41238176 0x102443e44a18246 0xf4c1fd84b10632 0x97c25083c307ae) (w 0x13405b81d1063e 0xf6c28f431f81d6 0x7c02680b7063e 0xfc078431f81d6)) (q (w 0xfe1fd82d3017a 0xfec01f80bd144d 0x794238403f84b2 0x96419f40bd89b2) (w 0x39e05d80e681e3 0x14e05d82a900a5 0x1db443e82670cf9 0x8c073433f809a)))) (q (q (q (w 0xf12011c0d5046a 0xcfc2628683032a 0x12c436f840902ea 0x964026807f007e) (w 0xa1405d8124807f 0xcac05e86df02ea 0xfc1eb8123065e 0x964011873d009a)) (q (w 0x19c1eb8122807f 0x8c39e803f01e2 0xf6c029402384b2 0x2dc18f802307b2) (w 0x742011c0eb003e 0xfe00f804d0636 0x1cdc2a885b30499 0x4c428686e909e2))) (q (q (w 0x18c430b828901f2 0x1fc11082ad0cca 0x7c02680e3007e 0xfe01184a501d6) (w 0x1a0c2f2811b0c31 0x1e2c07d845e80a7 0x19fa029c04d00a6 0x209c0fb8067896a)) (q (w 0x208c33e84b10826 0x1343418619052a 0x166c07e40bd84b2 0x12e425b86d50db2) (w 0x1e2c2408823037e 0x9640268053017a 0x2f61ea844a80a7 0x8c01f84df00a5))))) (q (q (q (q (w 0x13642d0402381d6 0x14e1a8804c807f 0x12dc36d84b9007d 0x72c2fb81cd037e) (w 0xe5c2808053009a 0x8e075801f0046 0xfe0a28143035d 0x4c2029c4d90f09)) (q (w 0x39e0a087a904de 0x1f12011c3df0045 0x94441340eb8ed6 0x10a423740f183e6) (w 0x55c35a84130806 0x73411486b7029a 0x1aec39784ed037e 0x19642a484770a16))) (q (q (w 0x7ac03f84d9019e 0x1fd435e40fb82fa 0x9fc07d86631206 0x424352804d04fa) (w 0x1ad42cd850e81f7 0x154435b819d0562 0x7342e585310e6e 0x143437485ed037e)) (q (w 0x1964220872f0a16 0x1fc26c8663019e 0x8c14e80fa8237 0x7ac3ed86b681f7) (w 0x1aec28785490e22 0x1ba42a8804d09be 0x48e01186630cb2 0x12d414a811713dd)))) (q (q (q (w 0x154409180050d7a 0x1fc33186590dd2 0x160118621009a 0x215a091c10d0a8d) (w 0x141288795020a 0x12d408b4005816e 0x2dc14f86bc816f 0x17b42a882b10a1e)) (q (w 0x33c32c84410dd2 0x2de142807f0cc6 0x1405b829f0701 0x1a9402680fb0c42) (w 0x1e8411440058046 0x3ee26c89fa816f 0x12e435c82650235 0x21c40e941058cc6))) (q (q (w 0x17ca029c053088a 0x14c426a81ab088a 0x4c4310850d07b2 0xa1413482670512) (w 0x45e03f84b70d7a 0x39e07380c10e5d 0x72c35b80530bd9 0x14e26c81bf039a)) (q (w 0x14c03f811701cd 0x12e435c84b70d7a 0x1a940028677020a 0x161ef8023009a) (w 0x9f2011c15712ad 0x1574476405383f6 0x1114180896481cf 0x16a2082c83d003a)))))) (q (q (q (w 0x124431541178a9e 0x11141ec84d48237 0x5d626c89a08283 0x1c1c26c807f0339) (w 0x16242c287530e6e 0xe5c26f8692832b 0xf7c343419d8d12 0x3ea0cec19d03a3)) (q (w 0x15040be87370e0e 0x33c0ab8229016e 0xcf42bd892e81f7 0x15fc22e82cf0b4e) (w 0x294245835d07ca 0xe4c1ac80fb03d6 0x33c4a88383072a 0xf7c343807f032a))) (q (q (w 0x67434a84b50d22 0x191c34486850d16 0x3ee002865d0d1a 0x65625a84df0d29) (w 0x1a440cec4971255 0x1a420e9c005032a 0x3ec0e983e9032a 0xe5c34340fb800a)) (q (w 0x3ec34983df032b 0x19c207dc0050d12 0x3ec34884b901e2 0x203400640f1800a) (w 0x19c44e1879503a7 0x9643b08695096e 0x110c0fb000a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1004408281698082881),(9,145138152308745),(10,117660227911766),(12,100957333674372041076719688),(14,139104395854000),(15,117660630597718),(17,13208337187767973240879),(31,166029410197518),(33,1292559484488859662),(35,1139547611231649980),(37,157234122432529),(38,1425454),(41,133603280773274),(43,1071953480082833547),(47,133605092581515),(49,132505379938449),(51,133053390233658),(75,138552827920470),(90,1089988771796639923),(91,16624574905800796888285198),(94,16980517069),(101,139103389196475),(115,13097638688033935319074),(117,6936818046012461826194),(120,8929260082198151020697),(125,1004408282235125913),(126,1094501165637755054),(128,102814874558598),(130,139104395690160),(135,914332989407846546),(139,197366699753520),(140,792372905794208187097280798734),(141,9150404801458388541468),(145,139100771770507),(147,8781690611767021273263),(149,127557711626392),(150,117659421818895),(160,139104395690141),(165,1819509227992186914),(173,139101174431920),(177,76171108290306255799656535),(183,1121502422637977753),(184,8928926761944420720733),(186,1062973771840176302),(187,2028404385679169108710247599513606),(191,16711614643),(192,16980476089),(193,73451135912666031086510254),(194,1342104577746755594),(195,1288147153387192367),(202,963875881494519872),(205,122610379088057),(206,16712098018),(209,1139544311354597559),(219,436899746758737937),(232,122608432103488),(233,1094477526070345862),(234,10552672617333183709271),(236,138550747488352),(247,12685074598),(248,1378164162030886930),(258,1094478076094660755),(272,9187573046025240559769),(290,1116998270905163831),(292,138554707198038),(294,582583352616985332079934690775999503859726),(312,12987624852548561412188),(313,138555110080632),(326,8892402627246401388689),(327,7084252354570109820987),(332,139104530301141),(343,1085497268072161446),(353,1085473625686147217),(364,36271648796553706417479720),(367,136904701452472),(368,12027736550504451858438),(369,8966153550553824026798),(372,9187564016834813739161),(373,1035949974516023496),(380,1116992773347090489),(383,133606300901577),(385,133056746307754),(389,181424519471114),(395,183624683593798),(396,138554572750960),(402,1135039063466459306),(416,12550791322),(420,163425615864559321056148537350),(421,21542158350),(422,2250768520160596934678),(424,35738087718959),(425,1288130660778958862),(429,1040453574143172743),(435,1094496769671348371),(441,75264524651099022461124785),(442,14351864157160289263626),(443,599230082293228958457462407307),(450,1139547611030405333),(461,14362542201),(470,16242204894),(479,133051108532248),(487,307039356319737415769300418588),(488,1139532765811146906),(494,106394770402078996147478615),(496,111230362711819051783135280),(499,23757471843),(502,1035943925054292115),(504,8781492448434473541767),(505,157236001628185),(515,138554706690072),(519,297137347494842340576483147810),(520,2434166482744992868098160277864488),(527,9150670557827942711496),(528,9150666055327894225062),(536,1441218405574606903),(542,122060555894859),(543,292764765326270486),(545,500916249596007452038377671161135122415682),(547,16175087821),(549,139104395952333),(558,13208332681419566800943),(559,138548129259536),(567,1121528814205984944),(579,9003105614086855344295),(583,1035930730981941422),(590,139104932765880),(605,224308694499386),(611,136901748523178),(622,14351864145614343323654),(623,16980582553),(624,14647012050793696149510),(625,1747451633954258978),(626,282280554242609088729612304402),(627,14942159955973048975366),(628,15089733908562725388294),(629,1842027226129039394),(630,3449143),(631,31435871654542306642878486),(632,3514655),(633,34456821090471478885957638),(636,3481873),(637,3514641),(638,136905372786872),(639,3186971),(641,3416349),(643,133605830910135),(647,1116998272918749241),(648,3547423),(649,102816082534554),(650,1787984030600593442),(651,14499591248083033849922),(652,14315123807345938333762),(653,217711624732730),(654,842274297670394009),(656,586850076478031976435410927754),(657,3186987),(659,136902151209120),(660,307043587818360484003345612858),(661,828762948495417479),(662,11806461178466844139537),(664,3481903),(666,34155991687194967395319822),(667,3186995),(670,3383607),(671,133053792886848),(673,1292563332980850710),(674,3547447),(675,139100771770522),(677,1139547061072363632),(678,13208332681418425950255),(681,1292558934397468686),(682,1445722008624889912),(685,3547457),(687,16712106137),(688,3187015),(689,14647165200672710262850),(690,3285347),(692,15052993570294320398402),(693,40686628061198),(695,3187019),(698,3023183),(700,43985431379982),(701,3514703),(704,3383639),(705,3449175),(707,3514711),(709,1094477526137757862),(710,16175128798),(712,1139543761531543739),(713,508966138500882524),(714,122060220809351),(716,31133049948863736691679246),(718,131951059804241),(721,2941263),(722,1103514963975757970),(726,79172421288017),(727,102816082608270),(728,85222285721734),(731,3481969),(732,211692274780913678),(735,770141377353924622),(736,1040432130981970062),(738,29058318350),(739,188022327369750),(740,100617260572822),(741,3449191),(743,62127373238289),(744,1139540462862344379),(745,8523395679382683443335),(746,1139531666232508604),(747,1657454966879428688),(748,194069641224206),(749,130857051963501),(750,3383631),(752,842273746773524627),(778,1585335794821365789),(802,16712097975),(807,1589832798117167152),(809,15089945614032249954338),(812,157236001693710),(878,783705507583754289),(879,8855301942176215605295),(880,1504264404458881094),(881,1360113478899417105),(882,3383655),(883,1445712111812001830),(884,3383583),(885,2629919),(886,21542158358),(887,133605092442251),(888,1117019159009239136),(889,136354878128230),(890,1445681871819456550),(891,136355549216880),(892,2941215),(893,157784281120816),(894,4464634540573453647920),(895,1134986279256858705),(896,3383599),(897,2892063),(898,508960090381213718),(899,3481959),(900,103366643826863),(902,29058351118),(903,1135040711994867814),(904,1441214007528063023),(906,8855139778499468304443),(907,999917328065044615),(908,15200662114419358572592),(909,1094477525801844870),(911,20334198798),(912,1000285777286424599248549101582),(913,4169450602750603173935),(914,157233853964302),(915,725165861937872960),(916,139104396050640),(917,1139547611231568050),(918,1139543212849643722),(919,292766964349321230),(920,136905574195401),(921,3514721),(922,869298094524833937),(923,3481935),(925,157786428899408),(926,10537361542),(927,29319845686888028321480733),(928,8781690611216795689130),(929,16309215430),(930,1445681871819423758),(931,2398346976349900914710),(932,2398324453952576495638),(933,1292563883072208918),(934,2810143),(935,252231819058167830),(936,8486326530506415587462),(937,3547439),(938,9150548936445525671993),(939,1040432131183337622),(940,16980353224),(941,1116992769656283190),(942,136353804632118),(943,963876435813646394),(944,139104933011640),(945,846779546632380562),(946,16712097976),(947,1139516821147631770),(948,846779546229497995),(951,122060220317843),(952,129755929600175),(953,1085473625686343855),(954,111230030526305587991805976),(955,133606502359210),(956,2398346971951317434382),(957,2892111),(958,9298280537558256320614),(959,139104933011688),(960,2744607),(961,9187528005075795230806),(963,1044962120432017583),(964,106115490046128),(965,1134992872366907451),(966,13208413754460270542886),(967,292764765326065678),(968,216198623187353614),(969,9150670558927857172656),(970,842274297670213779),(971,175934276116540),(972,133055269281878),(973,103366643761203),(974,12550873242),(978,91280836198947207556489230),(979,226503757889584),(980,2398346971951317467150),(981,436899747228737553),(982,1288132309711970321),(983,139104597450972),(984,14832697501),(985,13577312604388260847663),(986,999920077649698963),(987,16980476124),(988,1085497268072218825),(989,1139544860908855483),(990,9187564047074940698790),(991,122408351372412926619615298),(992,133605092835482),(993,999917328870465671),(995,16712097945),(996,106115489857689),(997,122059885076619),(998,4169450602748791193647),(999,139104530170013),(1000,12953452704),(1001,106115221577888),(1002,9335115473417257050290),(1003,1094477526070509718),(1004,1094477526070542490),(1006,1040432681274515591),(1007,133605562704022),(1008,139103120760986),(1010,1080982122229792827),(1011,1094498968359362743),(1012,101167351906451),(1013,1071983718934585510),(1014,134156727935186),(1015,130857722790027),(1016,139104933019868),(1017,1441220604597829661),(1019,869298094524833945),(1020,16443203754),(1021,157234122432534),(1022,118211661627592),(1023,139104932823227),(1024,130857051701387),(1025,102815746965565),(1026,16712106163),(1027,16309305554),(1028,508963939007823920),(1029,1094477526070411403),(1030,133603213631627),(1031,869297544769020057),(1033,136905506832567),(1035,1035927976296177703),(1037,16309346514),(1038,136905573720217),(1040,109413756493959),(1042,193521630584924),(1043,1035929081647349934),(1044,1974494),(1045,122060220710935),(1046,157236001693722),(1047,13208413754460270772294),(1048,136905506963639),(1049,1892574),(1050,133604824416456),(1051,1139547611231781064),(1052,8781695141208057888968),(1053,138554573168861),(1054,139104396050608),(1055,436899746759131150),(1056,43985162944529),(1057,869297544366366874),(1058,12322934004627232448586),(1059,98416425255046),(1060,129757338747019),(1061,19193348113),(1062,11806425149669825175577),(1063,101167352135815),(1064,136905573802167),(1065,826974172487537723501651214402),(1066,8781442908838840983698),(1068,16309256407),(1069,968358042658816138),(1070,8855306451275415290000),(1071,139104597278905),(1073,122060555313227),(1074,102816686727303),(1075,235852828254300),(1076,235851754471504),(1077,8892402627248079315142),(1079,1085498367919333575),(1080,1085498367919333552),(1081,1094496769671618707),(1083,139104530219186),(1084,139104530219191),(1085,16980517084),(1087,1085473625417711761),(1088,1040453574142902407),(1089,133605830836371),(1090,2028404383865780406318698835558406),(1091,1974487),(1093,1094496769671618713),(1094,16443203759),(1095,122060556165259),(1096,1892567),(1097,120960373448843),(1098,139104932954299),(1099,995407130697097394),(1101,1139516821147566234),(1103,1139543211641413819),(1104,139104597409985),(1105,133605830926514),(1106,12550750362),(1107,999917328266346631),(1108,9335137990867450216649),(1109,1121502422705299632),(1110,436899746758737942),(1111,8892375605650314936494),(1112,12282282134),(1113,9335119975917305544858),(1114,1121502421899804825),(1115,224305472954378),(1116,16712081639),(1118,1094496770006950035),(1120,1949911),(1121,16980582584),(1122,193528878342224),(1123,139104597016685),(1124,157233853972505),(1125,1094478076094898330),(1126,136905506832571),(1127,139104530301116),(1128,9003105600339402604630),(1129,116009685147786),(1130,103366643630219),(1131,846779546028163211),(1132,3166841946425881866471200815241582892791603226),(1134,61151628041330302333717630304372506634),(1135,123314123386407213708361757),(1136,102816284008602),(1137,1094505566838538410),(1138,102266796220470),(1139,1071953480082661515),(1140,1445681871819456526),(1142,14315123796898765725730),(1144,139100771704989),(1145,103366643802266),(1147,139104597278899),(1148,122060556288147),(1149,133603280773290),(1150,106115221422237),(1151,136905506963643),(1152,103366643761299),(1153,100617327452256),(1154,1139532765609918618),(1156,114912589840528),(1158,6899906535768877908119),(1159,16309305559),(1160,2028404386888058061867123749240838),(1162,1441187618846277661),(1163,106115422830746),(1164,11142297321521979711502),(1166,1035928531287326854),(1167,6862837375892594237487),(1168,1049460773398061206),(1170,1017935575335125146),(1171,8523413698176957669511),(1173,136905574211810),(1174,139104933011682),(1175,1504258906229702670),(1177,1657386792259026961),(1178,134705141104736),(1179,1080966175620202523),(1180,16912220219),(1181,16912957536),(1183,134156727894231),(1184,1504264404458881038),(1185,96218408665227),(1187,8781496958631842013354),(1191,1094505566838505638),(1192,1035945574924869696),(1193,12550873258),(1194,968374537145409671),(1196,127558852591782),(1197,1139547611231781052),(1198,106115422945440),(1199,133603280773295),(1200,1071980969685639343),(1202,139104060244156),(1203,122060555919499),(1205,1139516821147680944),(1207,132506990485680),(1208,139104597450940),(1210,999920077649698973),(1211,14430126230),(1215,136904768495799),(1216,16644243543),(1218,136353804386390),(1219,16644751512),(1220,1049465171914449106),(1221,1818799),(1222,133051108442199),(1224,6936818041062713122950),(1225,1080963972637270070),(1226,828750302903738504),(1228,1135033558256771143),(1229,74962293209700666021634215),(1230,9298276032309361516649),(1231,9150675058121249792105),(1232,1071986468854382766),(1233,1071960077957988527),(1234,846779546229465235),(1235,968375087236792473),(1236,1089950282312196177),(1237,103366643802269),(1238,103366643810479),(1239,133605562704007),(1240,15089733908563463725062),(1241,999920077112828061),(1242,1090001967546941610),(1244,1085463728873414798),(1247,1094478076094898346),(1248,842270998262898835),(1249,1094477526137757831),(1250,846779546565165203),(1251,124258371362986),(1253,968375087236792467),(1254,1040432681274720431),(1255,8781492448984833540251),(1256,139100771729562),(1258,103916131205270),(1259,101167352037523),(1260,55617339958289979032076423),(1262,139104396001450),(1263,1139516821147631786),(1264,1139544861982597307),(1265,117659959230487),(1266,139101174431904),(1267,3800277003555106373646),(1268,9150620988537844391975),(1269,16309215382),(1270,133605092892873),(1272,183623408468015),(1274,1396163716999208998),(1278,1441214007528095791),(1279,1360143716006101039),(1280,1441187618913443865),(1282,1121502422369714342),(1283,16913416288),(1284,1103504517205704800),(1285,16443203767),(1286,139104597016733),(1287,26391433494550),(1288,19193520150),(1289,16241131579),(1290,292764765258956817),(1293,7895909093815544946774),(1294,102814740267142),(1295,103366643630227),(1297,166029477404714),(1298,11843372707403870634032),(1302,963856087936098331),(1305,16175055023),(1306,12953297049),(1308,139104530342076),(1309,963832448436281361),(1310,133055268962363),(1312,1139547611097522352),(1313,133055269781590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88434983970d11 0x140e8800501e2 0x74629f869481e3 0x137c0e883e91061) (w 0x3c607d80f1000a 0x1a2407881950d25 0x12e43384005800a 0x161ef800481e3)) (q (w 0x279207dc0f90261 0x1c342cb41d184b6 0x99610488a28443 0x134a156c2970f91) (w 0x21fa0d1c49b0346 0x247c33e42cf827a 0xc6e1e687048603 0x36435586b10c3e))) (q (q (w 0x12c310431f8182 0x60c367404b8272 0x12e433786d90b32 0x13422f8345096e) (w 0xf343d54183837e 0x196c2f286190d06 0xb140c1c1830657 0xcfc1ef8096867f)) (q (w 0x134167807f146a 0x74449d800503a2 0x2794002433f800a 0x1664387826486bb) (w 0x12e403f866f0db2 0x12dc36a4381896e 0xc6a1c0c3810686 0x1864341867d019e)))) (q (q (q (w 0x5451a83810cb6 0x13416281bf0582 0xf7c1ae833f000a 0xd5a18dc35d1276) (w 0x7443887590896 0x1faa19fc44509b2 0x63c3dc800702ca 0x1d6424d843507d6)) (q (w 0xae426a84d10752 0x11140ba84d9067e 0x21041f4899882cb 0x18b436c80f904ca) (w 0x12dc25c85f90dfe 0xcfe1ef80150656 0x521aec13d0272 0x4f4026807f0306))) (q (q (w 0xafc1ef80050272 0xc6c09e816506ba 0x56c0024183800a 0xe0609e81e686bb) (w 0xc6c0c1835d000a 0xe5c16c846686bb 0x283c42085b7029e 0x3e41e383cb0a1a)) (q (w 0x18b40ea80cf0f56 0x12dc22f866f0daa 0xf7c00a832b0b3a 0xd7419f82bf037e) (w 0xc6c09e81390306 0x24e20c1c005009a 0x118a0b2c67702ca 0x1ad421d89590812))))) (q (q (q (q (w 0x5340ab82d7086a 0x6b4420830702fa 0x1b742d685cf0356 0x16dc29881650d6e) (w 0x17b402580f90a1a 0x60c33186770c42 0xc6c09c813d00fe 0x12e002804d09b2)) (q (w 0x59625c84b70db1 0x19e0b280670d05 0x12a0c1c4b70ced 0xab2025c00504b6) (w 0xa5c15f41d5827a 0x8343ea42ad84b6 0x12c14d844509a2 0x1c0c1ee42d9800a))) (q (q (w 0x7ec3a987a48637 0x12d41f186ad0b2e 0x17ac35283cd068a 0x1fc1ef86b10c3e) (w 0xb6414b82c102c6 0xab40df84d9101e 0x14026804b03aa 0xafa0b1c00504b6)) (q (w 0x1414b82c10702 0x1412d81630096 0x58e03985ea8097 0xab626c85bf0871) (w 0x5942c783dd0ce9 0xab41f481330dd2 0xc6c09942ad80fe 0xba4156893a85b3)))) (q (q (q (w 0xa9402682c50272 0xc3c0a680c1104e 0x344118884f001a 0xb3c10489a70466) (w 0xab6002804b04aa 0x53415681bf141d 0x82411982310182 0x14025804d04aa)) (q (w 0x6fc507804c855b 0x8240a682330182 0x14025825503de 0xc7c42882d883df) (w 0x85c10482330182 0x4f403f813904aa 0x276442342d9809a 0x3e42ef42e9846a))) (q (q (w 0xc6e49b81cf0bca 0x7bc16282ad05b1 0x140258255054a 0x7be00282a51276) (w 0x69c19d88690a65 0x8c40be87b9029a 0x126c106843507d6 0xf0c1d487591412)) (q (w 0x11140ba84d509a2 0xafc0df804d09b2 0x3040a6879082eb 0xafc0df82330462) (w 0x9540f7804d00fe 0x19d20d3c0050096 0x7dc4bf83dd02ca 0x6ac0be884908d6)))))) (q (q (q (q (q (w 0x14c42c783df037e 0x1fc099850d0dd2 0xba4060893b027a 0x59609e8255046a) (w 0x2142156ca2d0ce9 0xf7415642d9841a 0xba627887330262 0x1fc17485330359)) (q (w 0x5940a682d91276 0x6fc3fb8175034e 0xb0409e807f057e 0x14025825503de) (w 0x4f40f383df009a 0x9540f782c1057e 0x1d8a0b2c0050096 0x9540b28795052e))) (q (q (w 0x4fa002c0050096 0x12e16082bf03c6 0x19f40b2c4b90da1 0x8cc4d280ea82eb) (w 0x144c340eb83e6 0xb7436441a7834a 0x93c46181a683df 0xe9434041a787be)) (q (w 0x14441a981ac85b3 0x94c461432b8ea6 0x180c1d28693067f 0x69e0d28005034e) (w 0xd4e30983a50db5 0x261a16cc2d90c01 0x286c358435d87be 0x141ae438187be)))) (q (q (q (w 0xf34315435d834a 0x25fc1068372878b 0x1fc195437390a2 0x17aa1e3c1bf0b2e) (w 0x1aaa1e9c34507be 0xf8c1f0837307be 0x6fc19583d30b7a 0x16743ba43d380fe)) (q (w 0xe6409583730812 0x694002832b0b7a 0xd741e9837f037e 0xb0409d83c700fe) (w 0x183a095c24f057e 0xdce300832b8972 0x69400283990c8a 0x694002837f130e))) (q (q (w 0xe04412831887a7 0x4ac02583c707a6 0x694002824f057e 0xe64358404b81d6) (w 0xf1436d412b8c26 0x12e127804a8703 0xd74025821710a1 0xd7625b86808097)) (q (w 0xf161f183430ded 0x180c1ef83990d0d 0x69c02581a5000a 0x69e09d82c28097) (w 0x11a161c2a70e69 0x10b43f343c7854a 0xaac025883287a7 0x113c22289a087ab))))) (q (q (q (q (w 0xf6e2c683eb07af 0x123a1f0c3e90a0d 0x12c41443fb84ae 0xf4405a44038556) (w 0x4241ec897504fa 0x4bc38183c4816b 0xf041dc80f30786 0xf461098488878b)) (q (w 0xd8c1e8822b13d5 0x12c41980fc8457 0x25a1e8c1a50556 0x25e1cc83d10456) (w 0x93c115c83305c5 0x12c0d2809707a3 0xd142fa40978556 0x1a0425b86da8883))) (q (q (w 0x117e018891c8897 0x113c23944639162 0x25e04b806688ef 0x93c240c1a5091d) (w 0x25e1ea80970923 0x5fe12b817f104d 0xf141dd805d108d 0x3041e38363104e)) (q (w 0x19f21e3c3c301ba 0xf1c38244a18fca 0x1d8437b8987078f 0x304155804b034a) (w 0x1f7c4c344f5849e 0x13d412785018ec2 0x38c155804b07aa 0x1b5a27ac403012e)))) (q (q (q (w 0x230a282c2d90972 0x38c1d2850504ae 0x21e204bc4f5012e 0x38e14d89bf085a) (w 0x25e04b83d50921 0x184a216c0d10fd1 0x25c248c601096e 0xf540d2817e89eb)) (q (w 0xd3c0e7846682ff 0x117c11a45058816 0x217222fc0d9071e 0x13d409c8403034a) (w 0x1aa42dd85048a0f 0x5a44d782e90bd6 0x112c1cb831f046a 0xaac02581a50632))) (q (q (w 0x5fc27a807f07aa 0x5fe03385070806 0x13d409e87d3104d 0x5fe0bf83d5034a) (w 0x25c0bf82550921 0xba60d281e682ff 0xa9c16182bf0806 0x5fa161c24f02fe)) (q (w 0x3041e3431f8ec2 0x69441989870a02 0x18340bf82ab0096 0xcac18f80970806) (w 0xc7e12780970c02 0x1aba195c2550ec1 0xcdc49782d70e86 0xd0c098850d0e6e))))))) (q (q (q (q (q (q (w 0x1b4c41986cd00fe 0xcac340862b01f2 0x12c18f82c31052 0x110a195c17f0556) (w 0x4c4412850d0b6e 0x1aa41a1807f0442 0xab435586970d4e 0x12f41ce83a1072e)) (q (w 0xf54201832b0586 0xaac025888b02fe 0x6941ed4221863e 0x24ba156c2ab0096) (w 0xf1e03f832b8686 0x19ea1edc6d10d96 0xf6c25c867d078e 0x4c418d81ac878f))) (q (q (w 0x5344f2813d00fe 0x144450880c1046a 0x290a18dc2550ea6 0xf5418d857d078e) (w 0xb0c18f8221055a 0x12c0d2845f02fe 0xf5418f82550556 0x184c1e883be82ff)) (q (w 0x25c155804b034a 0xf54240409782fe 0x25e0bf809704aa 0x1ac2110c71f0355) (w 0x1fc11042ad896a 0x9f40be80f30587 0x25ac0df81f313be 0x93c04b817f0536)))) (q (q (q (w 0x79c2c6848e812f 0xe64355417f92d6 0xe6433a431b8c1a 0xf7c4d7431f8c02) (w 0xf1e0d286de877f 0xa321e8c45511c5 0x2b44d2428d88a2 0x49e22c812687ab)) (q (w 0x2d21edc3ef081d 0xec413f40b58542 0xfc622b83f08543 0x24ba201c24f13c9) (w 0x281a207c4670aea 0x93c413445f812e 0x12dc481867707c2 0x25c22f81a50d7a))) (q (q (w 0x2d605a813e87c3 0x69405a825502fd 0x4f44c340b587c2 0x12e433b40b5816a) (w 0x25c35c80b502ff 0x95625c85e4816b 0x2102240c8330d69 0x17b42d6862101f2)) (q (w 0x19dc4c3813d0e4e 0x120435b80e305ba 0x25c15586a51052 0x2d61f080b509b6) (w 0x136c33b845507f5 0x2d40d286b90972 0x95c11540e3812e 0xf8606387fa8557))))) (q (q (q (q (w 0x69435e82ab0305 0x1d8404b80b501c6 0x2d605a825701c6 0x2572071c737125d) (w 0x100c22f42ab849e 0xd1c49743fb816a 0x13d604b893a8903 0x140605a824f0581)) (q (w 0x13d2282c5c70d2d 0x69428082b70456 0x93c162422b87f6 0x2d420180b50456) (w 0x8ae0ff800c816b 0xade33a83970ced 0x2d4162c98b0099 0xfee22b8432816b))) (q (q (w 0x10ce35e83970d61 0x13227ac4b50da9 0x73c2f8445f88be 0x272c0e945018d92) (w 0x117c100824f1386 0x19da05ac98b016a 0x262c25b804d012e 0x25c35e40b5816a)) (q (w 0x2d605a898b009a 0x23f21a9c3530d79 0xaec247445f849e 0xaac05a829b0f12) (w 0x284c33b40b59316 0x2d402680970557 0x1e2205ac24f01fa 0x12e433d40fd854a)))) (q (q (q (w 0x123e25c867c8577 0x1aac283c3970d6d 0x12e4340451f8da6 0xada29fc6d70a77) (w 0xaac29f8397147a 0xade15b86808a93 0x2d6419898b0169 0x153e1b1830f0789)) (q (w 0x1dba2aec1070ddd 0x1fc0d7456781b6 0xdde18783768aff 0x166e0ff810b11c1) (w 0x11322d0c1690fad 0xc3c0c68303124a 0x1d422d5c3eb021a 0x322d9c1ff01b6))) (q (q (w 0x261c2d985ab8b56 0x21cc0e945bb9316 0xf122ddc9870b76 0x343ef830f0182) (w 0x261c033836310e6 0x5a42f043c58b76 0xf142d585bb81a2 0x16ec0e945ab9316)) (q (w 0xf142d584db08ae 0x7a2d5c06703a7 0x74c2d583971116 0x4ca0e9c0b5078a) (w 0xd0c03f87190dd2 0x42c00643c5839a 0x1e9a2ddc10d0b57 0xa143d445c3850a)))))) (q (q (q (q (q (w 0x173e141827d02fa 0xdde405800b06ed 0x74a2f0c22b04f9 0xaca2a3c5bb0a8e) (w 0xe9430145e58dea 0x13405a83c50bcf 0xe5c00f43c58182 0x151c05a83c501b2)) (q (w 0x17be25c8690878b 0x19c41cb801f13d6 0xef41e188088be7 0x1340e6840b061e) (w 0xd8c25c86ca8bfb 0x19ec1cb801f071a 0x2d41e285f30bfa 0x159c00643c58a8e))) (q (q (w 0x151c05a8397003e 0xe3400f43c5878a 0x153c1b945f3872e 0xe3a1b9c0c101b2) (w 0xe9400f837308c6 0xdce05a8547072e 0x16c42f980b30019 0x2d42a383c506e6)) (q (w 0x118e250838c878b 0x34416e89eb003d 0xe9403f860d0ad6 0xeec18383d9126e) (w 0x12e436883690782 0x346006867d016a 0x34405580b30be5 0x1340e98373001a)))) (q (q (q (w 0xf143648547016a 0x74e0c5880081a3 0x262c068437388ae 0x6240ff828281a3) (w 0x12861ec83ba878b 0x18aa2a3c2dd0dcd 0x80c44145b187b2 0x17ce22b88e68407)) (q (w 0x76c0e685f70cae 0x18ac1a1873f037e 0x1b6c1de83c307b2 0xddc34084b7061e) (w 0xc5c45b41db8d26 0xb74412884509d2 0x15642ee873300f2 0x179415981590aa2))) (q (q (w 0x18fc32b81cd0b9e 0x27435786cd0d42 0xf14141817d001a 0x342f081ff050a) (w 0x1b4c05a869303b6 0x1dec422407981a2 0xf041e18307104a 0x1e429f83690776)) (q (w 0x1b4c35781db001a 0x1e605a80d10d9a 0xacc0e6898b0cad 0xf0c41285970ab6) (w 0x56646a8285111e 0x5660ac86ef0a7d 0x14fa0edc3c50b65 0x3406d81db13d6))))) (q (q (q (q (w 0x1a4c369807902b2 0x16ec03cc0b501a2 0x24bc2bd824c82b3 0xff20edc1cd00fe) (w 0xf940a681bf022e 0x115c4e381bd0372 0xb741cc81db0cae 0x18fc10e86af0686)) (q (w 0x153a08bc6cd0d8a 0xd8c1c680c101b2 0x41c3158289022e 0x1b4c02e805500b6) (w 0xac202ec0b50d26 0x8dc11c814d0a8e 0x2d434986af0466 0xf94144838d0d9a))) (q (q (w 0x2cc081848b0c56 0x17400680b10156 0x1e40ac86810a7e 0x17605a80d10d26) (w 0xf1400640799052 0x41e46b85e081a3 0x186a08bc20d11ed 0x122a0acc695079a)) (q (w 0x8ba059c0b10166 0x7343a241db841e 0xd943da422f8e22 0xc5e17e8388849b) (w 0x3be074821101dd 0x1972108c2450cb9 0xdde03f868d13ce 0xe260158027071d)))) (q (q (q (w 0x1c921e2c0710bf1 0x1426d454780e2 0x6de1a281b68a9f 0x1c5a2d9c0c50e09) (w 0x7840dd45bb85ca 0x17f63a5812e8bc3 0x25ba146c1e10519 0x3744534613888a)) (q (w 0x18b638a868e8c37 0x19a2317c2f90569 0x1c92328c60d047a 0x31450846578f02) (w 0x6fc14289468ceb 0xc8c3b846dd8562 0x20943314323865a 0x55c334432d8cd2))) (q (q (w 0x219c29946df8d92 0x1bbe06287488dcf 0x284237ac1cd1445 0x1c0e06286ff8e96) (w 0x1c0a36ec6dd0569 0xd5404c470b82ae 0x232c02d89be86ab 0x1c3e37589fc8e1b)) (q (w 0x8ca389c2850e5d 0x6f238ac1f312a6 0x7fc116800d004e 0x1c760dc804c8e33) (w 0xe0a38fc157016d 0xb741c147278e9a 0xa6014816a8e6b 0x1ce633089e70d51)))))))) (q (q (q (q (q (q (q (w 0x1ae239fc0710265 0xe8c2b447458686 0x49c0264749873e 0x27f41588239037e) (w 0xd2c48a41278566 0x1fc19b474b81f2 0x1d8e1a7808a8e9b 0x10723b5c7811281)) (q (w 0xf7c2b3441d9242 0x10e02181328acf 0x1db6003800b01bd 0x1140cf801102ed) (w 0x2240458131013e 0x2442008c06f0266 0x27c027801b02da 0x4cc09881ad0356))) (q (q (w 0x13a2022c5110ea6 0x6ac04f801b009e 0x1c045088131035a 0xe3200dc07f0dd2) (w 0x5e41ed408b87da 0xad402282b2813f 0x1d4c08c40458ab6 0xca418141198ab6)) (q (w 0x5de41486d082db 0x170a0cfc4a3099d 0xc542b484d70036 0x119c23282f10876) (w 0xde43a2874d066a 0x1142de857d06da 0x1a7c31e81cd00fe 0x3cc1de42f18d86)))) (q (q (q (w 0xc1c181817d0442 0x9bc25d43158876 0x144400d81ab0262 0x11942de85b50ea6) (w 0xcd431e869f062a 0x142c27689f4862b 0xdb60e786e28653 0x26341cb84df0dad)) (q (w 0xfac0e944d78d72 0x16d60c4895283a7 0x19c1ef84d70d59 0x7fe0ff89c089af) (w 0xcd22e1c0270b5d 0x12c34445758aea 0x1b8e24f87f08097 0x842012c0250131))) (q (q (w 0x3cc2bc409985f2 0x8461dc8905060e 0x1cdc1c188630671 0x33c285850d0b06) (w 0x3cc2b542f98cb2 0x1dbe03781308e9b 0x1dd624f8953095d 0xbf641c82fd0801)) (q (w 0x100610b82090911 0x287a3bdc1630261 0x7a3c2c00d0202 0x4c23c4c109146a) (w 0x1fc02246fb8df6 0x5c02488848f2b 0x15140998225044e 0xf8c45685970a22))))) (q (q (q (q (w 0xa140cc81250786 0x520ccc2b50562 0x1e12289c7890a26 0x1e2405d812100ca) (w 0x19600a829d026e 0x156c15a81c70331 0x10fa0ccc3e30b2e 0x66419d809b037e)) (q (w 0x1a9c11c825b0d0e 0x192c33086970c6e 0x19401b83c30182 0x4dc2898789024a) (w 0x26543528015053a 0x2ec0328037026e 0x26c05d80e88137 0x19609b8065006e))) (q (q (w 0x40407080ad04f9 0x19400a829d004e 0x48404680e8804f 0x19400a829d026e) (w 0x9e3c480bb004e 0x1fc47440658c0e 0x122a046c1cd0e22 0x7ec132827d0766)) (q (w 0x541f488330137 0x6e401481b4815b 0x23841d984888053 0x540c481fb0ff2) (w 0x3a60e686ee81c3 0x1ce409880f706e9 0x40633086970c6e 0x9c30f829109c6)))) (q (q (q (w 0x8ec299860709e2 0x8bc0d68779047a 0x18dc3538687039a 0x192c330815707ea) (w 0x1ac41e685b28243 0x278c39c81bf12d6 0x4ec09e861f0c0e 0x54090895d0d4a)) (q (w 0x4b4325866107ea 0x5ec17d80348243 0x13ec1a787630a6a 0x1a940e781ad0a66) (w 0x14cc278810109ee 0x3140668157035a 0x17ac0e7812d0e72 0x19841fa864b0242))) (q (q (w 0x1de451d8010806b 0x187c4078687045e 0x5439c89e3006a 0xfd434b86370d4e) (w 0x6b429984f109f6 0x55c09085eb039e 0x46096864b0cc2 0x4435480ad0f31)) (q (w 0x1ac40f3896a806b 0xd600a845b006a 0x4060be807f0085 0x65c1ed41219136) (w 0x119c0a7839b0746 0xd0c507804308ca 0x4bc28685b700fe 0x25ac0df812101e6)))))) (q (q (q (q (q (w 0x257409e86070c6e 0x4f44f182490d4a 0x54056803512ba 0x44354864b0cc2) (w 0x187c11e8064806b 0x278c11e843e80cb 0x1aa2056c6610c0e 0x2b2008c0111066)) (q (w 0x734008864b000a 0x4632580350d0e 0x1a9401ac34f07c5 0x1a940098762815b) (w 0x13c062837509ee 0x1dec50a836d045e 0x198434b863702c6 0x154438086e9039a))) (q (q (w 0x8e4388855709f2 0x4e2f5864b0022 0x13c4d8857311b9 0x1e3c09881ab019a) (w 0x1ba40e686970c6e 0x16dc2a885dd0e02 0x1c442ac87330aae 0x198430f86a500fe)) (q (w 0x9c32580110472 0x154437481870026 0x4411c864b0e22 0x3364f186fe8027) (w 0x1a1c008825d1309 0x1a1c008825b0026 0x33433040118026 0x15144f182268027)))) (q (q (q (w 0x62422b86dc819b 0x262a096c5510243 0x44356817b81c2 0x6660c48774830f) (w 0x92400a87550022 0x1e6a11dc18708ea 0xbee29e82230312 0x44343823b0259)) (q (w 0xa7c17d412d802a 0x540088661025a 0x61c23a82490476 0x61e0bd8010825b) (w 0x58450e423b8492 0x23cc48085af05f7 0x163c056439b8312 0x3cc03681310dd2))) (q (q (w 0x7742f5839b0786 0x6244798457128e 0xfac1508438815b 0x9ec11d8117015a) (w 0x62422b8187052e 0x2b600a8011025a 0x1194124843b13c1 0x4c428685b7068e)) (q (w 0x17ac3fc80f303f6 0x1d7c0ee88f304f6 0x16bc0da806d037e 0x44131818908ae) (w 0x4b6056814d002a 0xb520c3c7ff0029 0xfac4a9849d05be 0x8ec0c383230312))))) (q (q (q (q (w 0x10e216fc0150022 0x115c0c482df0752 0x8ec0c38011002a 0x386008898b01c2) (w 0x7a20c3c0f30261 0x240402a800d07e2 0x16bc096845b11e6 0x53400a8189036a)) (q (w 0x8ee0088457015a 0x8ec0c3820911c1 0x2b40a685af00da 0x1d5409085510dd2) (w 0x44096868701c2 0x1fe42684011802a 0x15543f940ad853e 0x38625286870eaa))) (q (q (w 0x62412484450159 0x4b600886ab002a 0x259403181e50c25 0x6fc20486fc830f) (w 0x1d540c3847108da 0x1234343849f0d5e 0x111426884d506f6 0x5414f80110d56)) (q (w 0x44355844f025a 0xf0c0db86a4825b 0x78c4e885eb01e6 0x27840c0896b041a) (w 0x54222812d0ba2 0x1dea096c0110d56 0xa54032418781e6 0x19633082b3056a)))) (q (q (q (w 0x28e4096c12d0491 0x5414f80110d56 0xf9c2b285388477 0x89c1fc80a103e2) (w 0x2344124c1570446 0xb7e372853d08ea 0xfa43f684471069 0x9243544323882a)) (q (w 0x14f420484750646 0x98c3f985510dca 0xa7430f86870d62 0x8f42a786068647) (w 0x4b433086870646 0x5400886ab0476 0xc8e00a8297034a 0xc8c026817b0259))) (q (q (w 0x85c00886ab089e 0xafc12d898682f7 0xb7c2a8432382f6 0x98c33087f305bf) (w 0x5411d86b1025a 0x14b21bdc6870812 0x187c01385eb05be 0x4b4131866106f6)) (q (w 0xb7e3438409002a 0x156c013852d0bd5 0x12a407085cd0c3e 0x102411d86b10cc2) (w 0x28c07f40e18d0e 0x4bc09982250092 0x12a42e685110a8a 0x1fcc47684ff097e))))))) (q (q (q (q (q (q (w 0x13ca051c2b10c5e 0x8941138049002e 0x1ba429e812f0266 0x1a9c4f180a30aa2) (w 0x98c33086970c6e 0x8ec358812d08ea 0x1a1c3578409002a 0x7ec16f40178eaa)) (q (w 0x4b400b80e1091a 0x5e3aa86af002a 0x28e02684531345 0x443558323002e) (w 0xad2070c17b002a 0x16a429b855b11da 0x88c050824903e2 0xf9a050c157044e))) (q (q (w 0xfe415a80e781ce 0x150429e87070aa2 0x98c31b86a70142 0x8e425740a182ae) (w 0x102407087830142 0x1984008812d08ea 0x98406640a1802a 0xfe415f85a90472)) (q (w 0x24ac05083e50d0e 0x5ec204812d092e 0x3843c1866102ae 0x4435580a30022) (w 0xa02050c17b002a 0x6a40be8435076e 0xf941fc85a90ea6 0x55c0fd88ff119a)))) (q (q (q (w 0x19843c1895f0c96 0x5ec2048015025a 0x284234846b037e 0x61a051c0110d56) (w 0x55c0d4853309e2 0x16341f4809a819b 0x9f40be80cd0d52 0x5c0f181fb04f6)) (q (w 0x44355812d0cc2 0x2840df817b002a 0x257c02640178146 0x54096817b002e) (w 0x154437487ac802f 0x7ec0df82850566 0x7842f5812d002a 0x4435581df0d0e))) (q (q (w 0x5409681fb0e12 0x1aa41f488ae8137 0x9f40be80cd0143 0x78c14b81fb04f6) (w 0x44355812d0cc2 0x192c0df8017002a 0x28435540a38136 0x26c00b812d0022)) (q (w 0x1942a8870113fe 0x8ec358866103ca 0x1a1c04d864b037e 0x58c3bc40658146) (w 0x28616789e28137 0x198411182290472 0x26a051c0110d56 0x26e0ab80870396))))) (q (q (q (q (w 0x9c303823d0025 0x1a1c04d85eb004f 0xf3430f81091086 0x11cc19d83e3098a) (w 0x8ec3588597089e 0x5c00a80110d56 0x26e330815700ca 0x6b2013c0270cc1)) (q (w 0x9c2f581cb02c6 0x9e3a9866102ae 0x17ac24a806308ed 0x8e43aa81cb095a) (w 0x187c14a87f30566 0x1ac40968687004e 0x5c00886ab0476 0x9e04d855b00ca))) (q (q (w 0x1aaa066c21f1421 0x4a050c0110142 0x33411380a104b6 0x4e33081570146) (w 0xa0c0be806f035d 0x9c00985eb030e 0x26c3a985110a8a 0x1a943308157002a)) (q (w 0x4e00a812d03f6 0x11cc013c3e905f9 0x19400986a908a2 0x44355812d002e) (w 0x62422980288027 0x192c03280110d56 0x11cc01380150026 0x194009864b08a6)))) (q (q (q (w 0x44355812d002e 0xee408783ba8023 0x560f382be8027 0x41a00bc1f313a9) (w 0x2712013c01702ba 0x7cc3b4800d0312 0x5e0ae8027002e 0x5e00b81f3046d)) (q (w 0x15c0de808103d1 0x1a3c37682b2804f 0xa1442a81bf052e 0x304141845701e6) (w 0x15e0f9801703fe 0x8b40de80550e31 0x9ec13f845700cb 0x15e0c4801700ae))) (q (q (w 0x26e06d80dd0019 0x19c2050c4570371 0x6a2051c681047e 0xf6409f40cd839a) (w 0x88413487a881c3 0x41e1a582b281ff 0x1192087c1cd06a1 0xf0c2d9412d8aea)) (q (w 0x195403f894082c7 0xe7c1e783131316 0x12f4361869f115a 0x5ee097850d0e6e) (w 0x16ec307882b0686 0xd7c16a82ef05ca 0x111436884490222 0x1ae20c3c6b901e6)))))) (q (q (q (q (q (w 0x183c060874502f6 0xbbc17285bb071e 0x4441bc85a505aa 0xef407983b911f2) (w 0x1114368844907b2 0xbc432a41118606 0xc0c22286d1138e 0x1a440c3836b075a)) (q (w 0xc0c08884d3054e 0xee447c800d077a 0x262c0c7411187b2 0xec07641118222) (w 0x1354153869082f7 0x136c32a8425021e 0x1b4433f83d91316 0xb12088c1111052))) (q (q (w 0xf642ea418780fe 0x6a425184d28353 0xb620d4c2a907b2 0x4a40928069026e) (w 0xf6415484d48373 0x152406b80ec83c7 0xb440dc873d0076 0x44425c83d90556)) (q (w 0x86410981e30996 0x12e416c403b8352 0x127c155803b0222 0x278201dc2a9141a) (w 0x1142cb4111841a 0x6a603f81cd104a 0x6e611e80c50f1d 0x1fc022857d0629)))) (q (q (q (w 0x78e361869f0c7a 0x446088844503cd 0x8820f2c2070581 0x173c13d80f302fa) (w 0xa1438781308433 0x7342e7821901e6 0x87e32783e28433 0x88e12f849f0965)) (q (w 0x89606787270cb1 0x766026809703b1 0x5b2116c45712c1 0x11443de416d8642) (w 0x92618d86b68477 0xa9e36a81cd0d29 0xaa6508878113e1 0xb3e2ce85ad0d6d))) (q (q (w 0xfea168c0f31005 0xf5400642df8312 0x93c14b80ea85df 0x27340d889b481d7) (w 0x60407e820d0462 0x6c626884d90936 0x6c2178c3a70909 0x167410f41b1854a)) (q (w 0x167439d8132843f 0x38217ec94300da 0x77417e800d01aa 0x8d406089d701fa) (w 0xf0c15287730806 0x3861278231022e 0x29c10d84c90a41 0x10b4119813f0156))))) (q (q (q (q (w 0x74a053c00d03ea 0x74e26c84d30936 0x86c08f80e5027d 0x39611981d30992) (w 0x39408b83c3043d 0x1dcc053815f037e 0x3f40ee80e102ba 0xa9421d8403049e)) (q (w 0x7dc0b2411f8362 0x29c08f867d01ca 0x774070815d02be 0x100c12780fd0ee6) (w 0x29e07581b1054a 0x38605380eb0895 0xaaa072c1f70b91 0x19dc25b86bd0346))) (q (q (w 0x12dc35e82a501d6 0xada08fc0eb0cee 0xf7c219813f896e 0x47c07580a701c2) (w 0x3ac3228066814f 0x29e053833f014e 0x8cc0a680c1141d 0x25c40df820d0462)) (q (w 0x93c02682a501fa 0x25c33b8939014e 0x38605380eb009a 0x45a04fc2f5013d) (w 0x47e14d89df0542 0xa8c22f813b0029 0x2bc1e94015849e 0x83c465413b83fe)))) (q (q (q (w 0x16820b2c2010466 0x594059845707fe 0x804004813b046e 0x4ee03f82188167) (w 0x8c20d1c1e108e5 0xd7c48241b183e6 0xb7417c41d385a6 0x87e30d82d483eb)) (q (w 0xa8624c83610911 0x10b2126c3df0499 0x1c3417742d384a2 0x19613c806485df) (w 0x282108c7590421 0x129403c40a18312 0x74e1ef81d280f3 0x892045c0db0115))) (q (q (w 0x4ca06dc2dd00e2 0x33c39a42798ed6 0xbe616e822485eb 0x37a070c0e11051) (w 0x275c11a802f070e 0x1024378814d080a 0x16dc2988461035a 0x10ec03f80fb0a1a)) (q (w 0xa9407e84d1037e 0x1884002824f09b2 0x19dc49a86b7002a 0x3ac053804d012e) (w 0x25c33b8939016a 0x2d407580a7009a 0xa5c455401581c2 0xcfc00a40b5802a))))))))) (q (q (q (q (q (q (q (q (w 0x29e053898a81bf 0x1af400a89031409 0x38606f804d012e 0x60a075c0df03b1) (w 0x30450781bf016a 0x3840a680eb0466 0x95c02680970d7a 0x5605380df002a)) (q (w 0x25e004800b0109 0x1b4a051c0a30cb5 0x29e334868f047e 0x2d634485e70d25) (w 0x37e19a89410b59 0x1a0a070c5110a8d 0x3ae3c58619052a 0x3f619b85a30f19))) (q (q (w 0x19c1ec89670075 0x11240c783028077 0x1f8402d898b061a 0xc3403384490606) (w 0xf0c2c9817480b7 0x134c4b8843b0556 0x12ac10781810812 0x5d6033849f1186)) (q (w 0x12c20c1c5ef0ce1 0x2394337418f8472 0x7c00a801083b3 0x93e103872a803f) (w 0x169c2c389e30705 0x1ad212bc2dd07ee 0xf9412b86c90b26 0xd64129825f125a)))) (q (q (q (w 0xbfc20b824f003e 0x5d43bf87610812 0x10ec3ac88290786 0x60212bc17512b6) (w 0x5d43b08257099a 0x1b1c25b86788303 0xa563b2817484af 0x7a152c3430d1d)) (q (w 0x1c1432c80c113d6 0x262c02681d900fe 0x165c2888175002a 0xb12155c93b104a) (w 0x95c15586710352 0xaae49d86730c66 0x76406182590921 0x1dc03e837509ce))) (q (q (w 0x52c2718131115a 0xad4134828703ae 0x190435182570562 0x156c1a18239096e) (w 0x30e41285970a22 0x76402685b30921 0x1a5400a898b04c2 0x24ec25b83190186)) (q (w 0x60414a88290786 0xc641e182aa8187 0x30e0c080c31052 0xf7c14a825f063d) (w 0x19f20a5c0c31276 0x137c30041818686 0xf7c00f86770732 0x1d820a5c14b0186))))) (q (q (q (q (w 0x5d406183a7049e 0x12bc12f812a849f 0x24ec0a584b707be 0x5d424b824f0186) (w 0x21641cc801e8187 0x124449d81750186 0x6761f4819c8297 0xcc418982c910a5)) (q (w 0x52c3e38174849f 0x11c10787608297 0x5d4061814b008f 0x9e0c580268187) (w 0x16820a5c2f311b1 0xefc00f41759386 0x102c2074257872e 0xb7406784ee84bf))) (q (q (w 0x1cc0e78598850f 0x1b403f871c852b 0x84c42f42ab89b2 0xbf651282b485e7) (w 0xacc158814b07c5 0x1ba428185510b1e 0x14fa0a5c2890a12 0x1abc1f0861101ca)) (q (w 0x3e409780c107be 0x7a144c62b0d02 0xa24336882d07be 0xa26315868101f2) (w 0x1c8217fc3df06cd 0x19da18ac7bf098a 0xc6631086890e96 0x1ccc01a81130111)))) (q (q (q (w 0x143201ac34f09f6 0x1cfc1a2807101c6 0x38e069885a8113 0x612089c455129d) (w 0x138c27285230006 0xc7e38d88e08637 0x1a22190c2250cb9 0xa5c02942a5854a)) (q (w 0xc8e14b88fa80a7 0xd5c48483270771 0x112193c9ed06c6 0x1ad20e5c1cb00de) (w 0xcd635486cd072e 0xbaa19fc1610841 0x115c19242eb862e 0x221c35643178312))) (q (q (w 0x22921a5c0cf064b 0xafc0df81018202 0x8243358655018a 0x14ca1a7c015040e) (w 0x73c1b68221006a 0x33c080403580de 0x221c15f86ad037e 0x22940be80350da2)) (q (w 0x4f409c85f50c52 0x1ae416080150cd6 0x82432a834f0c1e 0x26343564101840e) (w 0xd3e1ef80050273 0x55c1a8c8330d95 0x232428584ed0452 0xd5e00a866b018a)))))) (q (q (q (q (q (w 0xf342c7844107c5 0x4443b786d90dd2 0x183c09e86b90bea 0x7ac32a82c106ae) (w 0x18a407982070412 0xafc1a781010212 0x14d2080c209040e 0x1b2c4cf81cf02ae)) (q (w 0x113c41986d11352 0x136c2fa80150cd6 0x75400285f500de 0xd2c3c841118caa) (w 0xd4400a866b02ae 0xa5c15f81bf00de 0x19540ea85f5000a 0x9ea037c11104c2))) (q (q (w 0x1bc368803502fa 0x18a42fa86b9052e 0x1954088816f03aa 0x72418d40358202) (w 0x1e442dc8229038a 0x142c27686c30c7a 0xf7c09c406f8266 0x1bc0ab86cb1066)) (q (w 0x98c00a866b018a 0x195436880350c1e 0xc92037c65500fe 0xd601a806f131a) (w 0x1be06183a50dad 0x40606188870a91 0x20941ce844306a1 0xe8408086d10686)))) (q (q (q (w 0x143437485b70b1e 0xec36b862901f6 0x1b0c34f84b70186 0x1bc30780050cfe) (w 0x1ae432a803500fe 0x1be1d2860e806b 0x68407dc4eb0975 0x27f412387230986)) (q (w 0x1954361863d0e22 0x156c0bb80350d22 0x1b42080c0c304c6 0x4042cb8829104a) (w 0x183c4c686ad07be 0x78a080c06f0dae 0x1a440e683c3098a 0x3ea088c655006a))) (q (q (w 0x17943e684c1032e 0x91c0d8814d0222 0x98c361863d0472 0xd434881cd0186) (w 0x1b6207dc3430caa 0x1a440e682fd0ffe 0x4461a18655006a 0x53435680c7141d)) (q (w 0x8e407d81b107be 0x1a4432a81cd0222 0x3ee06183c3006a 0x113c46083990d59) (w 0x1b2a07dc0fb0da2 0x55c36c81bf1482 0x1bfc1ca83150372 0xf7c35689e300fe))))) (q (q (q (q (w 0x1954361869f0c7a 0x183c07d866b047a 0x5c2088c0350d22 0x20f421386d91366) (w 0x1b2c209823b08de 0x4e61e1814d02ae 0xad42a886e90ce9 0x19543818139037e)) (q (w 0x1b5c01a8691047a 0x3ec33580c30222 0x183c03786d70202 0xe7c1d185288223) (w 0xd0c3d982fd063a 0x1a440e686c30d3e 0x155c2db8655006a 0x8f408886d1109a))) (q (q (w 0x30c13180fb0cd6 0x195403786d70202 0x1ae401a86910c1e 0xf0c1e681e280df) (w 0x1a7c31e83430352 0x1bc00286b90d86 0x195401a8691039a 0xf0c21e894081f7)) (q (w 0x1fc3ca81a90afa 0x3ec314803b0212 0x1ae4361869f0c7a 0x1a440e6806f000a) (w 0x1ba01ac655006a 0xd4368844f0a9e 0xc1c1e1883e806b 0xee2037c3c10776)))) (q (q (q (w 0x1ba4183858f118a 0x1bc07981310af2 0xbdc253841081f7 0x262c01a410182f2) (w 0x62408f822c8223 0x5be01685c28273 0x6244a987f90959 0x5de1d884d482e3)) (q (w 0x5e6309875910f5 0x30a0cbc2590465 0xf7c35641a184c6 0xd40c484d68353) (w 0x1b5c44684ae8363 0x1ae44a98035072e 0x44426b81a90362 0x64000830a806b))) (q (q (w 0x214c2b0856f05c2 0xe741e584430a32 0x16dc39983e30742 0x15442ab85590bba) (w 0xa5c0f440018686 0x7cc4a989cc8033 0xe1c3b641118312 0x11ac12887871466)) (q (w 0x1d5c00a843503d2 0x11644e6815f036a 0x342e080590102 0x84c244818280b3) (w 0x540888059015e 0x60a02cc757139a 0x3405782130fda 0x5408880590316))))))) (q (q (q (q (q (q (w 0x60a02cc9cd0eae 0x1d5c02c802f0226 0x7dc088815f002a 0x5432381110306) (w 0x1664968034805f 0xc8a057c0710bed 0xeac41941118312 0x1eec479813907d6)) (q (w 0x44644681110536 0x2fa09cc49f1009 0x86a054c37d0152 0x149c08e80a904ba) (w 0xa6c24f813904fa 0x17b414a86b68153 0xb3c32686b50cc6 0x261c05487fe817f))) (q (q (w 0x476215811e8153 0x1744268820d112d 0x153a08ec29b023a 0x79a08fc0a90222) (w 0xb0409e896b0222 0x113c054829b04b6 0x5cc0d640a9823e 0x142c276814f13ea)) (q (w 0xd2088c50d0a62 0xf9423e811f8916 0x150c39f413986b2 0x16f40708610829f) (w 0x1024369893301da 0x5ce4b8827281c3 0x115c0b980e10809 0x17dc0b789ad037e)))) (q (q (q (w 0x44c105866d12a6 0x3860f9820d0312 0x9d444681fb02e5 0x4740f441138682) (w 0x7ec1f5822d062e 0xd0413a89ad0226 0x20c015802101c2 0x2c44d6800d0366)) (q (w 0xae1a0805504ea 0x2152058c1070d25 0xd0422b80970032 0x660c4802b04f6) (w 0x15400c80830b55 0x7844e740198682 0x641a0818908ae 0x6fc0ef80b081c3))) (q (q (w 0x64070809710aa 0xa14079845700da 0xd040c4802b04f6 0xae17f80348033) (w 0x1d0204bc1dd1169 0x50c05b40b189b2 0xd205bc145028e 0x97446140e18eee)) (q (w 0x44e1b18034820f 0xd208ec1f70069 0x7f401a414783f6 0x60e24b803482e7) (w 0xd20d4c49b0069 0xfa401a41b18912 0x75638d80348367 0xd20f1c4830069))))) (q (q (q (q (w 0x124c01a41e788fe 0x7de1b4803483d3 0xd20fdc2010069 0x11d42d241fd8f82) (w 0x86e23a83ea8403 0xd211dc8070069 0x1f5c01a42479016 0x9ce409803484c3)) (q (w 0xd213ac2990069 0x11d42c8427d8e86 0xa663228034852b 0xd214dc2e30069) (w 0x243c01a42c1917a 0x816102803485c7 0xd217bc3bf0069 0x270c01a42fd927e))) (q (q (w 0xc562c5803485ff 0xd218dc8770069 0x17c01a431d919a 0xc9641b803480bf) (w 0xc0a1a5c9eb0069 0xf4401a430388ea 0x9961328034869f 0xd2033c47500cd)) (q (w 0x80c01a4351890e 0xd5e23a85488407 0xd21b0c70d0069 0x232c01a43638fb2) (w 0xda6200803486cf 0xd2178c2f10069 0xbbc01a416582ca 0x5b623a816c85df)))) (q (q (q (w 0xd21b5c475080d 0xa8401a40b38166 0x16e23a805a8543 0xd21bcc8590069) (w 0x11d401d437b8f9e 0x95e12b80348077 0xd21bec55d0069 0x14c01a417582ea)) (q (w 0xc8e191803480a7 0xd2023c0470069 0x203401a431f863e 0xe6e3ef8034870f) (w 0xd2193c3270069 0x1f1c01a43ab919e 0x3960728034875b 0xd21dfc81b0069))) (q (q (w 0x18b433e4035833a 0xf2e2a18134833b 0x27e232809f08c1 0x14d214ac3df0529) (w 0x5460e4840d02a2 0xcb21e6c86f10d5 0x163c25b866f0e52 0x196c30b87fb0dd2)) (q (w 0x2ac00687cb06fa 0x30417b83790786 0x6cc17589890736 0xbae08983df05c6) (w 0x1f403b84e90e91 0x1cdc1988339067a 0xf640ec432d8a1a 0xc7c32d87fb0c2e)))))) (q (q (q (q (q (w 0x19941968a110c86 0xb5c1bc865f0c62 0x274183827d0182 0xc3c00680d30bfe) (w 0xf7c1cd82eb03fa 0x1d7213ec66305ee 0xb52175c27d0186 0x111c2228275079a)) (q (w 0x7a4398431f8366 0xba192c445064a 0xa3c34a404b8096 0x10cc36d428f81d6) (w 0xa3c0758670865b 0xa3e11e870281d7 0x21921cdc3df1315 0x33c28243cd84a6))) (q (q (w 0x85c0d843cf8d2e 0x151c3c0833287a3 0xb241638071068a 0x17a415181a687a7) (w 0x69e51a860507a6 0x141214ec29d1359 0x15442c082a387be 0x1a8a1eac0c51402)) (q (w 0xf54142828b020a 0x17a40f0829d0ce6 0xa760d3868507a6 0x1c41a285dd0665) (w 0x78415985e90aa2 0xcce16482c7037e 0x8941e9c3df0d2d 0x4921eac2cb058e)))) (q (q (q (w 0x3405c87b10206 0x62c0b08137051a 0x1c415581bb0bd2 0xa2c19983d500da) (w 0x18140d3868508a2 0x2e60a086a3053a 0x2e605c89ab0ce5 0x83c21884fd0d41)) (q (w 0x33c2e385890ab6 0x2e414283df0d2e 0x2e634c81a70d0a 0x7843fd80a10ce5) (w 0x1c42c485e90a22 0x33c11285c700da 0x18741e982cb058e 0x195c30240b98172))) (q (q (w 0x1924002807f13e2 0x2e616482c70172 0x10c40df82850209 0x20a2081c23f056a) (w 0x68c2f440b98172 0xfdc038833b0812 0x1cdc38383390662 0xb1c06785050b0a)) (q (w 0x1a6c34b82cd0592 0x12dc35141258172 0x10242d787290ce6 0xfdc0a6806d0676) (w 0x1c1c19c833107fa 0xb2416385850e6e 0x113c0924137859a 0x4941ef8a32824b))))) (q (q (q (q (w 0x50606186a0824b 0x15ec16482c713e1 0xb1c16683fd0b4e 0x1a6c092864902ae) (w 0x15ec4f840b98172 0xb1c2a641258b4e 0x115434d8125059a 0xaa2092c2c9058e)) (q (w 0xb24163800513c6 0x49426d41a38c92 0x68e10e86490346 0x19240d181251181) (w 0x68e3708698824b 0x15ec0d141a78e6e 0x1a8441785a70347 0xb3416482c70186))) (q (q (w 0x83e05c869d0d36 0x8761ef898b0249 0x1a7416482c70345 0x160c1e741a38172) (w 0x16bc03683390aee 0x87410781250592 0x68c2d383fd029a 0x49634d82c7059a)) (q (w 0xb1c1e781a70b09 0x224405c869d0592 0x3040cb40b9824a 0xe5c28286050d42) (w 0x1b842bb85830732 0x2e432f82c9058e 0x2e432f81fb0d2e 0xe5c0a041258d32)))) (q (q (q (w 0x1a7434b81250d32 0x197c0898272824b 0xd3a0a0c1250172 0x80c006805f061e) (w 0x20bc34d85d30366 0x15dc2e581410d42 0xb3416482c70dc2 0x1a7434c80b90cbe)) (q (w 0x496092811307be 0x15ac03f89b90c91 0x3cc02a81b70bd2 0x1a6409282c9058e) (w 0x49418781fc824b 0x224c009405f80be 0x2c02f83c312ce 0xd2a009c11307be))) (q (q (w 0x197c02fc00d01ba 0x197c2b380130172 0x31c15440138172 0xb1c32480050c0a) (w 0xa6432f40c78592 0xe5c34b41258172 0x1a82009c6990026 0x1412009c013024a)) (q (w 0x49634d83df026e 0x1b842bb85830545 0xb2416381250d3a 0x5c33941258d32) (w 0x4c05c865f0972 0x1a5a00bc1250182 0x5c063c3df018e 0x4962cd800c802f)))))))) (q (q (q (q (q (q (w 0xaa4324837302de 0xb1c06084b90ce6 0x86c05c865f0592 0x73434e41378026) (w 0x15f441481198232 0x262c324807f13e2 0x5434282c9058e 0x4dc00b80b90cbe)) (q (w 0x1a742f085e8802f 0xce4370834500da 0x4de16482c70662 0x156c2b582d10565) (w 0x6d42be806d037e 0x57c0c481370b5e 0x5434282c9058e 0x19cc00b84550d32))) (q (q (w 0x2e432f80130972 0x15f406081188027 0x27c4154807f0b1a 0x5c0098649018e) (w 0x5434282c9058e 0x492009c0b90cbe 0xd5a00bc15d06e6 0x5c00680c30ace)) (q (w 0xfd410d837302ba 0xe6c06183568173 0xb743a680d0818f 0xd0c16786a50106) (w 0xc1c03681bf025a 0x23042d781b50876 0x31c0c482df045a 0x116c22b83730172)))) (q (q (q (w 0x11c205cc3f50436 0x1bac158406380c6 0x15c33e40d1825e 0xacc03288028233) (w 0x8e42a88231046a 0x6fc09886fb0dd2 0x6242d781b500da 0x115c0af81a5005e)) (q (w 0x5bc0ed827a805f 0x16bc1b9808503e6 0x492032c0170312 0xdcc00b806507e2) (w 0x12e405c8118802f 0xcec2bc40658576 0x266c0dd847100da 0x954038856a810b))) (q (q (w 0x21400f81e105ba 0x1cb422283070736 0x30c03382bb00ca 0x5e22b821b002e) (w 0xabc16a8759033d 0x2160af8445017a 0x5e00b802f018d 0xd944bb80d306a5)) (q (w 0x2f625a83528173 0x15b439b82e110a5 0xe7c39285170a1a 0x1df435e83430746) (w 0x1b1c1bf8311017a 0x4c1b584b507ea 0xb5420b8352817b 0x1014026807f017a))))) (q (q (q (q (w 0x234c337816f01ae 0xb9c1ad888106be 0xf7c006800f0b2a 0x3e25a845500ce) (w 0x223c414883b0869 0xf7c007818d061e 0x1af2007c45500ce 0xdac470804d0b66)) (q (w 0x22e4069884709ea 0x2e44bb83c30cde 0x42c12683650ace 0x19c00780090016) (w 0x58c1b5400f896a 0x16fc48b40b98d7a 0xdac03f80e90d2a 0x19bc033800d01ae))) (q (q (w 0x2f606084f5096a 0x2f412680d30171 0xc5c026815709ea 0x3c36780670436) (w 0x6ba05cc4b50cde 0x5f435e83c30dce 0xb541868925077a 0xf7c03f838f05ca)) (q (w 0x55c4bb835f09ea 0x19c10d8317009a 0x12d4337800f0d9e 0x2e44bb8365001a) (w 0xe3c1c480248173 0x10dc0b685f9065e 0x6b40be81bf039e 0x4c42868531035e)))) (q (q (q (w 0x1b3c0ab821b07be 0xb52012c4b5001e 0xe341c7835f05ca 0x1fc27a83df004a) (w 0x3c10d8317009a 0xb5c2b5402580ce 0x9418383b70716 0x13403f80f307be)) (q (w 0x19c007821b062e 0x10240c7899c804b 0x11e42e583f90dfe 0x30409a83cb0a16) (w 0x42c006807f004a 0x1340ab80b901e6 0x86c03384f5062e 0x12d4337800f0d9e))) (q (q (w 0x4344524025910e 0x960338025031a 0x20a4492844d086d 0x208205cc18d061e) (w 0x3406e838f0f3a 0x3c10d83df0172 0x2e6012856700ce 0x8e422382a70df5)) (q (w 0x13441082d500fe 0x165400b838f06be 0x43400680dd0c36 0x159c34a80b901e6) (w 0x3c10d8025002a 0x3e25a806707be 0x13200bc5670019 0x86a012c39b00fe)))))) (q (q (q (q (q (w 0x16bc006822d02c2 0x2f645983028173 0x119415c81a9118d 0x96c35b82cf13ca) (w 0x140df831903be 0x24ec28685b700e2 0x19dc07c884b02fe 0x1e4a063c5ed0c42)) (q (w 0x3a626c8445063e 0xdcc18d81730019 0x120419a81b3067e 0x5fc06380e90d6e) (w 0x212c28687371276 0x17b406180f900e2 0x7c26c86770c42 0x8ea038c00507be))) (q (q (w 0xcfc1b9800d03ee 0x1b32063c4d90366 0xe5c1444119872e 0x462092c57d0a22) (w 0xe5c057412d925e 0xf7c00f8125025a 0x1c400280c7059e 0x4941ef8356824b)) (q (w 0xf0c43d8380824b 0x18ac2fb80f9036e 0xe5c09280710d02 0x30c03883df003e) (w 0xf7c061898680e3 0x25a096c071024b 0x3cc1a04097827a 0x6344864137905a)))) (q (q (q (w 0x1ada0a0c48f021a 0x5041c380c300ba 0x50604d80dd07be 0x92c0ce893701a1) (w 0x1a3c06186d306fa 0x8e407980d082bf 0xd8418a8247050a 0x1a3c04d80c102be)) (q (w 0x36606c860d002a 0xc3c447818d0179 0x2f627a848f021a 0x2f406c88330281) (w 0x1f0a04dc09b07be 0x15c13087510226 0x26c44883df03f6 0x15e04d83df08c6))) (q (q (w 0x36602b81f3091d 0x8dc1ef8031071d 0x2f400b809b01b2 0x123a00bc3df00ae) (w 0xac35540318216 0x2ac06186d30a0e 0x1bda018c0310216 0x147c1a580d30186)) (q (w 0x10bc14140578186 0x15c00481d5023e 0x2c01881f70782 0x7541e8820480af) (w 0x7dc018800b0012 0x24061851e8013 0x123c004c05707be 0x13d401889d103f2))))) (q (q (q (q (w 0x26004848f0012 0x1382005c0b309b5 0x4c27440318026 0x26e009856280af) (w 0x1372055c0130ad1 0x4c1ba40b38026 0x36600988de817b 0x13ca08fc0130691)) (q (w 0x4c02241418026 0x57e0098748808b 0x1e5200dc0130035 0x4c0a541618026) (w 0x40600981008297 0x20b1c0130395 0x2400640018026 0xbdc3e5800c8027))) (q (q (w 0x5b6004811307be 0x402025c0150095 0x116419f410187de 0x65e1ef8326831f) (w 0x3a2013c457004d 0x1c9c41640e9864a 0x96428e419d819e 0x684341419f800a)) (q (w 0x14095419f833e 0x78401441a18d7a 0x86c26c83170312 0x1b3c04485f9075a) (w 0x131a014c66f019e 0x25c34a81210472 0x175c3b840978312 0xd04183810b10aa)))) (q (q (q (w 0x154404b83c501be 0x143437485b70e6e 0x4ac26c81370312 0xd0c358866f0342) (w 0x5c204bc6bd0daa 0xa40d080970826 0x1ac406181a10256 0x4aa014c6bd07be)) (q (w 0x1af41ef8029033e 0xeea014c3df065a 0xa441440978226 0x1a540fd813b0daa) (w 0x13206fc683002a 0x37e34180df0b6a 0xd440b8c02909b5 0x5a40fd8315042e))) (w 0x98c06f831505fe 0xbfc177823282d3 0x5a406f819f83f6 0x16984c6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,794794986386243217567349653533),(2,14966702233),(4,16107331696),(5,999901933895573618),(7,16913195123),(8,14362787926),(9,131950657454192),(10,1581239),(11,131955825238128),(12,1116995523670302840),(13,1860211499453505570),(14,139104395854000),(15,14362820694),(17,13208337187767973240879),(18,1761295),(19,1080969475430596747),(20,16913260668),(21,118207567519858),(23,1040434330542137370),(24,1787947744971800582),(26,16711999602),(29,122058274218099),(31,166029410197518),(33,216198623455789070),(34,130869909614858717284810766),(35,139104932823154),(37,127008559784000),(38,1425454),(41,106115422699634),(43,1841990940500246534),(44,139104932872306),(45,122059549524083),(46,74962256289212361784475745),(47,968374534997622898),(49,8892402629995918655633),(50,8855473085561743728755),(51,16912957555),(55,8191300209317694275598),(56,1004404981955240080),(60,8486502173637977514081),(66,1139543212379529391),(68,463924093771759633),(69,8486502191233452327059),(70,508942495779250218),(75,999920077984972914),(76,1116998272919207993),(77,1787984033285242952),(79,7464223873909382567510261006434338),(80,102816149790862),(81,9150449853955188408377),(83,9150666030035837517881),(84,139102583791803),(85,1837523629186318408),(86,139104060137642),(87,136349106503695),(88,8523400165387843002538),(89,1751918947952836614),(90,136352327991360),(91,247723820377620494),(92,61057653761032549364220019),(94,1751930493898776586),(95,72544035498902456233623639),(97,2039994),(99,9150666051479066239090),(101,139103389196475),(102,11142342363015744405542),(104,292766964886224918),(108,15052993577442286829597),(109,463918595878346769),(111,9297992279694313930810),(112,129757875617906),(113,118207768879242),(114,100615582826610),(115,34458075653723773915750434),(116,1139543211842601074),(117,1135012671697158205),(119,87971199107208),(120,105565599457344),(125,999914572507381774),(126,36574175471417937675730958),(127,2398342468351690096654),(128,504460888263721017),(129,11807055750379109621815),(130,139104395690160),(131,16980582593),(135,62126769528879),(136,10588822941716588077070),(137,14430134386),(139,16980345011),(140,1117019158270976087),(141,9150404801458388541468),(142,12282388594),(143,17530678889124769464139782),(144,1441254696840339512),(145,139100771770507),(146,14966800536),(147,11806956639300933394492),(149,1135024764043100257),(150,122608030023824),(155,1288132309509922871),(156,97863179329587),(157,842270994436988975),(159,136353804664957),(160,4206118885623523786758),(163,12550824050),(165,5821299173575732107058574642094106),(167,247725469846388753),(168,4169428075403597389838),(172,9298023790046486437952),(173,139101174431920),(175,1837523630058733593),(176,15975330763532558262306),(177,15975330763532491046929),(178,842273745968218226),(180,9298001286896924196978),(182,1080982120619196528),(183,102816082485383),(184,16913383548),(185,12013690994),(186,69520134538887693346193522),(187,1139540461721452699),(188,16980517040),(189,7416419864085382987911),(191,12483190880),(192,1080966171660525626),(193,16712114290),(194,1342104577746755594),(195,1818639),(199,9150666051479267565703),(202,963875881494519872),(203,118211526918258),(204,139104932552879),(205,122610379088057),(206,391858252256043034),(207,846779546632380530),(212,16980549746),(216,134154512908402),(217,15504007282),(220,292764215570276366),(232,139101174235289),(233,139102651064474),(236,138550948839478),(241,124808731189362),(242,106115490013344),(243,134705409843314),(244,139104933027954),(247,1080990361923018823),(248,1378164162030886930),(250,8191345217275750178830),(251,14161174642),(253,102816619585650),(254,118211057238130),(255,842273747041968275),(256,1103499570611110003),(264,9335052415876452712462),(268,6899883986427813683214),(269,15436898419),(271,8191322759208849825927),(272,216198623455821838),(273,139104932921497),(274,391858252256043022),(277,842273747645841542),(278,124258371461295),(279,4169256925423617753102),(290,1116998270905163831),(292,131955757875312),(295,100948995705517228201410630),(299,837743755846893665),(303,36574175471421786637598734),(306,15168151666),(312,12987624852548561412188),(314,139104060350578),(316,508960089173049358),(318,118209714733110),(323,3837386685925720252463),(327,292764215503274009),(330,1139528916983570547),(333,8486344548204064129138),(336,139102516559986),(338,131954280898624),(339,9298239982621621100591),(342,138552827338838),(347,136353804664890),(352,999920074092601458),(353,26391433527322),(354,1818670),(359,16107307089),(361,12282175635),(364,1116994972370608186),(369,15168364658),(372,131953274781743),(373,102266796130358),(376,1099002568859426930),(377,16980345017),(378,1540287703248683063),(379,14429511794),(380,463918595878346766),(381,8523238031402607009938),(382,134155586953330),(383,842274297670066290),(384,8855274904080005603375),(385,129755929460851),(389,181424519471114),(398,136903292051570),(400,58035154348203282918801422),(401,106115422830706),(404,1292580925569687590),(405,12322934004627232448526),(406,138555109851260),(416,12550791322),(421,14429634674),(422,2250768520160596934678),(426,594272881453273220781851115656),(427,136353804664947),(430,136351925117048),(433,842273747041992818),(435,846779546565034098),(436,14094409842),(437,138548666589208),(438,1360149213027319825),(441,15168037003),(443,69520318997255801788555286),(444,14765711474),(445,139102986150002),(446,118208037216370),(450,1139547611030405333),(451,102816619257970),(452,122060220260487),(461,1761455),(469,139104060145778),(470,16711360626),(479,15503868018),(482,138548129792015),(483,1080969473349263407),(485,2029367048981885141006),(486,136901748514951),(491,1139543212044009646),(494,106394770402078996147478615),(499,23757471843),(502,1035943925054292115),(505,157236001628185),(526,8855486620552499224726),(527,9150670557827942711496),(536,1441218405574606903),(543,292764765326270486),(547,16175087821),(558,13208332681419566800943),(592,1139532765609566362),(605,224308694499386),(623,16980582553),(625,1747451633954258978),(626,282280554242609088729612304402),(629,1842027226129039394),(630,3449143),(640,8855473062466562695215),(647,1116998272918749241),(648,3547423),(650,1787984030600593442),(653,217711624732730),(655,136355549724784),(657,3186987),(661,828762948495417479),(664,3481903),(666,34155991687194967395319822),(667,3186995),(669,136351925076083),(674,3547447),(677,1139547061072363632),(678,13208332681418425950255),(681,1292558934397468686),(685,3547457),(687,16712106137),(700,43985431379982),(703,166029410254886),(705,3449175),(710,16175128798),(713,508966138500882524),(714,122060220809351),(727,102816082608270),(728,1139547059998621724),(729,4169401060403439853593),(730,12550873263),(731,3481969),(732,211692274780913678),(733,999917328266371207),(736,1040432130981970062),(738,29058318350),(741,3449191),(748,194069641224206),(749,130857051963501),(761,96768768483467),(766,252231818252861462),(777,139104395796656),(778,1585335794821365789),(808,8855256894083166642233),(809,15089945614032249954338),(812,157236001693710),(879,8855473083357954695207),(881,16980582620),(884,3383583),(888,1117019159009239136),(889,136354878128230),(890,1360149214235320362),(892,2941215),(893,292764765326098446),(895,252231818856939542),(896,3383599),(898,508960090381213718),(901,463901551636111385),(904,1441214007528063023),(905,851216066922332174),(906,102816619511958),(907,999917328065044615),(911,31131869222130632009891854),(914,157233853964302),(918,1139543212849643722),(919,292766964349321230),(923,3481935),(931,2398346976349900914710),(935,252231819058167830),(937,3547439),(940,16980353224),(941,1116992769656283190),(942,136353804632118),(947,1139516821147631770),(966,13208413754460270542886),(967,292764765326065678),(968,216198623187353614),(969,9150670558927857172656),(971,175934276116540),(974,12550873242),(983,139104597450972),(985,13577312604388260847663),(987,16980476124),(997,122059885076619),(1000,12953452704),(1006,1040432681274515591),(1008,139103120760986),(1015,130857722790027),(1017,1441220604597829661),(1022,118211661627592),(1035,1035927976296177703),(1038,136905573720217),(1042,193521630584924),(1044,1974494),(1046,157236001693722),(1049,1892574),(1058,12322934004627232448586),(1091,1974487),(1094,16443203759),(1095,122060556165259),(1096,1892567),(1098,139104932954299),(1101,1139516821147566234),(1103,1139543211641413819),(1104,139104597409985),(1106,12550750362),(1108,9335137990867450216649),(1110,436899746758737942),(1112,12282282134),(1120,1949911),(1121,16980582584),(1129,116009685147786),(1144,139100771704989),(1152,103366643761299),(1154,1139532765609918618),(1156,114912589840528),(1164,11142297321521979711502),(1171,8523413698176957669511),(1175,1504258906229702670),(1181,16912957536),(1192,1035945574924869696),(1193,12550873258),(1194,968374537145409671),(1208,139104597450940),(1216,16644243543),(1219,16644751512),(1221,1818799),(1224,6936818041062713122950),(1225,1080963972637270070),(1228,1135033558256771143),(1232,1071986468854382766),(1256,139100771729562),(1262,139104396001450),(1263,1139516821147631786),(1265,117659959230487),(1268,9150620988537844391975),(1285,16443203767),(1287,26391433494550),(1288,19193520150),(1305,16175055023),(1306,12953297049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x154415981bf0141 0x3409780550dd2 0xa141b181ff01e6 0x8cc0cf80c10312) (w 0x5434a81fb05fe 0x15613180df02d2 0x22635880cf0111 0x58c026845702e1)) (q (w 0x1b1c1e2892f0afa 0x1ac41a280870c82 0x22433780150d2a 0x2261a180fa810f) (w 0x1c4a050c18b0fdd 0x81c0d840df8182 0x34c01541638426 0x94c50584ae8057))) (q (q (w 0x34e1ef8011003e 0xf7c095849f130d 0x176c2c941698c12 0x106420b82490436) (w 0x102426c83a90eb2 0x5a437183c30956 0xf7c4c386090256 0x5c41d3816282e3)) (q (w 0x4ac0b484af0dc6 0x4ae30483df130e 0x4ae09584bd06d5 0x60c1d9879d095d) (w 0x261c092c125063a 0x34a095c12b07be 0xf7c4c3812b0732 0x1b8c0cd88c281a7)))) (q (q (q (w 0x261c06184b50d7a 0x261c09283df01a6 0x7ac09c40d387be 0x4960ab845d0452) (w 0xdea074c1e101d1 0xf64310412b87b2 0x414281268273 0x147c07987dd1322)) (q (w 0x21401785b50e2a 0x1a9c34386a50c3e 0x23c40c480110d5e 0xf7c1ab84b5065a) (w 0x1c4a042c0d3000a 0x1b40608991037e 0x1c5405880f30fba 0x12c01785b50b82))) (q (q (w 0xbe06980050312 0xd042d7810b05f5 0x143c09040198032 0x1d7409b86e90aa2) (w 0xd5c0698005005e 0x641cb868907be 0x141ef8357010a 0x664014401981a6)) (q (w 0x1400c80c3096a 0x11243db401981a6 0x8b41da8340805f 0x34c00282b70097) (w 0x12e41ef80190436 0x30c10d804a80db 0x64069800500da 0x77409e87d08033))))) (q (q (q (q (w 0x64069804b80e2 0x21651a80d280db 0x2e40b7802101d9 0xed4086800d0416) (w 0xa5c452890104f6 0x214036818912a6 0x34c002801901a6 0x6a417884d28033)) (q (w 0x18a010c01904ca 0x784493406d83c2 0xdcc0fb800d031e 0x1400c81b3077e) (w 0x34c03880b181a6 0x1a205cc019006a 0xe9c0638129088e 0x2c413283730766))) (q (q (w 0x1400c81b3077e 0xd405c80d30176 0x7843c940358032 0x2c626c8069888a) (w 0xb5404a80930609 0x62c1d9844900c2 0xc3c05080810be6 0x3415081b105da)) (q (w 0xb4c08e81a90a56 0x641ef84d904a2 0x2c420d80d3000a 0xd4069800500e2) (w 0x4fa030c0190256 0x186030802907be 0x1c600c812b0259 0x3a2040c0cf05d5)))) (q (q (q (w 0x24e06980050032 0x340fb81730361 0x1400c81a9004e 0x5ea013c16b01a6) (w 0x82c21481bd005a 0xda40b181b10756 0x6a426c83a70eb2 0x1401380830042)) (q (w 0x184038809301a6 0x5ea016c0350032 0x8540de82d511a6 0x134c21482a10362) (w 0x1edc01782f3022e 0x6a4069800509b2 0xb400380210032 0x18404980270106))) (q (q (w 0x1c40698005006a 0x7c1cb835c800f 0x24ec003802907be 0x6c2003c0c3000e) (w 0x51c44688a50766 0x34c00281890032 0x1962003c0070033 0x12c00240218652)) (q (w 0x1a002c00701a6 0x1600c8005010a 0x1e1f380570b3d 0x2aa00cc0050b19) (w 0x144c54027873a 0xb600288288053 0x28ca017c0051065 0xf241f14035800a)))))) (q (q (q (q (q (w 0x13ac0af404b867a 0xa4026404b8096 0x61cb800080af 0x2cc2cb807d0b89) (w 0x3dc07a8825017a 0xe8406c4061822a 0xe840134071915a 0x2f403b85790612)) (q (w 0x194c271806100e2 0x10c415a829103ae 0x18600284da804f 0x7a038c39704e1) (w 0x33431d40778696 0x262c1eb40838286 0x14017821b010b 0x3e42d883bc8127))) (q (q (w 0x22c204ac00501e6 0x1fc0e68535029a 0x19403c804d01aa 0xd0c1d286010816) (w 0x196002867d0cf6 0x19432d80a3004d 0xd0c01d86190002 0x18cc33c853b097a)) (q (w 0x1401780930cfa 0x17e2013c17f0972 0x9c033403b810e 0x40c13e402781e2) (w 0x14250862080cb 0x24e08782c4810f 0x28600280dd00f1 0x19f4018807d04f1)))) (q (q (q (w 0x3dc07a88a90a36 0x30418386770c32 0xd2c0fe84a1120a 0x1a0c31980f30226) (w 0xe5c00f4031800a 0x9c34086770062 0x133c0f389a08063 0x152c22783d90942)) (q (w 0x1f6002845b0c56 0x1e2050c0a10695 0xf5a055c00504ae 0x4e4058c7af03ce) (w 0xd403e80ab010e 0x1af203ec0f901e6 0x1f4043c6db0156 0x156c3cb823480fb))) (q (q (w 0x21144c0857d01aa 0x7c006815d0d76 0x43c04b82c1009a 0x1b4c183830f07b2) (w 0x3cc36680950c56 0x256002826901f2 0xa4026810f0d6d 0x1b5204ac0950156)) (q (w 0xbc03e80950126 0x1f60028031004e 0x1de06080cf00ed 0x46c30b80938e8e) (w 0x76411f8092812b 0x1f404a812b0db6 0xc407c826d04d2 0x4744aa4031804e))))) (q (q (q (q (w 0x43c1cd804c80fb 0x115c0344093802e 0x2561a680d080d3 0x1422288a9083d) (w 0x2ac19d82108157 0x1fc059c0051152 0x2e60898035009a 0x19dc044c0050111)) (q (w 0x1f402e86768177 0x2ec03f804d000a 0xadc08980b90cfa 0x242405883b880bb) (w 0x184c00e80630eb2 0x142228275089e 0x3fc13382b2803b 0x18c0df801c80c7))) (q (q (w 0x13409886e90aa2 0x13403f8027006a 0x9c018805d006a 0x43c28f401d805e) (w 0x18e0498029009a 0x17203ec005030d 0x9c017801d00c6 0x76013802f010e)) (q (w 0x18aa02ec1130165 0xf0c1ec850f0296 0x7c06781f5012a 0x9c018813100ba) (w 0xbc366863f0d8a 0x1400e866d0d02 0x2bc036804c80bb 0x113c13a805d00fe)))) (q (q (q (w 0x198a02ec027088a 0x19400f8103072e 0x18e01386e90aa2 0x1a408981970155) (w 0x9c0178081003e 0x4bc098807f009a 0x74018805d00c6 0x1b4c04486ba80bb)) (q (w 0x20941e1837880c7 0x1a6060834a80cb 0x1942cb8511025e 0x19f2036c6d30d76) (w 0x30404a867700ca 0x9f411f858f0696 0x4bc060838c810f 0x44c03680870dd2))) (q (q (w 0xd0c127406d800a 0xdbc35d8071072a 0x1b4c33682dd033a 0x7401786c50d9a) (w 0x163c286873700ba 0x1c6018812f0dd2 0x19dc331850f0129 0x7c0408071072e)) (q (w 0x9c00e803100da 0x1dc04a405d80ba 0x1a0c36d866f047e 0x9c018801d00ba) (w 0xc606a80e4803b 0x12f449d80a10d01 0xadc0178027003a 0x3202ec01d096e))))))) (q (q (q (q (q (q (w 0x19dc16c80d70056 0x9c1a581fd061e 0x32015c2b701e6 0xdf4272809d05ee) (w 0x1d3c075829302a6 0x7425e80d10bfa 0x196c33d86330cf2 0x174013802b0146)) (q (w 0xadc0138069005e 0x7a00ec01d096e 0x1a4c22783971182 0x222015c01d0d12) (w 0x1a3c013811300fa 0xac1cb801f003a 0x7600e86890d26 0x9e3a9803f0089))) (q (q (w 0x15c419b82db0135 0x9e4286830b0e6e 0x9ac2a9402b8266 0x1a022c3cb026a) (w 0x163c03240078292 0x1c7c37486c900bb 0x462036c07f0266 0x1b400f807f0e3e)) (q (w 0x9bc03b826d0186 0x1fc38f406d8972 0x9bc03b806d0d6a 0x1da036c4b904da) (w 0x19436f40718972 0x1de03f804480cb 0x1ba42c784b900ca 0xe5c4f44065825e)))) (q (q (q (w 0x134032801f00ee 0x7b400340658186 0x8a41fc807b00ea 0x1adc40b86f1008a) (w 0x172c03284b90d6a 0x1c4097850b09da 0xa4026801500da 0x1d72003c0c3005e)) (q (w 0x12e4061800704fa 0x1e0028829002a 0x55c03d81410451 0xf407740458092) (w 0xd7c18082d5027a 0x60402d80890a6a 0x19f42058677004a 0x1340ab80c30d02))) (q (q (w 0x304017867b0052 0x31430080cf003e 0x1400380150cb6 0xb5c08983908093) (w 0x1240c0807f01fa 0x19dc06080cf003e 0x55c33e80c30d02 0x5432d8029009a)) (q (w 0x1401780070cf6 0x4bc02281328093 0xaa022c5110a8a 0x9e41b8831300a2) (w 0x60403f87050b72 0x19f433b86790092 0x196c014804d02ae 0xbc003867b002a))))) (q (q (q (q (w 0x86c04280668053 0x7c1a5802b800a 0x196c01780c1019e 0x7e0038029002a) (w 0x7c201ac0350051 0x14dc11481850006 0x142c27184ed0a46 0x28442dc81910486)) (q (w 0x55c03f8a0f0dfe 0x7c0158035009a 0xbc33d86330cf2 0x30c34080150cb6) (w 0x2462001c029000e 0x177c3128073039e 0x141c740078c4e 0xa600283c0803f))) (q (q (w 0x1f82015c0050e2d 0x142ca4035800a 0x136002888e8093 0x1e202dc0050f95) (w 0x141c44065800a 0x1b600285ba80cf 0x22a038c0050839 0x140fa4073800a)) (q (w 0x1de002821e80eb 0x3ea037c00500dd 0x140054079800a 0x1600280968017) (w 0xfb203dc1a502cd 0x69414d4081834a 0x1ce0d28072810b 0x2fa043c1a502e9)))) (q (q (q (w 0xc00e408b834a 0x7616b878c8007 0x402001c0c30005 0x73423040938726) (w 0x25e21d809e812b 0x1b3a04dc2d7003d 0x98c001403b8076 0x27e0f98002813b)) (q (w 0xa050c1f90005 0xa7c00140a3852e 0x2c60c680028157 0xa059c10d0005) (w 0x42400140b98216 0x2fe13f80028177 0x612061c2810005 0x9dc00140c7813a))) (q (q (w 0x1360268002819b 0xa068c09d0975 0x32c0014085810a 0x34e44d80028197) (w 0xa06ac8950005 0x16c00140d78f3a 0x36644f800280b7 0xa06ec31d0005)) (q (w 0x277c00140e593a2 0x3ae04e811e81d3 0xa076c3630005 0xd9c00140ad815a) (w 0x3d60b2800281e3 0xa07bc09d09c9 0x4ec00140f98432 0x21e043800281f7)))))) (q (q (q (q (q (w 0xa029c0530005 0x1d9c00140ff8646 0x40e1c380028203 0xa054c0a90005) (w 0xa540014109914a 0x43611580028217 0xa087c3cd0005 0x154001400b8016)) (q (w 0x4560b6800280ab 0xa08dc19f0005 0x27402240038246 0x1b3405782f8808b) (w 0xbd4366409d872e 0x2be008875d072e 0xafa01dc03b0d79 0x8208ec209040e))) (q (q (w 0x1b43fe4021847e 0xc8208fc365001a 0x486008807f12a2 0x442e5809b0f19) (w 0x15fc06080cf0a5e 0x197403f81570b72 0x26e02b868d0d26 0x1a2416b834301f9)) (q (w 0x1bfc00880c1003e 0x15c32e8157050e 0x13c2bc40fd8816 0x435a405180a2) (w 0x32402780eb0d7e 0x1e3c37d815702aa 0x12f411f8711045e 0x602b81cd028a)))) (q (q (q (w 0x13e23389930cc5 0x12ac11380c100e1 0x1c624f88c30472 0x182c064c4090445) (w 0x5f40844095812a 0x25c410680e481d7 0x16f404a40e58156 0x1a3421d80270372)) (q (w 0x1afc02b810701aa 0x23c01940958d92 0xba417280390182 0xafc16a800d0086) (w 0x2840f2817d0162 0x40406980d703a6 0xd405580570152 0x1c0400081aa8073))) (q (q (w 0x1a3411f87110aa2 0x1ec04a86cd0072 0x1f407286c900ae 0x28606b815a811f) (w 0x41436481cd0d1a 0x1b3c055808f037e 0x33c507408f80ae 0x34e02b800f055a)) (q (w 0x35e02b815701ca 0x137c00f801d0d25 0x18a00ec68f0c06 0x184408480b1023e) (w 0xad411c823f1186 0x172c2a88011003a 0x1c0406080c5019e 0x6b43c880390a5e))))) (q (q (q (q (w 0x15c0ab80d3006a 0x35c02b807b00fe 0x16e200ec4b5011e 0xab4067805701d6) (w 0x15c00fc07f001e 0x324301406382f2 0xf0c34485b30b26 0x15c06a86e30876)) (q (w 0x31c15280508193 0x145429280c90136 0x18d434581c9038a 0x15c0df80a10d1e) (w 0xa3c2af860c80a3 0x26e02b8157093e 0xb9401980910609 0xf40778041001a))) (q (q (w 0x1bfc30680c1017a 0x440e982d5051e 0x106c36980a70042 0x1b0400484e30136) (w 0x7340e381c10c76 0x23c0ab807b00a2 0x6fc05083c7006a 0x18c00f807f00ae)) (q (w 0x15c25a808f02ae 0xe2004c01d037e 0x198a00ec0a9004a 0x7e06a843b0f66) (w 0x7c336840b009d 0x199401385bd0cd2 0x15c00e865d003f 0x197200ec4b50cde)))) (q (q (q (w 0x740df81cd0142 0x19bc072866900fa 0x1ec25a80090cce 0x11ec1e5400980ae) (w 0x55c067807f044a 0xe0a00ec66f1332 0x743674021824a 0x15c25a800f055a)) (q (w 0x5da00ec00901e6 0x2774222872d019a 0xce10d8027889e 0x36201ac13d03a1) (w 0xe6227872d0762 0x3a201ec0350de5 0x6bc0df817d023a 0x10ec0564041835a))) (q (q (w 0x8841a3817d08ca 0x41c01e85010be2 0xe402086df02ae 0x4c428685b70a62) (w 0x86c02b80a9004a 0xac122403981e6 0x404a86cc8057 0x1b2434686f5039a)) (q (w 0x74013803900ae 0x1172000c21b0012 0x40ab83cb08f2 0x142c2e580cf00ae) (w 0x3cc416850d0a62 0xf602b807f0012 0xdc036806706a9 0x1a3c006828f0c1a)))))))) (q (q (q (q (q (q (w 0xde02b83c7037e 0x10610d802700e1 0x1e3407e82d70055 0x73400680410d26) (w 0x55c0d6806b006e 0x13b42e585310002 0x94098850b0a1a 0x9c065803d0022)) (q (w 0x2ec05c80b30072 0x24079821b00ae 0xebc0244001803a 0x9e05480e9022e) (w 0x17fc33183a50cd9 0x178c0ad803504ba 0x5f40d5836d037e 0x4c42868531004e))) (q (q (w 0x15c07980a9004a 0x9e05980b9001a 0x19a40e6801f0ccd 0x9c32e807f00ae) (w 0x7400080330cd2 0x18d2000c00900ae 0x2004c1450106 0x2c41814001805e)) (q (w 0xc4c0af401d861e 0x3200fc5b304f2 0x42c1c280770006 0x4017805700e6) (w 0x1b405a4003801e 0x194044835f05aa 0x9e00a86930d12 0x2cc00e84cd017d)))) (q (q (q (w 0x3e200ec0b1009a 0x940858027013e 0xbc000800300ae 0xe0078001002e) (w 0x204100881d0c05 0x1a2434380890732 0x3e00a868f00fe 0x43c08680fb00ad)) (q (w 0x3c08780130002 0x40018057003a 0x15f4195400f805e 0x1af4358807f02c2) (w 0x1b1c36a8695054e 0x12d400786cf0c82 0xbc000801500ae 0x654344400f8006))) (q (q (w 0x27c07d40138d26 0x147c00a801300ae 0x600780030002 0xe0e081c70095) (w 0xb4000400f8b1e 0x4e16e80208003 0x10a401481e30185 0x2ac0f484d1084e)) (q (w 0x406e40178002 0x5c1d78046803b 0x5e0008059003a 0x734000801b01a1) (w 0x1544380800900ae 0x12f402b80b50e22 0x408a80170132 0x260168017130e))))) (q (q (q (q (w 0x180c32e870b0d19 0x760e6843e8037 0x1bec0be80f301d9 0x734000807f011a) (w 0x1fc06f402180ae 0x8411c80870236 0x860008057039a 0x2d401081150491)) (q (w 0x3cc07a40218002 0x15c50881310182 0x9602b807f0002 0x24016802f0041) (w 0xe643014009802e 0x278c00e40178d12 0x1e3c374800e803b 0x18ec36a86690cb2))) (q (q (w 0x1fc35b860d0d82 0x764f18011003a 0x64c2db809701c1 0x1cbc286814302fa) (w 0x1fc5088a0f0086 0x15c0e683f50002 0x15c00b801d0ca2 0x22444f180110012)) (q (w 0x22444c384a50032 0x56405d8004802f 0x197430185b30786 0x408a80570d12) (w 0x1ba402e8816800b 0x402b8a11141e 0x73400080690033 0x14000811500ae)))) (q (q (q (w 0x12a002c0170012 0xddc2dc858f0322 0x90406281570dd2 0x1fc346801b0e4a) (w 0x1a2432e86030d2a 0x1b3a00dc6350d16 0x55c30586bf0006 0x1fc3c786ff102e)) (q (w 0x7650886e90b1e 0x198c2ff80030cdd 0x163c01f801d0cca 0x284428686e90a62) (w 0x12001c07f0f1e 0xc02b4005805a 0x8f4009860a8007 0x172c2c184ed00ae))) (q (q (w 0x198c1cc85fe803b 0x2844285801d0043 0x444f1800300ae 0x2402b801b000a) (w 0x40c02f4003802e 0x41cc868700e6 0xbc344860300ae 0x188c00740058006)) (q (w 0x3c405d86210bf6 0x1fcc15882b5050a 0x14c401f86e90aa2 0x403f80250a1a) (w 0x4042400f80ae 0x8e4007401780ae 0xbc0008055002e 0xe0048003000a)))))) (q (q (q (q (q (w 0x1ad4002c07f0111 0x108c17e400980ae 0x6a405480611142 0x14304400f8002) (w 0x408980dc800b 0x5440e284ea802f 0x1fc00c801f016e 0x1bc406280570686)) (q (w 0x1142d483f907de 0x15c0ab8001018a 0x2417183e5000a 0x15c01780150226) (w 0x4001802d022a 0x54000827d002e 0x4c35a40058006 0x13b42c185cb0732))) (q (q (w 0x4402b83f30a16 0x1d2004c003002a 0x182403f87050786 0x15c004860d0c16) (w 0x8400180150022 0x144f18011005a 0xe0178003002a 0x1600180010759)) (q (w 0x1fc35b81cd0f21 0x1532004c689102e 0x7bc36486590df2 0x39c3c8401380fe) (w 0x4841ac8088802f 0x5a00cc05700fe 0x1b7c3608013019e 0x4347807f0c76)))) (q (q (q (w 0x38c1a5401380ae 0x4089805b0006 0x8fc4f48a0e802f 0x2400c81cd087e) (w 0x4c0088057019e 0x1401780170022 0x264c12f80108013 0x19a4333807f039a)) (q (w 0x1974331827d0cda 0xbc00080570012 0x24c37f4009800a 0xcf408c81570046) (w 0x172c057835900f2 0x1fc508850b0b06 0x116c00880cf00ae 0xbc0028009110e))) (q (q (w 0x143c40b86fe8027 0x4402b80cf0026 0xbc0028009110e 0x2400288870eba) (w 0x2c018800c8013 0xc00080090206 0x70c05280f68013 0x22005c14f0222)) (q (w 0x4029400d801e 0x6fc161400f8012 0x28c07f82bd02fa 0x4f402b800104b6) (w 0x3c07980090006 0x163c30a8006801f 0x196428686e90a62 0xd64037400780fe))))) (q (q (q (w 0x1fc003809d0176 0x15c007808b059e 0x1d740178009002a 0x44002800d0076) (w 0x2400a800f002e 0x28d40014007805e 0x17641ee40038012 0x36c0058a0e8027)) (q (w 0x1ad440b80cf0cb2 0x4c35986390bda 0x3c03f800d0002 0xbc443801100ae) (w 0x1c0018015000a 0x1d6c33140018012 0x1444380110002 0x48007002a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  intro h15 h16 h31 h39 h44 h55 h59 h61 h64 h79 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1274,(R Z2641 u123 123),Z3924⟩,⟨Z329,(R Z1498 u125 125),Z2947,Z4063⟩,⟨Z650,(R u98 Z1837 98),Z3445,Z650⟩,⟨Z1037,(R u44 Z2179 44),Z3716,Z1037⟩⟩,⟨⟨(R u65 Z115 65),Z1349,(R (R Z2699 u84 84) u114 114),(R Z3952 u112 112)⟩,⟨(R u1 Z420 1),Z1536,(R u90 Z3007 90),Z4099⟩,⟨Z718,(R u98 Z1932 98),Z3500,Z718⟩,⟨(R u18 Z1094 18),(R u44 Z2240 44),Z3784,(R u18 Z1094 18)⟩⟩,⟨⟨Z194,Z1402,(R Z2776 u53 53),Z4015⟩,⟨Z512,(R (R Z1655 u95 95) u128 128),(R u61 Z3185 61),Z4145⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z2016 39),Z3577,(R (R Z827 u79 79) u112 112)⟩,⟨Z1184,(R (R u109 Z2328 109) u125 125),Z3848,Z1184⟩⟩,⟨⟨Z244,Z1439,(R (R Z2881 u55 55) u64 64),Z4039⟩,⟨(R Z564 u79 79),Z1770,Z3321,(R Z564 u79 79)⟩,⟨Z962,(R u109 Z2096 109),Z3633,Z962⟩,⟨Z1218,(R u44 Z2446 44),Z3900,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 (R u82 Z1319 82) 90),Z2647,(R Z3931 u112 112)⟩,⟨(R Z377 u16 16),Z1503,(R (R Z2961 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨(R u109 Z654 109),(R u39 Z1856 39),Z3462,(R u109 Z654 109)⟩,⟨(R u117 Z1064 117),(R (R Z2217 u108 108) u123 123),Z3724,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1367 u31 31) u59 59),(R u117 Z2733 117),Z3958⟩,⟨(R u65 Z437 65),(R u90 Z1545 90),(R (R Z3093 u59 59) u64 64),Z4118⟩,⟨Z722,(R u98 Z1943 98),Z3527,Z722⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2304 109),Z3792,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1412,(R u117 Z2787 117),Z4020⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1666 1) 34),Z3220,Z4154⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z3589,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1189,Z2343,Z3860,Z1189⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u61 Z1457 61),Z2892,Z4046⟩,⟨(R Z613 u108 108),(R (R Z1794 u97 97) u103 103),Z3327,(R Z613 u108 108)⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2109 109),Z3641,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u117 Z2525 117),Z3904,(R (R Z1234 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u90 (R u82 Z1328 82) 90),Z2673,Z3938⟩,⟨Z388,Z1514,(R Z2990 u26 26),Z4076⟩,⟨Z671,Z1905,Z3467,Z671⟩,⟨(R u18 Z1077 18),(R Z2222 u123 123),Z3761,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1389 u95 95) u123 123),(R (R u117 Z2747 117) u125 125),Z3983⟩,⟨(R u65 Z449 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4123⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3540,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1156,(R u109 Z2311 109),Z3816,Z1156⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1423 90),(R u127 Z2837 127),Z4028⟩,⟨Z541,(R u98 Z1735 98),(R (R Z3225 u125 125) u128 128),Z4162⟩,⟨Z924,Z2053,Z3614,Z924⟩,⟨Z1196,(R u109 Z2361 109),Z3868,Z1196⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z1468 u31 31),(R Z2909 u128 128),Z4050⟩,⟨(R Z617 u108 108),(R u34 Z1802 34),Z3337,(R Z617 u108 108)⟩,⟨(R u18 Z974 18),(R u44 (R u34 Z2128 34) 44),Z3665,(R u18 Z974 18)⟩,⟨(R Z1260 u26 26),(R u34 (R u18 Z2560 18) 34),Z3912,(R Z1260 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u90 (R u82 Z1334 82) 90),Z2690,Z3945⟩,⟨Z402,Z1529,Z2997,(R Z4085 u112 112)⟩,⟨(R Z694 u16 16),(R u34 Z1917 34),Z3493,(R Z694 u16 16)⟩,⟨(R u18 Z1087 18),(R u44 Z2230 44),Z3765,(R u18 Z1087 18)⟩⟩,⟨⟨Z174,Z1394,(R (R u117 Z2752 117) u125 125),(R Z3999 u112 112)⟩,⟨Z486,Z1646,(R u63 (R u61 Z3137 61) 63),(R Z4138 u112 112)⟩,⟨Z815,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3559,Z815⟩,⟨(R Z1179 u95 95),(R (R u109 Z2323 109) u125 125),Z3830,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1430,(R u127 Z2850 127),Z4033⟩,⟨Z548,(R u39 Z1751 39),(R u127 Z3260 127),Z4166⟩,⟨Z936,Z2064,Z3618,Z936⟩,⟨Z1201,(R u109 Z2365 109),Z3874,Z1201⟩⟩,⟨⟨(R u39 Z316 39),Z1490,(R u61 Z2930 61),Z4057⟩,⟨(R u15 Z621 15),(R u44 (R u34 Z1814 34) 44),Z3395,(R u15 Z621 15)⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3684,(R u18 Z985 18)⟩,⟨(R u90 Z1267 90),(R (R Z2616 u55 55) u59 59),Z3917,(R u90 Z1267 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1277,(R Z2642 u123 123),Z3925⟩,⟨Z332,(R (R Z1499 u95 95) u125 125),Z2958,Z4064⟩,⟨(R u109 Z651 109),(R u98 Z1841 98),Z3452,(R u109 Z651 109)⟩,⟨(R Z1046 u53 53),(R (R Z2196 u47 47) u59 59),Z3719,(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1363 u31 31) u59 59),(R u117 Z2727 117),Z3953⟩,⟨(R u1 Z423 1),(R u90 Z1538 90),(R u90 Z3010 90),Z4101⟩,⟨Z719,(R u98 Z1936 98),Z3517,Z719⟩,⟨Z1100,(R u44 Z2241 44),Z3787,Z1100⟩⟩,⟨⟨(R u1 Z195 1),Z1403,(R Z2778 u53 53),Z4017⟩,⟨(R u15 Z513 15),(R (R Z1656 u95 95) u128 128),(R u61 Z3186 61),Z4147⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2019 39),Z3578,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1185,Z2329,Z3849,Z1185⟩⟩,⟨⟨Z247,Z1447,(R Z2882 u55 55),(R Z4041 u112 112)⟩,⟨Z565,Z1780,Z3323,Z565⟩,⟨Z963,(R u109 Z2102 109),Z3635,Z963⟩,⟨Z1228,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3901,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 (R u82 Z1322 82) 90),Z2652,Z3934⟩,⟨(R Z378 u16 16),Z1504,(R (R Z2964 u123 123) u125 125),Z4071⟩,⟨(R u109 Z663 109),(R (R Z1877 u45 45) u53 53),Z3463,(R u109 Z663 109)⟩,⟨(R u117 Z1065 117),(R Z2218 u108 108),Z3745,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1370,(R u117 Z2736 117),Z3959⟩,⟨(R u65 Z443 65),Z1606,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4120⟩,⟨Z723,(R u98 Z1944 98),Z3536,Z723⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2306 109),Z3799,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1413,Z2793,Z4023⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1668 1) 34),Z3221,Z4155⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2026,Z3591,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1190,Z2344,Z3861,Z1190⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1465 61),Z2898,Z4047⟩,⟨(R Z614 u108 108),(R (R Z1795 u97 97) u103 103),Z3328,(R Z614 u108 108)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2114 u97 97),Z3642,(R (R Z967 u81 81) u84 84)⟩,⟨Z1235,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3907,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 (R u82 Z1329 82) 90),Z2678,Z3939⟩,⟨Z391,Z1515,Z2992,Z4077⟩,⟨Z680,(R u34 Z1910 34),Z3488,Z680⟩,⟨(R u18 Z1081 18),(R u44 Z2224 44),Z3762,(R u18 Z1081 18)⟩⟩,⟨⟨Z139,(R (R Z1390 u95 95) u123 123),(R (R u117 Z2748 117) u125 125),Z3985⟩,⟨(R u65 Z450 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z3123 u108 108) u128 128),(R Z4133 u112 112)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R u39 Z1980 39) u47 47),Z3542,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1161,(R u109 Z2315 109),Z3823,Z1161⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1424 90),(R u127 Z2841 127),Z4030⟩,⟨Z542,(R u98 Z1736 98),(R (R Z3226 u125 125) u128 128),Z4163⟩,⟨Z926,Z2056,Z3615,Z926⟩,⟨Z1197,(R u109 Z2362 109),Z3869,Z1197⟩⟩,⟨⟨(R u39 Z310 39),Z1478,(R Z2910 u128 128),Z4051⟩,⟨Z618,(R u44 (R u34 Z1810 34) 44),Z3339,Z618⟩,⟨(R u18 Z981 18),(R u44 (R u34 Z2132 34) 44),Z3670,(R u18 Z981 18)⟩,⟨(R u90 Z1262 90),(R u34 (R u18 Z2561 18) 34),Z3914,(R u90 Z1262 90)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1337 90),(R (R Z2695 u84 84) u114 114),Z3946⟩,⟨Z404,Z1530,(R u90 Z2998 90),Z4091⟩,⟨(R Z695 u16 16),(R u34 Z1918 34),Z3495,(R Z695 u16 16)⟩,⟨(R u18 Z1088 18),(R u44 Z2233 44),Z3771,(R u18 Z1088 18)⟩⟩,⟨⟨Z176,Z1399,Z2753,Z4009⟩,⟨(R u90 Z497 90),Z1649,(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4139 u112 112)⟩,⟨Z817,Z2011,Z3560,Z817⟩,⟨(R Z1180 u95 95),(R (R u109 Z2325 109) u125 125),Z3831,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R u90 Z1432 90),Z2859,Z4034⟩,⟨Z554,(R u39 Z1752 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4167⟩,⟨Z938,Z2080,Z3619,Z938⟩,⟨Z1202,Z2375,Z3875,Z1202⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1495 u95 95) u125 125),(R u61 Z2931 61),Z4059⟩,⟨(R u15 Z630 15),(R u34 Z1815 34),Z3397,(R u15 Z630 15)⟩,⟨(R u18 Z986 18),(R u98 Z2160 98),Z3686,(R u18 Z986 18)⟩,⟨(R u90 Z1268 90),(R (R Z2619 u55 55) u59 59),Z3918,(R u90 Z1268 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1280,(R Z2645 u123 123),Z3926⟩,⟨(R (R Z348 u79 79) u103 103),Z1500,(R (R Z2959 u123 123) u125 125),Z4065⟩,⟨Z652,(R Z1850 u108 108),Z3458,Z652⟩,⟨(R Z1048 u53 53),Z2207,Z3721,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1364 u31 31) u59 59),(R u117 Z2729 117),Z3955⟩,⟨(R u1 Z426 1),(R u90 Z1539 90),Z3071,(R Z4115 u112 112)⟩,⟨Z720,(R u98 Z1937 98),Z3521,Z720⟩,⟨Z1129,(R u44 Z2242 44),Z3789,Z1129⟩⟩,⟨⟨(R u1 Z199 1),Z1404,(R u117 Z2781 117),Z4018⟩,⟨(R u15 Z518 15),(R (R Z1657 u95 95) u128 128),(R u61 Z3187 61),Z4149⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2020 39),Z3579,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1186,Z2341,Z3854,Z1186⟩⟩,⟨⟨Z275,(R u61 Z1454 61),(R (R Z2883 u55 55) u64 64),Z4042⟩,⟨Z592,Z1781,Z3324,Z592⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2103 109),Z3637,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2488,Z3902,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 (R u82 Z1323 82) 90),Z2654,Z3936⟩,⟨Z380,Z1508,Z2965,Z4073⟩,⟨(R u109 Z664 109),(R u117 (R u109 Z1886 109) 117),Z3464,(R u109 Z664 109)⟩,⟨(R u117 Z1069 117),(R (R Z2219 u108 108) u123 123),Z3756,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1381,(R u117 Z2739 117),Z3960⟩,⟨(R u65 Z446 65),Z1617,(R (R Z3119 u123 123) u128 128),Z4121⟩,⟨(R u15 Z735 15),(R u98 Z1948 98),Z3538,(R u15 Z735 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2307 109),Z3800,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1418 u26 26),(R (R Z2805 u86 86) u114 114),(R Z4025 u112 112)⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1669 1) 34),Z3223,Z4156⟩,⟨Z917,Z2028,Z3596,Z917⟩,⟨Z1191,Z2345,Z3864,Z1191⟩⟩,⟨⟨Z300,(R u61 Z1466 61),(R Z2906 u128 128),Z4048⟩,⟨(R Z615 u108 108),(R (R Z1798 u97 97) u103 103),Z3333,(R Z615 u108 108)⟩,⟨(R u18 Z972 18),Z2117,Z3644,(R u18 Z972 18)⟩,⟨Z1247,(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112),Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u90 (R u82 Z1331 82) 90),Z2679,Z3943⟩,⟨Z395,Z1516,Z2994,Z4078⟩,⟨Z681,(R u34 Z1911 34),Z3489,Z681⟩,⟨(R u18 Z1082 18),(R u44 Z2228 44),Z3763,(R u18 Z1082 18)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1392 u95 95) u123 123),(R (R u117 Z2750 117) u125 125),Z3987⟩,⟨(R u65 Z452 65),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 (R u61 Z3125 61) 63),(R Z4135 u112 112)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3543,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),(R u109 Z2317 109),Z3826,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1426,(R u127 (R u117 Z2843 117) 127),Z4031⟩,⟨Z546,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3227 u125 125) u128 128),Z4164⟩,⟨Z934,(R (R Z2058 u103 103) u112 112),Z3616,Z934⟩,⟨Z1199,(R u109 Z2363 109),Z3871,Z1199⟩⟩,⟨⟨(R u15 Z314 15),Z1479,Z2912,Z4054⟩,⟨(R u15 Z619 15),(R u34 Z1811 34),Z3341,(R u15 Z619 15)⟩,⟨(R u18 Z983 18),(R u34 Z2135 34),Z3680,(R u18 Z983 18)⟩,⟨(R u90 Z1264 90),Z2594,Z3915,(R u90 Z1264 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,(R (R Z2696 u84 84) u114 114),Z3947⟩,⟨Z406,(R u90 Z1532 90),Z3003,Z4095⟩,⟨Z701,(R u34 Z1922 34),Z3496,Z701⟩,⟨(R u18 Z1089 18),(R u44 Z2235 44),Z3773,(R u18 Z1089 18)⟩⟩,⟨⟨Z185,Z1400,Z2767,Z4011⟩,⟨Z498,(R Z1653 u95 95),Z3177,(R Z4140 u112 112)⟩,⟨Z820,(R u39 Z2013 39),Z3572,Z820⟩,⟨(R Z1181 u95 95),(R (R u109 Z2326 109) u125 125),Z3832,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1433 90),Z2875,Z4035⟩,⟨Z558,(R u39 Z1763 39),Z3317,Z558⟩,⟨Z960,(R Z2089 u45 45),Z3620,Z960⟩,⟨Z1216,(R Z2381 u112 112),Z3881,Z1216⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1496 u95 95) u125 125),Z2932,Z4061⟩,⟨(R u15 Z632 15),(R u98 Z1826 98),Z3412,(R u15 Z632 15)⟩,⟨Z1023,(R u98 Z2161 98),Z3688,Z1023⟩,⟨(R u90 Z1271 90),(R (R Z2620 u55 55) u59 59),Z3922,(R u90 Z1271 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 (R u82 Z1316 82) 90),(R Z2646 u123 123),Z3929⟩,⟨Z353,Z1502,(R (R Z2960 u123 123) u125 125),Z4068⟩,⟨(R u109 Z653 109),Z1852,Z3460,(R u109 Z653 109)⟩,⟨Z1063,Z2214,Z3722,Z1063⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1366 u31 31) u59 59),(R u117 Z2732 117),Z3957⟩,⟨(R u65 Z434 65),Z1542,(R u44 Z3091 44),Z4116⟩,⟨Z721,(R u98 Z1942 98),Z3524,Z721⟩,⟨(R Z1150 u31 31),(R u109 Z2303 109),Z3791,(R Z1150 u31 31)⟩⟩,⟨⟨(R u1 Z200 1),Z1411,(R u117 Z2782 117),Z4019⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1663 1) 34),(R Z3203 u64 64),Z4151⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2021 39),Z3582,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1187,Z2342,Z3858,Z1187⟩⟩,⟨⟨Z288,(R u61 Z1456 61),(R (R Z2884 u55 55) u64 64),Z4044⟩,⟨Z612,Z1792,Z3325,Z612⟩,⟨(R (R Z965 u81 81) u84 84),Z2106,Z3639,(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2513 u53 53),Z3903,(R (R Z1231 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨Z88,(R u90 (R u82 Z1325 82) 90),Z2671,Z3937⟩,⟨Z387,Z1510,(R Z2989 u26 26),Z4075⟩,⟨(R Z665 u79 79),(R u117 (R u109 Z1898 109) 117),Z3465,(R Z665 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2221 u108 108) u123 123),Z3758,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1388 u95 95),(R u117 Z2745 117),Z3981⟩,⟨(R u65 Z447 65),(R (R Z1628 u31 31) u64 64),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4122⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1950 98),Z3539,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2309 109),Z3813,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1421 90),(R u127 (R u117 Z2834 117) 127),Z4026⟩,⟨(R u15 Z531 15),(R u34 (R Z1729 u2 2) 34),(R (R Z3224 u125 125) u128 128),Z4157⟩,⟨Z922,Z2031,Z3613,Z922⟩,⟨Z1192,(R Z2354 u45 45),Z3866,Z1192⟩⟩,⟨⟨(R u15 Z308 15),(R u61 Z1467 61),(R Z2907 u128 128),Z4049⟩,⟨(R Z616 u108 108),Z1799,Z3335,(R Z616 u108 108)⟩,⟨(R u18 Z973 18),(R u44 (R u34 Z2119 34) 44),Z3661,(R u18 Z973 18)⟩,⟨Z1248,(R u34 (R u18 Z2557 18) 34),Z3910,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u90 (R u82 Z1332 82) 90),Z2681,Z3944⟩,⟨Z396,(R u90 Z1527 90),(R u90 Z2995 90),Z4081⟩,⟨(R Z692 u16 16),(R u34 Z1916 34),Z3491,(R Z692 u16 16)⟩,⟨(R u18 Z1083 18),(R u44 Z2229 44),Z3764,(R u18 Z1083 18)⟩⟩,⟨⟨Z172,(R (R Z1393 u95 95) u123 123),(R (R u117 Z2751 117) u125 125),Z3995⟩,⟨(R (R Z483 u2 2) u26 26),Z1643,(R u63 (R u61 Z3128 61) 63),(R Z4137 u112 112)⟩,⟨Z814,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3553,Z814⟩,⟨Z1178,(R u109 Z2320 109),Z3829,Z1178⟩⟩,⟨⟨(R u65 Z232 65),Z1427,(R u127 (R u117 Z2847 117) 127),Z4032⟩,⟨Z547,Z1746,(R Z3228 u125 125),Z4165⟩,⟨Z935,(R (R Z2059 u103 103) u112 112),Z3617,Z935⟩,⟨Z1200,(R u109 Z2364 109),Z3872,Z1200⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1481,(R u61 Z2929 61),(R Z4056 u112 112)⟩,⟨(R u15 Z620 15),(R u44 (R u34 Z1813 34) 44),Z3351,(R u15 Z620 15)⟩,⟨(R u18 Z984 18),(R u98 Z2148 98),Z3683,(R u18 Z984 18)⟩,⟨(R u90 Z1265 90),(R (R Z2615 u55 55) u59 59),Z3916,(R u90 Z1265 90)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1344,(R (R Z2697 u84 84) u114 114),Z3950⟩,⟨(R u1 Z417 1),(R u90 Z1533 90),(R u90 Z3004 90),Z4097⟩,⟨Z710,(R u34 Z1923 34),Z3498,Z710⟩,⟨(R u18 Z1093 18),(R u44 Z2236 44),Z3774,(R u18 Z1093 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1401,Z2768,Z4013⟩,⟨(R Z507 u66 66),(R (R Z1654 u95 95) u128 128),(R u61 Z3184 61),Z4141⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z2014 39),Z3575,(R (R Z825 u79 79) u112 112)⟩,⟨Z1182,(R (R u109 Z2327 109) u125 125),Z3847,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1436 90),(R (R Z2880 u55 55) u64 64),Z4036⟩,⟨(R Z560 u79 79),(R u39 Z1765 39),Z3318,(R Z560 u79 79)⟩,⟨Z961,(R u109 Z2091 109),Z3632,Z961⟩,⟨Z1217,(R u127 (R u109 Z2420 109) 127),Z3896,Z1217⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1497 u95 95) u125 125),Z2946,Z4062⟩,⟨(R Z643 u45 45),(R u98 Z1828 98),Z3441,(R Z643 u45 45)⟩,⟨Z1025,Z2170,Z3703,Z1025⟩,⟨Z1273,Z2633,Z3923,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
