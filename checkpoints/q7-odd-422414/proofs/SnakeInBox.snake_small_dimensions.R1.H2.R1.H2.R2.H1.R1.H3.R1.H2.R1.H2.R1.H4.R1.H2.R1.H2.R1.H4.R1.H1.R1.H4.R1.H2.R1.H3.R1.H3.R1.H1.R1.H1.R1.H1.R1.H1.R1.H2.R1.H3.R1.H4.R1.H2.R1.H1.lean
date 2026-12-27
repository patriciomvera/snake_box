import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133052584837166) (lf 90119) (lf 90119)) (lf 96218677297294) (lf 52232641470535) (lf 3514795)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 101717107974297) (lf 990912328639266970) (lf 3490127)) (node (lf 120407060603027) (lf 15638077641) (lf 1876195) (lf 3375481)) (node (lf 30239724216359) (lf 6510223439) (lf 202317387923504) (lf 13825704014))) (node (node (node (lf 109962438246537) (lf 14362820694) (lf 109962438246537) (lf 109962438246537)) (lf 1378131176212152338) (lf 1777753) (lf 3227941)) (node (lf 117108257235091) (lf 466993) (lf 121510733455517) (lf 3391835)) (node (lf 18144022454295) (lf 120410416455883) (lf 127558852821158) (lf 3408255)) (node (lf 1035927981128999074) (lf 1728595) (lf 133605831098546) (lf 13825064990))) (node (node (node (lf 25840603766799) (lf 15704342595) (lf 25840603766799) (lf 25840603766799)) (lf 12148170901) (lf 103972048137830297449857048) (lf 3309875)) (node (lf 47832446984199) (lf 1876181) (lf 6376054815) (lf 3359079)) (node (lf 6509830175) (lf 15906480331) (lf 1117020816129425576) (lf 123154966773776)) (node (lf 15637881001) (lf 133604958691475) (lf 66528305946681) (lf 548899))) (node (node (node (lf 26940249612303) (lf 126458199326806) (lf 26940249612303) (lf 26940249612303)) (lf 828762948696850582) (lf 1794139) (lf 3195205)) (node (lf 101715094446217) (lf 117661570236615) (lf 15101206689) (lf 3375473)) (node (lf 1368227) (lf 12322848423588720623630) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 15906250925) (lf 14832804051) (lf 208914994790492) (lf 15704809578)))) (node (node (node (node (lf 9518817198302440800262) (lf 113261912113206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719377) (lf 12617996333166656897046) (lf 3244303)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 136901614297241) (lf 1810525) (lf 3277139)) (node (lf 119857237680274) (lf 8560262142083443769480) (lf 1892455) (lf 3506553)) (node (lf 56628540203047) (lf 6510223433) (lf 63228563054643) (lf 1278053))) (node (node (node (lf 5033287691) (lf 1876154) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 66526963769431) (lf 3162407)) (node (lf 954862087519248530) (lf 175925618933792) (lf 1008927827197329612) (lf 3244381)) (node (lf 52229017165839) (lf 119860593524939) (lf 127008761233574) (lf 3539327)) (node (lf 3825606697) (lf 63228026216531) (lf 7852679253) (lf 827422))) (node (node (node (lf 43432789794827) (lf 119860592590926) (lf 43432789794827) (lf 43432789794827)) (lf 1098979476296319124) (lf 123709622509769) (lf 3473719)) (node (lf 118209782145171) (lf 56630151028807) (lf 53332555800657) (lf 3506535)) (node (lf 6509830161) (lf 14027432077) (lf 59930565173323) (lf 128652524994576)) (node (lf 1342097980609806346) (lf 133605361344659) (lf 1693419988130136120) (lf 14362001443))) (node (node (node (lf 97316511015049) (lf 123159932829786) (lf 97316511015049) (lf 97316511015049)) (lf 100617260679318) (lf 51133398212635) (lf 3342661)) (node (lf 6789122479188201341064) (lf 1646665) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 160535408869410) (lf 114912858267791) (lf 893035) (lf 15369175064)) (node (lf 26941189316623) (lf 16443449557) (lf 3162371) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 12214640694) (lf 1543626759) (lf 1543626759)) (lf 401425) (lf 119311441748119) (lf 3326235)) (node (node (lf 12013723795) (lf 16644874360) (lf 12013723795) (lf 12013723795)) (lf 1116994424494424216) (lf 6241869909) (lf 3424599)) (node (lf 121506572230797) (lf 58829979623499) (lf 56631493189671) (lf 3375485)) (node (lf 88859811084653856798556166) (lf 114912858316945) (lf 1666395090623021106) (lf 16241623154))) (node (node (node (lf 95118293082253) (lf 16644522104) (lf 95118293082253) (lf 95118293082253)) (lf 102816619585683) (lf 66526963769429) (lf 3309867)) (node (lf 47830836387863) (lf 811075) (lf 6510338139) (lf 3440993)) (node (lf 10551960966121102950414) (lf 5436448843) (lf 7047274537) (lf 10939924496)) (node (lf 11879653543) (lf 102157552558725185994768402) (lf 136905641320629) (lf 16241279006))) (node (node (node (lf 43433863536647) (lf 126457662455886) (lf 43433863536647) (lf 43433863536647)) (lf 31339772698647) (lf 119311441666201) (lf 3375425)) (node (lf 48930482233367) (lf 56630151012359) (lf 12986944728738600517664) (lf 3342697)) (node (lf 123705863905425) (lf 8707854109071898132620) (lf 1630362445917274154) (lf 10200793112)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 136905641238713) (lf 15033172003))) (node (node (node (lf 7674638256168252850316) (lf 128657491050586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8120639543) (lf 12765570287955625000986) (lf 3342663)) (node (lf 7969822190145161576584) (lf 5973352521) (lf 1053968771944571042) (lf 3391859)) (node (lf 1417385) (lf 114363102478478) (lf 130307833233580) (lf 136349643374616)) (node (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3260675) (lf 113261375242286)))) (node (node (node (node (lf 4764917767) (lf 133053121708086) (lf 4764917767) (lf 4764917767)) (lf 97318457409680) (lf 118761685926038) (lf 3490079)) (node (node (lf 14161436819) (lf 133056611369066) (lf 14161436819) (lf 14161436819)) (lf 12550815898) (lf 12839366271999406669900) (lf 3178841)) (node (lf 990879889489084564) (lf 58829979607051) (lf 1612345298024710182) (lf 3473789)) (node (lf 127005875314855) (lf 123709085556881) (lf 134156727894226) (lf 11677319198))) (node (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 53332287234073) (lf 3457327)) (node (lf 47832446984211) (lf 1745097) (lf 6376087639) (lf 3539297)) (node (lf 2214846489) (lf 7315529805) (lf 8121032745) (lf 9664225296)) (node (lf 12416589993) (lf 133605092925651) (lf 1103514964915290292) (lf 12214255651))) (node (node (node (lf 113811198713999) (lf 119861129461846) (lf 113811198713999) (lf 113811198713999)) (lf 1396146674501730326) (lf 123709622395033) (lf 3506497)) (node (lf 84628054252200188107210760) (lf 118211393167559) (lf 15101305049) (lf 3457387)) (node (lf 319523) (lf 44535523139599) (lf 130307900137643) (lf 100065759117336)) (node (lf 1053944578930204834) (lf 6241820755) (lf 7852630109) (lf 1876131))) (node (node (node (lf 1812111379) (lf 15369764960) (lf 1812111379) (lf 1812111379)) (lf 8120639529) (lf 121510733439131) (lf 3342667)) (node (lf 50029859659787) (lf 14564270279) (lf 827491) (lf 3277173)) (node (lf 1876141) (lf 53331750412365) (lf 7315529777) (lf 11678220334)) (node (lf 96218744414351) (lf 48934106587159) (lf 3350935) (lf 11677769774))))) (node (node (node (node (node (lf 155655) (lf 136351119769646) (lf 155655) (lf 155655)) (lf 1450033) (lf 52232641470487) (lf 3547567)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 136901614297269) (lf 120960977617050) (lf 3539279)) (node (lf 120409073885339) (lf 14027399305) (lf 1908965) (lf 3424633)) (node (lf 56628003282983) (lf 53331750412305) (lf 202317119488048) (lf 14362574934))) (node (node (node (lf 109962438312073) (lf 14631256154) (lf 109962438312073) (lf 109962438312073)) (lf 1378164161560985618) (lf 53332287348821) (lf 3260709)) (node (lf 99516339658901) (lf 466977) (lf 121510733389981) (lf 3440987)) (node (lf 18144022454287) (lf 129206509478091) (lf 1044962122311188646) (lf 3441023)) (node (lf 1384489) (lf 50033618231379) (lf 2007157) (lf 14362001438))) (node (node (node (lf 43432789811215) (lf 16241279043) (lf 43432789811215) (lf 43432789811215)) (lf 16443154611) (lf 123709622509781) (lf 3359031)) (node (lf 100615582834835) (lf 125358554317000) (lf 6375989279) (lf 3408231)) (node (lf 2214797329) (lf 13758980237) (lf 1049465172316979368) (lf 9664503824)) (node (lf 15637749897) (lf 133605361377491) (lf 66527500640313) (lf 1335363))) (node (node (node (lf 44532435656719) (lf 128657222615126) (lf 44532435656719) (lf 44532435656719)) (lf 101167352135846) (lf 52233044189259) (lf 3227973)) (node (lf 119307280490633) (lf 126457663258823) (lf 1013430876934635680) (lf 3408241)) (node (lf 1400995) (lf 12322848423588720590862) (lf 129758144315562) (lf 119856968712216)) (node (lf 15906218125) (lf 16443416787) (lf 3129438) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 401455) (lf 12617996333166656798742) (lf 3424537)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 136901614280857) (lf 53332555817045) (lf 3342675)) (node (lf 119859250954395) (lf 1663051) (lf 57731273482311) (lf 3539321)) (node (lf 56628003266567) (lf 6510223377) (lf 1666395641519816786) (lf 1876124))) (node (node (node (lf 2885902347) (lf 15436562534) (lf 2885902347) (lf 2885902347)) (lf 102816485367955) (lf 53332287348761) (lf 3309863)) (node (lf 1237015) (lf 581699) (lf 1008927827197329564) (lf 3162463)) (node (lf 17044242358287) (lf 128656686547147) (lf 1908841) (lf 83572547584016)) (node (lf 3288670217) (lf 50033618214931) (lf 8121131093) (lf 1875998))) (node (node (node (lf 43433863536651) (lf 123159127523406) (lf 43433863536651) (lf 43433863536651)) (lf 1499191) (lf 136904298930391) (lf 3522871)) (node (lf 100065759912082) (lf 56630687899719) (lf 53332555800609) (lf 3539303)) (node (lf 88521223381137) (lf 15906611405) (lf 58830516477995) (lf 133050571571216)) (node (lf 1342130965958639626) (lf 1089990970954121427) (lf 1693419987324829752) (lf 14362632278))) (node (node (node (lf 114908697043081) (lf 14630559834) (lf 114908697043081) (lf 114908697043081)) (lf 1515577) (lf 52232909905995) (lf 3162439)) (node (lf 7969714099905612644488) (lf 5436416071) (lf 106994141352965631956762658) (lf 3506545)) (node (lf 1384611) (lf 113813078204559) (lf 7315742797) (lf 126454038577176)) (node (lf 25841409253391) (lf 16443482325) (lf 3187075) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 15369420854) (lf 2617368583) (lf 2617368583)) (lf 97318524526737) (lf 119311441649815) (lf 3359007)) (node (node (lf 14161207443) (lf 128658296356966) (lf 14161207443) (lf 14161207443)) (lf 102816351084699) (lf 6241869901) (lf 3473751)) (node (lf 121506572181645) (lf 58829979639883) (lf 1612345848116297798) (lf 3391869)) (node (lf 88859811120682653817520134) (lf 123709085573321) (lf 134706483716307) (lf 16644276344))) (node (node (node (lf 112710479126669) (lf 13825065027) (lf 112710479126669) (lf 112710479126669)) (lf 133603213631667) (lf 53332287332377) (lf 3326251)) (node (lf 47832447000599) (lf 696393) (lf 6510338135) (lf 3473761)) (node (lf 10551960965571011592206) (lf 6241755211) (lf 66527500755017) (lf 95667175669776)) (node (lf 12416524455) (lf 102158438002440724053245970) (lf 134706483601589) (lf 16643981342))) (node (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 30239992635415) (lf 136903762043033) (lf 3408193)) (node (lf 48932092846103) (lf 98530627489893313900199942) (lf 12986944728738600452128) (lf 3359083)) (node (lf 123156108116120) (lf 1695823) (lf 1630361895557480490) (lf 10200834072)) (node (lf 129205167055019) (lf 1089990970954113170) (lf 16712016089) (lf 15033720928))) (node (node (node (lf 7674638256168252850312) (lf 133055537627226) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524279136297) (lf 12765570287955624935450) (lf 3162443)) (node (lf 7969822190145161560200) (lf 7047094345) (lf 1089997568963535010) (lf 3424627)) (node (lf 1482921) (lf 114363102445710) (lf 130307430383788) (lf 1277982)) (node (lf 1360112928808026126) (lf 1761367) (lf 3285391) (lf 117659421818926)))) (node (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 97318457376912) (lf 972895731106496662) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550750362) (lf 123709890978005) (lf 3211609)) (node (lf 990879889489084556) (lf 99739700883462732043010058) (lf 128108608643271) (lf 3539325)) (node (lf 127005875364007) (lf 123709085524113) (lf 134156727894194) (lf 12214255646))) (node (node (node (lf 17043571204107) (lf 827459) (lf 17043571204107) (lf 17043571204107)) (lf 8929043885775664726162) (lf 66526963769369) (lf 3522863)) (node (lf 30238650327047) (lf 1876169) (lf 6376087631) (lf 3162467)) (node (lf 53328528793625) (lf 7315628109) (lf 108807751456828358694338600) (lf 113259361976336)) (node (lf 11879653513) (lf 118211795902611) (lf 1117027413064843444) (lf 12215148598))) (node (node (node (lf 11678122127) (lf 123159664394326) (lf 11678122127) (lf 11678122127)) (lf 1396146124410372118) (lf 136904298930329) (lf 3522881)) (node (lf 101715094462613) (lf 127007486189767) (lf 15101305041) (lf 3506539)) (node (lf 352291) (lf 44535523106831) (lf 129207851638955) (lf 12483493912)) (node (lf 11879686315) (lf 6241853525) (lf 958573) (lf 15435874339))) (node (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 8120639513) (lf 121510733373595) (lf 3359055)) (node (lf 1270031589404983306) (lf 15638012103) (lf 860261) (lf 3309941)) (node (lf 1876149) (lf 5436465229) (lf 7047094321) (lf 12215091254)) (node (lf 96768768688294) (lf 52232775721031) (lf 3416479) (lf 15369355310))))) (node (node (node (node (node (lf 548875) (lf 12483739702) (lf 548875) (lf 548875)) (lf 3288719401) (lf 47834326425623) (lf 3383707)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 101717107875993) (lf 120960977551514) (lf 3244369)) (node (lf 120409073868947) (lf 15638143177) (lf 1941733) (lf 3449251)) (node (lf 56628540153895) (lf 5436465169) (lf 1990771) (lf 14631010394))) (node (node (node (lf 1812062219) (lf 15033909344) (lf 1812062219) (lf 1812062219)) (lf 102816619602099) (lf 66526426882133) (lf 3309861)) (node (lf 117108525703317) (lf 401441) (lf 123709890928797) (lf 3473755)) (node (lf 18144022421519) (lf 129207314784459) (lf 1044962122311188646) (lf 3473791)) (node (lf 3288670247) (lf 63227757764691) (lf 8121131123) (lf 14630469662))) (node (node (node (lf 43433863553039) (lf 16643981379) (lf 43433863553039) (lf 43433863553039)) (lf 12416622741) (lf 136903762043093) (lf 3408183)) (node (lf 118207768879251) (lf 1630279) (lf 105784551419033653416149022) (lf 3424615)) (node (lf 53328528744465) (lf 14832771277) (lf 1117020815994978472) (lf 15369109520)) (node (lf 1400875) (lf 120410953375891) (lf 1693419988130267224) (lf 13825064995))) (node (node (node (lf 44533509398543) (lf 133055269191766) (lf 44533509398543) (lf 44533509398543)) (lf 101167352135830) (lf 51133398278219) (lf 3260741)) (node (lf 119309428007061) (lf 126458200129735) (lf 1859683) (lf 3441009)) (node (lf 1466531) (lf 12322848423038629232654) (lf 129207784521898) (lf 123155503644696)) (node (lf 1433647) (lf 14295916693) (lf 2040033) (lf 16241680498)))) (node (node (node (node (lf 1327250) (lf 119858981978166) (lf 1327250) (lf 1327250)) (lf 3288719377) (lf 12617996332616565440534) (lf 3490073)) (node (node (lf 14161191059) (lf 16242221170) (lf 14161191059) (lf 14161191059)) (lf 136901614182553) (lf 53332555817037) (lf 3359063)) (node (lf 119859250946194) (lf 50033081294923) (lf 57731273482279) (lf 3187075)) (node (lf 56628540137479) (lf 101553310987325458780586000) (lf 1666395641519816754) (lf 15436316774))) (node (node (node (lf 5033385995) (lf 15704997994) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 66526426882121) (lf 3326247)) (node (lf 17044108140563) (lf 614467) (lf 1008927827197264028) (lf 3318163)) (node (lf 10551960966121102983190) (lf 128657491853515) (lf 8121032807) (lf 10470162448)) (node (lf 7046832169) (lf 63227757748243) (lf 13724918087124272316500) (lf 15435874334))) (node (node (node (lf 25840603750407) (lf 13825253454) (lf 25840603750407) (lf 25840603750407)) (lf 31339772796967) (lf 123709622509721) (lf 3211577)) (node (lf 117657945956498) (lf 56630687948871) (lf 53332287299617) (lf 3211625)) (node (lf 123705863938201) (lf 14832738445) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 102816082665643) (lf 981902380739747986) (lf 16712114393) (lf 14630469667))) (node (node (node (lf 6493974569610265067656) (lf 15369715802) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825655849) (lf 50033349713947) (lf 3211591)) (node (lf 7969822190145161576596) (lf 5973286983) (lf 106994141370980030466244642) (lf 3539313)) (node (lf 1417379) (lf 114363102478534) (lf 893005) (lf 128653061865496)) (node (lf 1360113478899417126) (lf 14832803989) (lf 3195139) (lf 12483674158)))) (node (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 97318524493969) (lf 118211661586583) (lf 3440927)) (node (node (lf 12013756563) (lf 133056342933606) (lf 12013756563) (lf 12013756563)) (lf 102816283967642) (lf 6510321749) (lf 3490135)) (node (lf 720662262378037388) (lf 50033081278475) (lf 1612345848116297766) (lf 3416479)) (node (lf 100617059377319) (lf 114912858284177) (lf 134706483585203) (lf 286750))) (node (node (node (lf 112161729937549) (lf 14362001475) (lf 112161729937549) (lf 112161729937549)) (lf 133602945163411) (lf 66526426865689) (lf 3359023)) (node (lf 30238650327059) (lf 11953940565911115726914) (lf 6510338127) (lf 3490145)) (node (lf 1318945) (lf 7315497035) (lf 66527500754985) (lf 100065222246416)) (node (lf 11342766217) (lf 102158438020455122562727954) (lf 1117027414004498644) (lf 11677319203))) (node (node (node (lf 81605370651179753903570950) (lf 133054732320846) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1396146674501828646) (lf 123709622493337) (lf 3440961)) (node (lf 48932092911641) (lf 98531217785703672605851654) (lf 12986944728738332016672) (lf 3391851)) (node (lf 123156108116112) (lf 44535523139655) (lf 130307900334283) (lf 10939990040)) (node (lf 837765199746654370) (lf 1744981) (lf 16712016057) (lf 1876003))) (node (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3195211)) (node (lf 1269787) (lf 7047159881) (lf 1089999767986790562) (lf 3506547)) (node (lf 1876137) (lf 113813011087502) (lf 7315726417) (lf 1277987)) (node (lf 97318524510375) (lf 52232775721043) (lf 3293443) (lf 119858445107246)))) (node (node (node (node (lf 92919001391241) (lf 1523779) (lf 92919001391241) (lf 92919001391241)) (lf 1466419) (lf 118761685827734) (lf 3178789)) (node (node (lf 86321931657363) (lf 136355683172466) (lf 86321931657363) (lf 86321931657363)) (lf 102816283967642) (lf 123709890977997) (lf 3342681)) (node (lf 990878240020267148) (lf 99740291179273090748661770) (lf 127008828350631) (lf 3359103)) (node (lf 819750800968704162) (lf 1008921229322191048) (lf 134156727763122) (lf 1523742))) (node (node (node (lf 17043571204103) (lf 1876035) (lf 17043571204103) (lf 17043571204103)) (lf 8929061900174174208146) (lf 103971162662587912732344344) (lf 3162419)) (node (lf 47830836371463) (lf 1745101) (lf 6376087583) (lf 3309923)) (node (lf 2214846481) (lf 14027432139) (lf 136904835915977) (lf 117657408552976)) (node (lf 15637815465) (lf 133605361361107) (lf 2039929) (lf 1523747))) (node (node (node (lf 13825851535) (lf 14362124374) (lf 13825851535) (lf 13825851535)) (lf 101717107957911) (lf 136903761928345) (lf 3547567)) (node (lf 101715094462601) (lf 127008023060679) (lf 15101272273) (lf 3539307)) (node (lf 417827) (lf 43435743043599) (lf 129758144512202) (lf 10201096216)) (node (lf 15906218155) (lf 7852466261) (lf 958557) (lf 15436374118))) (node (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 66524279021593) (lf 120410684874907) (lf 3440975)) (node (lf 1270064574753816586) (lf 13490512009) (lf 893029) (lf 3342709)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 202317388120144) (lf 1523868)) (node (lf 96768768688270) (lf 52232775720983) (lf 3449251) (lf 126455514972206))))) (node (node (node (node (node (lf 548883) (lf 12214362166) (lf 548883) (lf 548883)) (lf 3288719401) (lf 12617996333166656897094) (lf 3211535)) (node (node (lf 10134659219) (lf 15704342629) (lf 10134659219) (lf 10134659219)) (lf 136901614297257) (lf 120410617757850) (lf 3162451)) (node (lf 102265051635858) (lf 15638012041) (lf 2007269) (lf 3473785)) (node (lf 30239724199943) (lf 6510223437) (lf 64329148424243) (lf 15033663584))) (node (node (node (lf 2885804043) (lf 1523813) (lf 2885804043) (lf 2885804043)) (lf 100617462112403) (lf 53332287348809) (lf 3326245)) (node (lf 954862087250813074) (lf 3825606689) (lf 123709890863261) (lf 3490139)) (node (lf 52229017165847) (lf 129207314800843) (lf 127558852591782) (lf 3506559)) (node (lf 3825541159) (lf 63228026200147) (lf 66528306159701) (lf 15033171998))) (node (node (node (lf 25840603750411) (lf 117661569302606) (lf 25840603750411) (lf 25840603750411)) (lf 16443187381) (lf 119311441764505) (lf 3424567)) (node (lf 118209782161559) (lf 47834058006599) (lf 1843297) (lf 3457383)) (node (lf 6509830169) (lf 15906513101) (lf 1925227) (lf 126453501706256)) (node (lf 58827026554891) (lf 133605092909203) (lf 1693419988130267192) (lf 13825761358))) (node (node (node (lf 97316511015053) (lf 136353804124246) (lf 97316511015053) (lf 97316511015053)) (lf 101167352037526) (lf 51133398278171) (lf 3293509)) (node (lf 119309428007049) (lf 126458200178887) (lf 63229100089443) (lf 3457393)) (node (lf 1859747) (lf 114912858300615) (lf 1941613) (lf 10201374744)) (node (lf 26941189349415) (lf 14832836821) (lf 2031840) (lf 16643981347)))) (node (node (node (node (lf 1006706695) (lf 123157516910646) (lf 1006706695) (lf 1006706695)) (lf 401449) (lf 119311441748167) (lf 3244315)) (node (node (lf 10403111059) (lf 16643981413) (lf 10403111059) (lf 10403111059)) (lf 1116994424628740264) (lf 6510321755) (lf 3408215)) (node (lf 121506572230805) (lf 58829174317131) (lf 57731273252903) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 123709085573325) (lf 1666395641519685682) (lf 15704752234))) (node (node (node (lf 5033517067) (lf 16241868914) (lf 5033517067) (lf 5033517067)) (lf 133602810945683) (lf 66526426882073) (lf 3162411)) (node (lf 30238650343447) (lf 680003) (lf 995415378645057692) (lf 3375457)) (node (lf 10551960966121102983182) (lf 1679437) (lf 7047274569) (lf 9663922192)) (node (lf 7046897705) (lf 63228026183699) (lf 136905641320661) (lf 15704342558))) (node (node (node (lf 43432789794823) (lf 15369617486) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796951) (lf 136903762043081) (lf 3350935)) (node (lf 117659959222418) (lf 47834057990151) (lf 12986944728738600517712) (lf 3309929)) (node (lf 123705863938193) (lf 15906480269) (lf 1630362445917470762) (lf 10470227992)) (node (lf 129204361732267) (lf 1089988771796639890) (lf 16712114361) (lf 14631067738))) (node (node (node (lf 7674566190327676371080) (lf 126458467762266) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825655833) (lf 12765570287955625001034) (lf 3293511)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 133606435250403) (lf 3359091)) (node (lf 1482915) (lf 936862535504150670) (lf 130307900154029) (lf 133051108442136)) (node (lf 1360113478899417102) (lf 16443416725) (lf 3227907) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 128655075131446) (lf 2617434119) (lf 2617434119)) (lf 97318457409704) (lf 118761685926086) (lf 3473695)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 12550815914) (lf 6510321741) (lf 3539287)) (node (lf 8117288054694580748428) (lf 58829174300683) (lf 1612345848116068390) (lf 3441021)) (node (lf 127005338443943) (lf 123709085573265) (lf 133605898215603) (lf 1335326))) (node (node (node (lf 112161730035853) (lf 14630469699) (lf 112161730035853) (lf 112161730035853)) (lf 133603213598867) (lf 66526963769417) (lf 3440943)) (node (lf 47830836371475) (lf 1679561) (lf 6510338079) (lf 3514795)) (node (lf 18144022437905) (lf 6241787981) (lf 8121032777) (lf 12483428368)) (node (lf 15637749927) (lf 120410953392339) (lf 1117027414004498612) (lf 11678277678))) (node (node (node (lf 81605370723237347941498886) (lf 136353267253326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1396146674501828630) (lf 136903762026649) (lf 3473729)) (node (lf 84628054252200188107210772) (lf 98531217821732469624815622) (lf 123709890961617) (lf 3441003)) (node (lf 1335331) (lf 52232238784587) (lf 130307900334251) (lf 95667712540696)) (node (lf 1053937981860438178) (lf 5973385299) (lf 1121530463204868280) (lf 1335397))) (node (node (node (lf 1204243) (lf 15033213024) (lf 1204243) (lf 1204243)) (lf 3825541145) (lf 121510733439179) (lf 3244363)) (node (lf 50029859659795) (lf 14027399367) (lf 1876069) (lf 3539315)) (node (lf 1482925) (lf 1712209) (lf 7315726385) (lf 1335452)) (node (lf 97318524477583) (lf 48934106587207) (lf 3326211) (lf 123156980039726)))) (node (node (node (node (lf 110511187435657) (lf 13825949774) (lf 110511187435657) (lf 110511187435657)) (lf 63225610002451) (lf 118211594469526) (lf 3195173)) (node (lf 99516071190675) (lf 102816283967642) (lf 123709890977949) (lf 3359067)) (node (lf 990879889489035404) (lf 99740291233316286277107722) (lf 127558852821190) (lf 3383707)) (node (lf 1035923583082487970) (lf 941365585509941392) (lf 1099011914909499570) (lf 548894))) (node (node (node (lf 43431850270727) (lf 15435874371) (lf 43431850270727) (lf 43431850270727)) (lf 12416622771) (lf 103972048106303450790821912) (lf 3277107)) (node (lf 47832447049751) (lf 1876173) (lf 6376054863) (lf 3342691)) (node (lf 53328528793617) (lf 14832738507) (lf 136904835915945) (lf 119856431841296)) (node (lf 12416524425) (lf 120410819158163) (lf 66528306077785) (lf 1523875))) (node (node (node (lf 1187857) (lf 15369683030) (lf 1187857) (lf 1187857)) (lf 100617327796375) (lf 9150562459341049888920) (lf 3178821)) (node (lf 119307280507017) (lf 127008023109831) (lf 15101272225) (lf 3285391)) (node (lf 811043) (lf 12322848423588720623686) (lf 129758144512170) (lf 113259898847256)) (node (lf 11879686285) (lf 14564368595) (lf 893021) (lf 15704342563))) (node (node (node (lf 5570224147) (lf 133055940280416) (lf 5570224147) (lf 5570224147)) (lf 11511308765289750265880) (lf 120960977617098) (lf 3457359)) (node (lf 102814874558611) (lf 14564335817) (lf 958565) (lf 3252619)) (node (lf 1368103) (lf 5436465225) (lf 202317388120112) (lf 1278019)) (node (lf 96768768655502) (lf 48934106488855) (lf 3482023) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cca44fc3c3082d 0xd7a450c2110416 0x1062451c381096a 0x1452452c2650b2a) (w 0xb0a453c15902be 0xbdc1b848a985fe 0x22842c148ab86ea 0x22be02081ee915b)) (q (w 0x184a458c71f0d81 0x1c1431b46138e3e 0x22d638f86509167 0xdc245bc08f0531) (w 0x22ee02c88b98722 0x1b1c2e385ff0e0d 0x196e301865a917b 0x180432c48bf8552))) (q (q (w 0xa62460c6190552 0x1c1438148c381ea 0x1b92463c655118b 0xaa2464c7030e0a) (w 0x13bc28f48cb8422 0x233e22882c2919b 0x135231ac71f0c69 0x1712468c141096e)) (q (w 0x184c35748d38a5a 0x235e39385e291ab 0x236e30c88d98c02 0x1c742f148dd8262) (w 0x238638088df8c0a 0x1aba471c71f0e01 0x235446848e58e3e 0x23a638f871c91cf)))) (q (q (q (w 0x23b62f188eb8d5e 0x22c438048ef89aa 0x14b4469851311e3 0x199c356862491e7) (w 0x172247ac2b502d2 0x231c15448f791c2 0x17fc36348c78b92 0x99247dc51911f3)) (q (w 0x239c09648fd8366 0x23fe47088d291cf 0x1c02480c2350019 0x238c321490391d2) (w 0x2416193847e91c7 0x1452483c8e10b8d 0x6dc2a24909917a 0x24361e1847e9217))) (q (q (w 0xdcc487c33d1151 0x244e38f86e09223 0x14b42f185830e3a 0xe441ca82c2922b) (w 0x246647688d0922f 0x246e061823504c9 0x168448ec51d04d1 0x1804384491f846a)) (q (w 0xdd445582e49243 0x2496301861a9247 0x7b2493c1d30401 0x71414d49298312) (w 0x24b611982649257 0xa5a497c6350dc1 0x82c15449318466 0x178c30187289267))))) (q (q (q (q (w 0x18e43748616926b 0x24e625985e2926f 0x101a49dc2c506e5 0x74c3ce493d858a) (w 0x25060bf8268927f 0x1c8c2f149438a32 0x251e36285fd128b 0x22b2488c91106e9)) (q (w 0x12dc3d248ad8a5a 0x12f43d349498962 0x1d024a4c94910d2 0x160a4a5c141027a) (w 0xaa426a894d8b86 0x253e32886af0dc2 0x25460b282370019 0x18f24a9c39706e5))) (q (q (w 0x9c412a463d8e1a 0x255e12385ba92ab 0x81e10385390afd 0x25662be89130d81) (w 0x256e2e588c90afd 0x4c24aec5690a5a 0x8e24afc13b015e 0xf7c4874961847e)) (q (w 0x258e37f8662921f 0x126624c82b50d52 0x32354c19b0a41 0x1adc35a49658f96) (w 0x19fa32cc65912cf 0x1adc34049698dd2 0x17f62fe86468d03 0x1e924b5c8d509a5)))) (q (q (q (w 0x404006496d8972 0x1a7e38f869e92df 0x25c63df896f1045 0x3fc3e7c7cf0019) (w 0x324b8c9710206 0x1efc00649738fa6 0x25de2fc866892eb 0xb0a4bcc627056a)) (q (w 0xb7c1b6497b8726 0x25ee24e897a92fb 0x233a49ac9350c95 0x12fc42c48cf888e) (w 0x17fc31c497f8976 0x260e1c782c29303 0x26163d084c1108d 0x261426184bf0f45))) (q (q (w 0x1f663ec800c930b 0x1c7c32149878586 0x262e47182589313 0x1a42490c9210b91) (w 0x263e30a898d8e0a 0x1c7c34649918816 0x18562fe86149327 0x1c923ddc7bb0019)) (q (w 0x18e62f186390dd2 0x180c31d499583e2 0x18ee49086948c07 0x2486405827110cd) (w 0x206a4cbc19b04d1 0x2666407880b0852 0x18624cdc7150e25 0x22d434646018c02)))))) (q (q (q (q (q (w 0x203c13888808c33 0x26761448264916b 0x188c11185f30c7d 0x217c3e5817c8be7) (w 0x267e32f82b48f97 0x17e60b485f90c4d 0x189e26084b30f4d 0x268628085070b35)) (q (w 0x10624d1c6350d5d 0x59413449a5878a 0x74c2b149a782c2 0x26ae04a800c9353) (w 0x134a4d6c4ef0abd 0x1c7c33d49af8966 0x1a824d9c6af1363 0x26de34789b58e2a))) (q (q (w 0xdca4dcc4ef0b41 0x162428c49bb85b2 0x26fe4b48616937b 0x1fca323c8b30c8d) (w 0xdca459c7990982 0x130442f49c180b6 0x130c3cc49c38f56 0x25b43d149c58fe2)) (q (w 0x130425e885892db 0x66c293496d92da 0x27260cd8200938f 0x272e3d984bd10e9) (w 0x215a4e6c52d0a2d 0x219a4e7c7b30986 0x4c24e8c7b30982 0x1edc00649d39182)))) (q (q (q (w 0x269e4d3800c93ab 0x2241f6810f0151 0x1f1e3e3800c821f 0x189c42d84b70f45) (w 0x21ec25b87ac8c4f 0x276627387ae93af 0x139c43e49db8f62 0x277e12080a893bb)) (q (w 0x27863d584b710f1 0x1f4e3e984b70f2d 0x278e28085070b31 0x27960f889370261) (w 0xc8c0e7856f0ac1 0x111c1dd84188ac3 0x27a60b0819e93cf 0x992393c6b70e4d))) (q (q (w 0x1b9a4f5c0c30462 0x10a440149ed8bfe 0x1c7c36949ef8fe6 0x15fa4f9c70113e3) (w 0x1c1437949f5925e 0xdd419e832c8de7 0x244c36949f786e6 0x27ee4f985c693f3)) (q (w 0xa3a4fec71f0ddd 0xcaa4ffc17102ee 0x28062418487067e 0x280e406818910dd) (w 0x1912502c9fd0dc1 0xa5a503c6f10e2a 0x1c042e54a09843a 0x28361bb83729417))))) (q (q (q (q (w 0x7ca507c23f0531 0x1c342f44a118c8e 0x5a4004861d1427 0x171a50bc1c7142b) (w 0x169c2e44a198a56 0x28762d287b29437 0x95a50fc7150de1 0x95a503c58d140e)) (q (w 0x1c0432285c907fa 0x1bbc37886050bf6 0x95c47185c887fb 0xff42c7840307ea) (w 0x1bc438a86c287fb 0x17ee138889a8807 0x9860bf821d04c1 0x17a62f585e90011))) (q (q (w 0x17ae30286d30a9d 0x172a369c5a50b1d 0x762378c25911c6 0x9c43b848e383b6) (w 0x9c43f54a2184de 0x28962b4854c9447 0x1462513c3270ab9 0x14042794a298312)) (q (w 0x17fc32444f382ce 0xff62d283fc9457 0x282a516c2710551 0x14b42e54a0b8a5a) (w 0x19ee489867a945f 0x1e822ffc5ff0cad 0x1e9a489c4b5096e 0x244e489884b0986)))) (q (q (q (w 0xaa42ffc5ff0dcd 0x12dc3b24a318b02 0x12dc3cd4a338ea2 0x27d40f74a35901e) (w 0x4141e2848693eb 0x1f4e3e9800c946f 0x1fdc51cc4b70f31 0x28f608284829477)) (q (w 0x28fe43e84b70f5d 0x7f236cc6e90db1 0x28ac3634a418362 0x1b5638a86d49457) (w 0x24bc0f746458c8a 0x148e0bf8522925f 0x197c343c70d0d0d 0x19ce38686729487))) (q (q (w 0x291615a831b0cbe 0x121a4bdc49b12f5 0xa7c3df4a47864e 0x1b823dfc00d02c6) (w 0x110c1614a499326 0x292e20f841905b2 0x107c20c82f905c5 0x293e16c841c949b)) (q (w 0x91c1484a518892 0x29561e1848694a7 0x1b1252bc5690b01 0x23f44f44a598e0a) (w 0x296e16f837491fb 0xb0a52ec49d0909 0x127423f4a5f893a 0x298e1f382c294c3))))))) (q (q (q (q (q (q (w 0x120a532c33f0905 0x243c20e4a67811e 0x110c22482c2921f 0x96432381ec94d3) (w 0xa460b882908c8f 0x139c30286ef0b15 0x1bbe1f082c28c0b 0x1722535c49b14bd)) (q (w 0x862536c5a5085e 0x105a10cc21b02e2 0x28ac12c421b86ce 0x1b642a84a2b8a2e) (w 0x29c60ce852094df 0x16024c1c3931305 0x26040f7492f925e 0x29d647e826894e7))) (q (q (w 0x197a3aac7550019 0x284e15a80091426 0x166a0b5c16b0019 0x8cc1344a7789ca) (w 0x212425c884694f3 0x12fc3f9497f92fe 0x12e43fa4a7b8fe2 0x14042784a7d8fe6)) (q (w 0x1fc425a87f689e3 0x2a0617c82e094ff 0x12ae25582bd0959 0x1baa256c38b09a9) (w 0xf0c20c4a838d6e 0x2a1e1f58598950b 0xdb2544c3bd0906 0x1fc44c18a8b864e)))) (q (q (q (w 0x1fec27787fd059a 0x10439a4a8d858a 0x17ce2f98168951f 0x121a548c0c90019) (w 0x2c40964a6594ca 0x8cc2d04a938982 0x2a5e28e84f2952b 0x23da54cc22704c9)) (q (w 0x23b42684a9b8b4a 0x2a7e4da8720953b 0x123c550c5e308de 0xc545094aa38962) (w 0xbdc2934aa5861a 0x13bc2cc4aa78602 0x2aae195847e9553 0x185612b86150261))) (q (q (w 0x1a12556c2fd0045 0x258e1c682b512c6 0x2abe1d583a31425 0x14642898531031d) (w 0x2ace39285e29563 0x11541614ab58dd2 0x23643534ab788b2 0x2ae6121829691b3)) (q (w 0x2aee16183b70651 0x11ca55ec2df083d 0x29041004abf891e 0x2b0639085e29483) (w 0x1a9c2c586b70de9 0x170c34e84408deb 0x160c154864f05ea 0x1f44004820b0bee))))) (q (q (q (q (w 0x2b0e2ef85808883 0xf6c22083971142 0xdd41bb82c5080e 0x11c4156830b06e2) (w 0x1b84350869108ea 0x1c7c38a87050ca2 0x178c38e87210e46 0xe4023804d016e)) (q (w 0xea40978a93025a 0x82220c8db01ea 0x3ac0dfc0ed037e 0x13741cb84e1014a) (w 0xdc445587791306 0x2ac46c84750616 0x2a4c09680390eae 0x1fec3fb88db025e))) (q (q (w 0x110607a83a90882 0xc742fb864f0cf1 0x9ec2e54ac58012 0x23842e54ac78eae) (w 0x2a0e54186b491c3 0x15fa564c3211171 0x5a42988acb841e 0xad433386ad0c4a)) (q (w 0x1b8438885e107ba 0x2b3e119859a959b 0x2b4629783890af9 0x83c2bf81af0551) (w 0x25e2569c6e10ca2 0x2b4c268816907ba 0x1abc3fc87b50fde 0x1e624bcc389070e)))) (q (q (q (w 0x25e42f04ad38282 0x2b2a4bcca390e22 0x25e42694acb8a72 0x15124bcc6af1472) (w 0x8742ce4a398b5e 0x24d649a825695ab 0xd9456bcab50cfd 0x2b562d18ad495b3)) (q (w 0x15f246dc8db0259 0x26440964adb8702 0x4ec3cc4991817e 0x2b7e1be84d495bb) (w 0x27a2570c48f1539 0x1c545604ae38362 0x4ec3ab47138e26 0x2b9e08e877895cb))) (q (q (w 0x1c9e2f187270d29 0x1c4c2f04ae98816 0x2bae0a08a9c8e27 0x1d5a334c6690569) (w 0x2a4420c4aed81da 0x144a548c7b707d2 0x2bbe2968947928e 0x1d5a578c799097a)) (q (w 0x8cc3f64af3818e 0x2a46548859d15eb 0x2bde258814115c1 0x2be620c80910019) (w 0x2bee2d784450b3a 0x1c0457eca230b8d 0x139428986c10e3e 0x15cc29681dd0aca)))))) (q (q (q (q (q (w 0x168c1f48417058a 0x2bfe3fe82bd0ff6 0x14b428988f10b95 0x239432148f18ffa) (w 0x2bc09d825709a2 0x12c410e848f0f32 0x1084223875704ea 0x2c0657f859d0fd6)) (q (w 0xdc4357837709a5 0x185432180390e3e 0x1fac511814104ae 0x10640558799091e) (w 0x167410e84b11602 0x1edc57d880315fe 0x95a30ac7f51522 0x1b1c37486491446))) (q (q (w 0x1ff43f5852d0a26 0x256428946438156 0x105c162864292b3 0x18543fb8a691496) (w 0x16642ce84e5043a 0x2a4457d880315fe 0x185615e87fb0f6e 0x2372321caf70f31)) (q (w 0xe43cc80bf0282 0x1fdc48087eb0fe6 0x1edc2d7859d0bca 0x1b9a548c2e506ea) (w 0x2ad62be86e7956a 0xddc54888030a5a 0x185453e82e506da 0x2b8230ac7fd0ace)))) (q (q (q (w 0x1fdc3ab84bb028e 0x105c2108a69088e 0x25e2548c2bd0ff6 0x50424785e311d2) (w 0x23a625d85670f32 0x123c38e88e5099d 0x17943fb48e58bc6 0x1a52474c8e915ef)) (q (w 0x2fc5744afb8d6e 0x2bbe57787fc95d3 0x2c062cc8aff89ca 0x7742b284e5128d) (w 0xaf43fd85730a5a 0x200c16687f10976 0xb8c54887f311d2 0x1ff43fa86150fe2))) (q (q (w 0x1edc4b787788c2b 0x185630a848711d3 0x2b9a4b7c8ff0ff9 0x342b9809503c6) (w 0x168415e87fb0f6e 0x15542cc83eb07de 0x23242be46158c2a 0x19743254a9191a6)) (q (w 0x2cc13a89349607 0x2b7656e8a9c960b 0x175a583c757091e 0x23b42674b098512) (w 0x138a586c3771617 0x288c4834b0f82a2 0x2c4614b87ec920f 0x28e429089010339))))) (q (q (q (q (w 0x96a51cc4ef02e2 0x28e42b94b139606 0x16843db87fb057a 0x185630a84ef0b32) (w 0x1cca51cc2e3082d 0x18409a820300e2 0x168c38940618072 0x2540458ae6962b)) (q (w 0x2b32573c7b7001a 0x1abc37084cf15a2 0x1fbc2f1871d0e3e 0x2c5e3fe87f90f6a) (w 0x2c5a58cc421082d 0xdb258bc7f10702 0x2c542ce4b1b85ca 0xd3c1a5856715ce))) (q (q (w 0x1854161848f0962 0xe042c04b158ff6 0x2c7e4a881d4963b 0x200a590c4bd0f31) (w 0x159427285e515e2 0x2bc63fe87b7163e 0x1c7c380826315f9 0x5cc289819f0d82)) (q (w 0x200c4ab85bb0a5a 0x16842d184e50bca 0xdb41628af10b3a 0x67e3fe87fb0f6e) (w 0x16ea360c0b10f31 0x2bc63fd82430bca 0x108416684190fe5 0x1c0436285cb0a26)))) (q (q (q (w 0x1c8c055871f0e0a 0x288c2f189350e3a 0x200c57a852d0fd6 0x2bc42cc84e50bca) (w 0x1fc425d87fd043a 0x15bc58a87f7033e 0x1fec1618341068e 0x168c4834af18c2a)) (q (w 0x27a413149078a5a 0x255c2dd8173120e 0x2bc42ce85e51006 0xd040cf87f10976) (w 0xb0c3fe856f068e 0x2c543fb87fb0c2a 0x98c0b989e8833f 0x2bc623f87f4920f))) (q (q (w 0xb0c1a58341033e 0x15920cfc7fb0c2a 0x67c27785a1163e 0x185416183410ade) (w 0x320cfc7fb0f6e 0x2c5c3db8b1b078e 0x134a30ac19f0ace 0x123c30a4afd95a6)) (q (w 0x2c56258832f068e 0x7742b285971621 0x67c3fd8b150ae6 0x29242034b158fee) (w 0x29261c082cd0afa 0x4d407a81190ef1 0x2c7e1d08aa2962f 0x1fdc58a830b033e)))))))) (q (q (q (q (q (q (q (w 0x16040308362962b 0x1abc370867d09aa 0x1a34348871f0e0a 0x1861c084b3080e) (w 0x75433ec1030ef1 0x12143db85930aca 0xb0c1a0856f0696 0x2c543fa87fb077a)) (q (w 0x2fc0964b23833e 0x197430d8799164b 0x18542f184cb0e52 0x121407a84b30fd6) (w 0x1fc416680610696 0xd3c1a0832f1636 0xf0c3f987fd068e 0xb0c2b383a10fee))) (q (q (w 0x67c58a87f5077a 0x10845918b090ff6 0x2564295842b0eae 0x199c35686bd09da) (w 0x1842138423056a 0x16142a387ef0742 0xe0416687f90f6a 0xcbc1a78b1b0fe2)) (q (w 0xb0c3fb8341068e 0xf0c3f987fb077a 0x1ff40cf8b150fea 0x2c6c3f840618ace) (w 0x200c4f7852d1492 0x12cc1a0834700c2 0xf0c1de87f30586 0x1fec3fb8b150fea)))) (q (q (q (w 0x1ff40cf83a10ace 0x1856393840680c3 0x238230dc5e500c1 0x1d5a524c7eb04ea) (w 0x228413d8b1582a2 0x1b84380857f0b96 0x2c9e0a787789647 0x197a594c3c713a9)) (q (w 0x13b415a86bb0e1a 0x234c289837f0b56 0x1b8438086c90afa 0x1a3434a871f0d6e) (w 0x1a36166852d080e 0xe1435e84ed12b1 0x54433387330d5a 0x10bc27182b50eae))) (q (q (w 0x1a34210842d084a 0x2c6c3f88a7b059a 0xd2c1a38b290fe6 0x1ed43f7832f0682) (w 0x159c2a385850ff2 0x14b4030819f0742 0x1a363fe861b1006 0x43421782331491)) (q (w 0x1de40a6811d0eae 0x14b458d85550b36 0x1fcc1f183e50782 0x186c40183b914fa) (w 0x78c1de84e30ffa 0xb0c1ef83e10ae6 0x1fec3468061033e 0x101c4c98b2283c7))))) (q (q (q (q (w 0x1a560a687788aab 0x264e21789598eae 0x78c3f882cd0aaa 0x29f43f9852d09c6) (w 0xf7c1f083bd0772 0x200c34687fb0586 0xe843fe80610c36 0x2ad2030c567033e)) (q (w 0x1842b3852d06ee 0xb0c1de83b914fa 0x200c0cf87fb0d1a 0x144a030c7fd0c36) (w 0x54439941e38a5a 0x186e57587988aab 0x1592346c09304c9 0x7542b24a498616))) (q (q (w 0x2bae16183410ade 0x14fc595c1990a41 0x16c4114859a965b 0x1fd41e4800c965f) (w 0x198e33182b49663 0x14ac599c2e10a3d 0x147c4858528966b 0x2cde594819e9217)) (q (w 0x25c59cc0990531 0x1edc1e68aeb1677 0x13bc59b8461033e 0x32030c0610ff6) (w 0x67c3db80610782 0x1860cf87b71662 0xdc401c88dd0f31 0x1e620cfc377099a)))) (q (q (q (w 0x1edc00680c515ca 0x1c7c357819f09a6 0x12c424785e30e3a 0x108420c80ab0646) (w 0x12c4472419f8c86 0x28e421087f10702 0x67e3fd82c3033e 0xc9423f84a30ef1)) (q (w 0xb0c0cf86438fea 0x106a0cfcaf70ff6 0x50426948e5858a 0x178c38e871f0d5e) (w 0x52435789ae95cb 0xe4438e87330e3e 0xc8c58d85e306ee 0x10324d7c7f30966))) (q (q (w 0x6345578aa50172 0x1ab435e84ed0a32 0x108c18a82b50cce 0x19fc26788a3084e) (w 0x1ba435786910d8a 0x1c8c392871f0e0a 0xe0416684b30e3a 0x26bc3f88aeb8bc6)) (q (w 0x151c3fc87b50fde 0x1ff43fd82c3065e 0x123c3f984b30fd6 0x190e3fd82c30c86) (w 0x260c598c3231635 0x190c57b4b378586 0x2982321c19f0b0a 0x2cfe3fa8b3d864a)))))) (q (q (q (q (q (w 0x13b455880130a31 0x199c35686bd0c56 0xd8c2138423056a 0x1abc362867f099e) (w 0x1c9438f87050dd2 0x1ed43f7871d0e46 0xe0416684b30ff2 0x2d060db85429563)) (q (w 0x26bc3f88ab10bc5 0x1ff419785470b0a 0x123c3f984b30496 0x2ac449c87f2935f) (w 0x12241a28b1b0fe2 0x26bc3fa832508fe 0xb0c19785470b0a 0x1ff40cf87f30ff6))) (q (q (w 0x67e57b86430496 0x1ed43f78aeb0fd5 0xe4402d46438ff2 0xb1420b891106da) (w 0x1c8c38286c50a26 0x157427287fb0bc6 0x1843fd82c30646 0x1fdc401852d0962)) (q (w 0x16740bb85ba9273 0x34082809503aa 0x158c49c87f514ca 0xb0c03087b70646) (w 0x199c15a49398ff6 0x144c35682c90ccf 0x16640b484e50c4a 0x160c2d185ab0352)))) (q (q (q (w 0x1b2437588d30b96 0x133c35a86b70e12 0x11fa35ac3810a5a 0x122424787f5064a) (w 0x29fc51c84210d6a 0x1fbc3fb89390fe2 0xcbc3fe87f90f6a 0x67c40187fb0586)) (q (w 0x24e613d87568e13 0x1fd24d7c4bd0bc5 0x1c943cc89af14c2 0xb1428986c70dd2) (w 0xe3c2ae836d09ca 0x1b1e3fe852d0646 0x9d44d789030b95 0x298627285989207))) (q (q (w 0x16642d082430b75 0x200c13d88f09563 0x23c63fd8ab109ca 0x63c15a89770c59) (w 0x172c28a85ab04fa 0x1c1438086c511a6 0x26bc38e87230e3e 0x1ed43f787991206)) (q (w 0x1394401852d0ff2 0xb2416887fb1562 0x1d5c59f87fd11e2 0x1fc451c8421089a) (w 0xcbc03087090d8e 0x67c40187fb0586 0xc8c5868b1a831f 0x27bc24786b50fe2))))) (q (q (q (q (w 0xcbc3fc87b50fde 0x1fcc25c87fd1006 0x1fc4166894684fb 0x12e413e87f7166e) (w 0x1ff4401852d0586 0x1fec0cf8ab109ca 0x1ad213ec18f0fe6 0x1fdc3f88a7b13de)) (q (w 0x12241a2849d1636 0x9f43fa832508fe 0x1fe43da87ef031e 0x1fec161832f0ffa) (w 0x1e620c7c19f1006 0x108430d419f9232 0x18b647684d284fb 0x19fc3748617025d))) (q (q (w 0xed452182b48d6b 0x1c262228af88d8f 0x1adc35348f18f6e 0x1c7c3578afc8d4f) (w 0xddc24785e30e3a 0x1fdc2308a7d1636 0x228c18686429207 0x8cc48187f1059a)) (q (w 0x123c2a385850fda 0x1c94374867f0fee 0x29f43fe87f30bc6 0x15d4566464388c2) (w 0x109c1fb83870a26 0x1c7c3578a9d09a6 0x1c8c38286c50e3a 0xc2c2378ad30bc6)))) (q (q (q (w 0x1c8438a86a10c86 0x1fbc3fb848f0bc6 0x118453e87f90f6a 0x23c42f287fd0fe6) (w 0x16bc2ce859909ca 0xa4c3f64643831e 0x1a862b184870527 0x1fc41668ad71145)) (q (w 0x1674350830b064e 0x1c243f984b30b5e 0x190c3fa85e50fee 0x16743fe80610f6e) (w 0x95a321c18f0b5e 0x2941f84709817e 0x1c562218a3887e3 0x172a390ca7f14f6))) (q (q (w 0x1fac511825707fe 0x1974380864b15ea 0x178c38e87290e3e 0x8743fe8aef0a5a) (w 0x1fcc32188030c97 0x19762cc84e50b3a 0x1782478c3290ab9 0xad4481c56d0926)) (q (w 0x1c7c38687110cbe 0x13b4216871d0d76 0x1fbc325896f0bc6 0x151c2c287f90f6a) (w 0x288c0bf82628c97 0x1b142e3851504d6 0x1c8c38f87050e02 0x168427285e30e3a))))))) (q (q (q (q (q (q (w 0x200c1ea852d0c96 0x63c2d187fd0c86 0x134458b8abe8c97 0x197e24786b10d46) (w 0x192e3f9864b0cb9 0xb1457c8aff0b41 0x1edc22186a3882e 0x1ac63218803031e)) (q (w 0x1c762ce87b715f1 0x1c7421088cf160d 0x1fdc0c782bd0ff6 0x2bca358c64b0d62) (w 0x1a8a38fca2304f6 0x63c3db86b107d2 0x192e32586431006 0x24143f882cd1601))) (q (q (w 0x1b1a351c7fd0936 0xd7c03f853306f2 0x19fc20584070a26 0x1c1437486910d8a) (w 0x178c16687230e4a 0x1fbc350830b0d23 0x1fd41ea85850ff2 0xe142aa84e28d43)) (q (w 0x2b5c1af455586ee 0x138c59387328d63 0xb343588377070a 0x1fbc34846b18ffa) (w 0x63c1ea85850ff2 0x1ff418586431006 0xa4c2af46918c96 0x27bc34884e50b42)))) (q (q (q (w 0xc2c3f886b10fee 0xfac23f8483120a 0x190c0c780610cba 0xa4e3f9864b0fea) (w 0x13943fb86a10fe1 0x16642ce86a3120a 0xa4c21083e907ce 0x63c3fe80610fe6)) (q (w 0x192c3fa86431006 0x190e4828a388527 0x120a32ec4430936 0x28e41f3869191d2) (w 0x24141f3871c8d43 0x192c3fa82930d42 0xfac32146a1831e 0x1fd414986a107d2))) (q (q (w 0x1fda149c18f0c96 0x29f425989050936 0x2c843fa46438fe6 0x1c84321865d0c97) (w 0x197645e85128c87 0x28ea350c5a309ca 0x63e0c782930c86 0x134a149c2cd15dd)) (q (w 0x190e24789af11d6 0x1a8e2f18a9f08e1 0x200a358c49b1209 0xb341af46c595de) (w 0x1c7616688a28d8f 0x8d40b8854514e1 0x16bc4a8800d03aa 0x1fec3db85a10b32))))) (q (q (q (q (w 0x1c842f28ab08e43 0x63c4d684ef0ff6 0x26ac544472180c2 0xaf419485a10f6e) (w 0x17244808a228e47 0x27bc32f87050e06 0x16642d185a10f6e 0x105a32fc4b11006)) (q (w 0x1fd432f870385be 0xfac2d78723064e 0xc2c2cc83e907de 0x63c03084ef0aba) (w 0x168232fc7210fee 0xb0c19f834315ce 0x13bc2ae87fb0cbe 0x4ba0c7c061031e))) (q (q (w 0xb141b1465f8086 0x2ac374841d0cfe 0x19fe2f188dd0e4a 0x1b12374c26f0551) (w 0xf044ea46c58bca 0x1c860c787fb0586 0x13c2391c08b13bd 0x59411e44f182ce)) (q (w 0x6760b0819c847b 0x16e22dac5070b69 0x59c27a45b98a0e 0x8ee0b2823a89eb) (w 0x7620eac16303a9 0x58c0eb41d982c6 0x6860b081a083af 0x8e22dbc5070b6d)))) (q (q (q (w 0x141c4ab423982ca 0x16ee28385ba8e4b 0x150a2a0c5030a81 0x140c2a245438a06) (w 0x15ce28285728a8b 0x25822b8c5050ae1 0x58c47147b782ca 0xb5e15582d6917b)) (q (w 0xc7218fc2ad063d 0xab418d431d855a 0x72e0ad81ca8637 0x16b229dc4fb0a75) (w 0x57411145ad89fe 0x8860ae82208447 0xec21dac2af0769 0xabc1d943b1855e))) (q (q (w 0x7260ad81c88767 0x6420c9c1590325 0xaac16a419182b2 0xb4e15582d285ab) (w 0x13a2275c15f09d5 0x57c27644e982be 0x238e25b895e89db 0x2afa475c0c513cd)) (q (w 0xab456249018962 0x251e0ad8a169233 0x2b824abc2ad1549 0xabc557495f8962) (w 0x239e25b88e692c3 0x22321c4b70c85 0x17dc00445f58bea 0x17b62f680088bef)))))) (q (q (q (q (q (w 0x222f7c5ef0011 0x18740b440098be2 0x187630f81688be3 0x5a230fc62102d1) (w 0x18940b446218c46 0x188e33082b482d3 0x131215ac6650569 0x1ca42f144c58d56)) (q (w 0x182e382860a8bc7 0x1aea306c6b70c19 0x1c3433546258e1a 0x18a638686288cc3) (w 0x1312317c70d0c5d 0x1c3c33a44c58e1a 0x17b638785ec8ccb 0x188a30ec70f0c39))) (q (q (w 0x1bfc2f746238e1e 0x187e37f861e8bdf 0x22331c6ff0cc5 0x1b7c31040098dbe) (w 0xad636f82b48c43 0x17d2335c6ad0cdd 0x1ab433345f58d5a 0x184632786108ccf)) (q (w 0x17da319c64f0c65 0x58400645f78c9e 0x5be0b7800c82c3 0x320b3c1670019) (w 0x58c006415782ae 0x5960b2800c82c7 0x320b6c16d0019 0x1f5c006464f8f86)))) (q (q (q (w 0x19d63cb800c8cdf 0x32355c7dd0019 0x1ddc00646ad8fca 0x1aee3f4800c8d6f) (w 0x3236fc7e10019 0x2c0be400d8e62 0x5f615884ea8017 0x13b2274c2b109d1)) (q (w 0x13e40be44eb8562 0x13a627c84e882fb 0x13d2275c4f909d5 0x130459244ed8a02) (w 0x1bfe2608ae889eb 0x1c1621684250ccd 0x263435e870d880e 0x200c577894509d6))) (q (q (w 0x16143f787f90bca 0x1c8419783a10a8e 0x2cdc3f882cd031e 0x1ff43fd8a7d0fe6) (w 0x22b2387c721057a 0x29a394c3770732 0x1de40a6811d0482 0xcfc23a84e301ea)) (q (w 0x165c2ae830b0686 0x29e59082bd0742 0x2b32398c4a70ef1 0x172c2e385db0bba) (w 0xb14164841d0e3e 0x29c2cd84e515de 0xcbc3da87ef0ff2 0x2b044da88df0a5a))))) (q (q (q (q (w 0x27b43948945118a 0x1ff41e38b211566 0x10842268ac68eef 0x1f0e162836c8f2f) (w 0x1fc4272832315de 0x1e5c05387770b36 0x1ca42968945118a 0x2b044da8ab313da)) (q (w 0x29e1e38b210ffa 0x171c38f88a51445 0x1e5c05385a30e4a 0x200c2968945118a) (w 0x18415e87fd0bca 0x1c3c390818f1642 0x4ac1b240a78fea 0x26344b48475081a))) (q (q (w 0x2b044a28ab3136a 0x157427286c48e1f 0x15745468a7b064a 0xf0c19287f3166e) (w 0x63c03087fb014e 0x58a053c721057a 0x592362c2c30782 0x25c0b047218132)) (q (w 0x15140ea82990a42 0x166c2dd817302ee 0x1b1415e85e50e42 0x13bc4d6818f0ff6) (w 0x1b1a053c0a700c2 0x15a42be46c58626 0x29c3ff852d0d8f 0x1eda3bbc5e51006)))) (q (q (q (w 0xa842e3425d84ba 0x27b4380857f0f2f 0x2c843dbcab311be 0x200c2d1852d0ad2) (w 0x1ff427885e50b32 0x1f5e05387ff0fea 0x1ff455989ed0eed 0x2c54450477786ee)) (q (w 0x27b4591857f085e 0x1ddc55988df09c6 0x179440185690a5a 0xee41ef87f314fa) (w 0x1ffc3fe87d707c2 0x1dde3fd82c3014e 0x2a242d0809502c9 0xb0c3bb87d7877a))) (q (q (w 0x1dde05384f10ff6 0x1f761e680990b35 0xaa23f0c2f111e9 0x24c53a47e584f6) (w 0x229604b82988fd3 0x11c24bbc8df0ca1 0x230e56089b51186 0x19024d5c6e70b01)) (q (w 0x5fc13346418bea 0x145c1358a230e3e 0x19a417882eb0b96 0x83c04c85f9079a) (w 0x16ac2be857f0b36 0x1b8438088f90b46 0x1fe446f8ab30f6e 0x2c8429687b50fde))))))))) (q (q (q (q (q (q (q (q (w 0x17944018ab10ad2 0x1ff427887fb0fea 0xcbc15e80a70ffe 0x1b0420449af8eee) (w 0x29ec37349df8e4e 0x5a24f3c38f0e52 0x2c8c2bf8705041e 0x1fbc3fc88df0dc2)) (q (w 0xc8458d4a178f6a 0x138c21084069477 0xb3446b8a1715f6 0x279c51d87f114f6) (w 0xe841e1852d0fe6 0x179455888030ad2 0xaf419789af093a 0x1ff427887fb0eee))) (q (q (w 0x95a3bbc0a70ffe 0xf8454349af9606 0x166c1f185a093cf 0x1ad635a83649487) (w 0x2aca538c32d06d9 0x29fe3ff8a250db2 0x12ec1dc8aab0fe9 0x29f253dc7f114f6)) (q (w 0x1de253ec3bd0772 0x14ac3db4a87894a 0x13942cc8b330b46 0x1ffc2b4880314fe) (w 0x14ac12f8520951b 0x2ac49a87b70fd6 0x290c2cc85a3043a 0x106438f8a7f09ca)))) (q (q (q (w 0x2aac3fa8313151a 0x2a1c2b485e51006 0x1ddc3fd82c30fe2 0x29fa12fc0a70ffe) (w 0x1c3c3cc4a9f89ca 0xc4c54f890b058a 0xef41dc87f50fe6 0x1fc42f287fb0742)) (q (w 0x2a9605387ff0eee 0x1fd422183131519 0x2a1c5528aab04be 0x1ddc05387ff0fe2) (w 0x97e2f287fb0586 0xe5c546c8a10b01 0x2dc2fb4aa586ee 0x1e640988aaf817a))) (q (q (w 0x285c01c85370cd2 0xc2c188831906e2 0xf543da87ef0ff2 0x235c30085e51006) (w 0x15a446f86e1154a 0x14e42fc4a17826a 0x166435f85a30f6e 0x1ed43fc84e502fa)) (q (w 0x285c5784abf8b0a 0x138c55f8a7f0616 0x1fcc46f86e1154a 0x2a1c40185090e06) (w 0x285e2f287ff0ad2 0x102c3cc80bd12c1 0x14dc0178311080e 0x172c2a787f5058a))))) (q (q (q (q (w 0x263436c847f06da 0x2514559830b0e02 0x9ec2728a7f11be 0xfa43f987570b32) (w 0x108422184dd08aa 0x1ed43fc8a87142e 0x1ffc2b485e51006 0x153c0e28b10942f)) (q (w 0x15a4562c4e50b2e 0x2b1e3ff8ab30db2 0x242c1628993080d 0x263455284e3158e) (w 0x1fcc46f89450dc2 0xe841f083b907be 0xb0c3bb825f142e 0x15a42f288030ff6))) (q (q (w 0x29ea12fc0a70ffe 0x110c3814993950e 0x97c53e89931166 0x1fec1618777014e) (w 0xd7c162890a84bf 0x235c53f868109ca 0xb1c50949938ff6 0x14dc47a4a17859e)) (q (w 0x298253ec53914f7 0x13944854a618742 0x27c41af854d058a 0x22842c086e11362) (w 0x28c2563c3770732 0x1ccc450827b070a 0x4d40a6814f0eae 0x2b1c39884e30ef2)))) (q (q (q (w 0xc4c2f288030ad2 0x1ffc12f87770ff6 0x25dc1544a31814e 0x1d5c450827b158f) (w 0x2b5e3bc814d029e 0x138c570c1351006 0x1fc41c785e50e62 0x2cd2398c25f1462)) (q (w 0x25442ce4a3189ca 0x11942f085a30fda 0xdb416284070742 0x2b9e18583130fe2) (w 0x2ac448583a11279 0x2b9c5128ae989ca 0x235c36a899b15f6 0x15a43fd87f31582))) (q (q (w 0xc4c4be87f095cf 0x103c4854aeb8616 0x1fec53f84e5157e 0x200c3ff85690a12) (w 0x137457387ff15d6 0x97c15e87770bca 0x29c3ff87310842 0x2afe2fb868a8e63)) (q (w 0xb14295817f0a4d 0x29de10e8a7695cf 0x22844d5c5691355 0x29c3ff83770732) (w 0xbc18d4aeb84be 0xb14562890a95df 0x1fec23f83a1080e 0x2ba453f4ac58ad2)))))) (q (q (q (q (q (w 0x1fcc3fd8ac50616 0x235c57d8ac10daa 0x25642714ac58ffe 0x1fcc5628421085e) (w 0x1fd424e82bd0eee 0x2bac401825f0e62 0xc2c54f4777814e 0x1ddc1e1847f1562)) (q (w 0x127415e80a70ff6 0x29e12f87310fea 0x11fa398c3a10905 0x17940534777867a) (w 0x25661e3841e814f 0xf0c23f83211389 0x29c325849d1166 0xebc4ab40a784be))) (q (q (w 0x12ec238847304bf 0x2b16162835e875f 0x2a1e3fd8a870585 0x2ba62be867b06bd) (w 0x230c50f821d0b1d 0x18641544aeb9582 0x10bc13d80b10812 0x53445087570f32)) (q (w 0x2ba230cc135029e 0x159c2b981dd1492 0x13cc29682cd11e2 0x1c32524c7f10ffa) (w 0x13a448586bd058a 0x287c57d858b09ca 0x1c362848ac111ae 0x237c38687111205)))) (q (q (q (w 0x1fbc3fc87fb1492 0x16941d4854708c2 0xddc40180a71002 0x292605281189207) (w 0x2ba6154827b0eae 0x2ba2578c5670ab9 0x131c3cc813d0882 0x25dc27183970e66)) (q (w 0x240c1cb88a10ef2 0x2a1c3fd82c309c6 0x110640180a71002 0x1104481c6190ef1) (w 0x29c40088030752 0x119456284168883 0x7745884ac58742 0x87427288f10ae6))) (q (q (w 0x2ba6230858f0b16 0x1c7c2b68a7d0b8d 0xe8456284190bc2 0x1c4450f868115d2) (w 0x237c56088d70e02 0x1ed43f787f90fe2 0x16943fd82c307aa 0x138c1bb80a71002)) (q (w 0x7742b94a7d950e 0x1574579c565158b 0x1c0c1b384f315eb 0x9ec5764af7882e) (w 0x1e62576c26b0e3e 0x2bb44bb82a9027a 0x1ccc4508af707ca 0xb0c2718a7d072e))))) (q (q (q (q (w 0x11043f98a870ff6 0x2b5a220c803014e 0x200c2208a7d826a 0x2b5e055841c8883) (w 0x264a576cb330ff9 0x1ff43f889938626 0x1edc370852d154a 0x2a1c271837711be)) (q (w 0x200c05388010b4a 0x2b8422087ff0ad2 0x2a9613d8a9a8883 0x11543ab842113bd) (w 0xb0c22187f30752 0x110405388010ff6 0x277e16389568883 0x199c3674ae1859e))) (q (q (w 0x162c51885c48d9f 0x2bde19384849463 0x139c46989f31449 0x23c4ea49f38b4a) (w 0x2c062418af98832 0x23c0b04b07876e 0x9ac511826504c6 0x16341fb821d1536)) (q (w 0x1ff448584e50b16 0xc2c1af82c5059a 0x16943fd847f0906 0x235c34089450de6) (w 0xefc4ea4a239006 0xb0c3f88a23161b 0x1ff2511c3770ff6 0x13b453f890b09ce)))) (q (q (q (w 0x241418583670ffe 0x2c3440087fb08fe 0x20043fd82c31446 0x1fd454384e3014e) (w 0xe844814a238882 0x2c1c3f98a230d22 0x200c54387fb0586 0x1a42481c4410fea)) (q (w 0x11043fa890307be 0x110654387fb0586 0x1a463258b071165 0x110434884431165) (w 0x110654387fb0586 0x2b1a348c56d11e9 0xb52481c27b0286 0x1212511c5f70ce2))) (q (q (w 0x1102543c30b01ea 0xc2c23f4b118bca 0x1a04206835f0742 0x2c564a288d7131a) (w 0x106258bc32715e9 0x17fc2c14b218742 0x2643f445ff8552 0x22843f287568fd3)) (q (w 0x1f960a78135029a 0x3d4591c21d0531 0x1bd637a846e964b 0x251437988c51461) (w 0xc4c5504a3192de 0xb5e00a82d69543 0x2bf2585c3811615 0x235c4b38b278702))))))) (q (q (q (q (q (q (w 0x2cde1d0846e966b 0xb5a13ec27d0fed 0x188c1b0835f0cda 0x171a59fc4370992) (w 0x2d0e29c85830352 0x105a5a2c5690bc1 0x228c23782c50742 0x105c04983d0968f)) (q (w 0x13942c64b49883a 0x2d36276851e9697 0xd7a5a7c2dd0a3d 0x2ac216bc36105ae) (w 0x13bc2ae4b5189de 0x67e1c0819e96a7 0x10725aac48f1669 0xccc1af4b57818e))) (q (q (w 0x442fb4b59866e 0x2d6e1b1835f0052 0xed25aec2c50a3d 0x2d7e203840b00fe) (w 0x1fc1da8b5b0d15 0xb1c5b0c4070816 0xba415a4b6386fa 0x2d7c1d08689031e)) (q (w 0x20043f787f9080e 0xb0c1de818e856b 0x8745a546898ff6 0x2d0c53d85c49697) (w 0x27b44a288c50b4a 0x4044ea4a7b9566 0x67e4f7819e96cb 0x16342c580850761)))) (q (q (q (w 0xc944678af88763 0x2be63fd847f0906 0x11fc5b3c3c513a9 0xd7c014831e96d3) (w 0x2d94241431f86c6 0x2d963bc84890786 0x2d94400838114f5 0x1fbc3fc8497092a)) (q (w 0x2d543fa88030f6a 0xc2c5b44b6b833e 0xfcc3f787f9167e 0x2be259fc4890862) (w 0x2cfc27387ff16ce 0x1fd4244843b0eae 0x1bcc34083b1092e 0x267c343894511ae))) (q (q (w 0x1fbc3fc84970b4a 0x2be6218843707e6 0x153259fc2c50839 0x67a5b6c33b0666) (w 0x200c5b58b5515f2 0x2c061e18b0095f3 0x10845808af91001 0x1fd4244819f16d6)) (q (w 0x17e4368419f96aa 0x2dae192868895f3 0x13425b7c2dd082d 0xae40c74b718cb2) (w 0x2afa5b9c7fb16a2 0x162c2c683b1010a 0x67e0cf8b34810b 0x15ca59ac5a51689))))) (q (q (q (q (w 0x159403081dd056e 0x14825bac4ef16a6 0x23c25bbc52905f6 0x2de62778b53067e) (w 0x95a4b5c96b0259 0x19441544b7b843a 0x121404b83ce96fb 0x12741928b3d16ff)) (q (w 0x1ca42714b81857a 0x28c438684210ffa 0xcbc30c8ab313da 0x1fbc3fc87fb1622) (w 0x16940cf87f706a6 0x1fd41d485471006 0x1bcc57446198fe6 0xd4c30c82b7128a))) (q (q (w 0x1fcc3fa83a90b4a 0x1ff230cc7791006 0xe8455842938526 0x28c61858b368e1b) (w 0x1c3259bcb7516e6 0x2f44ab470d89ca 0x2e0e166840696e7 0x1edc295852d15d9)) (q (w 0x16943ff84ed0ad2 0x122430c4aed9002 0x2e043fa83a915d6 0x1fcc1a98b1115da) (w 0x200c40085a50fda 0x2a6a30cc19f0fee 0x108422c89399272 0xc2c1fb835e95db)))) (q (q (q (w 0xe841d2847f14f6 0x147c2b684e50b16 0x22b445087fd0b02 0xddc1cd830105ee) (w 0x1fdc3da87ef0ff2 0x251437987f3033e 0x2acc4f688d70d02 0x2a9253dc8030b4a)) (q (w 0x29ec2714aa5885e 0x2a943ab869515da 0x67c3fb88030fe6 0x2e1624f877894f7) (w 0x67c3fb880114f6 0xe6c5464a7b8c32 0x1ffc2aa84e30ad2 0xea45758ae90912))) (q (q (w 0x1d5c34a8a7b0fea 0x186415b8aed154a 0x200c1a988010b4a 0x1fb43f9819f0fee) (w 0x2acc4f689450de6 0x29fc312817c8aab 0x2cdc3ff83130be2 0x172c29685390ffa)) (q (w 0x108422c875704f6 0x231440187b50ff2 0x161456089b5128a 0x18660cf87f7014e) (w 0x1ff234ac5690ffd 0x2a7c28f4a7b919a 0x14b418587fd119a 0x9ec47485cb090a)))))) (q (q (q (q (q (w 0x116417c83050eae 0x1a52546c0a70842 0x22843fe8581119a 0xe6c18082f7115a) (w 0x23da34ac0a706ee 0x1fd413d86190bba 0x108422c8a8d0eae 0x2514462880309c6)) (q (w 0x17760cf87f7014e 0xc4c550870d1449 0x15ca30ccac10daa 0x1594478870d83a2) (w 0x2cdc149832909ca 0x127c3fa86190ffe 0xd4c3fd84890ef2 0x2b044da87f31006))) (q (q (w 0x29c15c82b70fda 0xa4e0cf87f70aaa 0x1774546c7e50ef1 0x200c2aa86950526) (w 0x178c32d819f0fee 0x2baa149cab313da 0x138a2aac5a50752 0x15722eec3050602)) (q (w 0x15f2386c5650e1a 0x121254fc37b0ada 0x162a474c32511d2 0x1ff41d0851f09ca) (w 0xe6c17b88ad082e 0x29a42ee84e306ee 0x27b454688e90882 0x2514559865b0de6)))) (q (q (q (w 0x1fdc14987fb0bc6 0x200c40085a5033e 0x108422689388bbb 0x121418582d6915b) (w 0x1fb40b481030cd6 0x14b429c853706ee 0x2a343db84e30ef2 0x196c34088ad0ad2)) (q (w 0x17743ff85e311ae 0xa4c1f987b50ff2 0x20042d2819f0fee 0x67c3fb8b851006) (w 0x11b423283ae8bbb 0x14dc2c5803f074e 0x160c272836306be 0x1ccc450855d058a))) (q (q (w 0xe641a3833d1692 0x20043da87f9057a 0x2d2201fc3770fea 0x1ffa1d7c2b905ee) (w 0x1ca401f87fd1326 0x138c1bb83af1622 0x26d434089ed151a 0x2acc456865b0de6)) (q (w 0x178c4a28ac111ae 0x16940cf87f70526 0x17743fa88031002 0xae416e8b48807f) (w 0xebc27988f0875f 0x1de42b384a70882 0x266c59a85e10ffe 0xfc2448ac1115a))))) (q (q (q (q (w 0xd4c40085a50bba 0x67c3fb82931006 0x11063738694807f 0x200c2208a7d09c5) (w 0xa4c01f80a70892 0x2bfa220c19f0fee 0x227c55882c505ba 0xae440187fb0786)) (q (w 0x10622eec0a70892 0x176c56646959652 0x1a5438f85cb0b8e 0x2cdc3fe852d153e) (w 0x23144da89ed0ffe 0x2b0455988df0c32 0x1fbc3fc87fb128a 0xae424482e90f6a))) (q (q (w 0x112440185dd0fea 0xa4c01f8441014e 0x2c8201fc19f0fee 0x13a42c5419f8156) (w 0xcae19584848527 0x2a2220c23304c5 0x177607880f3010e 0x186625184a10585)) (q (w 0x15742b2834b1589 0xc7c339899e8d2b 0x109c16683330dcf 0x1c7e1ed83810e3a) (w 0x125c367c6cf0a75 0x13540d682f5092a 0x259c2be858109a6 0x1ca655988d713da)))) (q (q (q (w 0x148249cc67b0b01 0x8fc11e4993833a 0x103253ec26904ce 0xb0a546c3ad016e) (w 0x134a552c44f088a 0xd8c09284d50e3e 0x25a42a382cd162a 0xe0446b89671566)) (q (w 0xb145b38416958b 0x1d5c09d84d495d3 0x162a576c4530842 0x19cc274831f07ee) (w 0x109c2ec899f0c4a 0x15b446884d30846 0x1ca4379896912ce 0xe044a28ab311ae))) (q (q (w 0x14f428f4aff8282 0x228c16182c5162b 0x2c862ae830b064a 0x176459084e50109) (w 0x12402784d3092a 0x1bcc4b489670ace 0x2acc46b87290cfe 0xe0428485bd128a)) (q (w 0x19fe29e8b4e810b 0x1fe43fd8b070109 0x1e6440087b50fde 0x1fcc3fb803f0fea) (w 0x2144748aa4810b 0x1fec0a08aff0fe6 0x20042de87ef0ff2 0x1fd42a387990fee)))))))) (q (q (q (q (q (q (q (w 0x133a042c03f0a12 0x2cca474c4950846 0xb0a57fc51f05f2 0x2b12583c45d08ae) (w 0x2b163fa87ef0ff2 0x2ba61858ae906bd 0x19a4590c5310bf1 0x1fbc3fc8ad10afa)) (q (w 0x2ba42ae4b378f6a 0x125424b8b370ace 0x27b44b4814109a6 0xe0446b89671566) (w 0x2b143f9838115da 0x1fd43cc87f7007e 0x1ff446b896709e6 0xd144544085810a))) (q (q (w 0x122457248a987ce 0x1e6404287f70702 0x2b165bf847e810b 0x1fbc3fc81410e51) (w 0x1b3a394c5090b7a 0x160417a86cf835a 0x4042414ae98afa 0xe042b4872895db)) (q (w 0x17e25a7c7ff007e 0x17825bfc7b50ff2 0x2dfc33484950b52 0xc3c568857d0a62) (w 0x1fe453f83810ad2 0x1c4437084e70fde 0x2d3c3fe87ff11be 0x2143cc87f71002)))) (q (q (q (w 0xa6c04a823a810b 0x17dc33c430f852e 0xd8c18f8049009e 0x7225a7c2cd151a) (w 0x2e162f88b7f8c5e 0x2e1e4a286f30b15 0x2145c4c5e5007d 0x2e2e02189d2810b)) (q (w 0x9a2578c30b15e1 0x2d540424b8d8462 0x7407840858fee 0xae415e8b10971f) (w 0x2165c480849723 0x97a5c4c4e50abd 0xea45c1425f874e 0x103c0c74b838e4e))) (q (q (w 0x233427782f915fe 0x8cc0e8829695ff 0x14f45b58b749727 0x2e561e485a096d7) (w 0x26c64d8869f168d 0xace2d682b30a75 0xa625a3c3450585 0x123c5854b978466)) (q (w 0x2b725ccc4210fee 0xfc229875716ca 0x2e643fa84210fee 0x13942ae4add810a) (w 0x101c34988f90a26 0xc945a987fd059a 0x63c03086890742 0xe0436340618fea))))) (q (q (q (q (w 0x1ffc46f86e10d13 0x1fdc295830500c2 0x1fcc0428b990842 0x12545b0406195ba) (w 0x235c585868115f6 0x1d5a349c381059a 0xe840c7845d0d82 0x117621084070816)) (q (w 0x1b062d8822d0b39 0x1ff4166872708b9 0x21401f835315fe 0x1860308add0fe6) (w 0x160424b8b630d9d 0x1a243498b0b11d2 0x1b8435783810ad2 0x235c57d868111be))) (q (q (w 0x186e30d87f688bb 0x1fcc030845d0ffd 0x1fbc3fc8b9915ba 0x2142c285bd0f6a) (w 0x18621087f7007e 0x1fda367c8f90a25 0x2c9c3fb472796aa 0x95256ec8df0d5e)) (q (w 0xb3453d4aff843a 0x1c7c3494a7b858a 0x1a243ff8b6b0ffa 0x16143da87ef0ff2) (w 0x1a0446f86e10fee 0x122458087f311ae 0x1c9c3fa803f15ba 0x1a4e2958061010a)))) (q (q (q (w 0xad433b84270cc5 0x1fe42a38a7b063e 0x2ba215ac5850fde 0x1ffc2b4845d166e) (w 0x1fbc3fc8381056a 0x1b842c285bd0f6a 0x235c57d868111be 0x1fcc3fb8497092a)) (q (w 0xfc56e84891602 0x18404287270fea 0x1f742cc40618d26 0xad631285f0810b) (w 0x1794030445d89d6 0xc2c3e1403f807e 0xea4551840700c3 0x1a5415e8ac48cef))) (q (q (w 0xddc33b4693962e 0x235c3578afb099e 0xb7c28f467791be 0x1c9e0178a448e3f) (w 0x1f761b682f91635 0x2b12522c3df1209 0xc8c1614a7b8642 0x2ba60ee81d495bb)) (q (w 0xb7c5a483bb13a9 0x19cc18e4b018e06 0x2c3423f4b27933e 0xaf453d4b0d958a) (w 0x1064048829894f7 0x11cc4ea83a101ea 0x1fb42ed830b15d6 0x159c2b487ff0aba)))))) (q (q (q (q (q (w 0x134c1c48387159a 0x257c46f89b50d5e 0x2c043fe84f31582 0x1ed43f787f915a6) (w 0x9f43fb803f0fe2 0x2c9a575c7f51002 0x2b4c01684d3070e 0x109c21186af08e2)) (q (w 0x19dc46f8aa3136a 0x1fc43f787f91582 0x19de2a383a9007e 0x15a446f8ad312f1) (w 0x1fcc33b89798ffe 0x20043fb87f515d6 0x2bae5b387028cef 0x159c2b48a270ffd))) (q (q (w 0x134c1c48387159a 0x13cc46f8a9d0d5e 0x1ed43f787f90ffa 0x18b2513c03f0fe2) (w 0x2bac5134b0186ee 0x289e01f87f115a6 0x1fec58686190ef1 0x1a4e193869295d7)) (q (w 0xc9c1b682db15d5 0x2c04513803f0fe2 0x25e434984f315a6 0xfc3f88677144e) (w 0x160213ec27d0fee 0x186424246779506 0x101c00c82d492f3 0x24c20e4a278812)))) (q (q (q (w 0x2bae38182df13aa 0x2c0615c82d91691 0xdb2522c3e71489 0x25c4ea4b0d85b6) (w 0x2cde1938905090a 0x6741db80c91579 0xc1419082c313aa 0x6dc3fd8aeb12fa)) (q (w 0x286050809a96ab 0x17e25b0c6230cd9 0x61428a4b63841e 0x9342e345358a6a) (w 0x2d9e05f813096cb 0x63a5b5c30b06e1 0xf041614b9985b2 0xb6c4ea818f1737))) (q (q (w 0x1bf41594b9d8ff6 0x16040d685f90da2 0x1bec2d642b38afa 0x5416a46d18cce) (w 0x2e7e19f8a628df7 0x2dd230ac2c50c29 0xe1c3684ba1864e 0x63a159c5e10566)) (q (w 0x2e74466853d163e 0x2e8418583230fea 0x1c44159418f96ea 0x1ffc2b488df0dc2) (w 0x1ed43f787f9031e 0x108c21385090b0a 0x10844018aeb0fe6 0x1b420c7c03f0fe2))))) (q (q (q (q (w 0x32420c42b387ba 0x16bc2cc4b1f878e 0xace15985e096eb 0x1fcc5948b99082d) (w 0x108413e803f0fe2 0x2a8c3fa4b298c36 0xfdc1b6830b064e 0x1af42758513058a)) (q (w 0xe1c15986670aea 0x151c3f787f906ee 0x296457e8423084e 0x161446f89450e22) (w 0x2bf601f87f10ffa 0x2e661e48105090d 0x63c4768afd1651 0x2bf63fb827d0c36))) (q (q (w 0x15f437c85310c41 0xacc1ee83870b5a 0x1b843888ad10bc2 0x2bf43ff856911be) (w 0x1fbc3fc818f0ffa 0x9f42c287f70f6a 0x2bac4f7418f8c36 0xfc3f884210b7a)) (q (w 0x63c2148b2884fb 0x2b3237cc7f70c36 0x237c370857d070e 0x1fe437c87ff0ad2) (w 0x14b421b87b50fde 0x1fdc30d827d0ffa 0xc8c45c418f831e 0x186e191836c84fb)))) (q (q (q (w 0x2cc237cc3c70831 0x22fc35c48b9856e 0x2b3611b829e917f 0x1fb2377c33f0ddd) (w 0x2bf640185558aaa 0x154a594c63f0441 0x1352598c4e5038a 0x2d541bb857d1506)) (q (w 0xb7c38f85290a56 0x153c568872696ab 0x2acc53f86d513da 0x1fbc3fc84e71582) (w 0x1c9e3ff8569007e 0x263420586fb11b9 0x267c3308aaf128a 0x125426483890cd2))) (q (q (w 0xc9c5b446fb892e 0x123c3fa848914ff 0xfc3f887f7031e 0x15a45aa87fc955f) (w 0x2abc3ff84ed0e4e 0x125c24a803f0fe2 0x1fdc0c7848f0fea 0x2bac3fe4aaf9002)) (q (w 0x2abc2108a7f0e4e 0x1fd424b84950912 0x1fc43fb818f091e 0x1cc253fc801007e) (w 0xb543f684070cfa 0x1bec4cf80010cc2 0x1fbc3fc84d50712 0x125c24a84890f6a))))))) (q (q (q (q (q (w 0x1fdc0c7848f0fea 0x2bec46f86af007e 0x1ca44f7400191ae 0x15a43fe80010992) (w 0x1fcc59b87ff0e4e 0x122401f87f114fe 0x123c3fa8497092a 0x1e6440087f7031e)) (q (w 0x19f61e48aec8003 0x1fd43bc800113aa 0x63c24487f7091e 0x63e1ef83d08003) (w 0xb7c20e80930e05 0x25c0478abc8df7 0x147c182890a8e4f 0x1cc616d8b148e53))) (q (q (w 0xb0a3dac1b10339 0x15ec1544347868e 0x231432884d50b96 0x235c4a288df12ce) (w 0x29fe541858293df 0x1852557c3a90811 0xea420346158752 0x1fdc569800095d7)) (q (w 0xa6404581188003 0x53c4ea87ed01fe 0x15543f947f78002 0xfc3f885851602) (w 0xf1c20b45558fea 0x254414c4ad385b2 0x1fb63f680ff162b 0x200c4ea85551002)))) (q (q (q (w 0x2c4426c84890bca 0x43fb849f094e 0x1fde46f8a0a8aab 0x282e23789b70819) (w 0x42f288ad1005 0xdb419184ec915b 0x161430a82b71216 0x50c13d88c68c2b)) (q (w 0x1fcc30a8ab70eae 0x260c210896f115a 0x1fec01f87f11722 0x42f288030b4a) (w 0x42f28afc8c2b 0x129c5888b010fe6 0x161430a84e30912 0xfc3f88b911306))) (q (q (w 0x445087330ff6 0x240c3ab46158fea 0x1fb44ea47f588b2 0x18562aa86151002) (w 0x18543f6c9770fc9 0x185600085e51006 0x10841ec893d0fe5 0xcdc24c88ad0a3e)) (q (w 0x160459a87fd09c6 0x14ac29685370fca 0x1944370871115f6 0x13b446f88d70f6e) (w 0x1fbc3fc85850b4a 0x1fc45c88983098e 0x179440187fb007e 0x126600087ff0ad2))))) (q (q (q (w 0x1f9640187f50001 0x29c3f287ed09c5 0x127c59b84991002 0x2284401861508c2) (w 0x260c2aa87330bca 0xfc3f880011722 0xb6c27940018ff6 0x29e16c889e807f)) (q (w 0x105a000c0010ef1 0x19dc256449985b2 0x6f42a245558716 0x13bc4854615860a) (w 0x16ec0bb85728cef 0x1f9604981608e67 0x1fb62f8862f0395 0x7ba3f8c1410f35))) (q (w 0x113420e47f5838a 0x1fee1e484868ff3 0xf1420f836b090d 0x1ffe13d881a8ffb) (w 0x401c1d3053d 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(4,14794586003383372562438),(5,1026919682631073939),(6,9799073808),(31,1089995918286594247),(48,114363101438023),(66,9003105606939157643476),(80,64383048328715367900954771),(83,8966104026902922125513),(135,121508115734677),(171,1196067),(176,1368210),(177,1400978),(178,1466514),(179,1859730),(180,222108060024866),(181,1384594),(182,1417362),(183,1482898),(190,194621209362531),(199,1089990971155439762),(200,10847144907794660253702),(201,10847144912192706764806),(206,100067236446375),(207,118761684885527),(208,126456052383911),(223,534850549165912247018506551433),(228,163830319898634),(229,163834346430474),(234,102266259734699),(235,128654538801323),(236,128655344107691),(241,1612355193965133894),(259,1657391190573965353),(268,11879694480),(269,7969961829225159319755),(272,168228903346194),(273,168232929878034),(284,837769598330101906),(285,1089971177462849682),(286,1089973376486105234),(302,837771247530205330),(303,2332724719933924086383570313297926),(304,828762946816860199),(318,1058459725644046478),(328,1116994424494465176),(329,111838699131638170830815314),(345,63140763971218915807341201539184787522),(346,195170025144354),(361,12027664488512367419398),(362,12027736546106405347334),(363,6775131975356348764950071230414920),(391,1089973926376145066),(397,12175256455500821782538),(398,12175328513094859710474),(399,6775141880085588885621298107613254),(405,8634067138824441004186),(419,1067478470241165512),(471,8929264583050610270409),(472,916177787583101432530488442964),(473,12470512451469814947858),(474,12470512453668838203410),(504,73752592536779443454320793),(510,36574249222369282846285874),(513,3039591),(544,1094477526137757862),(558,4206335085348504535074),(588,972895731106570441),(597,123160135155868),(598,12986944728738331623441),(610,117571578160276287869534238),(628,194620672491619),(629,194621209395299),(630,16242262243),(632,15705358563),(633,16242229475),(634,10551929453568162258970),(657,1044962122311188519),(666,13208413748962376736809),(669,13282196222757367775272),(672,136355080093864),(673,128108541313192),(674,136355079848104),(682,32644576221332034076016657),(688,8670987641972487217325),(696,15906717868),(697,15906472108),(726,1675405039932162132),(730,136355885498580),(731,136355885498548),(732,134706416484532),(733,136355885252788),(750,534854176828936409132123234440),(753,3539038),(756,14351864145614343323654),(757,1860046026913366058),(758,14499438098204019736582),(759,14647012050793696149510),(760,213311967002658),(761,4206308036808745959442),(762,14942159955973048975366),(763,15089733908562725388294),(764,224856839094306),(765,1117021357562339383),(766,3449143),(767,468418345470132256),(768,3514655),(769,3547439),(770,15237533085669964701778),(773,3449113),(774,3514649),(776,3350811),(777,3383583),(778,136355079987377),(780,1026942225773822109),(781,1058460275534569670),(782,216060746072098),(783,218259769327650),(784,220458792583202),(785,14499591248083033849922),(786,3187043),(787,15034138719),(788,3186983),(790,436900847076114464),(791,3186987),(793,3350827),(794,3383599),(796,2482270),(797,1544801200426909752),(798,3186995),(800,11326598117525976858630),(801,436899197002973215),(802,2974007),(803,16926990832651539952484374),(805,119858445148206),(807,1196099),(812,2892097),(813,3547457),(814,36574286156398625823440952),(815,86441664446133808216096785),(816,3187015),(817,14647165200672710262850),(818,3219787),(819,14942313105852063088706),(820,15052993570294320398402),(821,3318087),(823,1196133),(825,3187019),(826,1196062),(827,74962366992199753001402566),(829,3023183),(830,1094495670428213395),(831,1121523315976626377),(832,3514703),(835,3187027),(836,1657383493724545103),(838,950360688727310483),(840,32946918311655342468300834),(841,8929282601847367581903),(842,129207784677578),(847,3383643),(848,74055081818198237516447800),(849,423388948615282714),(851,3514715),(852,1044962122311065775),(853,15436234854),(854,16241541234),(856,8670983144970466771151),(858,232756606401022273084432007182),(859,1278098),(861,16644194424),(864,1121529911972421813),(866,826976288808761382545797021775),(867,202317321011280),(871,1914087023150121030),(872,297140974715023048832254017602),(873,1666398390298755122),(874,3416427),(876,3481963),(879,15704670314),(883,3724368744495445259213762556098501381221564482),(884,1441182120549810201),(887,1026942225236975816),(888,36573843362457421347078166),(889,3449203),(890,287236849347507371761057022026),(892,1094493471136465043),(893,1040450275608486035),(895,396364600662482975),(897,1040450275608510671),(898,122408203798455938494070850),(900,11437373169657520209951),(902,1058470170937868475),(903,232760233658150531925342208031),(905,63778922938460),(906,69521536631065378811396296),(910,12322888965331752706122),(911,1044962122311327951),(912,1728691),(913,116560246309013),(914,136355885252793),(915,1040449725315375251),(916,9150625517433354133702),(920,1121523315976560841),(921,1117027413668823244),(938,10201743384),(955,990912328639324365),(971,1693419988130267185),(986,100067437822119),(987,544999333834850398),(989,12215009334),(991,11946639506),(993,114363102478407),(995,13825622094),(997,963869287847886934),(999,14630928474),(1001,15033581663),(1003,133605831172309),(1004,1876114),(1006,8486479672687237652682),(1008,247614909555980318217855107106),(1010,14161338519),(1012,1035943925054292115),(1014,3911160127231346622474),(1016,100062068129825),(1018,1360181098931675150),(1019,544992186069614648),(1020,1013428126947156118),(1021,1094495119531524243),(1022,66196621656182437750923407),(1023,1116992766971658265),(1025,1058448728716075162),(1103,1094495120471548102),(1104,11678122033),(1105,1504255607157899334),(1106,116011027546259),(1107,196819561537571),(1108,125359158403281),(1109,113813011112078),(1111,11142049619144025038865),(1112,3383655),(1113,117659421892654),(1114,1117015865104793657),(1115,102816283811987),(1116,8671005660219488985293),(1117,932357836364963985),(1118,128655344148651),(1119,194067560792096),(1120,157783677075488),(1121,6899883975984265519186),(1122,3449209),(1124,3088753),(1125,175925618802705),(1126,1094503917638443206),(1127,1026940026482163865),(1128,1585320401054597151),(1129,1693419988130259032),(1130,2892063),(1131,3506270),(1132,2842718),(1133,423355959239458838),(1134,423355959239426062),(1135,3383390),(1136,544992735825428536),(1137,10551974489564368805902),(1138,972895731106103367),(1139,29319698112917294823981078),(1140,12986944728738264948816),(1141,118211795427475),(1142,2891870),(1143,436900846807679008),(1144,8707921672962785788108),(1145,4464634540025912688710),(1146,30226244885683271100596258),(1147,544999332895195192),(1148,3481959),(1149,1914086473058533414),(1150,8486326530506415726742),(1151,544999333499224152),(1152,1558298803491651610),(1154,1058466873409683663),(1155,8486331036855292018862),(1156,36574286156398625823326246),(1157,9150625517433353994438),(1158,1094495670428688586),(1159,68916704768359992030445718),(1160,8412692695292820635790),(1161,15034073183),(1162,544992186069549104),(1163,1026937277300465809),(1164,262466865186225991416331452422),(1165,1094475876802961555),(1166,8523418188582915293334),(1167,73450766883216111613165715),(1168,1117010367546572857),(1169,1035945575932575886),(1170,3547423),(1171,1058448728514674830),(1172,11142297321521979711530),(1173,12550619179),(1174,1094477526137757846),(1175,3984857034282886316046),(1176,133603213631658),(1177,175925618925600),(1178,423369154989801494),(1179,2482463),(1180,184175446065200),(1181,114363101986887),(1183,129204361715742),(1184,100617260548135),(1185,108205613165563492789141574),(1186,3440734),(1187,264949393987743655112111964166),(1188,15034171487),(1189,123154966257695),(1190,13577348622738778431536),(1191,124523823969273488976773152),(1192,16308986035),(1193,1013423728900579470),(1194,1396182408629731366),(1195,2028466290842674116885172300431366),(1196,1094492920239800467),(1197,4464598511777978187824),(1198,4464594007628595003440),(1199,53332421574688),(1200,2028466291749516060052333485178886),(1201,2028478670243140771177216585777168),(1202,14362493014),(1203,3514721),(1204,3481935),(1205,240188780772685932243049463830),(1206,14631485535),(1208,10537361498),(1209,15033581664),(1210,1523858),(1212,8412701696994047139994),(1213,8412728729038447321295),(1214,1040449725382910154),(1215,119861130412127),(1216,3481903),(1217,1026944424327389391),(1218,14362984543),(1219,116561924391058),(1220,3383607),(1221,1697887849535553558),(1222,3449175),(1223,2810143),(1224,232759326963731764560974307354),(1225,8560329705972183711912),(1226,423364756406321166),(1227,1040432131183337622),(1228,9150593984536427307062),(1229,3416445),(1230,1121496924475826326),(1231,14315123807345938333762),(1232,16309330098),(1233,2892079),(1234,986407080079573139),(1235,12282151058),(1236,1062978718233223343),(1237,58830180974640),(1238,1094504467595583658),(1239,1950089428668399638),(1240,8377170021388453065394537611518026),(1241,2892111),(1242,3416411),(1243,2842967),(1244,1094503917571162290),(1245,968388282987126926),(1246,108203104070562660382826534),(1247,2744607),(1248,936862535235518608),(1249,15369683039),(1250,113261375381550),(1251,1044962120432017583),(1252,1040432130981970062),(1253,136354072559711),(1254,1612355193964904486),(1255,136353267253343),(1256,136353804124255),(1257,28411823012470417455759374),(1258,11678138414),(1259,126458870415455),(1260,1053905541636317214),(1261,1089999759597133854),(1262,8634085096041432768608),(1263,16617195862012337906097615151594356742),(1264,15369764959),(1265,16309330130),(1266,232747236229651964539936358414),(1267,133605831188693),(1268,126455515512999),(1269,842274297670213779),(1270,3481969),(1271,4464548966684518973472),(1272,3383659),(1273,4464630038625644118090),(1274,3984965120673943207950),(1275,1053962173465280654),(1276,3023211),(1277,1634873192974450744),(1278,3383667),(1279,136351858475181),(1280,1053962723422486682),(1281,8486484158686758821927),(1282,3039601),(1283,35063091961344752762634262),(1284,12550750259),(1285,232760536037201907819716591638),(1286,113812742193233),(1287,102816753819802),(1288,1400645325454360590),(1289,2028448957264014187361744988487686),(1290,30225580640746137029001222),(1291,16617114724944771795730637837180223498),(1292,1693481561117065272),(1293,13872496542212319518776),(1294,136347294523422),(1295,3416435),(1296,136349642858551),(1297,2068998919981883390543564107759622),(1298,199018786078794),(1299,6937391252185562137352696987500616),(1300,13208332681418425950255),(1301,31435871654542306642804758),(1302,1441218404903419936),(1303,1693419987257720888),(1304,12766097270135124099163),(1305,123155503636504),(1306,123157516902454),(1307,986406529451647123),(1308,8486475169637500305608),(1309,69521315265630145689002184),(1310,990912328639144083),(1311,128657893703775),(1312,96218677321870),(1313,133605831123122),(1314,1058466323519676623),(1315,1058466323049865370),(1316,8117526747124300202137),(1317,68917073721256414755258518),(1318,1035946125889749142),(1319,972895730905194646),(1320,1013428127551529110),(1321,1117027410178801816),(1322,1094495120404332698),(1323,202317320814640),(1324,3449191),(1325,1040449725315760270),(1326,1013430326440575130),(1327,8412728729038447345864),(1328,134156726853715),(1329,1026942225639637192),(1330,120410617782426),(1331,990912328638849171),(1332,1026944424662982860),(1333,1026944424931451080),(1334,13872496542212252172313),(1335,1914089222441615402),(1336,8634058125577939419334),(1337,1914056233065988110),(1338,1035928531555958934),(1339,134156726853683),(1340,1094477526070509718),(1341,8929215044004330725581),(1342,8929061901822569136274),(1343,194070782279728),(1344,119311374598343),(1345,3023201),(1346,1094495120471548054),(1347,120960976511003),(1348,1094498968963555482),(1349,1058466322915647686),(1350,103367400751573946060759059),(1351,6715263390866586460175),(1352,36574286174413574424428624),(1353,10551929440923711389721),(1354,1094498968359362743),(1355,133056142303399),(1356,828762948898046099),(1357,544998783139381304),(1358,436900847076180000),(1359,202317119479885),(1360,3948026620722459328591),(1361,53332421525578),(1362,1121521666105204940),(1363,127007620407462),(1364,1099011915513651410),(1365,8634067138824709456076),(1366,109412682498185),(1367,103367400751576146292432918),(1368,9150679560628882538706),(1369,3473502),(1370,59380607991888),(1371,1026944424662892697),(1372,134702725243050),(1373,68916704768358342830153928),(1374,1040449725517127830),(1375,12507189738243388162054),(1376,3407966),(1377,202316381290544),(1378,8929215044004330766538),(1379,51680804995104),(1380,986402131606118542),(1381,202318260568105),(1382,1094477525197996179),(1383,1099011914909311159),(1384,1657384043413250121),(1385,8966090515553747280019),(1386,133604756594739),(1387,118761685827607),(1388,423381800648753166),(1389,1657384043480358991),(1390,8670996651920655474888),(1391,106389051217824415813804064),(1392,2028466291749552967052931537059858),(1393,126455716888743),(1394,436900847076114463),(1395,127000640020519),(1396,130304611565739),(1397,103367400751576146292432966),(1398,990912328638898323),(1399,12175256455500821782571),(1400,129207783759947),(1401,1067482319471345866),(1402,129207784538314),(1403,1058466873409659034),(1404,198468560027682),(1405,3514711),(1407,1396214294534086694),(1408,8929206035155875651785),(1409,3547447),(1410,4464535452035131523097),(1411,1121521666105114777),(1412,9187577554574280941721),(1413,436900847076180047),(1414,1040445877025063113),(1415,8302025743848535433361),(1417,1950088878576943126),(1418,16308986010),(1419,1058470171944542412),(1420,118211594469465),(1421,8486466158589753508040),(1422,1657384043010449456),(1423,1094493471136735379),(1424,1842029978868023330),(1425,12550619187),(1426,12549775387),(1427,2150183031385254387290908018622474),(1428,219905949851666),(1429,1044962122311065769),(1430,1121523315976364201),(1431,1121529913046130869),(1432,1630427871154364490),(1433,8560329705974331457736),(1434,1711434386572664924),(1436,116011027349651),(1437,14161502355),(1438,1058469622188753101),(1439,118761685434439),(1440,1049465172316979367),(1441,13873608934620693921833),(1442,208914994782300),(1443,1026942225304133832),(1444,8929206035155875692742),(1445,1666456668710273139),(1446,1089999768255258822),(1447,255945292832306852942358054504686526229012144997023775),(1448,74962366992199753001500882),(1449,1094504467595583690),(1451,972895730301067417),(1452,12322848430735546228806),(1453,67963555842068352477073370509482319890),(1454,127558852821063),(1455,6937420966373282454330931436748870),(1456,12064621030353373036610),(1457,224856839168034),(1458,113643491678315715204898855),(1459,86441664482175249685929998),(1461,114363101986891),(1462,1630361895557636173),(1463,1040450275608510665),(1464,11843246596168608317472),(1465,136128068501605072126751667825461470355474),(1466,1121529913046376658),(1467,127008761258150),(1468,73450951463264434129682638),(1469,1396214294534086678),(1470,226503153811488),(1471,213858098962442),(1472,8929282601297611768013),(1473,34760417766588171598618703),(1474,3689556003966953996298),(1475,522480785271013458),(1476,129758144053347),(1477,232756605736840407239085965329),(1478,842273746773524627),(1479,65288783422205408773849233),(1481,1094503914618151085),(1482,1094498968963268755),(1483,133603213631642),(1484,1094495119531794579),(1485,8966144556550051135635),(1487,1026942225639629000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a42456c4ef0ac9 0x17c2463c5370a72 0x3e42fa4903840a 0x1294161493d81ee) (w 0x8140b4496f894e 0x22ee19188ba92ef 0x2bf6409800b0f75 0x16623dac1f70f69)) (q (w 0xa6a588c3e907be 0x13bc5884b3783a6 0x29040d0820096ab 0x2da601489189483) (w 0x297a5c8c585152d 0x22f41004a5f87ce 0x25c23f48bd83fe 0x65c2904b9d890a))) (q (q (w 0x11d44db84069743 0x157c1a08328936f 0xa625d2c5651747 0x6ec5564ba7846e) (w 0x47a556c06f00e2 0x2bca5d4c11b0112 0x2e52579cb5309de 0x2eb63dd8bab92a2)) (q (w 0x2ebe11685b10b35 0x28925d8c5bf0bc1 0x25414b4a6194c2 0x23c3dd4bb38536) (w 0x2ede16d82c2976b 0x2ee64a481051049 0x9bc45a84530ec9 0x1e7451e87d29777)))) (q (q (q (w 0x12dc4a4847d08f6 0x2efe30c8772977b 0x1206240808f0fa5 0x2f0616183e70905) (w 0x2f0e31380c90fa5 0x1e9c5de82990f39 0x107c3e9809106da 0x25225e2c9130c4e)) (q (w 0x2ef424144818902 0x25245e288a90902 0x189c20b841f0f4e 0x22a42404bbd93c2) (w 0x2efa5e2c36d0903 0x189c4898bbd05b2 0x121a5dec9e11292 0x4043b94bbf811e))) (q (q (w 0x1f4c5de8bc78906 0x28142be4bbd9292 0x100e201858a940b 0x1f4a5e4c5a30bad) (w 0x189c4a48bcb878a 0x2f3e185836c979b 0x105a5decbcd1779 0x2f364828a8b1152)) (q (w 0x10725e8c5670b01 0x1bc25e9c4170fca 0x147c294852b02fe 0x2f5604881648de3) (w 0x9d437884ed0b3a 0xfa42228a331102 0x10840558bcd088e 0xb7c3818bc3146a))))) (q (q (q (q (w 0x27844a48bbd096e 0x1bc64898627157a 0x9d42e4817f1315 0x2a9418288810a4e) (w 0x167419085a30586 0x28d421080ab14aa 0x28cc04887271786 0x1c0c37887d3018a)) (q (w 0x25245de84b705be 0x244c3138abd13c2 0xc84240897c9317 0x13b428f83050586) (w 0x1c0c5e686f11316 0x189c4f082df157a 0x107a240c9491226 0x244c3138417178a))) (q (q (w 0x27cc4eb46f193c2 0x10845e68a3f0902 0xc8455288810616 0x27844a489130de2) (w 0x189c20b8bbd096e 0x1bc65de84b710fe 0x13c43788bd50b41 0x189c4f08bcd083e)) (q (w 0x120624089491226 0xc8423f86190f0d 0x12dc25087868de3 0x120a4c5c949177a) (w 0x12dc4a4898b1772 0xb0a3e9c7d3177a 0x120416c87d30de2 0x2ef425b89e10c4e)))) (q (q (q (w 0x189c5e589131292 0x1b6451244819292 0x12141f08b468c4f 0x8e2378c2f7090e) (w 0x1f4e2d085990486 0x2932487c90f06e5 0xf0c2d04913878a 0x166412185a09293)) (q (w 0x8e42d0498b8786 0x2f024ebc3c31316 0x107c20c8a6505f2 0x28ce0cd826693c3) (w 0x80251ac2991041 0x16ea51fc16302c2 0x6725a3c3e90b9a 0x2ee628f8529036e))) (q (q (w 0x15725ddcbbb101d 0x149a574c56515d2 0xb7c2944bbd860a 0x2f0e16285189783) (w 0x1bc61ba86f106e1 0x2ee25e2c2dd0585 0x60c50a4bcb85be 0x139c2c54bcd8316)) (q (w 0x2f6631785f097af 0x2d861558b6105a5 0x7b25edca1f0b1d 0x1c7c4424bdd8c06) (w 0x1ba25efc5010a06 0x243c55e46e98416 0x2442487c2df14b6 0x2cfa52dc3df081e)))))) (q (q (q (q (q (w 0x8743694b3f8842 0x2f8e16e841c97c3 0x21ea5f2c3e1079d 0x24c2ce4be78312) (w 0x2ef616d8bbc97d3 0x16325f5c2f905c9 0xd042b24bed89ce 0x82c4fa43418abe)) (q (w 0x114029872e93eb 0x1e84020873a808b 0x27140004045808a 0x2fc6166836297df) (w 0x23725f9c63903e5 0x2f9c4074bf580a6 0x2fde05f840897cf 0x274a52ec32514b9))) (q (q (w 0x2a8c3d34bf9815e 0x2ff61c0836097f7 0xc2c2b389391145 0x24e61c085650abe) (w 0x2ffe0e485f50c61 0x58c600c16103f5 0x30065d98c009807 0x3002602c00b1805)) (q (w 0x1eac6028c07839a 0x30261f083d0980b 0x2c33a4c0b88f2 0x290c3924c0d8f56) (w 0x2642434c0f8b36 0x304e5bb82e09823 0x148260ac4ef0a51 0x25c2ce4c1789de)))) (q (q (q (w 0x6e40d981fa9833 0x307616285289837 0xa5a60fc3e10799 0x1afc0be4c21847e) (w 0xd7a612c5f91847 0xf1c5264c278626 0x30ae1dd82c29853 0x2152616c48f0f09)) (q (w 0x16943a54c2f8b4a 0x30ce27388149863 0x1b40398349006d 0xc5418689608693) (w 0x2e960e98ba4861b 0x2cca61ac1d30ac9 0x12ba61bc2bb0a06 0x1e1a61cc2b70572))) (q (q (w 0x30645d34c3b985a 0x30f62b487ae9833 0xb0a61fc0cb0831 0x3012620c3990736) (w 0x30160f0817102ee 0x15f40d483370fc1 0x237a0d4c57f0bc2 0xe0426947e18902)) (q (w 0x5c40ec8c1a9887 0x306e296857e83b3 0x7c0754c458416 0x312633085f0988f) (w 0x153a625c33711e9 0x1e92626cac10daa 0xc4c2394c4f8626 0x314e081848298a3))))) (q (q (q (q (w 0x2d22201c4030a25 0x15a455a4c5585c6 0x315e1828544956b 0x233262cc48f0f49) (w 0x2ba262dc30505f2 0x16c44a88c0d032e 0x317627785990b42 0x19d45748097174d)) (q (w 0xc8c29f8521032e 0x16bc2d882c3181a 0x19d262fc4ef0f56 0x318e2cd8c618132) (w 0x317e16d84ef18be 0x2d4c33a83231735 0xb6c3d58c5f03ba 0xb0c1e086749737))) (q (q (w 0x13bc3d58b9b0682 0x14fc2904b9b85b6 0x15bc62e8c0d18bf 0x16c4161832316a6) (w 0x1eac5cd85990b5e 0x1dca5cdc2db09de 0x19d40468097023a 0x2d4c1a5834f1562)) (q (w 0x13bc3d582bd0646 0x31760bf8954823b 0x73c632c5451325 0x25443ce4c6782e2) (w 0x4741618a4318d3 0x13bc3d582db1736 0x2e6e1e38674823b 0x2bcc19483c90ce9)))) (q (q (q (w 0x2e6c170811d056e 0x31a42d0411d823a 0x99a08ec4ef023a 0x318c2cc4b9b8baa) (w 0x7b2634c5b118c7 0x1f4111863d1206 0x180c581825904aa 0x1e5413885c70e16)) (q (w 0x14ac2c287990f52 0x168c0e2817f119a 0x1f94132879b0f66 0x91c3d585b31562) (w 0x14a46348c630486 0x16ce49f84ef023a 0x16ec2e882651771 0x30340e783e30b2a))) (q (q (w 0x1f9446681b70b66 0x166c277811d0a52 0x2ee22cac4ef18c2 0x16822e8c675046a) (w 0x30340e785d10b2a 0x13bc29481b70b66 0x8e22cac11d119a 0x16ce0bb819b180a)) (q (w 0x16cc277811d0ba1 0x151415c85bb0b36 0x4744668529036e 0x157c1a0857302ee) (w 0x2fea2d9c4ef0b2a 0xe842b2830b0bca 0x16bc2cc83bd0f4a 0x474466853d0586))))))) (q (q (q (q (q (q (w 0x1eac27785950682 0x16bc33b45b38b66 0x14f416145d18572 0x2642cc85d11562) (w 0xd0408e88cd0f56 0x16ce2d984ef0b2a 0x290c161853d0e65 0x157c1a085b30b36)) (q (w 0x13bc08e88cd0b2a 0xc9c1b8411d8f56 0xe5c02c83708a7b 0x51c1378ac68b2b) (w 0x139c47d8ab28b67 0x1e661d48a0a8ba3 0xe7a47dc3010a89 0x211a481c2b9057a))) (q (q (w 0x106249fc75f0856 0x10ac3b64a0b812e 0x13c42d04bfb90fa 0x98c048823c980b) (w 0x4743d8423d84ce 0x6f40db81fe98c3 0xadc19688aa98c7 0x31ae115829898d3)) (q (w 0x31b624484831875 0x252c39781490f4d 0x31be1c088089297 0x2022638c0a301e5) (w 0x112452f4c7380a6 0x302e04b8c0a94bf 0x27525a0c5031681 0x2c0b249d580b2)))) (q (q (q (w 0x2fde2608bf698eb 0x1b12557c4b9155d 0x130c32f46c58976 0x12ce25988e88cbf) (w 0x2d9a474c4c11519 0x12dc46b4a8d8982 0x2ac64f18ab096cf 0x2c9a368c4ff0da1)) (q (w 0x12ec5c14b27855a 0x2ffe0ad8bfe9707 0x1a4251dc2b71475 0x12e44db469189fa) (w 0x231e27d88c6936f 0x1c3a5e6c1591799 0x130c5a7470f8986 0x2bae25c8aea969f))) (q (q (w 0x2ff263bc44f1601 0x12d46214bfd896a 0x306611b8c189887 0x2a82585c4b51615) (w 0x12e43cc4aa18976 0x17bc30480568973 0x31e623d832c8f33 0x31ee52185bb0b35)) (q (w 0x18ea63ec08f1415 0x120a31dcaeb0b4a 0xb844664c7f8912 0x320e27385149903) (w 0x145a2b5c56b11e9 0x1afc2754c85859a 0xafc28288f0990f 0xb8c20e4c898a02))))) (q (q (q (q (w 0x323604b85a09917 0x1512634cc6905c9 0x14ea647c52116ee 0xd042b94af995f2) (w 0x14b444e4c918abe 0x14b444d4c93912a 0x2c51f4c959126 0x224400586ba992f)) (q (w 0x304e60985289933 0x216a5e8c9ed17a1 0x326e43f8869155e 0x154a64ec5a510c9) (w 0x168c2cf4c9f8626 0x32860e98c008b3f 0x992651c08f0211 0x8cc6074ca5818e))) (q (q (w 0x32a61d4858a994f 0x2232655c4a714d1 0x1ab2656c8910b4a 0x32b400586bb0b4a) (w 0x14040058166995f 0x8961128c749963 0x16e2659c00b02c1 0xe1442a45b987c6)) (q (w 0xbc5c24cb58e96 0x32e62d2881a996f 0x32ee5d981090535 0xa6265ec52d0b8d) (w 0x1662608c1051822 0x40c2424cbf8786 0x330e0cc84f29983 0x7ea662cb630cd1)))) (q (q (q (w 0x23c33a4cc7839a 0x107c17c8a629993 0x40c3b94a638832 0x333623d8cba9997) (w 0x8c414a808f04c9 0x32440f0855e852b 0x3346106872e999f 0x98a669c0c904c9)) (q (w 0xe8463f4cd58336 0x99c0cc822498ff 0xb343d04cd784ca 0x1ec408e87ae99b3) (w 0xa0c1438cb0823b 0x33765ea826299b7 0x66429081c119ae 0x105c23b836c99af))) (q (q (w 0x1d8c25e875099bf 0x1d7c261875099c3 0x33960e68bb299c7 0x2022673c00b02c5) (w 0x98a674c8510312 0x139c4374ceb844e 0x212c189886899db 0x2fc057876099df)) (q (w 0x28ae0c48a2a99e3 0x47a679c00b12e5 0x12f43d04035806a 0x2c44104cf58976) (w 0x202a67bc75b0f3a 0x33e667887590162 0x33ee0c480af0ed5 0x4de09b813b0e81)))))) (q (q (q (q (q (w 0x7ba679c87919e5 0x2c35549a39346 0x2c3564cfd910a 0x3406185855099ff) (w 0x6245eecbdd0bc5 0x206c0c488969a07 0x27861e189e09a0b 0xd9235ac4c30d69)) (q (w 0x962683c2cd00a6 0x9c50a4d09817e 0x1062685c1f103da 0x168c53b4d0d97aa) (w 0x29642e389550a2a 0x2a5253bc8c50bfa 0x2e641e4829f0ab6 0x173c5674d0f820a))) (q (q (w 0x7140f64d11994e 0x8d45f482649a27 0x2fa65ea8be89a2b 0x212a68bc0c502c5) (w 0x14c4f24d1980a6 0x326e57d8c9a9a37 0x85a68ec1b9042d 0x6ee038806f0376)) (q (w 0x347e3b581390f59 0x1672563c271158d 0x24420c4d218466 0x5dc1484d238132) (w 0x303c4838c7a8523 0x34961198820920f 0x159c2a4855d10c5 0x9922a4c30b09ca)))) (q (q (q (w 0x166c2e782630fca 0x34962728d250b42 0x7142a5856510c5 0x202a693c30b09ca) (w 0x12046938d251a06 0x2c5a681c20b0bca 0xddc1c088471476 0x12041058bdc9a4b)) (q (w 0x34a640581890bca 0x241e4108233120d 0x1172695c1410f45 0x1254333445d8b4a) (w 0x34be19388589a5b 0x2c5c39e83991475 0x1e8c4b68985027a 0x74c6678c009a63))) (q (q (w 0x139469ac8211a67 0x27ac4b24d3790c6 0x9ec69dc7611a73 0x34fe13589211a7b) (w 0x27b462285db0b8e 0x14b432a8657118a 0x171a6a0c82110ce 0x27b44628c450bb6)) (q (w 0x34c42968ab3128a 0x179c43385090552 0x208469f8d319a82 0x1fcc433886309ca) (w 0x1a4c4c24d3f9a6e 0x34dc3f94d4192da 0x34fe69f8d378416 0x350e2d18acf1939))))) (q (q (q (q (w 0x87412b81270f45 0x168c6a1859b1016 0x35162e382a91042 0x110449687e51529) (w 0x9ac49088211a8f 0x2c0c46f88c51a8a 0x1bb437086e50cb6 0x138a6a4c8670afe)) (q (w 0x199a6a5c4890842 0x15442e5833105e2 0x1edc36c88c50b56 0x35362b48ab3128a) (w 0x211a60ccc1912c9 0x154418583570b2a 0x168c2e3870113e2 0x5a40e28d4d1832))) (q (q (w 0x217441a88211802 0xd5e2b4852d0f92 0x168c2cd89511041 0x15f437288c50b8e) (w 0xd5e2b4852d06ae 0xd5a60cc1c50aa1 0x844107873d0542 0x219c2968d490406)) (q (w 0x24821abc5e70ad2 0x237c4628d45120e 0x1b84372865b1606 0x1fcc1058c450dda) (w 0x219428484e506ae 0x15a4433852d09ce 0x71468049079a7e 0x34fe02c81fd06e2)))) (q (q (q (w 0x178a6a2cd2b0551 0x196c48385e50902 0x7b401381ca9a9b 0x160c2868d4f83e2) (w 0x9dc1d386909aa3 0x34e442c87611546 0x160c2a48d250712 0x14243e488350afe)) (q (w 0x2194272826b10b6 0x179424088df0dc2 0x24046974549920e 0x24e407a88471a5f) (w 0x71469385650536 0x216c285850d03da 0x241c69987f30bca 0x714694450d89ca))) (q (q (w 0x15fc2a485670abe 0x235c30186a70a1a 0x120446f86e10bc6 0x241c69987f30bca) (w 0x2a54694454989ca 0x2a8c2af83a1038a 0x34942bf88590ace 0x180c3538d510a1a)) (q (w 0x237c2f188d70dc2 0x34cc3f98d030a12 0x161427586bf0c66 0x139424088210a92) (w 0x179442d8d4d1a8a 0x1fca286c863120e 0x218c286820b1a6a 0xa8c4af450d89ca)))))))) (q (q (q (q (q (q (q (w 0x15262b4848f0566 0x152442c8bab12c9 0x295c56883871042 0x194437087111a8a) (w 0x139442e883511be 0x179442d84810b7a 0x139c43289070ad2 0x125433445498a1a)) (q (w 0xf743684939892e 0x18b43898a9d070e 0x1b845688b631272 0x34fa681c56911be) (w 0x340a692c84706ee 0x143427385491a56 0x16f43e4885d106a 0x241c2f2885b0902))) (q (q (w 0x15260e28c908a1b 0x87412a818108b9 0x350c2cd880b1242 0x1f2442e85a3193a) (w 0x34cc3f985e510ce 0x117627288631042 0x2174483c2790bf1 0x143427486bf0f92)) (q (w 0x171a681c5e510ce 0x18dc46285fd08ba 0x14e4647817f1a9e 0x1fcc68185f90346) (w 0x1f2442e88211a66 0x18cc431886109ca 0x219c28684e90d7e 0x329c6a3445d8bca)))) (q (q (q (w 0x2b7e21b8ade9a07 0x1f82693c4971a59 0x2552694c65108ba 0x166c405821d0302) (w 0x9dc69d880a9a5b 0x351413585f904da 0x34a469cc7c910ba 0x1afc22e885b1042)) (q (w 0x117669b850d09d2 0x1f82694c5850479 0x16946124d378bca 0x25c4591858e984b) (w 0xcdc334849107b2 0x1afc0be8b350b4a 0x15fc29b85390bf2 0x19a22c7c56914ae))) (q (q (w 0x171c19983db0a6e 0x2cd42d285510b92 0x1afc600817d038a 0xa841058b630fe6) (w 0x1e0c2b4858f0406 0x27b469b88671042 0x27c44fe899b118a 0x194432986550cae)) (q (w 0x14343e4885d106a 0x5c466b465388ba 0x2be232bc19b191e 0x295c2bf8389035e) (w 0x15a43e4885d1a8a 0x310c69284d29a77 0x123c66088589a4b 0x15441858d250912))))) (q (q (q (q (w 0x1fcc39e8c01038a 0x34ec101820b0422 0x34ac2b48ab30db2 0x120442d86af0dc2) (w 0x34962de85e51a6e 0x327461285391a91 0x219c27287c910ba 0x194c41087831a4a)) (q (w 0x34ee22e85690a1a 0x1a7412c80d10879 0x1aa42fc817f1016 0x14ac29b85390a42) (w 0xa8c2e485c707b6 0x218427287c910ba 0x178437288c50a1a 0x1f2442e88350b1e))) (q (q (w 0x179c263856910ce 0x195c49082a91a76 0x349442f84e510c2 0x143422e88210f06) (w 0x1a764fe89890ca6 0x127c16182db12fd 0x147c27184a5094e 0x17241bb852b0842)) (q (w 0x27b44628a570afe 0x237c34e87190e2e 0x34ec2b485e710ce 0x195c49082a9026a) (w 0x349442f84e510c2 0x143422e88210f06 0xddc6a5469d8ca6 0x1c4452b85c90bc2)))) (q (q (q (w 0x4d434e86e10e02 0x34ec32b89210552 0x219c43084e510be 0x20843c18d250bce) (w 0x11742b4850d0ca6 0x350c6968c248caf 0x1f2442e85a3193a 0x131234ec50d09ca)) (q (w 0x7c424983530252 0xbdc0bf86691666 0x148428f85f90be2 0x14ac29b853909c6) (w 0x17242e3842107b6 0x131c27281350546 0x122446f86350bce 0x1fcc4c4869d0bc2))) (q (q (w 0x1b9446285690cae 0x1e0c69288670b1e 0x11744fe86531042 0x21743e4850d10c2) (w 0x2941e74129906a 0x40c62985850232 0x27ac35f896d02fa 0x9e43b085f9029a)) (q (w 0xaa4135892104f6 0x21742f084890252 0x237c2b485e70f92 0x195c3f989890d3a) (w 0x194c3c18d2510ce 0x4a6410850d08ba 0x714262cbb312c9 0x14ac290817f03da)))))) (q (q (q (q (q (w 0x4a438c89ed0afe 0x208443084e50c6a 0x1fcc22e85690a1a 0x25c414d41298cae) (w 0x7b433481c50922 0x1784301817f066e 0x30942fc86f70a42 0x81c2c7852b0a6e)) (q (w 0x1b843888a570afe 0x15a432b87f30252 0x13943e4885d106a 0x1e0c692886710c2) (w 0x143422e86531042 0x7bc00981928253 0x127c660419383da 0x237c2a8896d0616))) (q (q (w 0xe5c170458f93e2 0x122428f84e305ee 0x171c59a84210a56 0x163c38087110b92) (w 0x30040a7817d038a 0x1fcc39e8c250d7e 0x82c108820f16c6 0x1f2442e85e70ad2)) (q (w 0x3494433886109ca 0x117432988210f06 0x4a415082030a1a 0x117607f8c6a8253) (w 0x323a286c0170321 0x133a2c7c52118c6 0x175466e46539762 0x1756354819b1736)))) (q (q (q (w 0x28942a78531196d 0x2acc37086d90afe 0x1754430856911be 0x17942408d3510c6) (w 0x79409487c910ba 0x195e66e8a328bab 0x1aa40cd8c8f0382 0x122423f88588d3b)) (q (w 0x2cd41d0846b0616 0x27f44cd8bd7144a 0x1b8437187b713e2 0xd5c2bf8865193a) (w 0x4a469a88630ad2 0x219c34e88610a5a 0x9b465b446b8baa 0x1b646a28a250a9e))) (q (q (w 0x217446f8ab30ca2 0x218c2b481290f92 0x1794240885b1a6a 0x25b22eac80b03ca) (w 0x153c0e2829b0206 0x153a37bc9f111be 0x15a44bfca25196e 0xa6407f89649737)) (q (w 0x1b745818255043a 0x2184290817f1736 0x15fc295852d0a72 0x20843c186f70dc2) (w 0x217469a88630ad2 0x202c0f281290f92 0x175449085d510ce 0x1634432446b88d6))))) (q (q (q (q (w 0x98c220821d0bab 0x35140bf826b0bb6 0x260450f865103da 0x4a45598ac111be) (w 0x71442d84811042 0x17943f985670abe 0x9fc2198a9c8883 0x5a43268d270cce)) (q (w 0xbcc1c381af0c3a 0x19442bf85811a8a 0x20d455988df13da 0x12042de87c910ba) (w 0x9fe2f2885b1a56 0x2162220c24b0882 0xc2c07a81031202 0x179442d85650536))) (q (q (w 0x1f2c22e89648c3b 0x34f2326c85f19ae 0x19344308d3104d6 0x219c3f9855f03a2) (w 0x193622088210f06 0x14dc29c8c4b0b01 0x1edc5c386e107b2 0x159c6a088df0e26)) (q (w 0x350c68188650c9a 0x1f2442e88351042 0x11ac22088670252 0x5fc6898c908883) (w 0x19364c9852102e2 0x1f2c2ed8baf0ba9 0x1934295853f0afe 0x62412681d110c2)))) (q (q (q (w 0x26d450f8d4f0c3a 0x4a42f18ac10c06 0x1b842f284811016 0x1fcc43188211a6e) (w 0x351413685f10c5e 0x1f2442e8d370ca2 0x1e0c2f2885b1016 0x18760818af68bab)) (q (w 0x2bde4b68985093e 0x20845d8c78311be 0x171c2ed857e9897 0x218431c864c98d7) (w 0x2bdc635852b0a5a 0x1b8438088210f06 0x219c49085e71896 0x1fcc43184410baa))) (q (q (w 0x1bdc3c1444188d6 0x17562b481291042 0x314c1198231079d 0x124442c8971146a) (w 0x122419b866707aa 0x20843c18d430bc2 0x15fc103853702d2 0x1754370871114ae)) (q (w 0x217441a827f10ce 0x15a423587f30f92 0x2a72326c24b0882 0x349c333871307ba) (w 0x9b41c3838902d2 0x1b846958d4514ae 0x34dc240885b0ca2 0x1f2442e88350bca))))))) (q (q (q (q (q (q (w 0x75c2624c4b8ad2 0x14ac430899302e2 0x1bdc370857f188a 0x312c43388210f06) (w 0x151c23587f30252 0x193440584410ad2 0x17c431481928883 0x216430e87828327)) (q (w 0x1e0a235c489091e 0x2bdc3c144c58206 0x20845d887e08c3b 0x1874240464d90c6) (w 0x13162628a348c3b 0x24e442382ed063d 0x134c247849708d6 0x218c42e883509aa))) (q (q (w 0x3d469746f78cf2 0x1f86185855b0536 0x9ac49688b702cd 0x193251ac2330552) (w 0xf2451e45d58baa 0x2bde01c8b6a8c9b 0x2a745d8c3d7170d 0xe2433489390b52)) (q (w 0x34e44b486f7070e 0x120442d8ab31a56 0x1bde094885d106a 0x172430e8bb1118d) (w 0x2ec609487c9106a 0x1d8449089eb02cd 0x2ec43b0c26b04f6 0x1c0437085810b06)))) (q (q (q (w 0x327443288210baa 0x2ec622084ef10ce 0x108427184890e25 0x172430e81350aea) (w 0x179443382a90b8e 0x32745d8876106ee 0x219437b85e510ce 0x1abc328844109de)) (q (w 0x218c41085d50e02 0x16042ef84d28c3b 0x1f843e185128def 0xacc47c89b50aea) (w 0x217441a8ab31582 0xe241c383770252 0x13441c0884708d6 0x1bdc1c0884708d6))) (q (q (w 0x1794240885b1a56 0xa8c635446b8b7a 0x11ac433852d0e02 0x1b8438884f30b0a) (w 0x218422085d50d5e 0xaa451a89208aeb 0x13cc2c2846b0aea 0x1104410861d10c2)) (q (w 0x1c4437086af0ca2 0x9fa235c8630baa 0x313213fc5691896 0x24c426281c512da) (w 0x15d641081290466 0xe34081831310b1 0x28940e283310536 0x18762b481290a9e))))) (q (q (q (q (w 0x25b40938b7b0989 0x1b7436a8b031582 0x2084151813d0c3a 0xaa2093c7a30f06) (w 0x15d440581271242 0x14e429b861f0d0a 0x15a452b84c70afe 0x19443e4885d0bce)) (q (w 0x151c27685d50dc2 0x11ac13f88670882 0x80c6508820824f 0x218c093820b0fe6) (w 0x17c4314819084ff 0x14a402c82e08883 0x25fa235c1ff16ee 0x15d62b48ab30db2))) (q (q (w 0x1f2442e85e50902 0x49c107820b0252 0x27ec5cd45d584fe 0x1f2442e8d430542) (w 0x2084107820b0252 0x1fcc34e88610a5a 0x219c13f81270416 0x1644c2461d8baa)) (q (w 0x8ac262896c8c3f 0x7f40e689650f96 0x1f2442e85750c3e 0x208413f820f0252) (w 0x84439e846b032e 0x49c10587f30406 0x7142f5870088d7 0x187c64e81fd0b8e)))) (q (q (q (w 0x21742b4857506ae 0x83c10181290f92 0x84439e820b0fe6 0x1874490827f024e) (w 0x219c23588610a5a 0x254c4c243578baa 0x179c30f81ff0a3a 0x4a43e4885d0aea)) (q (w 0x82c3f9820f0406 0x175409382110e7a 0x9fc2a3835709e2 0x4a636c854e824f) (w 0x2e7213fc48f09a5 0x65c62f4357864e 0x3132262c4ef08d7 0xbb428945758ad2))) (q (q (w 0x2614193896c8bab 0x168452183cc8bd7 0x187601c81fe879b 0x9fa30fc38f1475) (w 0x116c076427f8716 0x2ec2f446f782a2 0x1f2604e80ce8ec3 0x11023f0c3871989)) (q (w 0x231450c41a5834a 0x1fce2b4857e8883 0x17d23b0c0b50ec1 0x1e8a42dc04d008e) (w 0x216c0b4486799f2 0x24de49b81ee9243 0x304a4bfcc0f04c9 0x1a6c21f49fb89de)))))) (q (q (q (q (q (w 0x66c32b443f8c46 0x1a6e27385908caf 0x2caa50cc0c312c9 0xc2c1b74a358382) (w 0x14b43cb8c1a9477 0x2cae0ca823c8f2f 0x3aa57bcaf70aa1 0x16943c84b9b8606)) (q (w 0x303e138877a9763 0x5a2625c6410445 0x10a44af4c4d927a 0x17bc30780fc98bf) (w 0x3f4308868a993b 0x103207ec083076a 0x2308c2ab055e 0xe40bf81e903fe))) (q (q (w 0x2046254cb78406 0xb141b74c4b82ba 0x15be2b7856299af 0x327266ec2cd1451) (w 0x15ba681c049009e 0x13449e456f83a2 0x349610981fc9a27 0x31cc3cd4d2b839a)) (q (w 0x28843ff875898e7 0x34b63e68c9c8fff 0xfcc67c80b30ea1 0x34c602981309a5f) (w 0x34d610a819503fd 0x157269bc00b0211 0x6244ca4add95ba 0x34e60d88992932b)))) (q (q (q (w 0x102269dc2c515d5 0x2a7446d8afb08ce 0x278c4464d3d91ae 0x33fe4468cfe9a83) (w 0x1cd26a1c38111dd 0x2c726a2c74d04e2 0x5841314b1d8416 0x2c745418c429a8f)) (q (w 0x6660cc823c9a93 0x2032661ccc30479 0x284a6a5c859017e 0xbb416a4d4d81ee) (w 0x26d419884729aa3 0x354e2468ac10c5a 0x326aac5f91271 0xcc08b4d578016))) (q (q (w 0x351e0b28d469ab3 0x7ca142c285171d 0x2b1a5c7c15b02b2 0x3fc4b94d5b8416) (w 0x357e46385829abb 0x3072508ca1104b5 0x183c07d4c1d89ca 0x6e414740fb8bde)) (q (w 0x11cc12f84708c1f 0x32160c48c8484bf 0x214a6b0c2cd0a31 0x303c3c94d638ad2) (w 0x20241388856981f 0x2bf41388c989acb 0x359e00586b695fb 0x35a622b80a501d9))))) (q (q (q (q (w 0x21ac3e6883711e9 0x35b60da89e89ad7 0x3c26b7c48f10e1 0xe41b74d71836a) (w 0x35d61d28a129ae7 0x35de07c831908e9 0x339a6bcc23502c9 0x6246414d7b83b6)) (q (w 0x31d400583cc9afb 0x20ac65e883098eb 0x207c029879c9aff 0x7142b3892e9b03) (w 0x2dee05f8b7a925f 0x360e0a081470ea1 0x34f621580b11a79 0x36163af843b10ad))) (q (q (w 0x149a21dc43b1061 0x1d146ab4d87858a 0x10ee21d875a9aaf 0x134426983811b09) (w 0x4fc0a287509b0b 0x1cbc09d872a828b 0xc9c5744145828a 0x330e0b98cc29b13)) (q (w 0x10726c5c51d083d 0x3240b34d8d8e52 0xb7c5ef8d8c9b1f 0x1ca43f287029b1b) (w 0x323c28482df17be 0x36362848d8c9b23 0x147a0ccc1730331 0xb7c20e4d938a06)))) (q (q (q (w 0x365e01c89109b2b 0x160254cc0c31531 0x27a411e4d5f9abe 0x36661c58a56847b) (w 0x15926cdc5690e25 0x1e2c6b34d9d82c6 0x367e1c5872c9acf 0x20826d0cbfb10c5)) (q (w 0x1e0a6d1c75b0856 0x8a6d2c74f0856 0x1b603680710606 0x34ba181c33f18f1) (w 0x12fc5f84c798496 0x309e25d8c2697e3 0x22da697c4bd1aed 0x12fc68348b78122))) (q (q (w 0x341e2618d1a897f 0x343a25ac4b515bd 0x12c413f4adf846e 0x12c627d8af884ff) (w 0x309257cc15b1709 0x13044c84b8582be 0x309641b8d2c9323 0x2fd225bc4b712d5)) (q (w 0x333414d496b8986 0x2b6625d8ad897eb 0x2e12628c4bb18a1 0x12ec12f4b8589fe) (w 0xf8415e832a84bf 0x339a195ca01079e 0x76c0eb44bb83ba 0x343e2b4887c999b))))))))) (q (q (q (q (q (q (q (q (w 0x306a66cccd90f59 0x184441a4d1b8ad2 0x306c46488d28c23 0x34b611881649193) (w 0x20926bbc19b191d 0x2ca2410c8210852 0x2a6c64940098012 0x6a42e34b2991c2)) (q (w 0x145400d8b609b4f 0x2b5e1628ad68037 0x2caa5b0c02f15f1 0x1a440d44b2b82e6) (w 0x36340db8d908353 0xb0a6c6c71f1782 0x279c5584b6f96de 0x32642148cf29b23))) (q (q (w 0x20844184c998f96 0x36a61188cd29043 0x339a09fc13f0959 0x8d466944ad839a) (w 0x32460b18c909b57 0x7b24d2c0c91349 0x51c3ad4dad8416 0x8cc47e8a789b5f)) (q (w 0x8c40648a7491fb 0x36ce1f5859c9b63 0x139c16283a10805 0x351a6dac52d0b4a) (w 0x2e72653c167194e 0x20ba6dbc3270d2a 0x26453e4db98b4a 0x131c2f34a7d84d2)))) (q (q (q (w 0xa6411881629b77 0x31c50c4dbd8536 0x2740a580e89433 0x37060a581149b7f) (w 0x5fc13584e51211 0x9a413285a10b46 0x5043b949098b3a 0x37160a086749b87)) (q (w 0x1eb26e3c1410f41 0x3fc6e24dc98282 0x14b44844dcb9b86 0x373600f806e9213) (w 0x248a6e7c2351729 0x5043d94dd1864e 0xae41ef8c8a9ba7 0x57c2c84c8b87a2))) (q (q (w 0xea434d4dd582ba 0x322e6458a4c8d37 0x375e3d08aa10f5d 0x59c0b7816518f5) (w 0x376e14082649bb3 0x36e63888db90bc1 0x3ba346c0990d19 0x3672077c2f905fa)) (q (w 0x2546464ddd864e 0x377e4f384a8991b 0x35d26f0c1410f55 0x13044314d75875a) (w 0x130c4244de38f5e 0x1bc267accf50f4a 0xf7c1e74de5864e 0xfd41fd84029bcf))))) (q (q (q (q (w 0x1eac261884e87eb 0x1eb4261885087f7 0x37a609c875e8807 0x7fc10081b90959) (w 0x21bc25e87ac895b 0x1eac25e886c9bd7 0x49c260879c9bdb 0x19d45ea8b949bdf)) (q (w 0x2e5627881270982 0x25fa6f8cb450dbd 0x13c424085e51af2 0x33243fd4b95972a) (w 0x49c58b84c102ce 0x12045ca861f064e 0x8d41e489088ff7 0x274426081670f5a))) (q (q (w 0x187c2f28127162e 0x26143fd8481172a 0x16846e781648ff7 0x130c3e349098786) (w 0x2c7c0b34b958cea 0x24242788b3d14d2 0x1fec1e189e30902 0x19d425e87ce8ff7)) (q (w 0x24264c1836c8f9f 0x35e63ce84bd1045 0x1f3a484c4151211 0x37ce3fd896d0192) (w 0x139416288f31395 0x107c210844b0b46 0xf1c58f859d0b42 0xdb26fac481046a)))) (q (q (q (w 0xee45254df7881e 0x1f3a6fcc38f1306 0x25b46f98deb1bea 0x110c39247fb8ff6) (w 0x1eb44f987b09be7 0x259426086749beb 0x218426087ac92cb 0x1c04200860490c3)) (q (w 0x28741fa88d311e6 0x130429687b113b6 0x12042f2812713a2 0xfd66f188610ff6) (w 0x231437087111b4d 0x289421a86d713e2 0x139c2b4852d13e6 0x13cc34983f48803))) (q (q (w 0xfd64c2896d0ff6 0x18165288c2b1495 0x120423f83b71211 0xb141d08b189213) (w 0x23140f18bd70b8a 0x1c4438b88b113fa 0x10024edc52d09ce 0x31c48487550616)) (q (w 0x193c33781570fb2 0x37c424489a70b4a 0x242636f85a513b6 0x1aea10dc21b08fd) (w 0x1aac5ca89090bca 0xfd43fd84810d5a 0x22244f988909213 0xc843028885111a)))))) (q (q (q (q (q (w 0x13645ce4a4b8616 0x2934210844b1496 0x242406483c5134a 0x24261fa87fb0902) (w 0x27cc6fa84bd10e5 0x139c3a54a4b9bd6 0x27c432581e31a7e 0x80c10582111162)) (q (w 0x28bc4ae82c50e02 0x3384185827b06da 0x37ac210844d1496 0x2c66240856919ea) (w 0x171c1018d3f1861 0x1b5438088cb0552 0x1b2c36188b10cb6 0x4d40bf826b0a2e))) (q (q (w 0x9a453a8265058a 0x2c646918b4909c6 0xe3c15e87fb0ad2 0xfd46f680c90c0a) (w 0x37ac296848119ea 0x21c425e87ae8d87 0xa7c4588db89633 0x25c0bf81f90a2e)) (q (w 0x10641628a7504d2 0x13641b683711a46 0x14b43618489067e 0x18141c78deb0ff6) (w 0xfd46f687cf0192 0x2c642b4848119ea 0x17944e5429f9212 0xa7e2408909053e)))) (q (q (q (w 0x2932361cddd1729 0x3241e28b3d162e 0x1fec27984810d86 0x1cfa484c29f07ea) (w 0x8443b98a4d897a 0x108426f811712b6 0x9ac20c80950116 0x7e41338a7d04d2)) (q (w 0x27d432588bb03a6 0xd2c2f289cb0a5a 0x71401c8567069e 0xc8c1a083710aba) (w 0x1f3c0648605071e 0x24246f58cf51bda 0x1fec2798481053e 0x276c59a429f87ea))) (q (q (w 0x22246568891069f 0x21521fac885111a 0x130c42947fb8986 0x1fec3d849098f5e) (w 0xd3e2d2834e8ff7 0x1ec24adc4491601 0x23ca4edc873097a 0x139c4f988f380c2)) (q (w 0x27ce4468889195a 0x222465685691521 0x27e42be49f58a5a 0x28145eb49f98a9a) (w 0x29346684a058ad2 0x2f442b14a4d841a 0x244e06489129523 0x2f463b984c3103d))))) (q (q (q (q (w 0x37ba5e3cbc712d9 0x13044b28bc71676 0x82c0f84bc7824e 0x49c260877297af) (w 0x2f1e2408bc7093e 0x364c3944c2b92da 0x2f4c0b38bc08e53 0x25626c9c2df0df6)) (q (w 0x242c27681671b1e 0x112c2248a690c36 0x12045ef82df1b26 0x2566615829f0a12) (w 0x2e5451ec3c51479 0x103c276890a9b4f 0x1e726eec3c31b73 0x2e526f8c81f0986))) (q (q (w 0x30ac26f89a5934a 0x2f426fac9590902 0x369c2418b950202 0x37d427184491bba) (w 0x25641fd8c2b053e 0x2e745ca4bd18902 0x37d42718a69064a 0xfec615848117a2)) (q (w 0x82c2bf4bd192b2 0x271429589ed1bbb 0x2cd434e851f0e32 0xa7c48484ed0ad2) (w 0x231a38cc7fb139e 0x178421a87750efe 0x1c0438885c90b8e 0x1a54272858b13fa)))) (q (q (q (w 0x338c2d2827b0e32 0x31c3fd83a108ee 0xb7420e889f082e 0x126c24f8a690586) (w 0x273c5e88489093a 0x30ac14f848107f6 0x33d424085e512b2 0x13744d2443592b2)) (q (w 0x33d44c284350902 0x25661db89828e33 0x83466884c10e79 0x2f7c5348d92934b) (w 0x120421a838f0a12 0x25924e2c29f0e32 0x242c1b38bd1973a 0x25b41c9829f09da))) (q (q (w 0x179421a87191386 0x2e740b34c2b8902 0xe3c61585eb162e 0x25b424084350e32) (w 0x25ec6044c2b938a 0x14245ef86fb0e06 0x10d424084d7053e 0x25b44e1897a9813)) (q (w 0x1c6421a84811812 0x269452b4c099856 0x27c44e386e11166 0x13944fc854d0a56) (w 0xc2c1b385691b9e 0x1ac423f8de312ca 0x270c4c1897b077a 0xe5c60489c512da))))))) (q (q (q (q (q (q (w 0xddc14f84810e32 0x28d40cc429f886a 0x1e6c26188088333 0x369c6f84435853e) (w 0x14ac29144c3930a 0xb745e98b768a47 0x1c663bb8aaa8d63 0x1064241808f1729)) (q (w 0x29a2459c9850eef 0x27d444249a58642 0x22144f98890938b 0x36342408421134a) (w 0x37dc23f49f389da 0x130c24085e513e6 0x2a2c207890493e7 0x1b7a4f9c4c313e6))) (q (q (w 0x1aec35586ad1b6a 0x27d65ce847f06da 0x120c20c808f187d 0x169420049f9853e) (w 0x193c33786df0eaa 0xf1435586ad02ae 0x10062618d9313f2 0x120c20c808f020d)) (q (w 0xf1453386048dbf 0x28d624088910d76 0x1b7c5ea8d17052d 0x5943df46df8832) (w 0x1b7c1e2847d14cf 0xc8451a8401029a 0x138c2f289f50616 0x12044f984c31b26)))) (q (q (q (w 0x10046db86c28803 0x130c4f98d9309e6 0x1e6c260880a8803 0x332c14c46c3853e) (w 0x9c43d883fd043a 0x49c4e884c11bde 0x100436185e507fb 0x36344e244018902)) (q (w 0x29a42808891162e 0x202e24084210896 0x2224442852d1409 0x260c4468891195a) (w 0x260a4e2c3a1076e 0x241458b83b70a02 0x271410d49f3871e 0x27cc27685e51b1a))) (q (q (w 0x10041c783771016 0x1b0a200c4810986 0x1cba1fec40107fa 0xff2200c73d0982) (w 0x20321fec4810bca 0x130e14f879b097a 0x169467a88f31495 0x1cf64ed8deb09ce)) (q (w 0x2db417684631ad5 0x27c42898535144a 0x9c42e387011162 0x139c39e834f07b6) (w 0x25b46c68deb0a5a 0x272c2d284c319ea 0x13b41fe8b1913b6 0x14545b28bec88c7))))) (q (q (q (q (w 0x1b9445889fd118a 0x14b4273857d0dc2 0xddc6c685691bd6 0x25b458c84ed08c6) (w 0x272c2d284c319ea 0x29a2231c3fd13b6 0x25f46c985358646 0x232c39b473d8902)) (q (w 0x23ce10181fa9017 0x74c46482a51015 0x22ec2ae85650ace 0x29a44e681890c96) (w 0x9d4162865b1162 0x33841b6870b0e02 0x1084226853511a6 0x130c6f6896d0902))) (q (q (w 0x32846bc480b99ea 0xaa449982030c96 0x9c42e3870b0cb6 0x14b440584e3026a) (w 0x120439e8deb09e6 0x130c6f68cf512da 0x118c4ed89cb0b4a 0x29a4240446387fa)) (q (w 0x1f3a385cded12da 0x1c2c4b68cf50df6 0x9c426146fb87fa 0x1cfc25e872e9017) (w 0x27b42c18211097b 0x14b413885c70e0e 0xe5c1c786fb1bd6 0x272c2d2846306ee)))) (q (q (q (w 0x130c4ed8cf50902 0x71454843fd87fa 0x293412c86470c92 0x118e6f584c30312) (w 0xff624085e507f9 0x168c2ce80951729 0x108436b88c50b92 0x12042268ce304ea)) (q (w 0x11fc1858a25086a 0x1ddc1fe83c30906 0x2aac15e8ab109ca 0xff41e18909139e) (w 0x27e40a686de8c8f 0x120432389a509c6 0xff41e1847f13c6 0x1c644d2821a8c8f))) (q (q (w 0xf0c4f1847f0c8e 0x153210dc3fd0902 0x5fc27282590c8a 0xc1417c8bbd0a3e) (w 0x8744d786dc860b 0xfa4272859d0a9a 0x1002322c3bd1622 0x84410583c913aa)) (q (w 0x2184278895d1562 0xb0c17c83051222 0xc8455b8c790c8a 0x15a41388bd10616) (w 0x26141fe8481024e 0x27446f186c31386 0x1dca182c4210436 0x12044658401029e)))))) (q (q (q (q (q (w 0xf244b24401826a 0x289427287d71562 0xc2c200865113e2 0x13041fe84e317a2) (w 0x27442408271024e 0x314c3b944018d86 0x10044c183bd1bde 0x378c18281270982)) (q (w 0x120410d89851386 0x31e4433421b87fa 0x12042f2821a860b 0x2cf453488b28437) (w 0x12041e189e3120a 0x2f42200c21b07fa 0x86e10d84010bd6 0x9641e380ab1579))) (q (q (w 0x14ac293817f02c2 0x1b5c58188c50b96 0x139451282df0dba 0x25f416f87290616) (w 0x275400644018842 0x82c10883c714b6 0x37ac278895d1562 0x110c67082750802)) (q (w 0x37b467a8421089a 0x272c58c83fd0986 0x86c4b684810bca 0xf1c69185a08803) (w 0x10046c984f10f9e 0x86c1fe896d19ea 0x171c10e859e8803 0x2c0c462827104ae)))) (q (q (q (w 0x14b42be86ed0dca 0x13c42f285691396 0xee405587031bd6 0xe3c4c18df914d2) (w 0x120458c840106ee 0x25b42618ded19ea 0x2ac2200c3fd0436 0x1c0445881e309ca)) (q (w 0x37ac162840f145e 0x33844be836d04ea 0x108422684430a6a 0x10044e583fd0986) (w 0x25b467a8ded0bca 0x1682260c21b0902 0x1f3c5ea8be90d42 0x37ac296880b0832))) (q (q (w 0x272c1fe84c11b26 0xb14240896d0bca 0x14d610d8cf506da 0x14d42cfc3c70f9d) (w 0x14d610d896d07fa 0x156c5158a410c95 0x105c2d082c506d6 0x18141e38d230156)) (q (w 0x14b429a83230f9e 0x13044058d931bd6 0xa7c24085e51396 0xff44b684c31bda) (w 0x130610d8cf50802 0x12042f2880b1395 0xe5c25e45358436 0x86c67a84810982))))) (q (q (q (q (w 0x33840a185fe897b 0x12f45208d170422 0x14b429a84630c96 0xd9c6f585e51396) (w 0x2ac20b870306d2 0x260c6fc870b0772 0x13041bb8397071e 0x25b467a8ded0802)) (q (w 0xa7c24083fd0436 0x179413889ce8437 0x171a14fc4350902 0x2c0c46282590a46) (w 0x2cd4055871b0e2e 0x86c24482dd083a 0xda62d28909086a 0x273c1b4834f0805))) (q (q (w 0x13b4484829f0bca 0xb0c53487fb0912 0x120410d849b093a 0xa646f8436987f6) (w 0x1a542728a07043a 0x107423b84790156 0xfec5348435082e 0x86c24085a5093a)) (q (w 0x37c44018bee87fb 0x298c5ea80ab1456 0x14b434a847708f6 0xb1416e840309e6) (w 0xa7c2f289cf07fa 0x1fec21a82c306d2 0x86c24d849d07f6 0x2c5c1fa429f8902)))) (q (q (q (w 0x364c16c84f30586 0x12242f284d919be 0xa7c240849b093a 0x2b542e3429f8436) (w 0x22c4581870104ae 0x14b427285130d96 0x17944e78ab104e2 0x227c16282dd0806)) (q (w 0x126c21a8a690586 0x120424e8a630156 0xa7c1e189e30436 0x29a405382c286d3) (w 0xa7c1b483c313c6 0x120410d849b093a 0x120426d821a814f 0x86a053cbc7014e))) (q (q (w 0x37aa14fc48109b2 0x2c642768d8d069e 0x33d44ed89cb0912 0xd3e053821b12da) (w 0x37b415e834b15b9 0xda60538cf50436 0x28ac32588031af1 0x1f3c5ea8271011e)) (q (w 0x298c20b80ab058a 0xda41618a6907c2 0x1cf46f584f30a5a 0x272c10d8ded0986) (w 0x25b467a895b069e 0x35e21b4c0a70902 0x1c0c1b384f30e1a 0x135c4c183e1082e)))))))) (q (q (q (q (q (q (q (w 0x12041a78369071e 0x37b467a896d0436 0x167c558434f814e 0xa7c6c984f113ce) (w 0x25b41a78cf50436 0x1bbc34a4367814e 0x19721b4c9e71562 0x105c2ce82c50b46)) (q (w 0x9c43e783c71a46 0x13bc6f5852d053e 0x37b410d836909ca 0xd3c4b689cb0986) (w 0x1f3a10dc0a706ce 0x120410d844915a6 0x29c67a896d069e 0x3242053c4810bca))) (q (q (w 0x5ac647421b82da 0x59c10d429f82c2 0xd3e0ef80368437 0x227a1b3c06f00e6) (w 0x15a42a84369978a 0xfee196837487eb 0x3ac07882450151 0x100605388de87fb)) (q (w 0x1da2201c13d0e59 0x1e9221ac813015e 0x9bc5c544639bae 0x1d6c39b8211015e) (w 0x29c09a814d029e 0x1d9409b87a688f3 0x371c4254137828a 0x12060a0887c828b)))) (q (q (q (w 0x1eba25ec1410f49 0x1a7c62844c18902 0x135e05388d88987 0x4e43a744db98a2) (w 0x14d60538a9c8a47 0x13bc1a589e7095d 0xae4254459f96f2 0x6245f945eb856e)) (q (w 0x12f443445ff814e 0x13bc1a58dde897b 0x13946c8460596f2 0x191e4f18b6e8c8b) (w 0x29c5a88a3115e5 0x9cc0c282588c97 0x976048825c84e7 0x26c232ec0a70c59))) (q (q (w 0xe0442446a1814e 0x1b5e1898a248d87 0x1b763d0813d0e75 0x3aa36fcdc30f0d) (w 0x1e8237dc09d018a 0x29c31687078702 0x1c2e16e8bb88c5b 0x1dca386c4e50dad)) (q (w 0x168c53047178a46 0x2b046cd8aa10daa 0x1e043c787198626 0x1474171471b814e) (w 0x1c6e244871a8e77 0x158a38ac3e10e29 0xcfc51c83c702c6 0x167c38a84af0696))))) (q (q (q (q (w 0x136438d8c390956 0x1c62255c7850956 0xf846d9459f814e 0x18e605386388e2b) (w 0x329a38cc1410f39 0x8cc0cd82690192 0x1cf61d088e48e37 0x58a0ebc03103ad)) (q (w 0x1dde4988b9701fe 0x20b238cc7191049 0x1f3e244881f1542 0x2e123ebcaa110f9) (w 0x1c4436b85e11596 0x1a9434f89ed0db2 0x29c2b4831308de 0x129c65586468d3f))) (q (q (w 0x194c34446a5894a 0x27c44b386e10e22 0x29c1c085690db6 0x194c32286d68ca7) (w 0x1a7c1d086a5104a 0x20a440f882d1062 0x230a322c5090912 0x12242cb8653814e)) (q (w 0x17f462e47fb8742 0x25bc4a2821d16ee 0x213c42b88090ca6 0x25ba329c0a70912) (w 0x2242358c4d90d62 0x1ac434fc8890d3e 0x191c1d087fb0ca6 0x1424244871b09b2)))) (q (q (q (w 0x1a92323c4a7094a 0x25ba352c5010ff6 0x1a7c35286470e16 0xe8428484890ca6) (w 0x1ddc25286a51562 0x194e07f81668c8f 0x12ac32286470bcd 0x310c1528a568c8b)) (q (w 0x1b6c4f889670dc2 0x130c37046478702 0x2d8c0e48a570056 0x15440be86bf0c66) (w 0x15a41c08647144a 0x20b441388250626 0x79428487bd103e 0x130e18c8af88393))) (q (q (w 0x254407f8163052d 0x12240e48647962a 0x12ac32285e50b0a 0x51c5b886e88393) (w 0x29c42588090ebe 0x36bc22986a08d3f 0x15a452b8d490dc2 0x4189820b0702)) (q (w 0x29c40f882d104a 0x1a9607f87c68d43 0x12242f286470d41 0x82c0298bf88d43) (w 0x203c5dd87a70eca 0x1e9c3b28139014e 0x19140e486a08d63 0x191c41141c98956)))))) (q (q (q (q (q (w 0x72625581c90c8b 0x2ac41d086470f9d 0x12ac0e484f113ce 0x1794322c4ab0c8a) (w 0xacc0a28a9c8d43 0x237c4cd86e115a2 0x20cc6b188511582 0x1b6e053884b109a)) (q (w 0x10842cf8b0b10f9 0x12041c086428b3f 0xe843eb84631542 0x1b6c2f5859f1472) (w 0x13c44f384a9065e 0x72432285bd0d42 0xaca231c4890b0a 0x2c2c55a899b0a5e))) (q (q (w 0x15a443588371582 0x21a419780a70702 0x161424486a10952 0x21c442485bd13ce) (w 0x13c4322846310de 0x2a7c33441c98392 0x176c2968c1b16c6 0x192c6bf882b0b56)) (q (w 0x237c4da86e10e02 0x20a440282711582 0x20c440e88270f7a 0x2c7c10d4463814e) (w 0x32ac4b782e908c6 0x12ac24484a5094e 0x118e40f81c91052 0x20941c08ae50f39)))) (q (q (q (w 0x207c24484630903 0x13945744463814e 0x19161018c008b3f 0x26a2255c6470955) (w 0x28e2325c34b067e 0x118a1f3c3e107ce 0x9c453b44638956 0x1b6e2f284628d43)) (q (w 0x1b6c2448481103d 0x14c4d14481814e 0x28e41e381628e17 0x18b43858c428e37) (w 0x1a7c358820b1b06 0x122438d842108a6 0x158c05381c50002 0xd2c23184810c96))) (q (q (w 0x18141f384a9067e 0x158e36d85eb0392 0x15bc66d8da91a8d 0xd2c19f855d0902) (w 0x17ac23183e70952 0x158c0e486db0c0a 0x72425588228393 0x118e05389448393)) (q (w 0x29c021821113a5 0x12a60538ac68903 0xaa2201c4030ee5 0x356c44044ab8c8a) (w 0x23b46c24563814e 0x17ae6e988808adf 0x15ba302c7f1101d 0x29c351456f814e))))) (q (q (q (q (w 0x191662787ae8c5b 0x192e0e483e718a9 0xeba34fcc2f10ad 0x4b21d7c96f1956) (w 0x29c098412d814e 0x101e05384068263 0x134226ac0a709a9 0x29c09744d1814e)) (q (w 0x4ce0538132825f 0x11c2239c0a708e5 0x29c2374471814e 0x134e05384d288df) (w 0x102a267c0a7099d 0x29c206440b814e 0x10260538408881b 0x253a23ac0a708e9))) (q (q (w 0x29c1b046a3814e 0xd8e053836286c3 0xd921afc0a706bd 0x29c46e4365814e) (w 0x1b6e05389e48d63 0x2a6a385c0a713a5 0x29c49a471b814e 0x1f3e0538b048f8f)) (q (w 0x1eda3ebc0a711ed 0x29c2f147b7814e 0x1fc60538ac08bc7 0x2aca3fdc0a711ad) (w 0x29c37a480b814e 0xc7e053831e8deb 0x2d6a16bc0a705ad 0x29c5af4861814e)))) (q (q (q (w 0x22ce05388da90cf 0x1b9a461c0a716b1 0x29c00046e7814e 0x155605385548003) (w 0x23ba464c0a7144d 0x29c55a48cb814e 0x174605385d091af 0x16ca46cc0a7170d)) (q (w 0x29c47f45b3814e 0x1c4e053871291b7 0x26aa2bac0a70ae9 0x29c5ee48dd814e) (w 0x2396053899491bf 0x354a476c0a7196d 0x29c69e48ef814e 0x23fe0538d5a91ef))) (q (q (w 0x1fda484c0a71651 0x29c6cd47f7814e 0x238605388e0926b 0x350a308c0a70c21) (w 0x29c4f74945814e 0x24560538914929f 0x4fa4adc0a71a61 0x3d423a40a7814e)) (q (w 0x192e535864a827f 0x102a4aec1fd0001 0xc143cd496595f6 0x16c463a430599f2) (w 0x7fc00045b1810a 0x26164c7840c92db 0x32ea4c7c0430261 0xc844be499583a6))))))) (q (q (q (q (q (w 0xe445528d929347 0x2b5c1b1439192fa 0x235646a84d29357 0x19a21d7c49f075d) (w 0x2219c4330872 0x89c66944398cae 0x134c19d8580935f 0xcee1c386af0dc2)) (q (w 0x134a4d8c05306c5 0x16e24e1c379091a 0x90e13284190486 0x4c22dcc1030535) (w 0x20c5094937926e 0x69c0f643d987b2 0x5c0d38a14938b 0x7c40f7807b0056))) (q (q (w 0x24943018131025e 0x26ce4d984d2802f 0x15fc4e5c1af0961 0x64e4e28192939f) (w 0x5e32d80170551 0x2b406b80790259 0x2b612185d680f3 0x2b417d8b4104cd)) (q (w 0x2b62298289083a 0x35e26784010d5d 0x35a121c1410f61 0x22a407940d78852) (w 0x3ac454807485f7 0x274649285e2938b 0x4f43d849d38266 0x24407549d58e96)))) (q (q (q (w 0x1ab407f809d0532 0x25bc26c801f105e 0x21fc09a888d0f22 0x1ab24edc9d50486) (w 0x276c09a87911752 0x278c019879093c7 0x4d44ed84e3156e 0x278e121887f111a)) (q (w 0x1ab24f2c4010dc1 0x47a4f3c0eb011e 0x292405289e700d6 0x278c26e8c410f22) (w 0x21fc44689db026a 0x1ec2121c9d50486 0x90c3b789d58272 0xbfc17c8a8a8487))) (q (q (w 0x83610688ae85ff 0xd8a457c9b508e9 0x173c2ce467b8cf6 0x278e0cd852893b7) (w 0xd7a4f3c3a90c59 0xea423a49ef86ee 0x27d619f832893e7 0x4ba4fcc1f10001)) (q (w 0x339a4fec683124a 0x28ea502c28d0516 0x8040004a078072 0x27f64fe8360944f) (w 0x4ba517c12b0819 0x7640004a3181ea 0x28d62008b7c83b3 0x292641588e51009))))) (q (q (q (q (w 0x1ac2525c3a908e1 0x12e44114a4d8072 0xea420644b9905e 0x298e1358a3494c3) (w 0x134a53bc6f308c5 0x27942c14a918912 0x12ae0e984aa93cb 0x2a6e59982f70a3d)) (q (w 0x1fea54ec2cb0a25 0x8442c04ab395f6 0x28d44f6894c956b 0x29dc2c8494d9016) (w 0x2b060e78d2494ef 0x1032549c1391525 0x2c0c2f14ac79566 0x2b5e05f88b295ab))) (q (q (w 0x1a04099840506c9 0x2b961058a3495bb 0xea4582cbdb0fe1 0x11d46978d4c9617) (w 0xb1c4da84930922 0x1c3c3f88aa1059e 0x13e446c4b178626 0x57c2a94b1989fe)) (q (w 0xaac58b4b2982b6 0x2ca41d4870f1632 0x2c5e18987f10daa 0x103258cc0530265) (w 0x2ca623a813306ba 0x2599c9691015 0x29bc40544ab8956 0x35625a0c1c514df)))) (q (q (q (w 0x123c2684b59894e 0x2d7e0eb829a96b7 0x2d960b98177042d 0x153a5b6c6d91015) (w 0x9625b0ca2516c2 0x6840fd4b6f91da 0x2dde47c880a96e3 0xdc41b98321176d)) (q (w 0xe2c2694b79922e 0x2e1603e85f296fb 0x83c581825504b2 0x13525c3ca350bc6) (w 0x8446cc4b8b8702 0x29be1898a6e972b 0x33025dbc9d1025d 0x123c32e4bc5864a))) (q (q (w 0xea41898474978f 0x2034404881717a3 0x1ebc5e887b097b7 0xdb25e8c7a10f4a) (w 0x4c43cd4bdd867e 0xc6e198831a97db 0x2fbe21184270cd1 0x19a2362cb330d89)) (q (w 0x1fea5f9c37f06f6 0x2fe6166896592ca 0x1e40d5800f1429 0x3e09880d90552) (w 0x101a06cc5a50e25 0xbe45cf41ab92c2 0x50ac37106e6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(4,19949268501703615915835398),(5,1026919682631073939),(6,9799073808),(7,29233222134314316329596796922178171858345584148490),(11,8782530966338077492384473463119886),(13,487301631484064890391735115939970007236679),(26,66498447125093785481150608),(31,1089995918286594247),(34,113259361722383),(48,114363101438023),(54,53198934889711963091353740),(60,708186330525489717430808944659),(66,9003105606939157643476),(80,64383048328715367900954771),(83,1585320401054195729),(86,75264561531088465625817238),(107,544988887400505424),(108,66528171884636),(119,7416487435122425118868),(125,19948530537361227068293126),(126,4206263018957299736586),(135,121508115734677),(142,127001244287006),(147,1753174),(148,1914089222441812010),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,1288046537603203086),(155,123155504037921),(159,1558330689328922698),(162,123159127375905),(171,1196067),(176,1368210),(177,1400978),(178,1466514),(179,1859730),(180,222108060024866),(181,1384594),(182,1417362),(183,1482898),(190,194621209362531),(199,1089990971155439762),(200,10847144907794660253702),(201,6125540270296067348019052877791266),(204,8929264587446643253417),(206,100067236446375),(207,118761684885527),(208,126456052383911),(210,30831297969689458991448070),(212,4237642502640841575404974045994401460188938274),(213,465522895143708307142464802077541291606022),(221,62870562861605474578579596),(223,534850549165912247018506551433),(228,1094496220117393614),(229,163834346430474),(234,102266259734699),(235,8633859946850014077069),(236,1053944579802603566),(241,1612355193965133894),(259,1657391190573965353),(262,1360112928807968785),(268,11879694480),(269,1925266),(272,168228903346194),(273,168232929878034),(274,8412557571359201657000),(284,837769598330101906),(285,1089971177462849682),(286,599232499111769452597506064552),(289,16241279009),(302,102266997989527),(303,57491443542417847953778846112267059206),(304,828762946816860199),(313,11437526317883373985814),(318,1058459725644046478),(319,1585320401255530513),(322,65288746528717261354746001),(328,136351858401432),(329,111838699131638170830815314),(330,842274297670353043),(335,136354945843346),(345,63140763971218915807341201539184787522),(346,195170025144354),(361,12027664488512367419398),(362,12027736546106405347334),(363,827042477460455760500823244872),(381,564567458777234886729130999944),(383,1058466323519627465),(385,128657693171867),(386,117659959230487),(390,2028466291749516073564784185065478),(391,1089973926376145066),(397,12175256457150223441930),(398,12175328513094859710474),(399,827043686533867342118183862342),(405,73148646149317541103878290),(413,1855536377958367264),(416,129207784546474),(419,1067478470241165512),(420,53199082463666751791022216),(423,112162065580173),(427,1058466873409659027),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(435,62871669612204502599975048),(436,601708682971479263127449272524),(456,75264155693711646371954833),(471,73148535509391543813988509),(472,916177787583101432530488442964),(473,12470512451469814947858),(474,12470512453668838203410),(486,8966135553199758000274),(492,16617236416925606785221221818539524102),(499,8486497687635838484680),(504,73752592536779443454320793),(506,199018785882154),(509,8634058125027982229646),(510,534854175943384603354314457224),(512,413),(513,10470162465),(515,1540279456911474758),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(537,123314123386405014953541657),(538,1031424380426772503),(540,127005942538286),(541,1116994972370608217),(543,2434136767347830231678982132613144),(544,1896143544348737592),(558,102816485187731),(561,420),(565,1121523315976298665),(567,1558296054712647754),(568,1558296054712647706),(569,1558296054712582170),(570,1558295504352788506),(572,68008940267284168001904671),(576,2914837782819508502545),(588,972895731106570441),(596,66524144861216),(597,11806974655894640771104),(598,68915671633582329186009230),(600,4427691511731091472418),(601,1585320400987529296),(602,12987052816778052313120),(603,29319845686869884500394006),(604,599228872333896224760591335446),(605,1067478468093370536),(606,123159932780577),(607,100949106358957323512569887),(608,128657893703713),(609,32342455433374873197830184),(610,9187573052624927580329),(615,1585320401323098192),(616,1585320401323098144),(617,1585320401323032608),(618,1585320401054597152),(619,347),(621,481935743771074586),(628,194620672491619),(629,194621209395299),(630,16242262243),(632,15705358563),(633,16242229475),(634,10551929453568162258970),(646,10847144907794660253719),(657,85772107784223),(666,53332488683552),(669,13282196222757367775272),(670,1058466322915647630),(672,136355080093864),(673,128108541313192),(674,136355079848104),(676,129207784276011),(682,3984933617466851196945),(688,8670987641972487217325),(689,9150593919656718098464),(693,269903271019614747955890028578),(695,9150512885652569948192),(696,15906717868),(697,15906472108),(698,7181451306),(711,9150625516330419536014),(714,1013423729169260689),(719,1058456975590146147),(726,1675405039932162132),(728,5050921699085469258634026959601832),(729,53330005327897),(730,136355885498580),(731,136355885498548),(732,120409073991837),(733,136355885252788),(744,517972787932479526),(746,13208337187768711716937),(750,534854176828936409132123234440),(753,432),(756,14351864145614343323654),(757,136354475212833),(758,14499438098204019736582),(759,14647012050793696149510),(760,213311967002658),(761,4206308036808745959442),(762,14942159955973048975366),(763,15089733908562725388294),(764,224856839094306),(765,1117021357562339383),(766,3449143),(767,463901001343385614),(768,3514655),(769,3547439),(770,123157516566561),(773,3449113),(774,3514649),(775,1116994424628740273),(776,188030850195478),(777,3383583),(778,136355079987377),(780,1026942225773822109),(781,1058460275534569670),(782,96768768655375),(783,8486515704233438339277),(784,220458792583202),(785,14499591248083033849922),(786,3187043),(787,233653402353738),(788,3186983),(790,50583642456090),(791,3186987),(793,3350827),(794,3383599),(796,303),(797,36574249204355436173115448),(798,3186995),(800,11326598117525976858630),(801,436899197002973215),(802,1053962164874338334),(803,16308986013),(805,569521335145023207765188395208),(806,1094495670428459155),(807,1196099),(809,124807120396443),(811,127005942538415),(812,2892097),(813,3547457),(814,53332488618016),(815,10551893412126692425745),(816,3187015),(817,14647165200672710262850),(818,3219787),(819,14942313105852063088706),(820,15052993570294320398402),(821,3318087),(823,1196133),(825,3187019),(826,1196062),(827,74962366992199753001402566),(829,1661872248266997774),(830,1094495670428213395),(831,1121523315976626377),(832,3514703),(835,3187027),(836,1657383493724545103),(838,116010826260627),(840,4021768550024229486626),(841,8929282601847367581903),(842,129207784677578),(845,111829881547431942942285874),(846,1117019716348993711),(847,1117025762320228430),(848,127248408177052279909048358),(849,15200662105623265411104),(850,927844338112880718),(851,3514715),(852,1044962122311065775),(853,15436234854),(854,16241541234),(856,17594266599438),(858,23879015370781403396653070),(859,1278098),(861,16644194424),(864,1121529911972421813),(865,981897974974726225),(866,3948067152569081397327),(867,202317321011280),(871,1914087023150121030),(872,36272091640008665385730114),(873,1666398390298755122),(874,3416427),(875,1630361895557619791),(876,3481963),(877,14508844000472858901004302),(878,113259361976353),(879,15033663521),(883,454634856505781752285016908601761049657410),(884,1441182120482701337),(887,1026942225236975816),(888,8412701699742960402574),(889,3449203),(890,35063091961364546388115530),(891,75263934134590289566924945),(892,1094493471136465043),(893,65289927079803932852248712),(895,396364600662482975),(897,1040450275608510671),(898,122408203798455938494070850),(899,113256207884318),(900,11437373169657520209951),(901,2066251526631850164238),(902,1630427866859266127),(903,27506272499040244306853919),(905,7785513052),(906,133605495578802),(907,10470228001),(908,15033909281),(909,66528171720760),(910,12322888965331752706122),(911,1044962122311327951),(912,1728691),(913,116560246309013),(914,136355885252793),(915,1040449725315375251),(916,1117019716349272262),(920,1121523315976560841),(921,1117027413668823244),(925,1022430378534166695),(926,972895727079022663),(938,10201743384),(944,117570471175457090184601610),(955,133603213631645),(971,13873608934620694151271),(972,1582191371073917348503010435743750),(986,100067437764751),(987,66528238993512),(989,12215009334),(991,11946639506),(993,114363102478407),(995,30790016974870),(996,7896026205001801195669),(997,963869287847886934),(999,544983387359035417),(1001,8966135548799832473746),(1003,66528238829624),(1004,1876114),(1006,8486479672687237652682),(1008,247617327407619545277181337634),(1010,14161338519),(1012,1035943925054292115),(1014,3911160127231346622474),(1016,416),(1017,202317321011248),(1018,1360181098931675150),(1019,66527366414392),(1020,1013428126947156118),(1021,428),(1022,66196621656182437750923407),(1023,136351656902713),(1025,1058448728716075162),(1029,424),(1040,1117015867253014617),(1069,122406174417886809864421391),(1072,8296332496021207130562548075782162),(1075,846853145309220565352855535686),(1103,1094495120471548102),(1104,11678122033),(1105,1504255607157899334),(1106,116011027546259),(1107,196819561537571),(1108,125359158403281),(1109,113813011112078),(1110,1094503917571096746),(1111,1878051077896093722),(1112,3383655),(1113,17594266632214),(1114,1117015865104793657),(1115,12550594707),(1116,8671005660219488985293),(1117,1058459725644292241),(1118,1053944579131490446),(1119,194067560792096),(1120,157783677075488),(1121,1504253408134668358),(1122,3449209),(1123,4464603015927093018658),(1124,846849518089030855946956030024),(1125,53332220182560),(1126,1094503917638443206),(1127,1026940026482163865),(1128,1585320401054597151),(1129,1693419988130259032),(1130,1292586425543950368),(1131,7181500496),(1132,63779392733266),(1133,66528238952536),(1134,7181303856),(1135,26391433527334),(1136,66527433523256),(1137,10551974489564368805902),(1138,463901001410535438),(1139,29319698112917294823981078),(1140,12618090908207934595091),(1141,118211795427475),(1142,3288653839),(1143,436899196801646618),(1144,8707921672962785788108),(1145,96218677297201),(1146,30226244885683271100596258),(1147,3579078225696647274521),(1148,3481959),(1149,136355079921832),(1150,8966153550553756844182),(1151,66524144853024),(1152,1558298803491651610),(1153,117112015798416),(1154,1058466873409683663),(1155,1842038774759366690),(1156,9150675058121719349304),(1157,9150625517433353994438),(1158,1094495670428688586),(1159,8523422700980246069390),(1160,8412692695292820635790),(1161,8486488680436113793171),(1162,66527366348848),(1163,1026937277300465809),(1164,262466865186225991416331452422),(1165,1094475876802961555),(1166,8523418188582915293334),(1167,73450766883216111613165715),(1168,247607956867273801968778362895),(1169,1035945575932575886),(1170,3547423),(1171,1058448728514674830),(1172,11142297321521979711530),(1173,12550619179),(1174,1094477526137757846),(1175,8744526850458294542350),(1176,133603213631658),(1177,175925618925600),(1178,7785504860),(1179,14508844018487257410486286),(1180,15052993577442286829634),(1181,114363101986887),(1182,122407096840658888262115334),(1183,7896134288640320413774),(1184,100617260548135),(1185,108205613165563492789141574),(1186,53332220174368),(1187,264949393987743655112111964166),(1188,1094498968963571890),(1189,15033565217),(1190,544984488548368416),(1191,544988887131815968),(1192,16308986035),(1193,1013423728900579470),(1194,1396182408629731366),(1195,2028466290842674116885172300431366),(1196,68917073739273562312286415),(1197,10551893420373096783894),(1198,96768432914478),(1199,53332421574688),(1200,2028466291749516060052333485178886),(1201,2028478670243140771177216585777168),(1202,48384350666774),(1203,3514721),(1204,3481935),(1205,355810211233259542),(1206,96768164479022),(1207,1026944424931295389),(1208,10537361498),(1209,15033581664),(1210,1523858),(1211,1819509228327788578),(1212,8412701696994047139994),(1213,8412728729038447321295),(1214,1040449725382910154),(1215,9150679559526484951190),(1216,3481903),(1217,1026944424327389391),(1218,1292580927314640918),(1219,116561924391058),(1220,3383607),(1221,1094498968963571893),(1222,3449175),(1223,10551893412126692392977),(1224,26599578080272879938953242),(1225,8560329705972183711912),(1226,1058465771750285468),(1227,1040432131183337622),(1228,9150593984536427307062),(1229,3416445),(1230,1121496924475826326),(1231,14315123807345938333762),(1232,16309330098),(1233,8523382168583667310797),(1234,68917073739274662092333259),(1235,12282151058),(1236,1062978718233223343),(1237,100953275899579284265820174),(1238,1094504467595583658),(1239,968375087236817043),(1240,12322785372643577421855),(1241,1508759207657734176),(1242,3416411),(1243,27506309415048039130251290),(1244,1094503917571162290),(1245,968388282987126926),(1246,108203104070562660382826534),(1247,2744607),(1248,936862535235518608),(1249,12986944727088460570656),(1250,37887480728195765903539943364824760456),(1251,1044962120432017583),(1252,1040432130981970062),(1253,4427691511731091611682),(1254,1612355193964904486),(1255,911160140673584447870495752226),(1256,287),(1257,17044175241230),(1258,133048557641753),(1259,73450582456316567458594962),(1260,1053905541636317214),(1261,1121529911972405426),(1262,8634085096041432768608),(1263,16617195862012337906097615151594356742),(1264,8966144560948835467414),(1265,1040455772025577647),(1266,6979977264),(1267,517964540790104090),(1268,126455515512999),(1269,842274297670213779),(1270,3481969),(1271,1504317179809054790),(1272,3383659),(1273,12765664862997775466522),(1274,121510666289355),(1275,1053962173465280654),(1276,1360182748199043086),(1277,8966176092743230144678),(1278,24181431311140196295327758),(1279,136351858475181),(1280,1053962723422486682),(1281,8486484158686758821927),(1282,9187505471138766872729),(1283,936862535234707471),(1284,12550750259),(1285,972895727415115923),(1286,113812742193233),(1287,102816753819802),(1288,16624574905800796888285198),(1289,2028448957264014187361744988487686),(1290,8412710712440176369806),(1291,16617114724944771795730637837180223498),(1292,100615582834774),(1293,13872496542212319518776),(1294,136347294523422),(1295,3416435),(1296,136349642858551),(1297,2068998919981883390543564107759622),(1298,199018786078794),(1299,93469629595694),(1300,13208332681418425950255),(1301,31435871654542306642878486),(1302,1441218404903419936),(1303,103366367679853274331308047),(1304,1288114707726852110),(1305,1040432681274695830),(1306,3758489632),(1307,986406529451647123),(1308,8486475169637500305608),(1309,936862535235256395),(1310,990912328974688403),(1311,11745247374),(1312,1035927981598785678),(1313,133605831123122),(1314,1058466323519676623),(1315,1058466323049865370),(1316,8486340043495864393742),(1317,12765664863547799822362),(1318,78617229123606),(1319,972895730905194646),(1320,1013428127551529110),(1321,1117027410178801816),(1322,1094495120404332698),(1323,202317320814640),(1324,3449191),(1325,8412692696942356586638),(1326,1058469622188712090),(1327,8412728729038447386839),(1328,12618090910408099020822),(1329,12415533088),(1330,120410617782426),(1331,1261714),(1332,1026944424662982860),(1333,1026944424931451080),(1334,13872496542212252172313),(1335,486447589735653418),(1336,8634058125577939419334),(1337,1914056233065988110),(1338,1035928531555958934),(1339,63228495937586),(1340,1094477526070509718),(1341,8929215044004330725581),(1342,8929174493463661822102),(1343,194070782279728),(1344,119311374598343),(1345,3023201),(1346,1094495120471548054),(1347,120960976511003),(1348,1094498968963555482),(1349,1058466322915647686),(1350,10551929453568162258958),(1351,6715263390866586460175),(1352,1585388571379499040),(1353,1288077324264357913),(1354,1094498968359362743),(1355,133056142303399),(1356,828762948898070675),(1357,8560329705974331482318),(1358,13208337187768711700553),(1359,202317119479885),(1360,481935743771099215),(1361,53332421525578),(1362,1121521666105204940),(1363,127007620407462),(1364,1099011915513651410),(1365,8634067138824709456076),(1366,62871485144761566481203340),(1367,12618090910408166268950),(1368,1117026313418997970),(1369,343),(1370,202317387923473),(1371,1026944424662892697),(1372,134702725243050),(1373,68916704768358342830153928),(1374,1040449725517127830),(1375,12507189738243388162054),(1376,1058442131310518414),(1377,202316381290544),(1378,8929215044004330766538),(1379,47834259308566),(1380,986402131606118542),(1381,202318260568105),(1382,1094477525197996179),(1383,1099011914909311159),(1384,1657384043413250121),(1385,8966090515553747280019),(1386,311),(1387,391843406298734618),(1388,409871001766641678),(1389,1657384043480358991),(1390,8701861847966236941350088009269262),(1391,8966176086144348250259),(1392,2028466291749552967052931537059858),(1393,126455716888743),(1394,3758481440),(1395,127000640020519),(1396,1058470170803519662),(1397,12618090910408166268998),(1398,990912328638898323),(1399,12175256455500821782571),(1400,129207783759947),(1401,1094503917571113162),(1402,129207784538314),(1403,109415461452963107158966287),(1404,450385254390497290),(1405,3514711),(1406,9150404814659709632569),(1407,1396214294534086694),(1408,8929206035155875651785),(1409,3547447),(1410,63779392602162),(1411,1121521666105114777),(1412,9187577554574280941721),(1413,522480784801194034),(1414,1040445877025063113),(1415,8302025743848535433361),(1416,133605831155925),(1417,1950088878576943126),(1418,16308986010),(1419,4243233072146943696927),(1420,10551893420373029634070),(1421,8486466158589753508040),(1422,1657384043010449455),(1423,1094493471136735379),(1424,1842029978868023330),(1425,12550619187),(1426,12549775387),(1427,262473514573395310948597170186),(1428,57496048109911269118111202800784588822),(1429,8929061902373466005673),(1430,1121523315976364201),(1431,1121529913046130869),(1432,1630427871154364490),(1433,335),(1434,1711434386572664924),(1435,129205167055002),(1436,116011027349651),(1437,14161502355),(1438,1058469622188753101),(1439,118207567044679),(1440,94015492808778),(1441,13873608934620693921833),(1442,208914994782300),(1443,16443449524),(1444,8929206035155875692742),(1445,1666456668710273139),(1446,1089999768255258822),(1447,31243321878943707634555287773012210295862385197087),(1448,74962366992199753001500882),(1449,1094504467595583690),(1450,1094503917571219669),(1451,972895730301067417),(1452,68009641239055374371422353),(1453,1585320401255989280),(1454,127558852821063),(1455,70729060313452031253815437),(1456,109411771653784003861135400),(1457,224856839168034),(1458,12148154542),(1459,28723388447),(1460,262466865186225991416331493382),(1461,114363101986891),(1462,363),(1463,11437233557518913028111),(1464,8486322025807343861928),(1465,136128068501605072126751667825461470355474),(1466,1121529913046376658),(1467,359),(1468,69823878784447326914224270),(1469,11437787517865735675935),(1470,1585320401322639377),(1471,213858098962442),(1472,8929282601297611768013),(1473,4243215057748501389391),(1474,4206308036808745959447),(1475,34458075460063491642376224),(1476,129758144053347),(1477,1585320401054588960),(1478,842273746773524627),(1479,166029410197518),(1480,124807925784691),(1481,1094503914618151085),(1482,202317320953873),(1483,133603213631642),(1484,1094495119531794579),(1485,65289705903524282327285908),(1486,120960977551507),(1487,1026942225639629000),(1488,1044962122311000233),(1489,8670987648019868508330),(1490,8670987648019868377263),(1491,133603213394067),(1492,990879889489027212),(1493,1094498968963342483),(1494,8966135553747701907510),(1495,1121529913046163637),(1496,133051376935029),(1497,12550750355),(1498,100065961238582),(1499,17594266632206),(1500,1040455772025569454),(1501,8265118744350733107257),(1502,1040450824827379878),(1503,986403780672282771),(1504,1040455773166624934),(1505,1612398074918617126),(1506,8670960626971792859293),(1507,53332421509152),(1508,1121523865061097589),(1509,8523413693780991590574),(1510,31133529501154859706105866),(1511,114363102445643),(1512,856727655831627959765636988954),(1513,118761685827751),(1514,1466519),(1515,166029410222094),(1516,164383699566626),(1517,7018293144695921571928420030791706),(1518,995409880751382726),(1519,125908511481958),(1520,1666430276538884178),(1521,1040450275608436886),(1522,1089992620221554834),(1523,8486511180284925698087),(1524,134156727279763),(1525,126458401571015),(1526,10552357294983006568462),(1527,123314123386405015691821122),(1528,12322888959833724805134),(1529,15052993570294656000066),(1530,995407130629849244),(1531,12617969311018801094687),(1532,463919145969901590),(1533,8634085116382599127127),(1534,1504255607157899278),(1535,2435177406953227894790),(1536,102816149790890),(1537,11812593810),(1538,1094503367748239538),(1539,102816149790893),(1541,133055739748507),(1542,98967590600734),(1543,136351656935481),(1544,120410080764051),(1545,1040455773099507878),(1546,1094503917571063974),(1547,1094503917638443174),(1548,1630397080600928330),(1549,1657391190574424112),(1550,127004733890631),(1551,995415378779332754),(1552,102816753819818),(1553,224308023312483),(1554,8043185754948442865670),(1555,12322906976431257542726),(1556,8966153565948462940307),(1558,119857237205085),(1560,1089950282781990928),(1561,8486321992267675230262),(1562,1058470170803527855),(1563,1040457423172321486),(1564,121510666248348),(1565,123159933321309),(1566,15704367134),(1568,1026944424327389329),(1569,1585320401323024416),(1570,1657391190574424111),(1571,65289410570967669760229521),(1572,179776862355490),(1573,4206154914420542750726),(1574,247615513354622668202083311622),(1576,12765628834750780792858),(1577,990912328639144093),(1579,136355079987368),(1580,119853277749278),(1581,1094503917571219657),(1583,544988887333396512),(1584,129208119345182),(1585,128104850071694),(1586,74961924229792541808378024),(1587,614089292400864661346956189867),(1588,70730646931632093518160014),(1589,13873608934619888418864),(1590,1008921775722152029),(1591,927841585306673206),(1592,65288783476248604570755208),(1593,927841582420713487),(1595,9187568539678377894089),(1597,1117026313418735794),(1598,118761685475475),(1599,120406858768467),(1600,73450914556265487358607560),(1601,13208386729564038815782),(1602,108202698242195238399959087),(1603,224308023345251),(1604,129207985979598),(1605,73148498570861901555875986),(1606,133605830647955),(1607,1117019716348870822),(1609,1117025763930816617),(1610,1117021365884239977),(1611,8412526041763293757582),(1612,74961665921321318558793817),(1613,1062225701984066208323351543830),(1614,27203266064684118037315590),(1615,13355924648408021327914),(1616,129205167063215),(1617,119857237680279),(1618,968375087236792473),(1620,13651113095330339184727),(1621,8412728729038313152669),(1622,136355684065397),(1623,9150675030637351862389),(1624,124806650757288),(1625,1026919682631073959),(1626,1089984369185931345),(1628,1116992770998689846),(1630,1693419988130259000),(1631,1099011914909573335),(1632,990912328102273181),(1633,8929246551057766998185),(1634,30226244885683271100669986),(1635,842269899086995622),(1636,10403110942),(1638,128654740144299),(1639,129207784317098),(1641,968375087236792467),(1642,1040432681274720431),(1643,936862535503691847),(1644,1035941169831927838),(1646,108202661326189092844003375),(1650,102816082665619),(1651,1026919682631098536),(1652,8486430115490425069607),(1653,828762948898177171),(1654,8486484121854260568154),(1655,8265123242997524987979),(1656,963853886832238615),(1657,1008905284121591904),(1659,117660227665943),(1661,69518842685763405895426071),(1662,1035926881885814886),(1663,1089970077414260850),(1664,1630414672786972714),(1665,222853085791429195569276534799),(1666,9150620988537844391975),(1667,23878056036510077672480790),(1668,11437373169657520111647),(1669,50180385245263533398840790894287929350),(1670,118761685926067),(1671,128657893728352),(1672,1094498966815842487),(1673,1002758937318736161087940681743),(1674,1099011912090706067),(1675,118208976855191),(1676,8265069139324829949967),(1677,1657391190507315248),(1678,101716705263788),(1679,126454038577185),(1680,1099011913835569335),(1681,118761685672083),(1683,14942313113000029519938),(1684,6863017558368784269427),(1685,842269349196734606),(1686,12550856883),(1687,12765628834200420605963),(1689,129207784399023),(1690,824254950418817166),(1691,68916815309192502525001883),(1692,70126220951324129169359015),(1693,12618469225971206258775),(1695,896331460222980056011221336171),(1696,15369650290),(1698,1116992772810154000),(1699,12349530258),(1701,8043744286519219970071),(1703,11143175551486863466534),(1704,12027736552154121953286),(1706,30226724577590381214236706),(1707,810742502202146832),(1710,1008909131405549664),(1711,111225639894958075378270242),(1712,13208332681419566997542),(1713,128656685768782),(1714,1117005969499996217),(1715,98967590600860),(1716,75263491412736369298186390),(1718,126455515504777),(1719,1053962166686457949),(1720,65288783422209257534333078),(1721,936862535504150543),(1722,19109680895795185690677187267669344262),(1723,9150625516330956480680),(1725,1026919682966642856),(1726,108203104088588605979025455),(1727,13873068562593491091512),(1728,113262180294671),(1729,10201341985),(1731,127558852329543),(1732,8670987648569691291822),(1733,8523418197380820164758),(1734,1117019716349255887),(1735,124808999657623),(1737,127008090284239),(1738,1040450275608486038),(1739,8412692695292820635663),(1742,129207784521874),(1743,85771571437649),(1744,8634085150470546735193),(1745,963872585040011353),(1746,963856092365594713),(1748,968376736571383955),(1749,1094492919300546707),(1750,166029410254886),(1752,8486470650642897944723),(1756,5030636815415312259349856510435528),(1757,2031713),(1758,12550856858),(1759,55616380669045303061651592),(1760,5792971277609987088524),(1762,9798688801),(1764,126450683093025),(1765,102814739865633),(1766,62871558931738411075223692),(1767,1094498968963309715),(1768,8671005662968670707854),(1770,203417369329699),(1772,16644989074),(1773,824258249557745814),(1774,202317388120111),(1776,15368724513),(1778,8670996655768945770638),(1779,1089990421198299282),(1780,927825091356794911),(1785,9150688566178265882809),(1788,73450656270314461604733078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e2083c1070905 0x2ac507824717d2 0x3ac6388a3f024e 0x25bc24f801f05b2) (w 0x2d6455b84e30912 0x16541858c970146 0xe5c02c8373058a 0x7c01b806e8973)) (q (w 0x8fc04d4c09867e 0x2f541244c2b81da 0x1bc0b78c2b01ba 0xfb464b803701bb) (w 0x302437782c307d6 0x1642ca833f142a 0x101a124c4b9072e 0x8bc1214c2b9566))) (q (q (w 0x30ac1d083a90136 0x1bc07180df02de 0x2b241a18c970f0a 0x10842268ab7024e) (w 0x165425c824909c6 0xe5c02c8373058a 0x9265b6855281bf 0x74c55b8c2101d9)) (q (w 0x2cc455c44b99176 0x90c3c7859d0b42 0x202c4db86d90752 0x138c210844d024e) (w 0x22404b84b90606 0x42c6518d37012a 0x165418581090f0a 0x3d402c8373058a)))) (q (q (q (w 0x2adc2714553872e 0x2b2623d8321136f 0x2bac2058d4b0f49 0x2db613888309663) (w 0x136455b8033023d 0x37344b74c218146 0x308427181118222 0x37c5648553192e)) (q (w 0x37e02c8595072e 0x42c65180890971 0xc0c64b81110212 0xe5c02c859509c6) (w 0x42625487b28113 0x47c3bd41119322 0x325c0b78a990222 0x1bc09380e701c6))) (q (q (w 0x116c55b8a150686 0x3d40448421089a 0x1641b982c50b2a 0x422044c0df072e) (w 0x2d64084c77b0dfe 0x38c64b816f1532 0xd0c037812701ce 0x1084226845b156e)) (q (w 0x1641b982c50b2a 0x44604480df072e 0x1bbc1f583ed01b9 0x16460484af006e) (w 0x298c63840dd867e 0x325c06e896f003e 0x1654044811109c6 0x84c06f839700b2))))) (q (q (q (q (w 0x29aa044c203042a 0x2adc271849f1812 0x84c04483970642 0x422044c59500b2) (w 0x1dea06ec45b0842 0x1e1206fc4210dfe 0x1fec57d879115d6 0x2ecc3ce80df1a2a)) (q (w 0x5b407380e3023e 0x6ec03782c503b6 0xe5c093842106e6 0x11545b285bb089a) (w 0x149c52440df88b6 0xe410180c30f6a 0x242c48488308213 0x18e40f8411189da))) (q (q (w 0x8d4181c26902fe 0x9ac0dc828f0222 0x1084101810901d2 0xe422d861508b2) (w 0x13b42948a488223 0x234132859d0f6a 0x424088872301ca 0x18541018ba91766)) (q (w 0xe422d84550b76 0x5ac10b410980d2 0x3334084811182da 0x2d9400080df06d6) (w 0x2adc5cf83230686 0x1df206fc08908b2 0xd3c0dd81db17ea 0x426271833f12de)))) (q (q (q (w 0x1bc07981df1a39 0x42461c801f013a 0xcb410d808906d6 0xe5c06f84e3067e) (w 0x347406189fe8213 0x12ba0ddc0f301d6 0x1a40dd83ed013a 0xcb410d810906e6)) (q (w 0x37c27185e5067e 0xc0a06fc089072e 0x5b406181bb0116 0xe468e89ff0002) (w 0xd3c00f806f0bba 0x127c24d8a6b16ca 0xc8455b84e30bca 0x224101839701be))) (q (q (w 0x9a404a848681bf 0x2b8c0b680c30fd2 0x177416d8d1d13fe 0x179426c849b14d6) (w 0x166c1e7410996ca 0x11540b381650b76 0x138c23f8b9d089a 0xdb45b280690212)) (q (w 0x2241cb85e506e2 0x2e744ba410981be 0x42424f81db9982 0x23c5ac410981be) (w 0x34740b58dbf013a 0x2adc1a881e1042e 0x2740dd434f89c6 0x19c1a784d90222)))))) (q (q (q (q (q (w 0xe5c2f2837100d2 0x27fa1a7c0df0112 0x22c0788d1d0606 0x80c26c81bb010e) (w 0x90a043c0010bca 0x1fec06e8afb1662 0x2ecc661844d0842 0x6c429084ef0aae)) (q (w 0x78410b8d1d0ae2 0x18540938beb06a2 0x21c271844d156e 0x1a403382c50222) (w 0x17941b8836d0072 0x37c0448203072e 0x2a32033c34f0212 0x1a640c87b10486))) (q (q (w 0x1632043cb130bc5 0x67429340898b4a 0x37e487886481bb 0x37a084c0bf0d61) (w 0x37e44680ab017e 0x1c2a0ddc14b188d 0x249a0f0c26f015e 0x85e0e981fd0362)) (q (w 0x28aa181c0ff0229 0x14c1b2434f8a5a 0x80c105896c86a3 0x2fc4c28a8c8973) (w 0x155e1c088dc8aa7 0x214c428869b108d 0x1e9a2b8c84910aa 0x1ed66c187650272)))) (q (q (q (w 0x1caa4c2c9dd10f5 0x31fc20449918856 0x2776231898d0a6a 0x15fa515c20b14ad) (w 0xb345304a49987a 0x2b261a1803694c3 0x1e9a571cd0f1bb9 0x26fc1a84b1398b2)) (q (w 0x123c42449bf92b6 0x2e7e02987ac96cb 0x19725f5cde110f1 0x30263d38bf59626) (w 0x376a610c1d30abd 0x213c16142298452 0xd8a615c39b072e 0xbcc4e54c2f870a))) (q (q (w 0x6cc5078ce6987f 0x295c4798000988f 0x66c60948f39456 0x3156059840a989f) (w 0xdca62cc09502c5 0xdca19ec375067a 0xe842034c5d80b2 0xf1c064841e98e3)) (q (w 0x25c5cb4c7585be 0x1e0263fcd2118f3 0x1e82352cb150d4a 0xe5c5384c919bd2) (w 0xaf44cb89b900b6 0x27dc2e785e70e4a 0x2e4c08288fd0a3a 0x164c6588b9719ca))))) (q (q (q (q (w 0x6cc0b38c7f048e 0x3444119826904ca 0x58a123c23304ca 0x91c28ec931116e) (w 0x10a426842478d4a 0x1a9669682628b27 0x2aaa47ec2cd18e1 0x2aae6208397076e)) (q (w 0x33225dc5050975 0x13c25c9c3c90786 0x31c64a483c31b16 0x2a62615c3991855) (w 0x53c5ac42818502 0x19e0a880669533 0xf9a0f0c13903c1 0x4ec47b43e78572))) (q (q (w 0xf6615783d88277 0x35d247bc3f31661 0x16f46dd4b31855e 0x120609e848096b3) (w 0x2422056c0c70159 0x9c43cd49098b7a 0x328e4768d0898ff 0xdc230ec2030c39)) (q (w 0x27ba1a3c8ab068e 0x168c3eb49ef8616 0x355c0218c0c994f 0x1eb466c89cc996f) (w 0x265dc7a30f66 0x36944654195832a 0x332e05586b09987 0x21ea12ec25d0b39)))) (q (q (q (w 0x15cc4784ccd9b92 0x4d408c871699a3 0x1d8c057880c99b7 0x1d6c13d883099bf) (w 0x338e695800099c3 0x16825b8c1cf16e1 0x22ca67ac3c7046e 0x312c12d4cf9815e)) (q (w 0x3476108894c9a2b 0x2012692cc7f0f65 0x32f43d94d2b96da 0xfa42dd4d318f5a) (w 0x34f6108872e9a6f 0x1bea6a1c0c51b7d 0x34643d346fb919e 0x238e01c88e29a33))) (q (q (w 0xaa26a4c2cd080d 0x19a40b48b6304ee 0x121a333c43f0cce 0x14625f2c48517ca) (w 0x15926a6c46314b2 0x157225dc55d0976 0x1eb24fac4e313ea 0x10226a9c815017e)) (q (w 0xe41b24d598742 0x23c0b385a09ab7 0xf0c20c848317aa 0xccc15686e69ad7) (w 0xdf449c46e786be 0x1eca6bac4d109aa 0x32946bcc75104f6 0x8546064d8384d6))))))) (q (q (q (q (q (q (w 0xbec08c4d858426 0x7fc07f809d0366 0x7403987ab1806 0x740b883491b0a) (w 0x340460842fb9b0a 0x29bc3f887a50daa 0x30f402c81c50f42 0x328417d8c010f5e)) (q (w 0xbee6c281351806 0x22c06c848919b5 0x3fc32382990f62 0x179461e87170f66) (w 0x19d21a4c7b50cea 0xd2459b8c0181fe 0x5cc17d43498e2e 0x8ac33a42fb8692))) (q (q (w 0xd2460082988693 0x339433a43498ee6 0xbee17d8349181a 0x2aba181c09d0605) (w 0x31d460243499566 0x1dca600c235078e 0x279a601c7ab12de 0x1b3c4054c0581ea)) (q (w 0x254440146cf89ca 0x205c516889a9007 0x21142b5889a945b 0x14b4298852f0fce) (w 0x15ae2c1858109f6 0x3046405896906c9 0x78a66dc31306c1 0x3aa680c2cd09ce)))) (q (q (q (w 0x11ca122c0f1048a 0xb9c18444d789ae 0x2b763008adc85cf 0x3616024804f12c1) (w 0x1cd26c5c4e911b1 0x2c2c42a4d91827a 0x22ba6ccc8471092 0xc4c3f887fb15ba)) (q (w 0x82c2c048af80a6 0x2164680886e95bb 0x2c1242cc87510e2 0x366e1d489e7164a) (w 0x77e0ef806f0431 0x8663d9842f0ea1 0x1d3a00dc01b0a25 0xce42a64da784f6))) (q (q (w 0x69c28a43318662 0x2adc3954daf835e 0x1cbc3a2894b0272 0x8d404789969b67) (w 0x36de2778c8c9b6b 0x36fe1dc84470831 0xee45218b111a19 0x20b4273882a9623)) (q (w 0x30ce61988169a1b 0xb0a6e1c4291195 0x3372522ca4505fe 0x17fc231854b14b2) (w 0x152e1668b3306ca 0x19726e3c6310395 0x3d45db4dc98912 0x157449785649b9b))))) (q (q (q (q (w 0x24be6c8879a8acb 0x100c09e86470e6d 0x11641c984e29b23 0x147c2e987289ba7) (w 0x2d5462d82c28ba7 0xefc30c8aec96ab 0x824020801698b7 0x375e1ef80ea8413)) (q (w 0x376e43e89851449 0x127c2718de70905 0x222c654885c9bbf 0x13e627f84f910d6) (w 0x34c242ec429080d 0x346c44c4ca9943a 0x326a44ac895113a 0x89264dc7fb1196))) (q (q (w 0x140c13382690382 0x1dc409c87b2844b 0x37862f287b49a37 0x2ba26f1cae50001) (w 0x8242f14ae98646 0x375e1f28dd68413 0x8cc54a8c790799 0x24c0478a46952b)) (q (w 0x16941d486f498f3 0x2edc3c982430f0a 0x138c2448c391806 0xa440a88039156e) (w 0x17944e08373024e 0x23ac4d3429182f2 0x100c1cd83990586 0x1e2c38b86df018e)))) (q (q (q (w 0x300e14c877c8deb 0xf8460583d10132 0x138c0638a6b0832 0x1c5c22686f50f16) (w 0x269a1e8c6df026a 0x113406383d1163e 0xff21e8c6df0e2e 0xbf461c82dd1226)) (q (w 0x10641f083d105b2 0x31c3fc844d09c6 0x1c5c36f81350dea 0x66c2a082e685bb) (w 0x1104231405d80ba 0x169402e836b0612 0x121c1b3859d0486 0x9ac392808d04d2))) (q (q (w 0x1e4c61c8723021e 0x3ac078824507fa 0x7c2f2828509c6 0x4d415b82b908b2) (w 0xb7420187170dbe 0x3d4272829080bb 0x29d44dc809b0a3e 0x9a6118877c821f)) (q (w 0x29c41f680ed021e 0x1bbc19f80590586 0x29ac1b689530616 0x2c02e854509c6) (w 0x1c5c20182850502 0x1b7c09a85e50f16 0x301404d410f85ba 0x247c1218269050b)))))) (q (q (q (q (q (w 0x122409383e107da 0x1b7c2718a6b0f0a 0x43c172878b026a 0xa12148c2dd00ba) (w 0xf2c134826501c2 0x1c5c16e81270486 0x212070c7850912 0x1d40708235123a)) (q (w 0xa4416185bb069a 0x29ac140810f05ca 0xb7409a84e30bca 0x1b7c201806700ba) (w 0x992070c78b0e2e 0x2adc1a6807501ce 0xe5c09a823501c2 0x1b7c20180670186))) (q (q (w 0x42a087c78b0e2e 0x39c134809b13d6 0xd341e5807501c6 0x17455b845514d6) (w 0xe5c16e813501c2 0x1e2c36f80670186 0x26e08784030e2e 0x9ac50f8be104c9)) (q (w 0xea4575863b0d1e 0x49c1218a7b0f0a 0x8d448e897e8217 0x30c16282e50216) (w 0x2d3411e410b8e2e 0x39c2a2891b13d6 0xd0c02c8075003a 0x42c1b689530c36)))) (q (q (q (w 0x2adc22d87930502 0x38402e809b0842 0x1c5c09a80c300ce 0x1b7c1cb82dd0f16) (w 0x1f1a02ec6b70806 0xfac1f0859d043a 0x3866cd877c8137 0x29ac349803f1515)) (q (w 0x24d43c780e10f0a 0x90c2f287931762 0x100c1cb848907e6 0xfe3c086df0f16) (w 0xdc0bb89ff0bb9 0x126c24e801f00ea 0x19c1cb84d914d6 0x2e7201bc5e50f16))) (q (q (w 0x138c35b8ab70642 0xde3c58397006e 0x1641b58c5701b9 0xd0c03a8071003a) (w 0xdb416286fe81bb 0x2adc3fb878d01ba 0x1e0403383970842 0x15fa06ec77b0f16)) (q (w 0x15a449a89ed0b7e 0x82c3c7880b0dfe 0xdb40008b53058a 0xd2c19f85951636) (w 0x122461c809b0586 0x303c01b80dd09c6 0xfcc09a85e50f26 0x148c3c58403072e))))) (q (q (q (q (w 0x1b7c02e877b017e 0x37201bc7810ee6 0x138c2f28793181e 0xe5c02e8037007e) (w 0x4d420185230dbe 0x301a01bc7810ee6 0xaa43be80010406 0x8c435b403f9266)) (q (w 0x1b7c6d285348137 0x27ac6d4808f18da 0x26c13286b70fca 0x1df42f287870d4a) (w 0x3762f286de8137 0x2070c4e70ae9 0x2ecc59b81c5041a 0x180c4f68a570f1e))) (q (q (w 0x1e1c6cf86b90d66 0x39e39682110bca 0x24c04680ed1b49 0x30b46368421147a) (w 0x39c26984d50912 0x1dcc3c381551b3e 0x31b2073c5e50dbe 0x1e1c32e85e51672)) (q (w 0x42e3be85e50dbe 0x1e3c2b48b411765 0x1641b8830b166e 0x9b449040e781ce) (w 0x82c2f18a35002e 0x43c0738000821f 0x1dec3bf87750f12 0x1b7c3b980770136)))) (q (q (q (w 0x1e1c1c0878106ee 0x39e3be810b0bca 0x1641b8830b09ad 0xddc1c08d9f0f02) (w 0x1e2408780010c86 0x17943c3877f0eea 0x1e1461d809b0ef6 0x1b7c07380f5020a)) (q (w 0x1df42f280770ee6 0x39e05f8ac68137 0x197204dc09b0d6d 0x82c4ae410b8702) (w 0x33e43a7410f8406 0xa0c14580f50ef6 0x1ada0aac09b141e 0x2bc526423d99ca))) (q (q (w 0x6cc3bd874f095a 0x8f46b38287051a 0x1e2c3b986df02aa 0x28d20aac09b0bca) (w 0x26c13585e50dbe 0x1df40aa80010416 0x5561088a348137 0x232a11ecbe90df1)) (q (w 0x28ca134c20b129a 0xe42a94285818e 0x3234601428b858a 0x8dc3be42918132) (w 0x323a148c2910b42 0x1ada0e0c5210382 0x70c2a242918522 0x2ccc1b141c3860e)))))))) (q (q (q (q (q (q (q (w 0x149c29588e085bb 0xaa46518a8c85cb 0xb9e32d89251606 0x2ffa183c0590f01) (w 0x1dc12c87730176 0x66c35b877b181e 0x23cc515817f0ef2 0xcfe0e2809b0efe)) (q (w 0x16ac3eb83db0bc1 0x100438885f90cd2 0x303c48d86b68687 0x1e4c1a5c26b1b4e) (w 0x14dc1a1434d8136 0xd0e20086e10afe 0x23842d582f11989 0xcc41a1857b0f6e))) (q (q (w 0x1dfc3ba8789067e 0x1004370809b0f26 0x289401784630bfa 0x15a440586d90a9e) (w 0x1004370834d1596 0x1e4c2a3856909e2 0xcfe14884e50136 0x1de43968bf3060d)) (q (w 0x15f410884b916c6 0x1dd43c4857f188a 0x26c3c9852d0efe 0x1fdc65e83dd0bb6) (w 0x1c04370809b0f26 0x14540bf834b0802 0x1e34296846314b2 0x1e4c19f878f09de)))) (q (q (q (w 0xa4614884e50136 0x1ada183c69717ed 0x22dc505433f818a 0x1adc691877d1806) (w 0x178c17387728697 0x1e0c04d8c0f0ef6 0x359a1a6c4210696 0x27ac0d9826b007e)) (q (w 0x1004328877d171a 0x1d3c1a682810186 0x10841a58783085e 0xfe35b809b0f26) (w 0x229435b434b8e2e 0x10641d086d3043a 0x118c3798421067e 0x26c3c982910f22))) (q (q (w 0x6a219fc77d0696 0x16020d4c2790b86 0x1a4433480d9066e 0x171c29c82a50bf2) (w 0x1e0c21684250352 0x1b843808711067e 0x1dd43c48bb10802 0x1e4c14887910efe)) (q (w 0x1ada01fc03f0136 0x369c607877d13d6 0x1c6c04d879304d6 0x26c3c982910f22) (w 0x9c4384403f807e 0xa462e68aa88137 0xb7c5ef833d0585 0x97612e85d6854b))))) (q (q (q (q (w 0x362a083c3c3020d 0x17d44ab86bd0b52 0x1f7a19ec3150626 0xcfe0ad815f193e) (w 0xd2e43e84db1095 0x5521a6ca7f09a5 0x9c45c34155827a 0x1aa4290881902fe)) (q (w 0x82c2958c931002 0x222c3f188dd11ae 0xf2e44e854709da 0x34fc2d58bf310a9) (w 0x2d8c400874b0f6e 0x80c10582110af6 0x15a444588430fc6 0x1a7440c43d186ee))) (q (q (w 0x20041e888950952 0x27b42a384ed00a6 0x179444e880b0db2 0x306c0be43e18486) (w 0x642fa86bd07a2 0x4bc35880f701f2 0x179444e83e106ca 0x90c2b488430fc6)) (q (w 0x27b43fd86810c02 0x202c36c86d70626 0x12441d18aa087c3 0xf861f087b08747) (w 0x74c14d86530f21 0x1ac436c8af687d7 0x2b9440043ed9016 0x71414a8d4687fb)))) (q (q (q (w 0x82c352817f11be 0x9ac40c882f1002 0x20041058ae50b66 0x2b920a3c76f028e) (w 0x9dc51a444184de 0x179444e4455840a 0x21fc3b7827b08b7 0x1dbc4ea8ae5028e)) (q (w 0x90c1fe41479002 0x12b6105880087fb 0x5c42d80770d59 0x9e425681690f62) (w 0x222c42187e3113a 0x90c1fe85e31002 0x2d7c08d43fd8bca 0x3ca256c14b0206))) (q (q (w 0x7c210806f0226 0x128430c8535122e 0x52c6f284ad0912 0x51c44687910206) (w 0xe4572826b10fe 0x178c00b805310aa 0xff4121820b1086 0x20bc400888b0fc6)) (q (w 0x22cc03f847480df 0x243c0568dba895b 0x2d405b881910ca 0x223407b88b30156) (w 0x51c1fe824310fe 0xf745a240ad90e6 0x353c1788bef0cce 0x9e45ad848f0c86)))))) (q (q (q (q (q (w 0x1fec4b38169034e 0x1fc44cd880b1302 0x21fc200833b0ca2 0x11c2fb887315ca) (w 0x2b442d8631009a 0xe4029885500de 0x82c42185e3002e 0x200444583fd0486)) (q (w 0x3dc256406f8fc6 0xd82056c7fb0d4e 0x120c18584891366 0x2a4423f4147890e) (w 0x27f4309830b0d5e 0x51e0a380f5025e 0x222c42187e30411 0x2004037874b0486))) (q (q (w 0x69e185890080df 0x1ab2037c06f0f61 0x9d412c43fd916e 0x88c0248640895b) (w 0x23b406f825510aa 0x4bc05d80b50072 0x249442187e31166 0x311a06fc5e31606)) (q (w 0x22340fe81ff039a 0x95226bc0f500de 0x1ac405d8b25034a 0x222c3f184d70072) (w 0x9ac037850903ca 0x37c10185e31606 0x37e1358819146a 0x2ca20d2c42f18a9)))) (q (q (q (w 0x3452217c3ab016e 0x9401e81ff02fe 0x1bc42186b10072 0x265a26bc4630bfa) (w 0x2d8c49c423f847e 0x6b40b444db85ea 0x2b0a0d6c88b0fc6 0x349c0d684010dc2)) (q (w 0x222c121865d1086 0x148e2ef857c835b 0x197420086e1035a 0xbd429141ad8486) (w 0x232c20086e1035a 0x22720d6c2430cba 0xfac699452396b2 0xacc2b4889907d7))) (q (q (w 0x1bc44588430676 0x90c200882f0e22 0x16f40d684c905e2 0x306444c45238a46) (w 0x40c1858b370536 0x21cc24485df1982 0x20bc291895f0a6a 0x202c36c806f0f22)) (q (w 0x31743a545238486 0x1bc1c0838b10aa 0x66c5c6454186ee 0x2264699882e8aa7) (w 0xc2c54b81c50aa2 0x1641b881ff03fa 0x15e42a088550e96 0x148c10183810716))))) (q (q (q (q (w 0xddc40586d900de 0xa143b741ad835a 0x1bc138827b1032 0x6c4293428584d6) (w 0xe3c30d4523837a 0xa141bf89ce8a83 0x28d446e85690dc2 0x90c3f188990802)) (q (w 0x1bc42a83eb0a12 0xa16432882f0406 0x7dc22586150a4d 0xa1416f890f1b2a) (w 0x21fc446882f07fa 0x7de432806f035a 0x7ea142cb33184d 0x107469981d3152e))) (q (q (w 0x22341d787908aeb 0x15e643281ad10fe 0x16ce0d685e510fd 0xddc65a814f09c5) (w 0x13b42d98d8d0796 0x6b443f82430a8e 0x16ce3c8857910ca 0x20bc03783fd0ae9)) (q (w 0x7dc43285b31132 0x314c52e8db88aeb 0x16ce22584490206 0x36341e583e110a9) (w 0x112c12184ed1132 0x6b443f88650aea 0x1bc2d988731942 0x15d4534857903ee)))) (q (q (q (w 0x6b443f888d10ca 0x20ba0fbc82f0f22 0x12a21f0c06f07d6 0x1a405f827116de) (w 0x24940fb82431032 0x8921f5c5e31606 0x8960cd86a9198e 0x9bc3b7809f0ded)) (q (w 0x5fc67f8b870d5a 0x7fc235874b039a 0xe444e84d703fa 0x1a41f580bf09ea) (w 0x2494112881901be 0x1f8c41783fd0bc6 0x6b443f82431116 0xf8427681f700de))) (q (q (w 0xfac22d40698f62 0x100437087f2813f 0x14ac03482031132 0x1bc1f084ed0d52) (w 0x6b443f87b1013e 0x90c2f283ca80d3 0x22541e881ad10fe 0x22744178d331132)) (q (w 0x6b443f806f0bca 0x1b6420086e109e6 0x294a034c0691016 0x153a037c59d0b9e) (w 0x236a04fc5691256 0x6b63b880df8b4a 0x6b403486cf1561 0xb14207876b0a5a))))))) (q (q (q (q (q (q (w 0x1084191861b12fa 0x1dc4221876914d2 0x1d520d6c75f0896 0x10843fb87ff1802) (w 0x1dac3af844b0ee2 0x23e43e181e283ef 0x1da43af89831016 0x89622587710886)) (q (w 0x79c121c1fb0001 0x5fc175856b0406 0x92428a81e3038a 0xc2c37088f90036) (w 0x894200880b0b4e 0x1a4273852d11b6 0xfcc3b3876b03ee 0xcbc22587710842))) (q (q (w 0x7de3b6876914d2 0x1b6439484e51449 0xb7c3b6844b1016 0x260c0fb897d0616) (w 0x6b43b4875f0886 0x110c3b4875f1306 0x1dc406f8068835b 0x24b42088d2081bf)) (q (w 0x168c13587ff0eb6 0x108406f88db0fee 0x37e22587710ed6 0x17c41d386250525) (w 0x23d20fbc5a5118e 0x1d4c0fb80d90922 0x118c37987670eba 0x1ca20fbc537035e)))) (q (q (q (w 0xe84207858b09ca 0x17140fb8763167a 0x100423187010de6 0x108403485a50e36) (w 0x151c3b48a69065e 0x112c3b880df0a12 0x19dc2078b5083ef 0x1124225876903ee)) (q (w 0x309a0fbc0df0886 0x242c40582c512d2 0x1b643864225870a 0x2ab2112c80b044a) (w 0x13942e982c51ab6 0xc4c4b486d90dae 0x1caa149c0331016 0x11243a78293044a))) (q (q (w 0x6b4225876914d2 0x7dc3b684df09ba 0x314c1e185b2835b 0x13643b48a690eb6) (w 0x37c01f81ad0ec6 0x171c153858281bf 0x294412380ca835b 0x25bc0e4835315a6)) (q (w 0x1d6c06f8769093e 0x139c36b41f78e9e 0x5a449e825e844b 0x14c0f881830316) (w 0x1db469987570416 0x1a9c30186d5044a 0x1d7c3fd85e30fe2 0xebc580876b09e6))))) (q (q (q (q (w 0x1d8c17481f700d2 0x1d4c3a7849f12de 0x37c3b487670eba 0x60e244875b0ea2) (w 0xb143b58bd30a4d 0x235c142852b0a5a 0xe643af8aab0ec6 0x37c0c18769072e)) (q (w 0x62e2a385e50ee2 0x138c0fbc14f0e9d 0x37c0c1818b044b 0x10043708d5e8317) (w 0xf543b8875d0ea6 0x7ec39d8bd284bf 0x82c0008d3303a6 0x31041cd825f0406))) (q (q (w 0x1db40fb84e3072e 0x1d6c06f87690316 0x8920c5c5e50306 0x37c0c1818b06ee) (w 0x9ac6d4875481bf 0x8442548759146a 0x37c395813d0ee2 0x37e3a8875b0bca)) (q (w 0x60e02189ab131d 0x11c20c5cc1500d1 0x267a0fbc4cb07f2 0xda2112c48b091a) (w 0x97e25184a1154a 0x2022149c94900d1 0x37a021c7350086 0xf4618283cb815e)))) (q (q (q (w 0x1a21f0c2c51475 0x13942c483eb8b42 0x34e429043fd8742 0x104620e8126881f) (w 0x1aea1e5c3cb19e1 0xc4c1b244499766 0x122e566806888b7 0x2e9a246cc2900d1)) (q (w 0x34f451a44d7991a 0xa9c47044d99a4a 0x1b8429b837f0b06 0x2eda1bfc42d0802) (w 0x4f43a344dd80a6 0x1cbc09c872a89bf 0x50c09e87508a2b 0x56450841438a2a))) (q (q (w 0xb7228ac15b02ba 0x169446c42dd80a6 0x1c4a2bac3a90ad7 0x19e418f88c3066a) (w 0xd8c014804f0bee 0xcd63fd868106be 0x15e6249856d0e25 0x162607c831508e9)) (q (w 0x20aa217c0f7085d 0x2b841b045a183c6 0x16ce4d680688b4f 0x1a21e1c3c300d1) (w 0x8bc034422d845a 0x166e2cd8068845f 0x1a22ccc59900d1 0x13bc034459d8b3a)))))) (q (q (q (q (q (w 0x16d62c285b489df 0x13b22dfc95100d1 0x165c03444ed8b0a 0x8ee2c2823a8b2f) (w 0x1a21dcc3b900d1 0xf0403443bd877a 0xf3e2c283ce8783 0x1a21e9c58507a5)) (q (w 0xf1c03443c98792 0x8ce1198068878f 0x1a22dbc5850b6d 0x8dc03445af8b5e) (w 0x8d611a8068846f 0x13ca2e1ca5500d1 0x2a2403444f38b0a 0x173e55880688b9b))) (q (q (w 0x1a22eeca7900d1 0x16145a445e196a2 0x186e46680688c2b 0x1a231dca4300d1) (w 0x227c034464196a6 0x19de2c28ac48c87 0x1a2042c08500d1 0x2e64034468f963e)) (q (w 0x1ab62c28b808d27 0x1a2359c58518ed 0x275c034467d8cfa 0x1b3e4c580688d77) (w 0x1a2377caf300d1 0x2eb403446f5975e 0x1be65d380688def 0x1a2386c5851861)))) (q (q (q (w 0x3204034472398f6 0x1cb665f80688e57 0x32ba39dc5851959 0x2b3c03447478b0a) (w 0x1d3e49880688e97 0x1a2360c6c100d1 0x2a1403447578fa6 0x1dc64f080688edf)) (q (w 0x1a23bacd1100d1 0x2eac034477995be 0x1e0e59780688eff 0x1a21e6c3cd00d1) (w 0x25fc0344785915a 0x193632680688f13 0x1a23c8c91b00d1 0x161418744c5898a))) (q (q (w 0x1e4e2c28908861f 0x2caa3d8caa900d1 0x373c03447c38b0a 0x1f8e6d580688fa7) (w 0x1a23f9c58514f9 0x37e403448019bb2 0x20be2c28c8a9033 0x1a20ccc5850331)) (q (w 0x7240344843991a 0x191e32380688393 0x1a242ac90d00d1 0xda403447778eee) (w 0x1a86350806886d3 0x1a7a432cb1500d1 0x1614195469f8b0a 0x21ce4ed80688657))))) (q (q (q (q (w 0x1a22d8c5b100d1 0x2e5c034487f982e 0x22362c28bd09117 0x1a244ac58514f5) (w 0x16142b84247848e 0x147628e80688ae3 0x1a20c7c585031d 0x2e4c034489998e2)) (q (w 0x227e4d08068913b 0x1a2452cc7500d1 0x16145f248ad96ea 0x23ce6b58068919b) (w 0x1a2480c5851b31 0x41c034490999ea 0x24366db8068820f 0x13e248dcb5500d1))) (q (q (w 0x97403444f98b0a 0x24762c28dde84bb 0x1a211ec23d00d1 0x2c4403448039006) (w 0x24866df8068923f 0x1a2495cdb500d1 0x2a54034492d9b22 0x25262c28c9a9263)) (q (w 0xeba148c29100d1 0x27ec03443af8b0a 0x1be03780688b0b 0x1a238ac71500d1) (w 0x135c034425f84be 0x1a6114806889af 0xd2114c8a113f1 0x294079802102e2)))) (q (q (q (w 0xd62d285c68043 0x4a2450c7ff1469 0x214c094c80b09ce 0x33b42a7494d90a2) (w 0x254640586d914de 0x254e5d4810d0235 0x15fa4bfc52d1905 0x28324c5c581187e)) (q (w 0xe243f049a18072 0x20944a2881e8fc3 0x26b64a288089357 0x18fa4d9cca70b39) (w 0x101436982210c42 0x118c37987b91022 0x100438085c5035e 0x2dc210871b0b4a))) (q (q (w 0x18866298804880b 0x49c47b84070742 0x10241d288f48c7f 0xcbc31f82ef080a) (w 0x116455b812712de 0x201c3dc8811089a 0x2bec3cd877b1026 0x1c042e281af0ff6)) (q (w 0x108438d85a50802 0x10842de871b0ffe 0xcbc2f2881a865f 0x1d6409c879a865f) (w 0x181454c8ab6874b 0x1dec40987bb011e 0x101609a80e901e6 0x1dec202809d0f75))))))))) (q (q (q (q (q (q (q (q (w 0x116604a859c880b 0x1dec09a84a7023d 0x39620280e50c0a 0x39431fcab70c09) (w 0xcc31f40e59026 0x3963bd881301ca 0x44c31fcc4109c5 0x22dc4024113814a)) (q (w 0x1dec08980eb0f76 0x39430281351026 0x1eec0478dc091eb 0x101447a80db0ef6) (w 0xa3c0dc807481b7 0x204c30285e51882 0x29412288f5080a 0x39409a80db01d6))) (q (q (w 0x38c31f40db8ef6 0x29600f896f014a 0x25bc019806b136d 0x29408f806b803e) (w 0x1dec09a881312de 0x24bc30280db003e 0x2adc08980ea81b7 0xe842cc40e38066)) (q (w 0x36e06d83a481cb 0x3ae0558d950609 0x159c2b48c21102d 0x8243db87eb100a) (w 0x36c40387b91022 0x3c2089c52d0f36 0x49c68b80ed014a 0x5a440b87050abe)))) (q (q (q (w 0x9e42b3856d0ad2 0x44c39a87ff0f6e 0x14b44698cbd04d6 0x20442f2881b1972) (w 0xcbc40988070f72 0x2054200870109e6 0x30cc2b48b60814b 0x1fac4028d33102e)) (q (w 0x82410882a904ee 0x5340a787590e6a 0x202c32886d9014a 0x201c3dc88110802) (w 0x296279879b01b6 0x1af427480090b21 0x3e400c846d127a 0x30bc66d836100f6))) (q (q (w 0x1cd4021898f0cbe 0x202406d88070f72 0x1bcc3fd86810c02 0x2436940ed88c6) (w 0x1ec07c801908da 0x1ac4097836306c2 0x203406d88070f72 0x1bcc3fd86810c02)) (q (w 0x26a4402401988c6 0xc4c40b8ac10ae6 0xb1420841138616 0x4ac089835f13e6) (w 0x22ca089c0390156 0x13c3f58113189a 0x32e45a1801918e6 0x3b42f283991036))))) (q (q (q (q (w 0x201c3dc881106ee 0x1424197879b01b6 0x1b844068809014a 0x1a9c34084010e02) (w 0x366c40240198ff6 0xebc65c81270227 0x53c2f284e30912 0x2034052832f1026)) (q (w 0x1cd41c280ec823f 0x6408f40ed9012 0x14243cd880d01da 0xe1468e4019814a) (w 0x1ffc39a881b0e36 0x138c0a6814f0bca 0x127c404832f01b6 0x2a1c1b040ed8032))) (q (q (w 0x36c39a80430cbe 0x180424f88090f36 0x316c3dd40438d02 0x1fec0218c410736) (w 0x3b41bb80191026 0x228453180208033 0x36c27085e50422 0x1cd41c78983065e)) (q (w 0x641c9896f072e 0x44c40640219026 0x5346e98489093e 0xdcc01c86b101d6) (w 0x49c3cd80db05b6 0x32e4052832f1b26 0x10e00c80210bca 0x5343ac87ff14d9)))) (q (q (q (w 0x1c04021896f09c6 0x49c2f2881b0802 0x204c00c80211b26 0x34ca00cc0a5065e) (w 0x191c402402189de 0x170415940438032 0x197438985350712 0x3552052c4010e22)) (q (w 0x1604075c2f3035e 0x28d419d857f014a 0x922052c4010dc2 0x34243ce40ed82fa) (w 0x95c28682548227 0x210c0488770823f 0x1eea122c6bb0526 0x204c1228293046e))) (q (q (w 0x31cc45e87ea846f 0x202444c86b50072 0xfa41618321064a 0x1dbc2ce82c505f2) (w 0x23c04a879b083e 0xc2c07a87bb0c9a 0x204c06d88550906 0x18643bd42778786)) (q (w 0x15ba147c81304ee 0x297c407848901b6 0x9dc1478451089e 0x2ac5f6428f9026) (w 0x1ae4492847b0ee2 0x204c52f880f09a2 0x9dc244842101b6 0x4bc3cd42f98072)))))) (q (q (q (q (q (w 0xe417c85c301ea 0x1ae449288a9142a 0x204c52f880f09a2 0x9dc244842101b6) (w 0x2ed4523428f851e 0x8dc1e1870309e2 0x42a11bc28f0ede 0x202413b848901b6)) (q (w 0x10c3bd410b846e 0x42c11bc80f0087 0x128c66088048217 0x188213bc3210ef6) (w 0x1dec40982c307be 0xcbc40785350912 0x1532147c0db0842 0x2054619812915de))) (q (q (w 0x267c3398569102e 0x201c40882e90e62 0xa3c27688171012 0x232c19b8809148a) (w 0x125440987f10daa 0x203c4af880d0a6a 0xe0406d8421065e 0x203c21080db1196)) (q (w 0xbcc54e428f865e 0x1c6c07585c485f3 0x201c3dc88111972 0x206c197880f0842) (w 0xe961d488c8870b 0x36c46583850a69 0x2314197880f0842 0x26b2147c28f08c6)))) (q (q (q (w 0x257c406828f04ee 0xcbc407842101b6 0xa3e6318c9684ef 0x464120808b0475) (w 0x257c407423b8532 0xcbe60e85908483 0x212a1c2c501186d 0x26443a043e9927e)) (q (w 0x10461898874880b 0x15d2227c30b06bd 0x3084444845189ce 0x1404283874b0a0a) (w 0x9ac28585ca89c3 0x27a410e82670b22 0xd240558aeb14ea 0x141c3a583a91122))) (q (q (w 0x263446287cb0a02 0x5e467e84630de6 0x157a285c17b02ea 0x141428080470fea) (w 0x7bc029838c8a1b 0x1a1428681cb041a 0xce433486630c66 0x13dc4448c1b122a)) (q (w 0x10b422884c7107a 0x4105850b084a 0x202c4f6898109c2 0x21b428385010e96) (w 0x33f42f28891181a 0x5d40bd81790f96 0x36c44c3420d9052 0xb0415f82bb1842))))) (q (q (q (q (w 0x1404414820d0a0a 0x172c13d87688577 0xb1430a8421089a 0xaec44484e703c6) (w 0x179444882c10a5a 0x118c52c88c5041a 0x140428388290e96 0x5ec0ba817919fa)) (q (w 0x1d1409e8208841b 0xaee41e87d509ee 0x26c419cc17f1b0d 0xaec615805303e2) (w 0x410582c106ee 0xaee28085030d52 0x14c0f8817f0a41 0x27ca1c6c5030a02))) (q (q (w 0xcb42d983a9145e 0x71401c83710616 0x5fc16288df03e2 0x1c7c290851f0f96) (w 0x25a415d838d109e 0x202c4c689b51302 0x410584630fe2 0x1404606820d0d52)) (q (w 0x5d42828503057e 0x836436817902f6 0x342413585d715f9 0x118c37f85fd0842) (w 0x5ec0ba85030a0e 0x1c7c3e5881302f2 0x8340bc817b02ea 0x1404281852102fe)))) (q (q (q (w 0x314424484e28577 0x10d40958151089a 0xddc2fe89b504b2 0x222461384630fe2) (w 0x5ec0bc8cb710da 0x3224599881302ea 0x213c1c285e515fa 0x5e40bd81750576)) (q (w 0x140c106852102fe 0x140c2808b5d0a02 0x2ac3fc84348577 0x5d42f28afd04b2) (w 0xafe409817902f6 0x5d40bd85e515f9 0x116c427432d82f2 0x21b44428bdf0576))) (q (q (w 0xaec64488888577 0x29644b489cd17be 0xafc16284631016 0xcb456a8d0910be) (w 0x83440985e51122 0x143c39d85c68577 0x1034162852519fa 0x5d4280817b0752)) (q (w 0x5fc448850302f2 0x1404042898d118a 0x2fc43682c10a0e 0x5d40bd81790f96) (w 0x204c2f2832d08c6 0x10f215fc2bb041a 0x1b1c3b082f10d32 0x308405788891a5e))))))) (q (q (q (q (q (q (w 0x8741d082390f8e 0xf7444f8d41047a 0x32f421080010e76 0x33f43fb81890a5a) (w 0x5d4280817b0a42 0x141428181790a0e 0x5fc263883d0faa 0x26d423188c507e6)) (q (w 0x224440589ed0fe2 0x179415d82bf1026 0x1eac436820d065a 0xe8410e8b04841b) (w 0x127c0818c530532 0x5d441487470f16 0x1cb42f2817902f6 0x8e6280820d0a0e))) (q (q (w 0x303405f8b230f8d 0xcb4414878b0206 0x8e43e5820d0496 0x8f60ba817b02f2) (w 0x1b543c58103013d 0x33f444484e70fe2 0x141428186a91842 0x1404283874b041a)) (q (w 0x5d40bd823d1026 0xf3a15dcde302f2 0x314a15fc2c10d1a 0xafc3c5832d893e) (w 0x14043a582bb04d6 0x204c11c820d0a0e 0x46211cc829047a 0x1da43ec8101013a)))) (q (q (q (w 0x8e409a8c0d0272 0x127c0bc817b02ea 0x253a106c20d0f16 0x2faa11cc2710852) (w 0x2b4449c423d841a 0x1f5427b856916c6 0xaee1068879107a 0x251462184db0d11)) (q (w 0x20f43ea84f70aae 0x1004370820d10f2 0x15fc0d785f8857f 0x13dc15d8939146a) (w 0x1b84568883d0faa 0x83443c85690802 0xf741c38666835f 0x6bc49a853509a6))) (q (q (w 0xafc4278bdf15a2 0x20f43ea84f70ad2 0x2d9c4b3823d07e6 0x5e40bd8175181a) (w 0x1b84328820d10f2 0x140461088890802 0x179c2de88290a0a 0x2d6444841af841a)) (q (w 0x141c29a84210bae 0x9ac10688790a06 0x6bc000823d15ca 0x2b74075857e8577) (w 0x20f43ea84f70bbe 0x2b94105820d10f2 0x420086e1047a 0x2ad2075c2bb035e))))) (q (q (q (q (w 0x2c44ee41af8716 0x40c07587cb0856 0x21b43c58c0d047a 0x20a41068879091e) (w 0xaee0bd817902ea 0x227c40982a116f5 0x314c1e7874b014a 0x1da40a58119013a)) (q (w 0x30340d78d570576 0x1b8458185df047a 0x1e2c08184010bc6 0x1404244848f10da) (w 0x1f5427b82c10a0e 0x20a41068879107a 0x5ec0bc80eb0f96 0x1f8453140a582ea))) (q (q (w 0x108464c84230bae 0x13dc28385350cba 0x21e441e87d50a06 0x5e407587cb041a) (w 0x2fac052817502f6 0x37144b940a5841a 0x5d6559840881d7 0x5d20bcc0930ce9)) (q (w 0x5ee3d187b30852 0x35e2066c0930199 0xddc2c0420d8bca 0x9ac51f8de2847b) (w 0x1d5409c8a4d0126 0x31c0bc80930156 0x33415dc0931a8e 0xf8c2a18b08819b)))) (q (q (q (w 0xe5c48b83951932 0x263400683730812 0x1ac423182090072 0x55c337816b0742) (w 0x2940b7816d0c9e 0x5ae5268a3e82af 0x55c35883df1b2d 0x33450c816b0002)) (q (w 0xaec0bc80930156 0x59c29440cd814a 0x3363f28093019a 0xdb41e9847d1239) (w 0x342f283970e46 0x2f540b786b712e6 0x4d40a0813d02ce 0xaec0bc8093019a))) (q (q (w 0xb141d08ac6819b 0x33420a80ab024e 0x55e1cb8b0e819b 0x33a0b5c40d024d) (w 0x208a066c0cd0126 0x34c2067c65d091e 0xdd20b6c7b318fe 0x24c4ba42bb8616)) (q (w 0x22cc07a829a857f 0x5e404980ab02c6 0x5e604980eb057e 0xdca15fc03913ed) (w 0xfea160c0a512b2 0xb061608373071e 0x2f544e980f50f7d 0x2ac16080390cea)))))) (q (q (q (q (q (w 0x5e406684150126 0x2b92049c0930436 0x11dc60f40cd9a4a 0xb1420a816a82f3) (w 0x24420b5c3a10156 0xb060528413088e 0x19da1c2c9cd1061 0xb0a1c6c2bd064a)) (q (w 0x29446742c3814a 0xf4e0528982871f 0x2aea1f1c0a514d1 0x29448543fb814a) (w 0x105605289108827 0x178221ac0a5156d 0x294005443d814a 0x111e0528aa48017))) (q (q (w 0x1862228c0a51151 0x294583445b814a 0x131e052890e88ef 0x296a26dc0a50de1) (w 0x29462044e1814a 0x1406052897a89ef 0x339a281c0a50ee1 0x2944bc4505814a)) (q (w 0x142e05288188a0f 0xda2286c0a51349 0x2945354369814a 0x147e0528caa8a1f) (w 0x2812292c0a512dd 0x2941c84529814a 0x150e05289c48723 0x192a2b7c0a5192d)))) (q (q (q (w 0x2942d845c1814a 0x19e05280668b63 0x245a2ebc0a51af5 0x29455545e1814a) (w 0x18660528cb28c0b 0x2de21a3c0a5068d 0x2946f24621814a 0x192e052891a8c7f)) (q (w 0x291232fc0a518b5 0x29412f4663814a 0xebe05283ae84bf 0x38a035c0a500d5) (w 0x29437d40e3814a 0x91605282448ccf 0xa3a337c0a514bd 0x28c08a40a5814a))) (q (q (w 0x2ce05984ac8147 0xf5c0418abf0769 0x13c1668bf9158e 0x45635888b3004a) (w 0xa3e1518b7b0531 0xd8a1dac6a108c5 0xbec4a544ad8b4e 0x19ce1288a348b4f)) (q (w 0x71440e8dcd0535 0x184231cc63903de 0x364a308c835017e 0x39c41a4685888e) (w 0x2ccc1a840e78f3e 0x20cc34cc2ad0556 0xabc158856a8d6b 0xabc1558ac68ad7))))) (q (q (q (q (w 0xaac0c48d4c8d6f 0x28a235dc83f0562 0x2552378c2b10556 0x189c40546fb9412) (w 0x1c0e15882ad0c4f 0x1ba22b5c56b1089 0x114c225875d0f6a 0x1844378883f1b26)) (q (w 0x1a644c68a591066 0x1e7c200865108c6 0x1bea308c56b0fde 0x180c5818929038a) (w 0xaac0c481e30d96 0x17c234cc20b0562 0x1b2e3e0883b0302 0x264c0d881b500e5))) (q (q (w 0x18c295873910fe 0x27b42c0857f06ee 0x1bec0f886490072 0x4d4277820b0496) (w 0x1a6441f85b30ace 0x81c2f941b18fde 0x18d42fe86e104aa 0x18bc36581b10c6e)) (q (w 0x7142d981cb0ace 0x1c00287c11076 0x210434c883f04e2 0x6cc6b840078fde) (w 0x34443f89930eba 0x171c2e4852b0842 0x2ac10e859b0b46 0x13bc125825904aa)))) (q (q (q (w 0x6c62fe88c5026a 0x5fc43f852b18d5 0x18d446286e10362 0x3443ae41b18c6e) (w 0x5ac10e80f104ae 0x168c21087b10b36 0x17f44c685c70b96 0x34609a84ef118a)) (q (w 0xddc03180730e71 0x6f406886e50b06 0x323c0e0852b0386 0x5fc01c818b10fe) (w 0x1c0d881ed03de 0x20fc27782710416 0x21043f788450d32 0x1fbc2de88ff026a))) (q (q (w 0x16cc0e88504800f 0x14ac29f857f0ace 0x237a031c4ef0dea 0x264c0bf81710a92) (w 0x1c422806310fe 0x82c12584010dc2 0x1aec42084ef0fde 0x1e3f787030c22)) (q (w 0x364a031c4ef1b11 0xaac42e40d18896 0x13bc5e5416b855e 0x1e003881c8363) (w 0x20744018c7d0c9d 0x242432741b5800e 0x6d40dec81d09e2 0x167455c8b46836b)))))))) (q (q (q (q (q (q (q (w 0x200c32785bf012e 0x6f440e800703a6 0xabc15580e7036a 0x210457c824881cf) (w 0x296428985311a66 0xac415682ab08c6 0x1c0f280051076 0x20fc07384f3103a)) (q (w 0x39e3138840800b 0x21020dac54107c5 0x202c36c82b1144a 0x74c14b41bd855a) (w 0x20742c8821d037a 0xabc15884630de6 0x8440e41bd800e 0x39c0038005037a))) (q (q (w 0xfa002c2b1055a 0x8cc14c80078206 0x860028807103a 0xab41558b331145) (w 0x26d409f888a81cf 0x201c15782ad0fe2 0x20740108837000a 0xabc1588a768043)) (q (w 0x6f610e813f8042 0x118c10e8a591285 0x1a9440e41ed827e 0x1e7c0a08a3504d6) (w 0x296428c817f1072 0xac4002880708c6 0x1fba156c83f0556 0xab410181e903fe)))) (q (q (q (w 0x296401c851902fe 0xac415584630d62 0x20fc41c879f0282 0xaac41f81ed0156) (w 0x7b600288070562 0xaae19283fb0905 0xab66c9845112f9 0x1adc41a80c90c9d)) (q (w 0xabe00288070156 0x1e7c0a0820b0c71 0x7b426380391072 0x5ac4ce88448563) (w 0x2c457d821d0eba 0x20d435b87fb027e 0x1e7c41c82af0562 0x1e7c35a8005100e))) (q (q (w 0xaa430e81308163 0x20e209fc65b124a 0x6f44cb40e781ce 0x201c0f680b10fde) (w 0x363c5e0416b800a 0x5ac05586b7106a 0x1fbc0cd80e71066 0x7b400288070162)) (q (w 0x364c2218414800b 0x17942b540b185be 0x2f4a002c0050042 0x86277818b0ba6) (w 0x1ccc2af81f906e5 0xae437780850652 0x17942a288fb056e 0x2ee40c5861b036e))))) (q (q (q (q (w 0x1bba010c02109de 0x5dc39140e7856e 0x24c40b081d5046a 0x66c277872917a6) (w 0x5ae2f2818b0042 0x5de31d823502c1 0x192c6c987330109 0x16cc3c283410652)) (q (w 0x840bb85e502d6 0xca2010c4ef0316 0xd043c282c305b6 0x323a0b5c02109de) (w 0x13bc2b9817102c2 0x179427783410b66 0x7f40b88c6482ef 0xca41b58573199e))) (q (q (w 0x1e142d98177046a 0x18ec15c80210682 0x5ae2f284ef02d6 0x5de16d83230585) (w 0xb8439183c702dd 0xadc2f2843d0e42 0x84277817711e2 0x2945d041778c82)) (q (w 0x8bc63381d50a0a 0x16fc10d85e5046a 0xaf431d88f106d6 0x13bc32081770572) (w 0x1bba052c16b0042 0x5ac0528559057a 0x62e1e3816282ef 0x842f2843d05c2)))) (q (q (q (w 0x39a0dbc17702d6 0x39e0b580a50ab2 0x6740b985e50b75 0xb0c0fc8ae91262) (w 0xd1c27782df010a 0x156401080e7036e 0x6f60bb816b014a 0x7560b9853f0b75)) (q (w 0x14840ea85b1191d 0x6dc16f81bd010a 0x2940ee817701ce 0x86277802102d6) (w 0x21602480f9025d 0x2963af8a93108d 0x1642073ca6304cd 0x4ba0b5c5130e7a))) (q (q (w 0x127c27141779182 0x6f632c84d0836f 0xd9a0eac4f709c5 0x85c0d041dd82a6) (w 0x2e7c67441a1924e 0x7f619385c283db 0x2092050c3bb0141 0x5c45b842178a6a)) (q (w 0x8be1ec840882e3 0x2a3412d80251895 0x144928b0309ea 0xabe323878684cf) (w 0x2df2158c99912bd 0x49a0a4c149117e 0xae616282df0dfe 0xaf6161864b17c5)))))) (q (q (q (q (q (w 0x10f20c5c18b0831 0xca627783c7123e 0x192c15e83b90831 0xd041948162857b) (w 0xa42194c4ef057a 0xca40b1818b078e 0x62e27782bd0682 0x5a148cd6515c9)) (q (w 0x7c40ac86731022 0x26042f1896b00a6 0x349415ec0051016 0xca61488ae50416) (w 0x14028804b0bd1 0x1340f482668683 0x2fc35885e3146a 0x4c4689812c84cf))) (q (q (w 0x545114347800a 0x2b1c213802501ee 0xea41a486b11166 0xbb42e24367800a) (w 0x284a1dcc5330a26 0x11bc23a80251186 0x10b4212895715b2 0x1f6a1ddc0050752)) (q (w 0xfee0ac815f1ac2 0x132411282ed0509 0x1450b4415800a 0x11466758d288897) (w 0x132627a80f5166d 0x3632299c3d708dd 0x14f22a0cd9308a6 0x13c43318905068a)))) (q (q (q (w 0x23c149876f091a 0x232a04ac097012a 0x2a2a29ec96506b6 0x38a145c63f0516) (w 0xefc16140e380d6 0xe3622d8483071a 0x152616284e51771 0xddc3fd86810959)) (q (w 0x157e0c480b28ab3 0x1c22b5c2e70bc5 0xe5c033807300d6 0x1f8c6f9859c80d7) (w 0x1c611a83c70d1e 0x15ce06182351339 0x251a2ddc0c50831 0x1438245c5800a))) (q (q (w 0x17be00285ee8b97 0x17da2fac0050be9 0x144cf45f7800a 0x186e00286688c23) (w 0x17a230ec0050c45 0x142f645e9800a 0x188e00288608bdb 0x1b42159c0050565)) (q (w 0x145a74627800a 0x18d600286908c5f 0x24f231bc005118d 0x145ff4639800a) (w 0x19060028bcc8c77 0x342a324c0051a4d 0x1449c464f800a 0x198e002885a8cb3))))) (q (q (q (q (w 0x3272334c0050ec1 0x14625468f800a 0x1a660028d028d23 0x357a07dc00501f5) (w 0x1400b46b5800a 0x10ce0028432802f 0x258a007c005001d 0x1421f46b7800a)) (q (w 0x1aee0028bee887f 0x1e62365c00517e5 0x143f046d1800a 0x1bbe0028d748dcb) (w 0x6a2104c0050411 0x141a141a9800a 0xcf6002833c8687 0x3552004c0050011))) (q (q (w 0x1411246f1800a 0xcd60028334844b 0x2af2002c0050229 0x375a08acd93031e) (w 0x6fe1ef83e5037e 0xa2c546837711a9 0xf9605f88048517 0x2e740b383571b39)) (q (w 0x1bfe1e184828df7 0x912381c5e90c21 0x18ec64f47059212 0x1c865bb8c828e3f) (w 0x992394c0170bc5 0x1aea119c2330a3a 0xcdc1ec47339186 0x161c12b43d985d6)))) (q (q (q (w 0x1ac22e4c2710b92 0x9e42f8453d8a7a 0x23a434c4739946a 0x250a39dca61059a) (w 0x86c11a878909ca 0x35242d180e48e7b 0xc9c37d40e591a6 0x1d1e27787568e8b)) (q (w 0x51a3aac48913cd 0x5fc2e847578702 0x1d861668c108ebb 0xaa45c582f51395) (w 0x28ca3b4c6510d5e 0x13c004423f847e 0x1fec30080850d62 0x1da63b485828013))) (q (q (w 0xd923b8c0170d71 0x892168c04f05a2 0xd8400a82ed0bd2 0x21407b846906be) (w 0xf140808a468f13 0x1e6633181688f17 0x19b2043cbe7010d 0xb046c9466d8bda)) (q (w 0xf1c22c42c1898e 0x59c0b2872288b3 0x27945158c948e47 0x46e019811a8f3f) (w 0x7fc10081b90bad 0xe6410d860483ff 0x3406f844d09c6 0x4d433a813d0272))))))) (q (w 0xe663be8719093e 0xf1438b844d0b75 0x181424f8aec8c0b 0xe6638c8399078a) (w 0x37a302c4211b25 0x1e7409c84f711d6 0x7ab92ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(2,2312449737668424247267662166745110),(3,14698373275),(4,1845894884780889384495627758649362),(5,98967590600851),(6,9799073808),(7,3568508561317665567574710873074544053856681994),(11,1072086298937728802744458010638),(12,1013409982253522998),(13,59485062437019639940397353020015870024),(16,1058472921126355058),(26,1693419988063158328),(27,85767746076705),(31,156),(33,15100985398),(34,113259361722383),(46,113811735674913),(48,114363101438023),(49,71032915284523648158122098),(51,1013423727491358865),(52,824258247879999602),(53,68009715026031669142495374),(54,53198934889711963091353740),(55,7748465774756885626994),(56,9150598488685878075506),(60,708186330525489717430808944659),(66,10551947481160811274251),(67,569520124632220564321810636822),(68,1666398390298886194),(73,14161666199),(74,69521315270104604231188594),(77,11437526309087281037343),(79,1630405879780958306),(80,64987621918987124745617555),(81,6678442016945235763340),(82,86446092236734625036361754),(83,1585320401054195729),(86,409868250168680467),(88,1040455223410811022),(89,11437526309087280939033),(102,1116992766300389406),(103,981886979858366496),(104,1121523315909517519),(107,544988887400505424),(108,66528171884636),(109,12214255649),(110,16711385121),(111,123709487775768),(112,63229100089386),(113,68007981018575742337949837),(114,7627032830268672713271571842261071),(115,824250001340629024),(117,15033581601),(118,13060808273374600577066),(119,7416487435122425118868),(125,1254513719845685641222),(126,4206263018957299736586),(131,66499000721085074328666226),(132,391843406298734606),(133,986406528108871734),(135,11409670193),(136,11879694482),(137,11437819043063127269414),(138,69823509831548701609443443),(141,8117490718327281238161),(142,127001244287006),(143,767611684168065468537604784168),(147,1753174),(148,517973337956999210),(150,1288047087694594070),(151,1288047087694594062),(152,1288047087694561294),(153,1288046537603203086),(155,123155504037921),(157,436899197472727065),(159,130872677081337733121826838),(161,10201727009),(162,123159127375905),(163,542281209391555010140188172302),(164,436899745148305425),(170,3758350353),(171,8302025743848468324497),(176,1368210),(177,1400978),(178,1466514),(179,1859730),(180,222108060024866),(181,61484056442545548688442607980019204146),(182,13873068562593222656030),(183,1482898),(184,8671005642625155195053),(186,48384350765078),(187,2066251526631850197006),(188,995413179554685074),(189,9150548884212012007446),(190,194621209362531),(193,6775032974612055878588697816588305),(197,1058472920454709362),(199,981904029939548275),(200,10847144907794660253702),(201,6125540270296067348019052877791266),(202,100616656707630),(204,8523413677836462268531),(206,100067236446375),(207,118761684885527),(208,8671005645374336917646),(210,12618117929805699014681),(211,1558357078010716186),(212,63145794026134199823227380016511131682),(213,465522895143708307142464802077541291606022),(214,113652604392412726218588193),(215,202317388062737),(216,71032915266509249380204658),(218,8670983143871089336518),(219,8302021240248908120221),(221,65289410557456870878118033),(222,1445708812874612768),(223,64383085321286005657092240),(224,1117019716349010086),(225,16644907145),(228,995415378846400626),(229,163834346430474),(234,8302025743848803926161),(235,8633859946850014077069),(236,1053944579802603566),(237,120960977551517),(238,554660009269444551059874889864),(239,62870673551084263922843784),(240,247724369865023502),(241,1612355193965133894),(246,69520835506110756309753871),(251,856683826994317094600625569815),(254,8670956121173276180594),(255,833264898855452814),(259,1657391190573965353),(260,3689560502618242146321),(262,123705259139102),(267,1008908577287110688),(268,1116976276444995614),(269,1925266),(272,168228903346194),(273,168232929878034),(274,14315123814493904920648),(276,1360182754641494030),(278,102816485367922),(279,3813563557349565451057300626683036591835922438),(281,102816686727282),(282,100617327632498),(283,12214599734),(284,544988887064698912),(285,66497819980831275630149747),(286,202324166148144),(287,1040432131384664214),(288,8264961050187745640480),(289,96768433111086),(290,8338914727845095194738),(291,102816619053134),(292,58830449360938),(302,616567892599378012461369319538),(303,75264155662188648540119154),(304,828762946816860199),(307,34457595844717575797997599),(308,544988886594871328),(313,11437526317883373985814),(315,119309226369078),(318,1058459725644046478),(319,1585320401255530513),(320,100617461899411),(322,481935193277063238),(325,2620635682577669083426277507141292302430101518),(327,93698650796019503474155551),(328,9150512902143968927776),(329,1017933926738837618),(330,842274297670353043),(335,136354945843346),(338,69823399137573463825432678),(341,581898317464849825275187888282),(342,1040453024387555530),(343,123157852602464),(344,614085967227473207596039979040),(345,7707612789455434058513330266013768),(346,195170025144354),(348,8523328116583991533599),(349,113812742193227),(350,6714970653592272502815),(351,1053962173465280527),(352,1040449725315358862),(353,14228750536),(360,12322888955435275247623),(361,12027664488512367419398),(362,12027736546106405347334),(363,827042477460455760500823244872),(366,360331405596942367),(370,8523287566047618203704),(371,15975272211790069760031),(380,13208332681419567013961),(381,842269347316768798),(383,1058466323519627465),(385,6899802945829683224716),(386,117659959230487),(387,15938383244286520385567),(390,2028466291749516073564784185065478),(391,842273197957398643),(397,12175256457150223441930),(398,12175328513094859710474),(399,827043686533867342118183862342),(404,1117005969499742240),(405,70730241085243671794827379),(406,1013430326775996573),(407,111834161457776018038775858),(408,1630361895557537869),(410,2353021984515705045999965473857554),(412,127558851551271),(413,1855536377958367264),(414,156546838469044241108743050036489664741382),(415,1630431714076123171),(416,14351922699557398528015),(417,299614134193882740616442740770),(419,1002817873374779577945752330262),(420,517963990832963606),(421,70730425516595134570651674),(422,3837359667078345654304),(423,36573806387904480635379734),(424,12322780866295170981919),(427,1058466873409659027),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(435,19109721485375612037220243545558081558),(436,69823546729544850863652978),(447,544983388969836577),(450,13208985751745121009702),(454,581898015048859899945064489075),(455,119311441690777),(456,9187518998432672465041),(460,120410953170977),(465,481935193746874447),(466,6937391256114866212516770131591240),(471,8523409193480435769459),(472,916177787583101432530488442964),(473,12470512451469814947858),(474,4464625533376749035558),(476,113652235457531251960594505),(477,31608697296444705490859237808514012121835503763462),(478,120410819158130),(480,117112149532786),(481,120410953375858),(483,118211661160562),(484,120410684416114),(485,1013393482733314071),(486,8338910223695174844530),(487,963886882650996851),(488,8301854571868054609943),(489,123709286916303),(492,2028471242300673572443619741220870),(496,936862531476611143),(497,123709622509772),(498,837769592087765015),(499,1035949424760234190),(500,8265105228602035347534),(501,124258908258418),(502,515045622238861879591110434838),(504,73752592536779443454320793),(506,199018785882154),(509,1612415116274950179),(510,97863179329587),(512,413),(513,10470162465),(514,8264825971336050040848),(515,1540279456911474758),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(519,8560329705972183736494),(520,9150566911256583331915),(521,1117019716349132998),(522,960673812940915499691307376719),(535,856757880895007686586643243027),(537,15052993577442018426905),(538,123709622419609),(540,127005942538286),(541,1116994972370608217),(542,9150643533480191475826),(543,297135835857889432578000748568),(544,30239724142617),(547,136903762043084),(548,136351992594552),(549,2028456387322359838346022978994186),(551,1504313881341321286),(552,6863017558367844589683),(554,25841274978329),(556,1098996516981465202),(557,121510733349021),(558,102816485187731),(561,420),(565,1121523315976298665),(567,1558296054712647754),(568,1558296054712647706),(569,1558296054712582170),(570,1558295504352788506),(571,136903761952921),(572,68008940267284168001904671),(576,355815158968401937),(581,842266599142613106),(582,8486470661086043594866),(588,972895731106570441),(596,66524144861216),(597,11806974655894640771104),(598,55497297290311987246705503494408912910),(600,4427691511731091472418),(601,1585320400987529296),(602,12987052816778052313120),(603,29319845686869884500394006),(604,11141234737),(605,1058470170803470504),(606,123159932780577),(607,100949106358957323512569887),(608,128657893703713),(609,32342455433374873197830184),(610,9187537021625127215218),(611,1040449725315334286),(612,708172733763010338040922243103),(615,1585320401323098192),(616,1585320401323098144),(617,1585320401323032608),(618,1585320401054597152),(619,124257364500594),(620,1116992772809949214),(621,986402131404865678),(622,355810211233259546),(623,1035907085977788447),(624,977399330801049742),(628,194620672491619),(629,194621209395299),(630,15705333875),(631,129208120270962),(632,15705358563),(633,15436898419),(634,10551929453568162258970),(635,123709286916241),(636,1666451723256750181),(640,1013431426891784399),(641,986406526230118514),(642,98967590625448),(643,986399382491603098),(645,8302003222002040750194),(646,8302021240799134081227),(647,123709890977992),(650,247723820377620494),(654,102816619356274),(655,1013431426757615773),(657,127006882013353),(658,123709890822301),(660,1121498023584948377),(665,12765561280206480253002),(666,53332488683552),(669,13282196222757367775272),(670,29319698144468330805977110),(672,1040455773166624921),(673,4482848325663525781442146834940040),(674,136355079848104),(676,1040431581158465607),(677,32342566095827116572925966),(681,8523238035801190350995),(682,3984933617466851196945),(683,58830382293040),(684,4239271222677328702707396220436494),(687,93696215596118192817561625),(688,8670987641972487217325),(689,9150593919656718098464),(690,71032730740451889146880014),(693,391843957598060575),(695,810744151738220686),(696,7505070978810781986970028349177906),(697,1121496922798055538),(698,544998783407841367),(700,7785373773),(706,8671010163818981802098),(708,12765556771658379026443),(711,9150625516330419536014),(713,12987052816778924843040),(714,1013423729169260689),(715,124808731189362),(716,134155586912370),(717,134155586650226),(718,134154512908402),(719,1058456975590146147),(720,13208904686953036529734),(723,1008909132612509726),(726,1675405039932162132),(727,136905641074802),(728,616562451916671906465533198450),(729,1062978720179241074),(730,136355885252723),(731,136355884990579),(732,120409073991837),(733,972895731106128019),(735,12550824050),(736,69521536658088626178605256),(737,986406529451376754),(738,32342455235198897004625926),(740,931024605758256128664122351638),(741,14942407690241203429452),(742,1017933926604423282),(743,1117016966630621298),(744,517972787932479526),(745,127008761389254),(746,13208337187768711716937),(747,98967926169768),(750,842273746773524594),(752,116562259992721),(753,432),(756,1751918947952836614),(757,136354475212833),(758,1769933346462318598),(759,1787947744971800582),(760,213311967002658),(761,4206308036808745959442),(762,1823976541990764550),(763,1841990940500246534),(764,224856839094306),(765,1117021357562339383),(766,3449143),(767,463901001343385614),(768,3514655),(769,3547439),(770,127008023109721),(773,3449113),(774,3514649),(775,1116994424628740273),(776,1747451636638908488),(777,3383583),(778,8043753311868605218931),(780,98967590600871),(781,1837523629186318408),(782,1769969634775760968),(783,8486515704233438339277),(784,8523382166934332252302),(785,1012735900393213761052850970642),(786,3187043),(787,4427745561524495286344),(788,3186983),(790,50583642456090),(791,3813882065300745560858799776979029577131376671),(793,3350827),(794,490938543703916578),(795,544995485342662690),(796,14942272545964605792262),(797,207189223567081478),(798,3186995),(799,1058466322848104590),(800,3800479664988045328394),(801,986407080079966322),(802,1053962164874338334),(803,12550643826),(804,1824012831176761416),(805,1058472920589369458),(806,990912327095312498),(807,6125535302819505553570406605144070),(809,124807120396443),(811,127005942538415),(812,1837523630058872904),(813,3547457),(814,53332488618016),(815,986405429805555859),(816,3187015),(817,14942074387581001416719),(818,3219787),(819,64987289796530653948436616),(820,14351814606019314769930),(821,3318087),(822,1472695771055865862),(823,1013431426891849943),(825,247724370401951767),(826,1196062),(827,8117553798412569755763),(829,1661872248266997774),(830,990912325082046578),(831,1121523315976626377),(832,3514703),(834,1121523315238363340),(835,3187027),(836,1657383493724545103),(838,116010826260627),(839,3320567070499664904198),(840,513438396878766086),(841,986399381619105906),(842,129207784677578),(844,27203745680032234112958479),(845,111829881547431942942285874),(846,1117019716348993711),(847,1117005965138223182),(848,127243907139973097386860582),(849,15200662105623265411104),(850,102816686727334),(851,3514715),(852,1044962122311065775),(853,15436234854),(854,8670983144970533838963),(856,17594266599438),(857,9187460451637516640371),(858,13577348619989999288354),(859,247617025176164644919093821456),(861,15052993577442018517068),(864,1121511768487010418),(865,981897974974726225),(866,3948067152569081397327),(867,202317321011280),(869,1837523629186359375),(871,1017933926738862194),(872,193132550029904561722414415878),(873,1666398390298755122),(874,3416427),(875,1630361895557619791),(876,3481963),(877,14508844000472858901004302),(878,113259361976353),(879,15033663521),(882,3689785710090689847330),(883,55497419007054343473973257905663180870),(884,1441182120482701337),(887,123323420558933362301591584),(888,3689785715037888118818),(889,3449203),(890,1121520564580032626),(891,8338914712451663413302),(892,102814673166450),(893,1058466873409659082),(895,990912328974418034),(897,247613398103517339262421909510),(898,8338914727844826472562),(899,113256207884318),(900,11437373169657520209951),(901,2066251526631850164238),(902,648584874647511056),(903,27506272499040244306853919),(905,7785513052),(906,121510330515570),(907,10470228001),(908,15033909281),(909,66528171720760),(910,12322888965331752706122),(911,7342497225312352008637223834566662),(912,517972787999858726),(913,136351522635890),(914,136355885252793),(915,1040449725315375251),(916,30224916589484681816432654),(917,71032952232058840738758770),(918,1099002568590942322),(920,1121523315976560841),(921,8276050092462848744593839612354630),(924,14315218391732326776864),(925,56826829551951518652840163652334174223),(926,886440030199942339682926125126),(930,129207382008015),(931,71032915243979706371031154),(933,1099002566443196530),(935,102816619511922),(938,995358745675096090),(939,66196436693304502038814734),(942,752164366870962246),(944,463918595677175822),(948,68462706006793751885182196916429275168),(951,986407080079573106),(952,874015892652067958760598134798),(954,1017916332539568242),(955,102816619405426),(956,8670956105778502721650),(959,1017933924859535474),(961,1121520564311597170),(962,1058472919582457970),(964,30512035821975053840924863109280808301809214152731),(965,8670956121173276205203),(968,828762947018973298),(969,1035894442466934840),(971,13873608934620694151271),(972,30224879664471336938520591),(975,111230326043575206021562415),(981,8302003222000631423009),(986,15033630753),(987,66528238993512),(989,12215009334),(993,6863017558368448749683),(995,30790016974870),(996,7896026205001801195669),(999,544983387359035417),(1001,1017933924591100018),(1003,66528238829624),(1006,8486479672687237652682),(1012,1035943925054292115),(1014,3911160127231346622474),(1016,416),(1017,7785363769252576936051),(1019,66527366414392),(1020,1013428126947156118),(1021,428),(1022,66196621656182437750923407),(1023,136351656902713),(1024,16644194418),(1025,1058448728514576498),(1029,424),(1040,1117015867253014617),(1047,69521278376644494559953011),(1066,990912328974811250),(1068,7261716727097430492021553269260367),(1074,12550619250),(1075,846853145309220565352855535686),(1081,1121511768352768114),(1093,102816619380850),(1094,856725237389638826925274415130),(1098,8117553798412234236019),(1100,70730241089731879131857010),(1102,986404327072653426),(1104,1116992773346951200),(1106,8523364149785433104498),(1107,196819561537571),(1109,113813011112078),(1110,1121520566325100658),(1111,32342123373969347006685210),(1112,3383655),(1113,17594266632214),(1114,1117015865104793657),(1115,12550594707),(1116,8671005660219488985293),(1117,1058459725644292241),(1118,1053944579131490446),(1121,1504253408134668358),(1122,3449209),(1125,53332220182560),(1126,8080637785666051260531),(1128,1585320401054597151),(1129,1693419988130259032),(1131,7181500496),(1132,63779392733266),(1133,66528238952536),(1134,7181303856),(1135,26391433527334),(1136,66527433523256),(1137,10552181678238582693913),(1138,463901001410535438),(1139,29319698112917294823981078),(1140,12618090908207934595091),(1142,3288653839),(1143,436899196801646618),(1145,990912329042026610),(1147,103371201177185291808202822),(1148,3481959),(1150,12618523262569463603279),(1151,66524144853024),(1152,65894353303266140340469810),(1153,117112015798416),(1155,1842038774759366690),(1156,1017931725836279922),(1158,1058472916428152946),(1161,8486488680436113793171),(1164,262466865186225991416331452422),(1168,968391028141899890),(1169,1035945575932575886),(1170,3547423),(1171,1058448728514674830),(1172,11142297321521979711530),(1173,8523220017003292156018),(1174,79172487880735),(1176,8338910223695779127410),(1177,175925618925600),(1178,7785504860),(1179,14508844018487257410486286),(1181,114363101986887),(1184,100617260548135),(1186,53332220174368),(1188,554663031952743786333545431062),(1189,15033565217),(1190,70730646877534465519370282),(1191,544988887131815968),(1192,69521277926230652866912298),(1193,8117549279416289566860),(1194,1396182408629731366),(1195,2028466290842674116885172300431366),(1197,10551893420373096783894),(1198,96768432914478),(1199,53332421574688),(1200,2028466291749516060052333485178886),(1202,48384350666774),(1203,3514721),(1204,3481935),(1205,355810211233259542),(1206,96768164479022),(1208,10537361498),(1209,15033581664),(1210,1523858),(1211,1819509228327788578),(1215,13208413755560050876454),(1216,3481903),(1218,8634112177563386011744),(1220,3383607),(1221,111225603109568413039984674),(1222,3449175),(1225,8560329705972183711912),(1226,1058465771750285468),(1227,1040432131183337622),(1228,9150593984536427307062),(1229,3416445),(1230,1121496924475826326),(1232,113812741693455),(1233,8523382168583667310797),(1235,12282151058),(1237,1008919578711621664),(1239,968375087236817043),(1241,7748434218219788238904),(1242,3416411),(1245,968388282987126926),(1246,108203104070562660382826534),(1247,23879015370789649801011222),(1248,936862535235518608),(1249,12986944727088460570656),(1251,1044962120432017583),(1252,1040432130981970062),(1253,4427691511731091611682),(1254,1612355193964904486),(1256,287),(1257,17044175241230),(1260,1053905541636317214),(1262,66194370657973198062354454),(1263,16617195862012337906097615151594356742),(1265,1040455772025577647),(1266,6979977264),(1267,517964540790104090),(1269,842274297670213779),(1270,3481969),(1271,1504317188130594886),(1272,3383659),(1273,12765664862997775466522),(1274,4787230566592869173743951543910560),(1275,1053962173465280654),(1280,1053962723422486682),(1281,8486484158686758821927),(1283,936862535234707471),(1285,972895727415115923),(1293,13872496542212319518776),(1294,136347294523422),(1295,3416435),(1296,136349642858551),(1298,199018786078794),(1299,93469629595694),(1300,13208332681418425950255),(1301,202317320814639),(1302,96723216208173269390852128),(1304,1288114707726852110),(1305,1040432681274695830),(1306,3758489632),(1307,986406529451647123),(1308,8486475169637500305608),(1310,990912328974688403),(1312,1035927981598785678),(1315,1058466323049865370),(1316,1657453312712507422),(1317,12765664863547799822362),(1319,972895730905194646),(1320,1013428127551529110),(1323,202317320814640),(1324,3449191),(1328,103367400792108542871592982),(1330,120410617782426),(1331,1261714),(1335,486447589735653418),(1336,8634058125577939419334),(1337,1914056233065988110),(1344,119311374598343),(1345,3023201),(1349,1058466322915647686),(1350,10551929453568162258958),(1351,6715263390866586460175),(1356,8301958157414907936913),(1357,8560329705974331482318),(1359,202317119479885),(1361,53332421525578),(1363,127007620407462),(1367,12618090910408166268950),(1374,1040449725517127830),(1376,1058442131310518414),(1379,47834259308566),(1380,111611974221965),(1384,1657384043413250121),(1386,311),(1387,391843406298734618),(1389,1657384043480358991),(1390,202317387923503),(1393,13577857603715317104687),(1394,3758481440),(1395,127000640020519),(1396,8670987641972487307438),(1397,12618090910408166268998),(1400,129207783759947),(1402,129207784538314),(1404,450385254390497290),(1405,3514711),(1407,1396214294534086694),(1409,3547447),(1410,63779392602162),(1413,522480784801194034),(1414,1040445877025063113),(1417,123159932805150),(1419,4243233072146943696927),(1420,10551893420373029634070),(1421,8486466158589753508040),(1422,1657384043010449455),(1424,1842029978868023330),(1427,262473514573395310948597170186),(1430,1121523315976364201),(1432,2332724718724998253256490438705158),(1434,1711434386572664924),(1435,129205167055002),(1437,14161502355),(1439,118207567044679),(1442,208914994782300),(1445,1666456668710273139),(1451,972895730301067417),(1452,991329),(1453,1585320401255989280),(1457,224856839168034),(1458,981897974974750798),(1460,262466865186225991416331493382),(1461,114363101986891),(1462,136351924559927),(1465,136128068501605072126751667825461470355474),(1470,1585320401322639377),(1471,213858098962442),(1473,4243215057748501389391),(1474,4206308036808745959447),(1475,34458075460063491642376224),(1476,129758144053347),(1477,1585320401054588960),(1479,166029410197518),(1480,124807925784691),(1482,202317320953873),(1485,65289705903524282327285908),(1488,1044962122311000233),(1489,8670987648019868508330),(1490,8670987648019868377263),(1492,990879889489027212),(1500,1040455772025569454),(1501,8265118744350733107257),(1502,1040450824827379878),(1503,986403780672282771),(1504,1040455773166624934),(1505,1612398074918617126),(1506,8670960626971792859293),(1507,53332421509152),(1508,1121523865061097589),(1509,8523413693780991590574),(1511,114363102445643),(1514,1466519),(1515,166029410222094),(1516,164383699566626),(1517,7018293144695921571928420030791706),(1518,995409880751382726),(1523,8486511180284925698087),(1528,12322888959833724805134),(1530,8265123183072328810526),(1531,12617969311018801094687),(1532,463919145969901590),(1533,8634085116382599127127),(1534,1504255607157899278),(1540,1008926168667389982),(1545,1040455773099507878),(1549,1657391190574424112),(1553,224308023312483),(1554,8043185754948442865670),(1561,8634112154473641828406),(1562,1058470170803527855),(1564,121510666248348),(1565,123159933321309),(1566,15704367134),(1569,1585320401323024416),(1570,1657391190574424111),(1572,179776862355490),(1575,8523413693231168676015),(1576,12765628834750780792858),(1577,990912328639144093),(1580,12013887643),(1583,544988887333396512),(1584,129208119345182),(1588,70730646931632093518160014),(1590,1008921775722152029),(1591,927841585306673206),(1593,927841582420713487),(1596,1058466322848080019),(1599,100063678767134),(1602,108202698242195238399959087),(1603,224308023345251),(1607,1117019716348870822),(1608,113259898847265),(1610,1117021365884239977),(1618,968375087236792473),(1620,13873068562588725870622),(1624,124806650757288),(1628,1116992770998689846),(1629,108208011476515446937927710),(1630,1693419988130259000),(1633,7895909108658951815200),(1636,10403110942),(1637,83015275634702),(1638,126458870415393),(1640,8670987648019868516524),(1641,968375087236792467),(1642,1040432681274720431),(1643,936862535503691847),(1644,1035941169831927838),(1645,12322906976431257542670),(1646,108202661326189092844003375),(1647,8043600154838469697559),(1648,136351925338169),(1649,842268247806033966),(1652,8486430115490425069607),(1653,828762948898177171),(1655,8265123242997524987979),(1657,1008905284121591904),(1659,117660227665943),(1661,69518842685763405895426071),(1664,108203325485547936780312655),(1666,9150620988537844391975),(1667,23878056036510077672480790),(1668,11437373169657520111647),(1670,1053968769125081187),(1671,128657893728352),(1676,1008919572671488015),(1677,136349643374625),(1679,126454038577185),(1681,118761685672083),(1682,136351656124446),(1685,136351925583929),(1686,12550856883),(1689,129207784399023),(1690,824254950418817166),(1691,136355885293748),(1693,12618469225971206258775),(1694,9664077854),(1695,896331460222980056011221336171),(1697,64986551913254707258335368),(1698,1116992772810154000),(1699,12349530258),(1700,12618036865563303231567),(1701,8043744286519219970071),(1703,11143175551486863466534),(1704,12027736552154121953286),(1705,1035927976699158551),(1708,1540347076943732758),(1710,1008909131405549664),(1713,128656685768782),(1714,1117005969499996217),(1716,75263491412736369298186390),(1718,126455515504777),(1719,1053962166686457949),(1721,936862535504150543),(1723,9150625516330956480680),(1724,136349642858526),(1726,108203104088588605979025455),(1727,13873068562593491091512),(1728,113262180294671),(1729,9150553435097082044446),(1730,16617195862012035674647215643683971087),(1732,8670987648569691291822),(1734,1117019716349255887),(1737,127008090284239),(1744,8634085150470546735193),(1745,963872585040011353),(1750,166029410254886),(1751,1612345298024603689),(1753,977393278989377552),(1757,2031713),(1758,12550856858),(1761,544988887064903712),(1763,222108462702602),(1764,121502545084448),(1765,102814739865633),(1768,8671005662968670707854),(1769,8302025738900263403673),(1770,203417369329699),(1773,109416420787301503696896074),(1774,202317388120111),(1776,16711352353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec633a813d0019 0x1e743d5813d0e6d 0x83c2f847ab8e32 0x1f0604984168f7f) (w 0x14943e5ca5105b2 0x100c22687d589c6 0x1f6609a81431296 0x138c3e58525007d)) (q (w 0x23e5c7ab026a 0x1f2c38c47e180b2 0x1f2c22685e68f97 0x1f8e01989528f97) (w 0xf8c3ea44a7894e 0x1f2c3da8717094e 0x1eac1cc81350fb2 0x1f2e13d871a894f))) (q (q (w 0x1c043e580d51afd 0x46a06ac5a50802 0xf8c2e783c7021a 0x3540e484e30886) (w 0x1eac06f839909e2 0x1ed40a18717026a 0x86a06acd1b094e 0x138c1f180331752)) (q (w 0x1eac25383990392 0x1ed40a18717026a 0x159c06c410d81aa 0x108427189f50912) (w 0x35408684f30f96 0x4d43da80df1a36 0x35625387ab0732 0x185417e866712e9)))) (q (q (q (w 0x17041f382b71872 0xe6409a844d09c6 0x179c06a84a70f56 0x179c22684e2821b) (w 0x129c06a810d0392 0x3563d58399026a 0x35606a85e50e31 0x138c0e483af007d)) (q (w 0x364c3d58399026a 0x43638c80d581aa 0x436086844d0e31 0x3541f1851f0fc5) (w 0x4343da87170286 0x3aa06ac1350732 0x35409a80310606 0xc64a586df0f6a))) (q (q (w 0x746a181b90a85 0x27405181170016 0x4d407580ff018a 0x252c36f87b501aa) (w 0x8ac050410d8062 0x6ec00e82c30016 0x199c07f80c5013a 0x43401980eb071e)) (q (w 0x1ed436f894b0062 0x1062005c0d5026a 0x113406a80c51676 0x58c0b282968063) (w 0xc600580d50062 0x35407f8d230531 0x19d2019c0310e2e 0x9ec3eb40a18272))))) (q (q (q (q (w 0x2342ce85a50842 0x2a64045845d1a6e 0x35407f803307c6 0x179468d80df0142) (w 0xc40a1800b0e2e 0xc613782588017 0x107a019c20b0e51 0x18b2050c41d09c2)) (q (w 0x135206ac8b3033e 0x196435d840b05d6 0x198416a410d892e 0x3e459341178c22) (w 0x67e07b88b28237 0x6e600980150ba1 0x6ee015802d0491 0x188a0e4c63912ed))) (q (q (w 0x2124c0b707fe 0x8741fe41cd839a 0x9ee0c48cdd04b6 0x217ecaaf10e9) (w 0x2cdc00043038992 0x1ecc58b88568733 0xbe21d7c8751136 0xbe618685f7190e)) (q (w 0x17f44c685c90811 0x6ec097430d918a 0x9419b822e8377 0x14d457d82eb002a) (w 0x1fec4b288b30d62 0x1f34435894910d2 0x1f141ec422f8692 0x14f429a88cb109a)))) (q (q (q (w 0x22cc3588025002a 0x25943fd8afb0812 0xf8e1de88ac87b3 0x21ac43485f70219) (w 0x259c10b84670f9a 0x22cc2048083004a 0x1fec57d840b002a 0x5436842178d62)) (q (w 0xe94330822487cf 0x232c57d8aeb05d6 0x1842175c7fb0a6a 0x12541be88670d0e) (w 0x232c4c689691186 0xe96231880b0a6a 0x124097802d0ec1 0x230c1be8d491662))) (q (q (w 0x2f4492898d12d2 0x118c40585351196 0xdf61668bf90bc6 0x4ba1fecc350001) (w 0x180447789f316d2 0xbf21ffc7fb0d4e 0x35da17ec98d061a 0x230c317430d8332)) (q (w 0x110e6218381059a 0x17a4368822516f9 0x2dc05e85f688cf 0xbac1b388ef0d76) (w 0x21bc6a9836685d7 0x310a253c7ad0fb6 0x1842124c2490e66 0x13c28985e909f6)))))) (q (q (q (q (q (w 0x23a418b8bf109ce 0x1c741c084431186 0xc5e1fd8c43059a 0x138a221c3dd12ad) (w 0x2b1c21081210eaa 0x1fec57d813515d6 0xd9c41244c98752 0x287c6ea8805017e)) (q (w 0x138609383a90fe2 0x28ca289c4f517b5 0x84c0b8451f83fe 0x3942e586bc82e3) (w 0x39654f84e509d6 0x84e27585f70d7d 0x8fe0cd823f0a3d 0x22cc09780ab0072))) (q (q (w 0x60a28fc7fb0c02 0x62c09341838842 0x49a29ec0ab017e 0x34ac38d45438c0a) (w 0xf434845c19062 0x1ac445987c70076 0x5860b08bc08b93 0x592302cbdd14e1)) (q (w 0x2ac4cb8615846a 0x2d6a09fc19b027e 0x278a317c8251042 0x198616f88a502ce) (w 0x2333c31d0159 0x2f1a343c4dd0a3e 0xc3238ec8250702 0x24000858d09ca)))) (q (q (q (w 0x1a1c07b824b12d6 0xc345a589968013 0x2ac09580330002 0x287c34385a50012) (w 0x1ef440f88310fe2 0x11a44594009904e 0x172c33482d701b2 0x19c429b857b0aee)) (q (w 0x15e42e381690be2 0x2142e085a50bf2 0x1804340820f0e02 0x34ac3fd84a90802) (w 0x1ef440f8831100a 0x208c2848009104e 0x8441c586a28013 0x338421d800e85af))) (q (q (w 0xe409382c10eb6 0xd4c28486b106ce 0x180430687bd104e 0x3e2f1865b0ff6) (w 0xcc0008059047d 0x3e400780ab0256 0xb5c39b87bd104e 0x49a007c8310802)) (q (w 0xe402384c705d6 0x22cc09780010156 0x1fec300800f0a3e 0x1ef441383530a12) (w 0x10846c98820801f 0x3e007882485af 0x554000826b0cad 0x1ef441387370412))))) (q (q (q (q (w 0x10ee2ad89c885d7 0x1654186805909da 0x544035877c88d3 0x2b9401c8ce10a6f) (w 0xbac23480010066 0x208c00787bd104e 0x364c093400f8012 0x34ac4a7882488d3)) (q (w 0x364c21085779062 0x241a9850909c2 0xb5c2bb457b801e 0x9c42a1894e8aef) (w 0x21d4434880d0472 0x8e600780090af6 0x6d66c982df0369 0x2fc20682e70d2d))) (q (q (w 0x2c416281270752 0x1cdc1cb805906e6 0x34ac47f800102aa 0x3c11c8831100a) (w 0x1c64004c8230012 0x17d41678aea801f 0x162427486bd0b96 0x2c5c2ba8579085e)) (q (w 0x249457d86a70b4a 0x207c41885e30ff6 0x8e61d488270f7a 0x45a2a1c3770991) (w 0x4cc1768015084a 0x249458c8ac70692 0x1a9c23a83330bc6 0x45e4f383a90ff6)))) (q (q (q (w 0x240058239024d 0x104a11cc8230a12 0x38c1628075003e 0x15d406184c909ca) (w 0x1d6c1cb806712ea 0x49c09a88310e6e 0x8e4007805d0016 0x19e004813d0272)) (q (w 0x169446c8549158d 0x1cdc3ad806b00b2 0x36c05f80371062 0x49c09a83a900ce) (w 0x240058139027a 0x208c007823906a6 0x3e1c087688013 0xde411871d103d))) (q (q (w 0x1afc3128b630e71 0x20b41898a2502fa 0x84284833f104e 0x1fc441886d5103e) (w 0x19e4118009006e 0x19c41282d712bd 0x2ac1bb83ec80eb 0x28cc57c856914ae)) (q (w 0x3e413582790542 0x209c0f2851f027e 0x178c20086e1105a 0xe429b873681c7) (w 0x82c00b804119c2 0x178c071800115ca 0x8441387bd1062 0x1d6004806700ea))))))) (q (q (q (q (q (q (w 0x38e27d84fd0afd 0x1c2203ac0751045 0x2c405681270be6 0x1cdc2ca80590616) (w 0x5540008b03041e 0x23fc2bb85e30952 0x1ef441888051a56 0x1d40338009104e)) (q (w 0xb3c31c40679046 0x1af400088af06a2 0x1534272817d0d3a 0xc4c2b486810daa) (w 0x8441687fb0fe2 0x14243de881f0e32 0x19c004800b024e 0x2c60bf858480eb))) (q (q (w 0x208a09fc19b1179 0x2c4684407580ea 0x8445a85e31606 0x2c09380db0012) (w 0x139460940b180ce 0x3424189817f144a 0x36c40f8d2b105a 0x1b542f18b03024e)) (q (w 0x1d4058800b0fe2 0x1d641180670282 0x19c00480210e31 0x8e602c813e8163) (w 0x7c2150c71900cd 0x82c11a80c31282 0xe4000860312ea 0x1d6c03582390bc6)))) (q (q (q (w 0x4d405882a10e6e 0x4e409e8009007e 0x1aa058c07500ce 0x8e639b875b00b2) (w 0x4e409e803f026a 0xa8603380750e32 0xe44e980f70be5 0x1f1c684806b0302)) (q (w 0x1ef469587370eb6 0x2c0c05f8823104e 0x4d415080010bc6 0x36c09c813d007e) (w 0x2c438c800b024e 0x26004806700ea 0x19e1bc849709a5 0x19c2fc84330ddd))) (q (q (w 0x2c62fa863080eb 0x232c49286810305 0x141a0c1c5e30ff6 0x10ec18642a18556) (w 0xaae01c80530002 0x2ff216bc4511a8d 0x159400b830b0d06 0x1ef44138d810416)) (q (w 0x3d434343338702 0xfb6029803286f3 0x13bc0c58bd50525 0x10ee24f877c8867) (w 0x207c21d83790909 0x120a1bcc0090bce 0x2ac07a819b0fe6 0xcc35886870002))))) (q (q (q (q (w 0x1ef440f82ab0876 0xde400485e7104e 0xec41ea84f686f3 0x1afc34584e309d2) (w 0x1df45b1873708f2 0x5542d284210de6 0x10ec2e08463146a 0x1ef440f88051a56)) (q (w 0x242f38461104e 0x14242a383791062 0x87c34c43b187e6 0x22cc35887c708a3) (w 0x207c4028d2b017e 0xec409384610f7a 0x10f21bcc00906f2 0x13bc24d869502f2))) (q (q (w 0x13bc3e9821a82f3 0x1d1a1d8c3790012 0x13bc2e683bd121a 0xb9c2108306892f) (w 0x13dc3be847909c6 0x201469584810e6e 0xe841e48179103e 0x49c1f28497087a)) (q (w 0xde41d884ef048a 0x2c320bcc5e70012 0xc9c37d850f0a02 0x5e600485e702f2) (w 0xb9e16d839506d9 0x8a2183c45b0df5 0x271c0bf86770556 0xc0417b8aa71206)))) (q (q (q (w 0x202c2718981073e 0x4f409a86dd1b66 0x2c356803f093e 0x8a62f3800902f2) (w 0xe6c27b865f12e9 0x127c3ad843509c6 0xfc09c81350452 0x240bc800b0d5a)) (q (w 0x2b9c19a42298bce 0x16941bb8113035a 0x138c37087010bfa 0x10d42008463043e) (w 0x20c4695875b0f8e 0x151c23087bd103e 0x2fc3568139026a 0x8a4005812701b6))) (q (q (w 0x242f3803f093e 0xfc24f874502f2 0x86a0bcc0090bce 0x179c01f849f0cfa) (w 0x60a0bcc1790012 0x13f456d41838706 0x66c16b422989f6 0x122407a86fe8557)) (q (w 0x2af405585351166 0xb5e6c983c30842 0xe46c0813f0001 0x4fe40f83c3028e) (w 0x51e0b281670525 0x49a17bc1670d39 0x2ac07a83018a06 0x34ac4b584dd04ce)))))) (q (q (q (q (q (w 0x277219ac81f100a 0x36b21bcc8b301ea 0x10a41bc438382b2 0x1ef46c08032872b) (w 0xec6000839f904e 0xf960bc84ed061a 0x126c24e866f06d1 0xe46658996887b)) (q (w 0x3d424188bd0b2e 0xec40cd851f0d3a 0xf942f381790876 0x36045eb43b18012) (w 0x323a1f2c5e30c06 0x41f2817f0332 0x6660bc84ed061a 0xdec23cc2a30685))) (q (q (w 0x15a41058a2b040e 0x209c40f8831105a 0xf940ac84010dc2 0x127c33e82f70002) (w 0x179c0048199007e 0x117a0ccc1790762 0x10d46a382db0cbe 0x363444a84e30ba6)) (q (w 0xe5c0a782f7893e 0x2b943be826b05d6 0xc3400080090bce 0x53e0bc819909da) (w 0x10d4135871b1a35 0x4d427182f70842 0xbae24f800b112a 0xe5c56e85690e91)))) (q (q (q (w 0x17409e82eb06ee 0x420086e109da 0x5e4276814f061a 0x1760cc80090bce) (w 0x53e004843b0bcd 0x1df40ccc67d12e9 0x176004805d029e 0x22cc3de8451103d)) (q (w 0x320a7c7c70d62 0x10641db83c509ee 0x49c0a6844d09c6 0x55405580bf0796) (w 0x644188271029e 0x24230877d093e 0x88a006c05d0bce 0x18f408f81910006))) (q (q (w 0x2e1c10785f10c52 0x201469583350952 0x142441387bd1062 0x118c2fe800d0012) (w 0x1bfc093400380ba 0x662868854801b 0x15aa0a7c05d1009 0xc6c681271a56)) (q (w 0x5e402e814f09da 0x364c21e80188323 0x9404086d08033 0x22cc2e487c70026) (w 0x1ef45c382670d62 0x2db405f8353104e 0x6440a78019024e 0xe00185e70012))))) (q (q (q (q (w 0x17f4089817f1825 0x2db4276812708c6 0x55a00cc00b01b6 0x1cdc3ad85c10842) (w 0x4e401f849f0032 0x179c001805d027a 0x662001c00902f2 0x179c001803f093e)) (q (w 0x5cc69b40038012 0x149c1d085450b3a 0x5fc5de82b917ee 0x2bec2fe821d1a12) (w 0x2fc3fd84630f8e 0xd2c43440098842 0x1764a8894c8033 0xc72089c0b707fd))) (q (q (w 0x15c05686070cca 0x23b4073414f8da2 0x28416289cd02fe 0x39e01c846314b2) (w 0x18420a4c2110291 0x64605685e9074e 0x25d20b5c4e702d5 0x98436941998f16)) (q (w 0x106416283a1139a 0x172c09380c716ae 0x338413c856d02d2 0x171c3db826b1a56) (w 0x10843808a590de6 0x236c20084630a5a 0x169441387bd1056 0x310a111c0031062)))) (q (q (q (w 0x2552130c3810f12 0x4ac0024185830a 0x2fc18042798ec2 0x26ec16142eb8156) (w 0x31a415f42f78bc2 0x17dc34542bf8072 0x2544ba43018766 0x108424488f2812b)) (q (w 0x86a186cb8b1886 0x20c45ac882500e2 0x63431c40718446 0x208c1078b8702d2) (w 0x9c441387bd1056 0x1efa18ec8050952 0x1ef440284a90cd2 0x4bc4598049104e))) (q (q (w 0x18041118831063a 0xcd600180710ff6 0xddc2858bc71049 0x2484161832306e2) (w 0x208c40280af0eb6 0x207c05580a105b2 0x22cc0978039066a 0x1c43fd8601063a)) (q (w 0x1c641882230006 0xb342d0852d01c9 0x1c0437088271056 0x29643fd8afb0802) (w 0x88c2a3812708c6 0x286418800300e2 0x396135879119c1 0x43c2d1855b0b35)))))))) (q (q (q (q (q (q (q (w 0x8d40728a351afe 0x100438089230436 0x83c39c40e58072 0x2f431c85e902d2) (w 0x180409380e50262 0x3e43de88270ff6 0x28440f882301ee 0x88c00180711062)) (q (w 0x2964166873c8143 0x43e45980ab08c6 0x20ac08780e5103d 0x49c3fd8601025e) (w 0xc03882230142 0x3e40c686908143 0x34ac27a8d090e12 0xc4158823100a))) (q (q (w 0x17f405080e58446 0x49c3fd84630c02 0x83c57c407180e2 0xe7c2b48c1b14de) (w 0x20b4415882706a6 0x3e441884010dc2 0x34fc39b40a19046 0x80c108800106ee)) (q (w 0x14b460d8c450afa 0x20c4050881f0ad2 0x1004370882d1056 0x11d424883008143) (w 0x1241898c51015a 0x180409780110d4e 0x207a180c8b30ff6 0x4bc055830101ce)))) (q (q (q (w 0x180436a80a11166 0x208c41687fb0fe2 0xc3de88311056 0x2861f9822300e2) (w 0x13c073c5f70d95 0x1b1418983a30ec2 0x3dc07c87bd104e 0x15441858594863b)) (q (w 0x83c1088af90e6e 0x15a46228c1b0002 0x1b8407c831d103e 0x10044188823104e) (w 0x2141d180e6863b 0x39e3de88270d8a 0x2f407382bf103d 0xc74459812f016e))) (q (q (w 0x20ac411882d0c5e 0x180420086af024e 0x2843f886d50ff6 0x95a050c0710006) (w 0x17c2073c2730be6 0x2ec3348691030a 0x39e07c80f701ce 0x123c4af842101a9)) (q (w 0x53428587d4830b 0x1d6c0c28825089a 0xc0405580af103e 0x34ac3be80e71166) (w 0x20c44158823100a 0x118c2fe88270f7a 0x2840388003105a 0x49a038c22307e6))))) (q (q (q (q (w 0x18042fe807101ca 0x1c605087fb08c6 0x1bfc5ac843b1049 0x2f434740a19062) (w 0x9e4002802d00f6 0xf244ba40e588c2 0x1f4c4ba40e7948e 0x207c073814d89e2)) (q (w 0x3d4050812701ca 0x20ac3de822300e2 0x25428140a18006 0x374440f40958072) (w 0x49c01c882b021e 0x180409780ab012a 0x1ce2072c8b30ff6 0x11c33185e912ee))) (q (q (w 0x1cdc69f881e81cf 0x2d8c03283770d96 0x306c46b85ab0406 0x42b4852d0f6e) (w 0x2dc072882d01ce 0x2ac0088095024e 0x1b5405088b3025e 0x1fec3f886e10c02)) (q (w 0x209c03882230802 0xc41588310f7a 0x2565ac897280cb 0x1f1c35880810d31) (w 0x207c05588050f7a 0x91428184f103fa 0x88c03884610006 0x28607a80651a56)))) (q (q (q (w 0x17f404082730be5 0x49c05f84630f8e 0x1ef441382230142 0x2014001882b1062) (w 0x22cc050c0651a56 0x2154251877c81cb 0x1dbc3ad838f064a 0x13c407280ab015e)) (q (w 0x1c41118003048a 0x49a038c065100a 0x2014050807115ae 0x293c161406580ca) (w 0xe431f4071871e 0x28627a8a8d01ea 0x10bc53080bd0775 0x1a043008b83059a))) (q (q (w 0x3963fd86a715f6 0x43e03281411049 0x88e44b8a6110e9 0x207c4158a611045) (w 0x1fec57d81270242 0x4942ac42738016 0x10bc5c184c907b6 0x215c16689e714c2)) (q (w 0x49c3f3889710ea 0x1fec3538afb0c02 0x2c23186f309f2 0xc06001882a84f3) (w 0x32f421684250351 0xc762d281a991b6 0x1b8409383fb0602 0x296420087110e02)))))) (q (q (q (q (q (w 0x2c23186f309f2 0x194087827304f2 0x15d2139c81f0006 0x82c26481f10a22) (w 0x1cdc4118001072e 0x2c09381350472 0x1df40918139027a 0x180c087882b1062)) (q (w 0x9cc03280030bc6 0xc2c6e98b1a866b 0x279c4f983970912 0x4d468d88750e9a) (w 0x2c3fd86a7024e 0x27cc03084c88697 0x49c26f886f072e 0x1f740ab40618016))) (q (q (w 0xec639b875b072e 0x50c1cb87dd09c5 0x6b21d9c00b026a 0xddc1cb870d0a5a) (w 0x4d41d98dd31636 0x1224185813d0016 0x2c09389e713e6 0x1a9c20087010dc2)) (q (w 0xd2c03088230ff6 0x1fec3538273066a 0x43c032813d0006 0x2fe4216896080c3) (w 0x1d84092804f0092 0x13e005812708ea 0x3524563842d16e5 0x124c248804f08ca)))) (q (q (q (w 0x1a9c3008afb085e 0x2c09382cd0ff6 0xc4c461804e84e7 0x2c09382cd18a2) (w 0x78c02c859e809f 0x1661b68371058a 0x4cc4b080131399 0x4ce1fc842d07ee)) (q (w 0x1fdc2ec82a71835 0xdfc09341e391a6 0x11b420642a78016 0x7c219ac2cd0ec2) (w 0x8e4000820b0c82 0x3dc4138335103e 0x4d4090812301f2 0xfc09c813d024e))) (q (q (w 0x1fec57d8301021e 0x19400585e30c06 0x2f417c8bf08473 0x13c5fc8315024a) (w 0x1fec353868107f6 0x49c1d5846314b2 0x2a7c18a81330016 0x1004370800b024e)) (q (w 0x296429688a70c02 0x1a9c239862d08c6 0x20c411c881f0ff6 0xc03280610602) (w 0x13c139881e809f 0x20c429688a70472 0x1942318a590602 0x13fc27e8796809f))))) (q (q (q (q (w 0x1c04370804f0267 0x13e18088310802 0x12942e7805909e1 0xc2c39b83b1072e) (w 0x1a9c31684730742 0x1662318a590ff6 0x1adc2be85d90359 0x124c24881e3085a)) (q (w 0x4e409e812700b2 0x100438086e10282 0x4cc29683530016 0xfc4188239009e) (w 0x1b84180810f00c2 0xc03284010e02 0x10840db404f9046 0xe841de840909ee))) (q (q (w 0x4d407a81210906 0x16624f800b024e 0xe840db89ef08fd 0x127c205840d0842) (w 0x11fc21088fc80c3 0x1d841bb830b036e 0xb34030812517e2 0x1a040058127026a)) (q (w 0x207c24f87fb15f6 0x194087803f0602 0x10d43ad4061809e 0x187c39b8397036e) (w 0x4d4087803f00c2 0x4e409e80030016 0x5a027c04f00ca 0x1412030c603171e)))) (q (q (q (w 0xe0440f4065839e 0x4ce10782a8821f 0x195c0fd828300c9 0x160c3638203105a) (w 0x1960cd852b0a7e 0xc7a09ec10f019d 0x187417682f50d8e 0x9b409941ad8cca)) (q (w 0x73e14189ae8267 0xc5a0f1c0c90919 0x15ba0fdc127084e 0x25d2107cac11a6a) (w 0x58a11cc757078a 0x411f89c90192 0x207c11c80391b02 0xb1433d40c9806e))) (q (q (w 0x19635489e300ca 0x82c51580170dd9 0x414482aa802f 0x324465839f1b46) (w 0x4fa064c10f009e 0x313c000413f8866 0x8e640f84ef0666 0x33544cb82891139)) (q (w 0x19603287570b2e 0x66c03280391179 0x43c09f8239103e 0x360400b4065809e) (w 0x8e441680650002 0x1ef408780c9027e 0xdf200bc037104e 0x244c4ba40658d76))))))) (q (q (q (q (q (q (w 0x1a0457d8a5903f6 0x1fec23183db0d5e 0x43c32e88cb0802 0x1f0a064c4611056) (w 0x32401b413f850e 0xc34064c81f002e 0x7ee20086af006e 0xb3400282491289)) (q (w 0x1abc413882b021e 0xfec3fd86810802 0x49c002c46314b2 0x32400b846103f6) (w 0x5e412881f006e 0x2fc546873b09e9 0x1ef4415881f100a 0x3263fd8afb0c02))) (q (q (w 0x7ee20086e10ed1 0x8042ad8bbf02c5 0x106420b80391722 0x772100c4ed0eae) (w 0x2994011845b073a 0xe404780c50906 0x86c1e287570832 0x77600b88048047)) (q (w 0x410083c502cd 0x207c4d5839f0842 0x235c17a853a8403 0x19fc3668023105a) (w 0x424a846b035a 0x19c21081331886 0x26ac087839f0e6e 0x142423085bd104e)))) (q (q (q (w 0x100437086af0ca2 0xdc10087fb0d02 0x207c0ee804f0306 0x7ec5b186ba8047) (w 0x209c3de810f00ce 0xf640c1c4010d5e 0x20140d6c81f017e 0x16f42848023024e)) (q (w 0x10fa011c017009e 0x22cc2b380af15a2 0xa8423e80f50aba 0xfcc20086e11472) (w 0x14bc46b882d0842 0x12241ed86f105d2 0x19c0998c430efa 0x1ef441589ab021e))) (q (q (w 0x1abc32885bd104e 0x207c27988050802 0x774064812683bb 0x5c01b804f0046) (w 0x12dc24481068047 0x299407a8971011e 0x146c12e85af06d2 0x11843b786430156)) (q (w 0x239a064c2450786 0x1d6c53280af01ea 0x3242108453088e 0xdc08583c3021e) (w 0x3260278023002e 0x2fc1bc8183103d 0x14240648127100a 0x13c00b80370b7a))))) (q (q (q (q (w 0x13545ad86c28193 0x43e0b38160820f 0xae435889a11195 0x364c229875a82c3) (w 0x60e05f80af024e 0x14246c984450549 0x7ee0bf82e483bb 0x43a100c1830d61)) (q (w 0x2f541f540c5818a 0x2345cd410f8126 0xb9c5238a8b026e 0x116c08082db05fe) (w 0x23663c8327026a 0x21ba080c3870565 0x2df402b4137830a 0x17dc30486591886))) (q (q (w 0x57c10940578bde 0xe84244828a82bf 0x208c002800c8427 0x251462182610912) (w 0x1abc3de8827103e 0x1fec34086010802 0x19b4169400581ea 0x3605f80bb016a)) (q (w 0x96c026821f0b89 0x8e623185fd0d62 0x106416284530709 0xf1c4ba423f883e) (w 0x29644158189047e 0x1d6c05f812708c6 0x2be0558805015e 0x624026869104b5)))) (q (q (q (w 0x17d46e3423f804a 0x17fc124c02b048b 0x97605a80bb0256 0x124097802d17f9) (w 0xe3c3e080708093 0x4c2038c2c305b2 0x2494581812d047e 0x1542f68606847f)) (q (w 0x37241ab40558022 0x986545867506ee 0x9ce411827f0e6d 0xa2e3d2827f0e5d) (w 0x268c190834510a9 0xb3411486e68543 0x109c21183811886 0xaa63838bf4854b))) (q (q (w 0x251215cc3c50b75 0x1af407642a5854a 0xe943248355059a 0x12d46e184290b26) (w 0x772076c7fb12ce 0x59c14f42d38d66 0x6760f2819c853f 0x16a0e9c1d30001)) (q (w 0x66c000405b83ca 0x7e60fc80008337 0x20cbc1970001 0x7d40004215842a) (w 0xb960f289c083eb 0x1fa217cc5610001 0x7944c942ff83ca 0xc5645d80008603)))))) (q (q (q (q (q (w 0x2ee218bca410001 0x7945e5431f83ca 0xcd65d280008667 0x21a2c9270001) (w 0x2724000434b8b2a 0xdf6262800086d3 0x35b21bfc1e51b11 0x11ac000438583ca)) (q (w 0x75e0f281d6871f 0x21cec56f0001 0x265c000439f932a 0x4460f28110874b) (w 0x21d5cba10001 0xbec00043b199aa 0x77e0f281de85f7 0x21d9c8030001))) (q (q (w 0x34cc00043b79256 0xf660f28ae88777 0x103a1f2c5530001 0x163c00043eb83ca) (w 0xfe62d3800087ef 0x20d8c1e50361 0x7fc00041a18342 0x18e0f2806283ff)) (q (w 0x20f2c20f0001 0xaac000413f827e 0x5c60b88000841f 0x49a000c6610001) (w 0x292c09342ab8016 0x1084215846887f7 0x7ee16281fa87ff 0x289a205c04f0f39)))) (q (q (q (w 0x54233440f82fe 0x109c07b83a9158e 0xe431f822f1046 0x2a3405f80f5004a) (w 0x209c3ce882509ea 0x249420086af0f7a 0x8be09383530bc6 0x239449480270fd9)) (q (w 0x2c220bc7bd1056 0x440ad81cb00fa 0x24a412a8259004e 0x442058c18911ca) (w 0x2c204ec0f3013a 0x4cc20b40b18416 0x100432888270416 0x1b92088c5e30c06))) (q (q (w 0x1f8406782f707aa 0x1df439b8199062a 0x209c3de8a3502aa 0xe2c1c3814e882f) (w 0x9431f80cf1046 0x1ac4459803901ea 0x1ef42a38251031a 0x2f220a7c3531056)) (q (w 0xe8428b8b050a56 0x2ac20e8419058a 0x29642f18b0304b6 0xf5421f442b88c6) (w 0xe1c18a82f712be 0x33c13988230712 0x22cc01c80f50c7e 0x53c215824f0d62))))) (q (q (q (q (w 0x9ac137875b08a6 0x8c11783f3082e 0x209441385bd0f3a 0x20ac20587fb12ce) (w 0x53e1938306819f 0x8be19386950df5 0x1c642a38111019d 0x1df2067c40b0bca)) (q (w 0x28409341118332 0x2863fd86010222 0xacc31a830b0a65 0xddc1c4838706e2) (w 0x1f845e3895f091e 0x16f405082731046 0x1a9c41387bd019e 0x4cc38887fb12ce))) (q (q (w 0x28620584010ca2 0x4f427a830d024d 0x259c050881f000a 0x20943ce87fb0c02) (w 0xaa43d34005819e 0x121401c82128143 0x446193863f148e 0x20ac3ce80af047d)) (q (w 0x142f180cf0496 0x179438c840b0bca 0x3d408840058816 0x109c59340af89ea) (w 0x4460bc879c819f 0x2332046c08d06ad 0x444002413d864e 0x5e65d187848223)))) (q (q (q (w 0xb4a0ccc1b30c31 0x1401b82010072 0x6b441241b38222 0x16f400285090f3a) (w 0x8c3ce41ad8222 0x8060058023904a 0x84e00281110d0a 0x20943ce8719015d)) (q (w 0x6b2057c5e3124a 0x103c12d41ad8e32 0x49c05781ac849f 0x8a0d6c213015f) (w 0xab405742138e32 0x140d683250df6 0x6b410080ae835b 0x4c401e8638815f))) (q (q (w 0x5a43ce8183096e 0x52435c826d124a 0x1cdc24782730716 0x1ef441388251046) (w 0x138201ec111000a 0x92c411879d0366 0x1c641a980050a12 0xde0578719006e)) (q (w 0xda057c5671315 0x22b201bc1110bca 0xc5416181318782 0x1cc4117803d12ea) (w 0x1401b84ef0222 0x5262fc861a807b 0x108c213826d070e 0x49c10b8267178e))))))))) (q (q (q (q (q (q (q (q (w 0x2094411803d0362 0x8bc29e87bd104e 0x92c002803709de 0x16c417c82c2807b) (w 0x86c087818b0262 0x13bc398822f06fa 0x151c01e811c8307 0x209201ec005006e)) (q (w 0x151c08e803d0192 0x4442f28005006e 0x4c41ec82c2800b 0x179438c8004806f) (w 0x1f8418b40058222 0x2e540e28737007b 0x20ac416882501c2 0x1420086e10496))) (q (q (w 0x44622982b88193 0x102a064c0c90425 0x326064811d8bca 0xddc01c836f103d) (w 0x2f5c162830b06ba 0x6245148a251456 0x1b844158d0d105a 0x29642f186030802)) (q (w 0x143f886d508c6 0x238c3ad40c98192 0x1e74011854103ba 0x178c49280c909da) (w 0x24d2011c825000a 0x96c56385870de2 0x1dc3688013002a 0x584012842712ea)))) (q (q (q (w 0x49c05f8a8d09ea 0x2e541a987310046 0x1b8427688250426 0x1ef42f18b03124a) (w 0x1944099882d104e 0x1e7402780050802 0x1e7402785e50192 0x8e08e87188027)) (q (w 0xc06640138026 0x37741c489ca8007 0x20b42b489331456 0x1b8432885090f7a) (w 0x32400185bd0802 0x4c412824b000a 0x4c60ad8382809f 0x92c06485e50005))) (q (q (w 0x262a001c013009e 0x82c516404f8ad2 0xe38c80028193 0x2cd410383370685) (w 0xc2f288311a56 0x20b41058a2b0ad2 0x1c44370824b104e 0x178c30181310802)) (q (w 0x16b2001c013000a 0x4e49a853507ba 0xe2446582f511ad 0x17e437e80130de2) (w 0x1ef4412840b0b7a 0x1944099811d104e 0xc002882d0802 0x1605a864e8007))))) (q (q (q (q (w 0x2b9420086e11315 0x14d208ec8ff0416 0x9b438886f10566 0x2b942008389070e) (w 0x15a447f820b11ba 0xe0118002835b 0x364a011c3870685 0xef41f841b388a6)) (q (w 0x18842d784a108ae 0x6960fd81a48403 0x178c492803b0375 0x9641028b848077) (w 0x178c5818a3504aa 0x9d40d280b28377 0x1fec57d85e31606 0x69622d867c8167))) (q (q (w 0x368a001c0031009 0xa04141822719a6 0x25d44af87e103ca 0x1004357882304e6) (w 0x179c279822f03cb 0x8f20fdc8250006 0x1f844ae83710406 0x2e540e2830b0e6e)) (q (w 0x34342b480e1144a 0x1b84416882b104a 0x7ec3f886d50802 0x179c0f2882483f7) (w 0x257c568810083cb 0x208c2b4848f178e 0x209c416882b104a 0x40620087110dc2)))) (q (q (q (w 0x84e4388b950e7d 0x31e41e4887304c9 0x85e0a6821b046a 0x179c0fd800303ca) (w 0x16f400182170202 0x83a0f2c5e703f6 0xda44b685d70506 0x2af209fc19b027e)) (q (w 0x1c2c0558cf70fe6 0xa243ce87370422 0xe43f0820f04d6 0x794001819b027e) (w 0xadc0ee413f8bce 0x76403741dd8d0a 0x8d41e485730762 0x59408783a480df))) (q (q (w 0x189a037c06f02ce 0x24d417883870846 0x208c2478bc712be 0x49c2de882d104a) (w 0x4fc0c1806f0002 0x1c640f280030bce 0x27da000c40b0bca 0x34f4524406f98d2)) (q (w 0xddc1f0410f8a5a 0x60e1888550827f 0x2a8c2f483d70c21 0xdc44ba830b00ee) (w 0x257c5e382f106ee 0x11c0ecc8270f7a 0xcc19d8039009a 0x2094411820b0802)))))) (q (q (q (q (q (w 0xdfc3de88270f3a 0x37420f2c00109e6 0x764411897103fa 0x1df401c804d008e) (w 0x1ef420080330676 0x4105879d104e 0x44a0ecc1e5104a 0xcc1b3804d0256)) (q (w 0x209c3ce88251046 0x44e00083530f7a 0x2a2c16d814f007d 0x1224412865d06ee) (w 0x7960ec83270df6 0xb4c191839100b5 0x408981270d0a 0x76428485470816))) (q (q (w 0x5941e6405b83ca 0xdc25d83230d0a 0x18c59687310f06 0x40ec805b09de) (w 0x102c2f2840b0006 0xde20585e50e32 0x38403b804d0b89 0x34344ba80331b5e)) (q (w 0x2964413882d1056 0x4c40008ae508c6 0x1e7400085e30c06 0x16f4080405b806e) (w 0x1342031c14d0816 0x259c4cd81018566 0x1bac3718389070e 0x402089c57f069a)))) (q (q (q (w 0x40635787110676 0x16c01b80630005 0x82c0278ae480b7 0x1b8428485bd105a) (w 0x178c30181310802 0xdc02d840b0002 0x179438c840b0bca 0xce41b140018816)) (q (w 0x400b403783e2 0x2032000c79d0006 0x358c3db4003978e 0x23e42968d010d3e) (w 0x179400040179016 0x8643fb40018816 0x202dc7b31af2 0x620585e50e32))) (q (q (w 0x18e24382ff1199 0x414d8a310ce9 0x1a4c0b383fc829b 0xeea0ecc001064e) (w 0x13cc0ec41e589e6 0x766000832707fa 0x20f2c1e50001 0x40f280070766)) (q (w 0x7ee0708896800f 0x226c64a85fb0069 0xd62008701102e 0x4a643d8d0f0251) (w 0x20fec0e10f19 0xc2c26d420f8536 0x116c22384988423 0x28dc51e83c50642))))) (q (q (q (q (w 0x3c210bc00102c6 0x7c0a580f30f92 0x2df42ef81ae81e7 0x100437086af0e92) (w 0x314c0498d68844f 0x52c079845b0586 0x368426d85290642 0x2a341bc80390842)) (q (w 0x40c10b8127017e 0x205c0e685e3124a 0x89c3c780010f5e 0xe410885508127) (w 0x38440a8a8d0ad2 0x202c36c85e3124a 0x3843d640f3824e 0x714081821701e6))) (q (q (w 0x1c049803f0002 0x4a443e40938bce 0x13040708ccc8253 0x1c09480930297) (w 0x8ac0004093838a 0x85e11680008423 0x20e8c1d10001 0x16fc00041d383a6)) (q (w 0x41608280008457 0x2081c1030001 0xa5c00040ff81fe 0x8d614e8000845b) (w 0x211ec2990001 0x8c400041cd839a 0x92e4f580008463 0x212ac5dd0001)))) (q (q (q (w 0x1a4c00042739676 0xa5e245800084eb 0x214cc6f50001 0x1be4000429b8dee) (w 0xab619a8000853b 0x2169c3450001 0x22dc00042f798a6 0xc1e3a5800085f3)) (q (w 0x2186c74f0001 0xa5400043158d82 0xc8e3ba8000852b 0x2192c45d0001) (w 0x1dfc00043358ef2 0xd1632680008673 0x21a6cce30001 0x36f400043579aba))) (q (q (w 0xd8e6e5800086bb 0x21b3c6470001 0x1ddc00043698ca6 0xdf6432800086df) (w 0x2187c30f0001 0xe64000437f873e 0xe462dc80008707 0x21ccc88b0001)) (q (w 0x28f4000439f8956 0x91e1238000874b 0x21d8c6a50001 0xbec00043b38a3a) (w 0xf06484800085f7 0x21ddc3bb0001 0xf9400043c99262 0x27e04f800087ab))))))) (q (q (q (q (q (q (w 0x21ebc4d70001 0x8ec00043d98892 0xcb619680008477 0x21eecbc50001) (w 0xfe4000428f851e 0xf96696800087c3 0x21fcca370001 0xabc00041a18342)) (q (w 0xc0e1818000855f 0x113a000c2330001 0x1e3c37881db0592 0x4cc62183810912) (w 0x1f7c4298893110e 0x1abc328881710fa 0x1c40589690802 0x12240ed42338126))) (q (q (w 0x25342a88c430616 0x100435781fd0ad2 0x4a40fec80b0db2 0x24c0e280070466) (w 0x24e00381c50296 0x1f403f8c330b21 0x9c31d407d816a 0x3d405587fc8297)) (q (w 0xe4097814d0d62 0x5362f18925062e 0x1dec27a80f5041d 0x24941c8814d024e) (w 0x1cba0a6c0930bc6 0x1e9c3d78b95007a 0x24c20086e1029a 0x52c0fe403d800e)))) (q (q (q (w 0x4408187870f1e 0x1f42f18925025e 0x1bcc10780f51166 0x83c081877308c6) (w 0xf60038093007a 0x333408184e7013d 0x1b6401e84c10dbe 0x226a01ec0071016)) (q (w 0xce40b1409387ea 0xf400384f1013f 0x1c1436787228297 0x7f61158292829b) (w 0x8ce01e800709e2 0x40c3bd84f50ee5 0x2494093820f01ea 0x52e0a582330bc6))) (q (q (w 0x1544185827502c5 0x7142b4880b0db2 0xe4401f42338982 0x1c01e814b0466) (w 0xf94082823c807b 0x8d20a5c03d02c6 0xf641f28095020a 0xec204ac03d0296)) (q (w 0x10120a5c287032a 0x2b2429a838b00da 0x121c6368cc3024e 0x4a40a981f503f2) (w 0xa040e78ceb0d1a 0x1f4c2828283064a 0x7140e68163020a 0x2540a5800709e2))))) (q (q (q (q (w 0xf41f2822d007a 0xe441258162800f 0x1ed436f85e70512 0x162a003c03d000e) (w 0x205201ecc331972 0x2052036c97f12aa 0x59411a409581c2 0x1f841b84153852e)) (q (w 0x656114884c82cb 0x226a001cc6f0005 0x24e04988570822 0x8b20fac3c102c5) (w 0x2ac41742298456 0x249428988b3024e 0x8ce3fd86a70bc6 0x2122140c4a90f35))) (q (q (w 0x13cc1d482ad10b2 0x1a9c4f98d4a850f 0xa4e09387fb1166 0x249414bc2bf1519) (w 0x1aec05342c98bc6 0x1ee436885f711de 0xa46a580b7017a 0xa4c09684f5025e)) (q (w 0x1abc2f18925024e 0x118c37984f90802 0x310c19f87888053 0x178c4928381128a) (w 0x1fec34084010d5e 0x1b840ca880b0db2 0x2ec61240a78802 0xe409786b100f6)))) (q (q (q (w 0x28940e2802f062e 0x21bc43884e701c2 0x1b642f18925101a 0xbe27983bb1016) (w 0x375448c863b01c1 0x108420c83a11546 0x2ec5e3895f070e 0x1bcc1a986b10156)) (q (w 0x1ee07c80f708c6 0x63455189bd04b5 0x221c1b880570616 0x3841bb83890fbe) (w 0xb1418b81c5178e 0x1ec01c812b13ee 0x100435785e31606 0x13cc1dd880b11f2))) (q (q (w 0x15e01780f901ee 0x10843558d230479 0x59439a407b92be 0x2f1c13f830b06ee) (w 0x15c40b8c33144a 0x1b6420086af00f6 0xbc27983bb1016 0x184202bc02f030a)) (q (w 0x108c11083110c7a 0x90434d8a25084e 0xb2407b88171866 0x49c27c8029094e) (w 0x1b641a9802f00ae 0xeec23186f31016 0x1f845b5405789e6 0xa2c4ec83770a9a)))))) (q (q (q (q (q (w 0x1eb460487af187a 0x202c36c84010d5e 0xa203dc4f30776 0xbc02b80f5030a) (w 0xbe1a9800700f6 0x24940978039062d 0x1dca02bc1d30bc6 0x3d402b807b86d2)) (q (w 0xbc0e981530776 0x49c14b880c80af 0xaca0a9c5e3124a 0x204440b83870ad2) (w 0x257c24784270592 0x1fc44cd8153178e 0x13c42de81f5024e 0xe244cd82b282a7))) (q (q (w 0x30f43f88535070e 0x54c3d48b131812 0x1c01780570452 0x1842017c5e70b7a) (w 0x15a424a8ad116fe 0x19c621804901c2 0x2124435886f10e2 0x1b8435785e3124a)) (q (w 0x1263fd86810802 0xe0402bcd631299 0x2be4298801a80cf 0x1c4c27381538b52) (w 0xe1c4288d6310a6 0x13cc1dd8195014e 0x202c47c84010dc2 0x59607c848f178e)))) (q (q (q (w 0xf9a0c6c3f3030a 0x3e4237840d06b2 0xea405f8a8d01ee 0x56c0c681270a26) (w 0x123c1c582f100ce 0x1a9c0838049178e 0xc49286af15f6 0xeec2f184010ff6)) (q (w 0x1752033c4f30552 0x21bc62186f105ea 0x23e435788490f9a 0x178c32d81331016) (w 0x3de20086e1032a 0x6140c6c0f50705 0x1004357810701ee 0xbc00183bb09ca))) (q (q (w 0x274418140f7800e 0x1c00180f7024e 0x63409640f7805e 0x4b629886f0820f) (w 0x310c2b4868915a2 0x21243e6886f10e2 0x100437081950d5e 0xe1c6b182b2831b)) (q (w 0x2f1c24782f10702 0x16f40ca818d16b6 0x100438886e10d5e 0xbc03382a901ee) (w 0x682017c5e7000e 0x5041f040678fc2 0x2f0c20e402f805e 0x49c0558bbb04a2))))) (q (q (q (q (w 0x23e41818107073e 0x178c405865b124a 0x1e9c40783bb09ca 0x376a07bc02f10f6) (w 0x21f443b81290986 0x202c36c8869055e 0x3dc2f1865b0266 0x3de017880f000e)) (q (w 0x19e07b80671295 0x5fc67982150485 0x23e41d08519062a 0x1394279880b158e) (w 0x5c442582cd0776 0x179c0e9894b00ce 0x3dc15580bf10f6 0x19e017880f0f4e))) (q (q (w 0x2c083c7e100dd 0xbc41bd8d8482e3 0x1b145fc87610e1e 0x5c44258cef059a) (w 0x2fc033887d1296 0x1f4443480f70556 0x203c3d3887b10ee 0xab2017c007005e)) (q (w 0x196c1cf406789e6 0x4ba07bc5e304e2 0x18ac05d88ed0c72 0x9c408f825712aa) (w 0x1d7208fcb03124a 0x63c20f4171858a 0x35bc621418d883a 0x3fc0b7418f90a6)))) (q (q (q (w 0xdd40b88a26842b 0x3843f0830b038a 0x21c42738213144a 0x2c8430d417190de) (w 0x2a8c0bf83a70a2e 0xa0c18582c50762 0xe241ce837106e6 0x1f841a68377070e)) (q (w 0x221c6b782270cba 0x23e40a587df1126 0x1b8440586d902e2 0x84e27983bb0802) (w 0xe7414181cf1a8d 0x73e0a587e1069a 0xc64188838902a5 0x28945e380e1168a))) (q (q (w 0x23e42008711091e 0x54e273880b0db2 0x54c27e81af0e85 0x1b841a983f3039e) (w 0x3d411a41af8802 0x8743168221838a 0x1a6c1d4848f01c2 0xd4c0d784f902a6)) (q (w 0x1b640b884630de6 0xeec20086e11016 0x28d20a9c21309e6 0x2d142d486e51316) (w 0x220c2478bc70ad2 0x5c410981530fb6 0x202c37087110db2 0x13cc1dd85bd0802)))))))) (q (q (q (q (q (q (w 0x2c083894a82a7 0x141414183b082e3 0x52e0a581cd03f2 0x13cc1dd817102a5) (w 0x54e003802f0bce 0x23e40aa8daf15f1 0x73c08341559016 0x4a2083c4f30776)) (q (w 0x261401d887702aa 0x41c3a0887b10fa 0x1c0b881530f4e 0xbc2f384f30776) (w 0x19421786228077 0xe044e182cd14c2 0x224c438885310c6 0x1abc2f189250fbe))) (q (q (w 0x1fec3538afb0d02 0x19620086e1032a 0x15c0c28ad102c9 0x100437083f31ac6) (w 0x202c36c84e70dae 0x1004357818f0092 0x21440538136820f 0x29e1548049020e)) (q (w 0x15c10e82211495 0x15e423857116ca 0x2b419f80150bd1 0x2146218cdb082a) (w 0xe044a28313050a 0x1b64379819500ae 0x1abc37086810d4e 0x29c0328049124a)))) (q (q (q (w 0x10043fd880b08c6 0xec00382a90bc6 0x1c7a00ac4f30776 0x12618984e705a2) (w 0xb341d483130e1d 0x333425e814507c2 0x12202bc2ab0982 0x180434086d9010a)) (q (w 0x212c3fd80ad1016 0x21ec434887d19de 0xec02b80150f4e 0x5600384f30776) (w 0xc3201dc1d30619 0x13c41e481e302c6 0x91c1a980070076 0x106a003c02f002a))) (q (q (w 0x143428782d905f2 0x1c1e283f9074a 0xbe63f8ca8802b 0x7ec20080f30e02) (w 0x7140b18015006a 0x8f200ac20f03b2 0x74c0b18a010132 0x561be820f002a)) (q (w 0xee3d680e10f5d 0x12643780e110e1 0xea401c8a8d0079 0x1fec300812700de) (w 0x5aa01ec4630de6 0x1e4c08f84210a5a 0x1b4254827102b2 0x68c01a81fb012a))))) (q (q (q (q (w 0x8741088bd50a0a 0xec024803d047a 0x2c0c0e681c502c6 0x1bcc40588f90bc6) (w 0xf600a81e508c6 0x71401a856900b9 0x83c00a803d03ca 0x30f4537401586fa)) (q (w 0xf63d787a10f4a 0x18040938a8d0085 0x25440b40578ff6 0x54082816280bb) (w 0x1b609784d880cb 0x49c2268a0b02c5 0x22cc27a80ab0796 0x1fec30080f5000e))) (q (q (w 0xec0e281d300ba 0x1be0e981c5002a 0x216082816f061d 0x1eca04ac01500de) (w 0x124400d402f805e 0x2cd42bc83b90aea 0x28743d289d90a5a 0x4bc3d487ad0f5e)) (q (w 0x1c04388860111f2 0xd4c20087fb1016 0x79418b803907b2 0x254037801501ea) (w 0x106404b82328037 0x1a9c3008513024e 0x19c45980ab0ff6 0x49c1e5844d01ea)))) (q (q (q (w 0x1c28980431166 0x1a9c300801501ea 0x25400d80670ff6 0x6e2008701005e) (w 0x3d409780390341 0x1e6a017c9d1002a 0x74c1ec802f01ee 0x3d415f812e805f)) (q (w 0x1fec30084f103ea 0xc2c1a584d880cf 0x19c3d78c3d0aa2 0x1c40586d900ca) (w 0xbc00a81c50036 0x1f84300806c80cb 0x3d418b87fb0072 0x10a032c065002a))) (q (q (w 0x3d4033c8b3017e 0xbc278814d024e 0x1dcc00380150036 0x10a036c0150206) (w 0x19c093406f89ea 0x19c0e2803c80cf 0x1b400d84f103ea 0x5407a8065005e)) (q (w 0x183c4ae4095800e 0xd9c05482e301de 0x1fe4490822d042e 0x2ac01c80430796) (w 0x180400388b3025e 0x25400a80f50ff6 0xbc27883c100ca 0x168c0b640958036)))))) (q (w 0x191423a83a10b32 0x6c04a87a10f4a 0x1c043fd86a709e2 0x5407a806d0802) (w 0xdc065005e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12349530226),(1,8043708257722670956576),(2,411077715706092359963135384342587825643526),(3,15436873774),(4,5030609575595627290424260231094303),(5,1761313),(6,193140409412957761349448032266),(7,8357263916844940415671103060721696),(9,112434528956207391442698272),(10,9150620988540126085152),(11,614088989246599629309033111639),(12,70730425570698803507068954),(13,9150621006683946991648),(16,1058472921126355058),(17,2454438987317062286975384001249314),(20,36225803771439073490311464117971705882),(23,9150643532928421052448),(24,1396146123604959254),(25,3689560502618242146318),(26,9150639029328794247274),(27,6775072593529606585026371066912782),(29,1053968764359753758),(30,1053962173396893726),(31,156),(33,15100985398),(34,113259361722383),(36,8634112174264851054634),(39,111225603105064813412614178),(42,193128923104894284342929514506),(43,8301998703547261378574),(44,6937141223661031260738377006440475),(45,1116976277384519710),(46,8634112154473641459754),(48,130869909538296972857040910),(49,569518614656015118688978886703),(50,9150621002285900480544),(51,8301998703547261378586),(52,824258247879999602),(53,68009715026031669142495374),(54,9150621008882970247200),(55,86446497956982118374694938),(56,968390482010407065),(58,871540014381422235921080909849),(60,708186330525489717430808944659),(61,15234981918),(62,916146359717950851494646571027),(66,986388385362042995),(67,569520124632220564321810636822),(68,1666398390298886194),(70,581901642195339221187691700257),(73,109416937314146673646043178),(77,11437526309087281037343),(78,534845714089854616053950251055),(79,124259512180850),(80,1008926177123106846),(81,6678442016945235763340),(82,86446092236734625036361754),(87,111229919701724856603508770),(88,93702893330992470717554735),(89,8522940745993075220505),(98,1040449725315358871),(100,96723216208173269390843936),(102,1116992766300389406),(103,17614299425297769913979851183625953290),(104,1121523315909517519),(106,65289926773522866186215450),(107,544988887400505424),(108,66528171884636),(109,12214255649),(110,16711385121),(111,123709487775768),(112,63229100089386),(113,24696889392),(114,2454456319384417372527687511588895),(115,2454419164255842100553733996929030),(117,15033581601),(118,20106885895891063999733878431341166624),(125,1254513719845685641222),(126,4206263018957299736586),(127,10537361555),(128,68457675954358579298978949427441827872),(129,14698127515),(130,14698111123),(132,391843406298734606),(133,986406528108871734),(134,8276094731444385803449840840212502),(135,13577857559735992901662),(136,1121516718168154259),(137,2434171435411992020351961683853344),(138,69823509831548701609443443),(139,20106906165921267037176037952750567446),(141,17614299410440977953203345825040949275),(142,3984956117322979098656),(147,1753174),(150,31738103244576495296380962),(151,1288047087694594062),(152,20267261987),(153,175925551767584),(155,569518312461003295929179299866),(157,436899197472727065),(158,71032472540147878844317811),(159,932323193627697223),(161,10201727009),(162,123159127375905),(163,120410952843378),(164,3689727158896883466274),(165,1121496924005982254),(166,9150602994486676471922),(167,1058466322848481437),(171,8302025743848468324497),(175,4206335084793312657414),(176,571990863640075441368765554710),(177,1400978),(179,1859730),(180,222108060024866),(183,1482898),(186,48384350765078),(187,2066251526631850197006),(188,71032915316054894205812850),(189,9150548884212012007446),(190,194621209362531),(193,13355929156955451007018),(194,7932536850888888934426),(197,1058472920454709362),(198,8043748798918967836787),(200,1282428976983931286263464048971205446595592198),(201,6125540270296067348019052877791266),(203,127004935774254),(204,101716906573991),(205,127005875298350),(206,100066833784879),(207,409845160357314579),(210,986398280094212210),(211,1558357078010716186),(212,7708246691522817406152589749968930),(213,465522895143708307142464802077541291606022),(214,282282671412527088152913133600),(216,71032915266509249379713071),(217,1121523315238363289),(218,1058472921126330575),(219,8302021240248908120221),(220,517972787932028935),(221,282280554168840128482416803872),(222,1445708812874612768),(223,64383085321286005657092240),(224,1117019716349010086),(225,16644907145),(228,247615512727464894893350150150),(229,163834346430474),(230,11611234350),(232,15772000427),(233,15771983918),(234,8302025743848803926161),(235,8633846428353745231919),(237,120960977551517),(238,1121523315238363278),(239,62870673546573516261883951),(240,247724369865023502),(246,69520835506110756309753871),(251,856683826994317094600625569815),(253,9150620954452648878122),(254,124259512541298),(255,833264898251276334),(256,5050891985803742064346595903783026),(259,1657391190573965353),(260,3689560502618242146321),(262,123705259139102),(263,1392794),(264,12148170899),(266,12147990683),(268,1116976276444995614),(269,1925266),(273,6937198172229634782358807857717270),(274,14315123814493904920648),(277,1466482),(278,1458346),(279,129207784661199),(280,12282388627),(282,11946770586),(283,12214599734),(284,156547669236452464418905822690118446866454),(285,8117387135535851716723),(286,1458330),(287,1072090532207275337998464704534),(288,8264961050187745640480),(289,96768433111086),(290,3910903417103307587590),(291,12281856078),(292,3910903417103911632902),(293,101167351931027),(295,93698023552660209299472406),(298,100616455241842),(302,262474420197709230964178378775),(303,75264155662188648540119154),(304,71032472508617729824260126),(307,34457595844717575797997599),(308,544988886594871328),(313,1728659),(314,120410080436338),(315,119309226369078),(316,41210733380680143680404701278867021850),(317,7261870192064704909931283600498710),(318,1058459725644046478),(320,819721655856398366),(323,59487983418475003351288696908167143470),(327,11437674927874984124447),(328,9150512902143968927776),(330,101167352070291),(332,136904365744242),(333,1017933924523720758),(334,10335969394),(335,16644890770),(336,8523382168583600185458),(338,61151628041262602118884343342978162720),(339,66525755678753),(341,704545),(344,614085967227473207596039979040),(346,195170025144354),(348,986407080079597715),(349,113812742193227),(350,6714970653592272502815),(352,1040449725315358862),(353,14228750536),(361,129203757498414),(362,12027736546106405347334),(363,571994494771501847447356047391),(366,360331405596942367),(370,936862535235272751),(371,1040445326933696657),(373,8080367521303252688919),(379,120960977617053),(381,79717680291870),(382,1042420474522404676952757035030),(383,1035943925054070831),(384,8560329705972183662639),(386,117659959230487),(387,134155586691186),(390,12282314866),(391,100067639115891),(395,1035927981263011886),(397,12175256457150223441930),(398,7708246691522817401648990122598434),(399,1040455772025569327),(401,124257230577778),(402,12147990675),(404,1117005969499742240),(405,70730241085243671794827379),(406,123709756686493),(407,111834161457776018038775858),(408,1630361895557537869),(409,8523413693780991590447),(410,1058466321237434482),(413,1855536377958367264),(414,156546838469044241108743050036489664741382),(416,14351922699557398528015),(417,299614134193882740616442740770),(418,120960977100914),(419,1002817873374779577945752330262),(420,517963990832963606),(421,1013423729169014830),(423,36573806387904480635379734),(424,12322780866295170981919),(427,123155839672416),(430,1499290),(431,1504246261309063238),(432,1504246261309063182),(433,10402668577),(434,1504245711217672206),(435,1286258),(436,15234998427),(439,12282208370),(444,66192267688615845080326166),(446,1261682),(447,129207247274030),(449,15771844654),(450,126455045496879),(454,581898015048859899945064489075),(455,1121523315976249390),(458,66193153172863779785138198),(460,12282183794),(465,481935193746874447),(469,1044962122310950958),(471,74962034874231481420374103),(472,12349530278),(473,12282159218),(474,4464625533376749035558),(475,8523220006007638736942),(477,15772434478),(478,120410819158130),(480,124259243548786),(481,120410953375858),(483,118211661160562),(485,1013393482733314071),(486,8338910223695174844530),(487,963886882650996851),(488,8301854571868054609943),(489,123709286916303),(490,1040432129304059950),(491,15167807602),(494,1058466873409642653),(497,1121520566727778418),(498,1499315),(500,8265105228602035347534),(501,8560329705972183736367),(502,3689704624953277808671),(504,73752592536779443454320793),(507,9150625516329815359534),(509,12766110732555360362522),(511,1040445319886348313),(512,413),(513,10470162465),(515,1540279456911474758),(516,1540279456911474710),(518,1540278906820018198),(521,1117019716349132998),(535,856757880895007686586643243027),(537,1058472920723677298),(538,123709622419609),(540,127005942538286),(544,30239724142617),(545,19441987904646748472609581715368853510),(549,2028456387322359838346022978994186),(554,25841274978329),(556,1098996516981465202),(557,121510733349021),(561,420),(567,1558296054712647754),(568,1558296054712647706),(570,1558295504352788506),(571,136903761952921),(572,299614134193882736217859309601),(596,66524144861216),(598,55497297290311987246705503494408912910),(600,4427691511731091472418),(601,1585320400987529296),(604,11141234737),(606,123159932780577),(607,100949106358957323512569887),(608,128657893703713),(611,1040449725315334286),(612,557135886064202096774431907871),(615,1585320401323098192),(620,1116992772809949214),(621,986402131404865678),(622,355810211233259546),(623,1035907085977788447),(629,194621209395299),(630,15705333875),(631,129208120270962),(632,15705358563),(633,15436898419),(634,10551929453568162258970),(635,123709286916241),(636,1666451723256750181),(642,98967590625448),(643,986399382491603098),(650,247723820377620494),(657,127006882013353),(658,123709890822301),(666,53332488683552),(672,1040455773166624921),(673,557107777653434323411017146399),(677,32342566095827116572925966),(682,3984933617466851196945),(683,58830382293040),(687,93696215596118192817561625),(689,9150593919656718098464),(700,7785373773),(708,12765556771658379026443),(713,12987052816778924843040),(729,1062978720179241074),(730,136355885252723),(731,136355884990579),(733,972895731106128019),(737,986406529451376754),(738,32342455235198897004625926),(742,1017933926604423282),(744,517972787932479526),(745,127008761389254),(753,432),(757,136354475212833),(761,4206308036808745959442),(764,224856839094306),(766,3449143),(768,3514655),(769,3547439),(770,8634071641874446803142),(773,3449113),(776,1747451636638908488),(777,3383583),(778,12282388594),(781,1837523629186318408),(783,8486515704233438339277),(790,50583642456090),(793,3350827),(795,544995485342662690),(796,14942272545964605792262),(799,1058466322848104590),(800,3800479664988045328394),(801,986407080079966322),(802,1053962164874338334),(804,1824012831176761416),(805,1058472920589369458),(807,6125535302819505553570406605144070),(813,3547457),(814,53332488618016),(817,14942074387581001416719),(819,6693457639999320171120349900070922),(821,3318087),(825,247724370401951767),(826,1196062),(830,990912325082046578),(832,3514703),(834,1121523315238363340),(839,3320567070499664904198),(847,1117005965138223182),(848,127243907139973097386860582),(851,3514715),(856,17594266599438),(858,13577348619989999288354),(861,15052993577442018517068),(865,981897974974726225),(874,3416427),(876,3481963),(877,14508844000472858901004302),(878,113259361976353),(879,15033663521),(884,1441182120482701337),(888,3689785715037888118818),(889,3449203),(895,990912328974418034),(897,247613398103517339262421909510),(899,113256207884318),(900,11437373169657520209951),(901,2066251526631850164238),(905,7785513052),(906,121510330515570),(907,10470228001),(909,66528171720760),(912,517972787999858726),(914,136355885252793),(915,1040449725315375251),(917,71032952232058840738758770),(918,1099002568590942322),(920,1121523315976560841),(939,66196436693304502038814734),(944,463918595677175822),(952,874015892652067958760598134798),(972,30224879664471336938520591),(975,111230326043575206021562415),(984,9799073825),(986,15033630753),(989,12215009334),(995,30790016974870),(999,544983387359035417),(1003,66528238829624),(1008,113809185431598),(1014,3911160127231346622474),(1016,416),(1021,428),(1023,136351656902713),(1024,16644194418),(1029,424),(1068,7261716727097430492021553269260367),(1094,856725237389638826925274415130),(1100,70730241089731879131857010),(1104,1116992773346951200),(1109,113813011112078),(1111,32342123373969347006685210),(1112,3383655),(1113,17594266632214),(1116,8671005660219488985293),(1128,1585320401054597151),(1134,7181303856),(1135,26391433527334),(1136,66527433523256),(1138,463901001410535438),(1140,12618090908207934595091),(1147,103371201177185291808202822),(1148,3481959),(1151,66524144853024),(1152,65894353303266140340469810),(1155,1842038774759366690),(1168,968391028141899890),(1170,3547423),(1172,11142297321521979711530),(1174,79172487880735),(1177,175925618925600),(1179,14508844018487257410486286),(1181,114363101986887),(1186,53332220174368),(1189,15033565217),(1194,1396182408629731366),(1197,10551893420373096783894),(1199,53332421574688),(1200,2028466291749516060052333485178886),(1203,3514721),(1204,3481935),(1205,355810211233259542),(1208,10537361498),(1211,1819509228327788578),(1216,3481903),(1220,3383607),(1221,111225603109568413039984674),(1222,3449175),(1228,9150593984536427307062),(1230,1121496924475826326),(1235,12282151058),(1241,7748434218219788238904),(1242,3416411),(1247,23879015370789649801011222),(1256,287),(1257,17044175241230),(1260,1053905541636317214),(1262,66194370657973198062354454),(1263,16617195862012337906097615151594356742),(1266,6979977264),(1267,517964540790104090),(1270,3481969),(1272,3383659),(1273,12765664862997775466522),(1275,1053962173465280654),(1280,1053962723422486682),(1281,8486484158686758821927),(1283,936862535234707471),(1293,13872496542212319518776),(1294,136347294523422),(1295,3416435),(1296,136349642858551),(1298,199018786078794),(1301,202317320814639),(1306,3758489632),(1316,1657453312712507422),(1324,3449191),(1328,103367400792108542871592982),(1330,120410617782426),(1331,1261714),(1336,8634058125577939419334),(1337,1914056233065988110),(1344,119311374598343),(1345,3023201),(1350,10551929453568162258958),(1351,6715263390866586460175),(1357,8560329705974331482318),(1361,53332421525578),(1374,1040449725517127830),(1379,47834259308566),(1386,311),(1393,13577857603715317104687),(1394,3758481440),(1400,129207783759947),(1402,129207784538314),(1405,3514711),(1407,1396214294534086694),(1409,3547447),(1410,63779392602162),(1413,522480784801194034),(1417,123159932805150),(1419,4243233072146943696927),(1420,10551893420373029634070),(1422,1657384043010449455),(1427,262473514573395310948597170186),(1434,1711434386572664924),(1439,118207567044679),(1453,1585320401255989280),(1473,4243215057748501389391),(1476,129758144053347),(1480,124807925784691),(1507,53332421509152),(1511,114363102445643),(1516,164383699566626),(1523,8486511180284925698087),(1531,12617969311018801094687),(1533,8634085116382599127127),(1545,1040455773099507878),(1553,224308023312483),(1561,8634112154473641828406),(1565,123159933321309),(1566,15704367134),(1570,1657391190574424111),(1572,179776862355490),(1580,12013887643),(1583,544988887333396512),(1584,129208119345182),(1591,927841585306673206),(1593,927841582420713487),(1602,108202698242195238399959087),(1608,113259898847265),(1618,968375087236792473),(1624,124806650757288),(1629,108208011476515446937927710),(1636,10403110942),(1638,126458870415393),(1640,8670987648019868516524),(1643,936862535503691847),(1644,1035941169831927838),(1645,12322906976431257542670),(1646,108202661326189092844003375),(1647,8043600154838469697559),(1652,8486430115490425069607),(1661,69518842685763405895426071),(1666,9150620988537844391975),(1667,23878056036510077672480790),(1668,11437373169657520111647),(1671,128657893728352),(1676,1008919572671488015),(1677,136349643374625),(1679,126454038577185),(1681,118761685672083),(1682,136351656124446),(1693,12618469225971206258775),(1698,1116992772810154000),(1699,12349530258),(1701,8043744286519219970071),(1703,11143175551486863466534),(1704,12027736552154121953286),(1705,1035927976699158551),(1708,1540347076943732758),(1713,128656685768782),(1714,1117005969499996217),(1721,936862535504150543),(1724,136349642858526),(1726,108203104088588605979025455),(1729,9150553435097082044446),(1734,1117019716349255887),(1737,127008090284239),(1750,166029410254886),(1751,1612345298024603689),(1757,2031713),(1774,202317388120111),(1776,16711352353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ec0bf84b90501 0x1e8432287610072 0x49c03387ad0f66 0x1b440588f90036) (w 0x5407a8065005e 0xda401f4015800e 0xea00dc3830776 0x83a017c2ab051e)) (q (w 0x2c0c0178065838a 0x137a033c0db0bc6 0xb144fb87e101c2 0x2fc1d48afb081a) (w 0xd401d80490ff6 0xee0e280db0556 0x12600a801b00cd 0x10d41a5847b02ad))) (q (q (w 0x187c08187170806 0x1ec2033c00b000e 0xc5c3f0840301fe 0x6c02480670076) (w 0xf5c400403b802a 0xee01d801b09e2 0x2142033c103007d 0x12e400b88dd06b6)) (q (w 0xe4684817f006a 0x9e456389d304e2 0x19c4468287017e 0x2c0c47c804901ea) (w 0x1fec2f1880b0d4e 0x36c155800b000e 0x5e00d803b002a 0x1eb43d982fb021d)))) (q (q (q (w 0x13c41eb8a668077 0x93a024c0170036 0xe41e6821d18b2 0x1b8401d80bf13a6) (w 0x3fc2f184011606 0x12407a803f0206 0x36c00d84f1002e 0x179400a800b0556)) (q (w 0x561ae8007800e 0x180409780111165 0x3fc0b140118ff6 0xf941168015007e) (w 0x15c26c4007800e 0x36341fb80390fc2 0x65c2f381d309da 0x58c0e682110a0a))) (q (q (w 0x348a00ac007047a 0x1c241e58127089a 0xf402182710f8e 0x58c04c8a010126) (w 0x202c58186d90bce 0x71410e80150bc6 0x50a00ac1d3047a 0x7040e187e101d2)) (q (w 0x14140cb83ab07ee 0x58c04582110122 0x74c27681cd000e 0x26c01e4017826a) (w 0x58c04c8a010126 0x178c4058b030db2 0x5415580db002e 0x8f40e981c5043a))))) (q (q (q (q (w 0x56107823d0456 0x86a00bc367007d 0x25c20f401b81fe 0x3fc14f403b811e) (w 0x5600a803f000e 0x1260cd81c10871 0x13b40e983e50459 0x12600380150092)) (q (w 0x8b41cc83b702c5 0x1c00a80490c2a 0x58c192803e802b 0x74c276838f0a0a) (w 0x1260e68007002a 0x15040654057841e 0x124187406d822a 0x1b6393806c8117))) (q (q (w 0x5ba037c06f0ee5 0x8541bf408f820a 0x24602b808b011e 0x279c3d2802910d1) (w 0x180403781271876 0x13b403681270ff6 0x22c10a808f0122 0x15c07a800706a6)) (q (w 0x2e4401d818c8053 0x2ac097803905a6 0x3d43fd88b30c02 0x26d41fd8d4a8077) (w 0x2843f888b30076 0x179461d83bb01ea 0x19740c286c28077 0x3d42f28c3b0032)))) (q (q (q (w 0x18043b984f5024e 0xec07a877b0ff6 0xa4042808b042a 0x66024801500ae) (w 0x22c02b821501b9 0x5e00b80150032 0x5dc33a401986ba 0x9ac07f8de10072)) (q (w 0x52c12182030512 0xa0c0ff801901ea 0x5c0cd80150762 0xf5433a4029800e) (w 0xa438b81771992 0xa24135801901ea 0x52c12182030072 0x541d8828303fe))) (q (q (w 0x1e00380170336 0x1a00ac1eb04b5 0x24a40f640178652 0x661058dad03de) (w 0x202c00b898101b6 0xa600384f3045e 0x19e433185790ccd 0x17e40b480470b4a)) (q (w 0x38c0f78d051406 0x1b84098820b1b5a 0xd4c40589810802 0x45a01dc0cd0652) (w 0x280c3d68d530246 0x36b40f789291a0a 0xaac40589810416 0x287c00584f901b6)))))) (q (q (q (q (q (w 0xec024c0070fe2 0x74428281a30052 0xee0e280070a8e 0xd40fd88ff00b9) (w 0x17f4017805c806b 0xec003803508c6 0x974097402f838a 0xbc10740358d62)) (q (w 0xee5ec8d4e805f 0x5a202bc0651251 0x22cc437806d8c72 0x24a400c8673045e) (w 0x134328813311be 0x1b8410580e30066 0x202c4c081310802 0x1be27980650033))) (q (q (w 0xe1c185819108dd 0x2bd45e3848f0712 0x8bc13e880f101a 0x1340238c730086) (w 0x82401987350072 0x13cc03787b91022 0xea037c7fb0d4e 0x62401dc20b0266)) (q (w 0x1ea43d6879b010b 0x19444c0806f0f2a 0x1be2a384011016 0x15c045c04f1125) (w 0x1b841058ae50262 0x15e40589810802 0x174401c813f18e5 0xcc5158a2503d6)))) (q (q (q (w 0x2054619805d102e 0x1b5402b87b91022 0x15e20086e10fe2 0x7c41858d730f41) (w 0x2894162837706aa 0x27642e88a2b0416 0x1eb43cd87af0312 0x1b54370898100ae)) (q (w 0x1bc3f884011016 0x15e01780070b7a 0x2f9a047c1c50469 0x23a048c0070bca) (w 0x96c6d68093843a 0xaac05f81410122 0x17f4405898101b6 0x2c204ac00708c6))) (q (q (w 0x151c04a87ad0546 0x17f4405898101b6 0x130204ac00708c6 0x1342e280978bca) (w 0x96c0f8826d043e 0x38c0488d091b5a 0x1c05f820b0282 0x100437080db0556)) (q (w 0x118c2fe880b1302 0x33641bb8a068123 0x82c51281f1058a 0x27640c485d11456) (w 0x25404887ad0f5e 0x202c36a86e11302 0xaac00387f10802 0xbe017805701b6))))) (q (q (q (q (w 0x81439084fb0b89 0x239401a807d0176 0x1bcc3fd86010d62 0x18201ac15b08c6) (w 0x1a02bc1eb03ce 0x3411c406f80de 0x71c0ad853107da 0x23e46be82ef09f6)) (q (w 0x360c485d11016 0x38c00680470fd9 0x4c41368dad006a 0x1b84328820b1266) (w 0x62440589810802 0x24cc138808a801b 0x194400687db0416 0x1642006c4010dc2))) (q (q (w 0x171410f825b00fe 0x82c6d688e50372 0x27640c48d7d0a62 0x343d487ad0f5e) (w 0x17f440588f91302 0x1742006c4630de6 0x15c1bb830b19ae 0x31cc02e8a2b144a)) (q (w 0x30cc40b80330072 0x1ee440888150f36 0x1b8436c806f001a 0x1c200880b0bc6) (w 0x15e0c488de806b 0x15a037ca731015 0x18c46a7405780ca 0xe431f8c7280ff)))) (q (q (q (w 0xa40244091800e 0xd410781c5012a 0x28c0eb820e8053 0x1eb426f8d1f007e) (w 0xbc01a81350052 0x15c06d4029800e 0x82c0148007006a 0x9ec2064029800e)) (q (w 0x6409987ec805f 0x19442a387db1106 0x82c03f40198802 0x26042a381310cc6) (w 0x4bc45980b51016 0x62407a87fb0c02 0x4bc0238019000e 0x180401480f509e6))) (q (q (w 0x1eb200cc0070ff6 0x643ca87a9010a 0x260420086510a8e 0x2bd200cc0071016) (w 0x9f4407880d034e 0x31cc5478043045e 0x20443cd80330072 0x1fec35380190f72)) (q (w 0xa407a84f3000e 0x4cc128864e8033 0xa9201ac9330416 0x15e34089670dc2) (w 0x3600380190019 0x82c0f58daf0c9d 0x1004328805d1266 0x118c52c85e30c06))))))) (q (q (q (q (q (q (w 0x205440887b91866 0x22cc008812f00fa 0x2494379800d0f36 0x6407a85e308c6) (w 0xd2006c0070052 0x2d409384c7109a 0xe445984f50156 0x10043288053009a)) (q (w 0x178c3018131124a 0x660f482588023 0x7c201ac333000d 0x1ee4019405d8ce6) (w 0x49a03ec0071022 0x35445fb407f8212 0x19ac33183ad11d2 0x1b8409880e302d2))) (q (q (w 0x10041368afb0c06 0x82c57287fb0bc6 0x2c0c00c4085809a 0x25651085e31142) (w 0x17204cc96b000d 0x178c35886030416 0x82c15e405d800e 0x7145c4858c8137)) (q (w 0x176c03781f1049a 0x4741058ae50ace 0x118c37985e30c06 0x1c02e87950143) (w 0x7ca051c00d0a12 0x20c58240a78492 0x5a401d8663049a 0x196c301826d0bb6)))) (q (q (q (w 0x178c008811d15ca 0x14c3e2884d0a12 0x3400385470146 0x17940078d188107) (w 0x1e5428485bd0416 0x33437080070f42 0x20c00680070802 0x358c08e400f8146)) (q (w 0x142402e80530f8a 0x1760078007001a 0x20e2848c3d0239 0x3c3ca8007001a) (w 0x94c053400f80ba 0x2af427283a10b22 0x4bc0988127006a 0x2ac05a80bf0176))) (q (q (w 0x1ac430086030de6 0x1c3fd85e308c6 0xd403f405d8a8e 0x25201ac05d09da) (w 0x3c00381dd0582 0x21202ec039001a 0x174093800706a6 0x142400380110256)) (q (w 0xd6006800f006a 0x1760b480bb0c71 0xc2c10e80150aa1 0xe400384db047a) (w 0x1fc436a85e31606 0x257c13087a4802b 0xb7c6c987a70842 0xe4455407f836a))))) (q (q (q (q (w 0x14243b980a1029e 0xd400680070f2a 0x2c2a042c00f064e 0x2b942ed803b049a) (w 0x178c301865b023a 0x1fc3d180850f4a 0x1e540078509000e 0x151c01a800d0f52)) (q (w 0x343ca8082801f 0x3e0038035001e 0x1c01acc7300f9 0x1dea03ec00f0f36) (w 0x1e6c01980910206 0x1fe00388110f72 0x279c211811b08dd 0x257c1d482f1070e))) (q (q (w 0x1fc4068bc7091e 0x1a9c1a988110f36 0x1f46c981270ff6 0x151c0078277001a) (w 0x164a03fc00f046e 0xe2402785390de2 0x82c51589331bba 0x178c32d87fb12ce)) (q (w 0x20e2b484010dc2 0x20443dc8509101e 0x205c13b8d93024e 0x1f4003807f0086) (w 0x2cfa006c00f001a 0x25ac4a282dd0156 0x92c33a400f8702 0x2b94370804e80fb)))) (q (q (q (w 0x259c03a407f8802 0x13407340758ff6 0x13ec27e8ddc810b 0x14d431986ba8123) (w 0x15b42ef81cb1a1e 0x218c4c581930bca 0x16f4572820b009e 0x1b8404885e30c06)) (q (w 0x351a04ac0070802 0x5fc6d681c5052a 0x1c572826b0762 0x3600685e30c06) (w 0x28609780f506b9 0x87c1d6832f11d1 0xac0bf81870d1e 0x346458c806f03e2))) (q (q (w 0x2bec30080bf028a 0x1bcc2f186030ff6 0x4c42f282ab08c6 0x50423085e30c06) (w 0xae003800d0416 0x7c407c81870489 0x346458c842f00de 0x180405f8145097a)) (q (w 0x180c3fd86a715f6 0x4c42f282ab0bc6 0x82c01585e30c06 0x1c00680db0282) (w 0x45c42b402b8a8e 0x127c11d40a39092 0x4d401f81030bce 0xaaa053c00d0056)))))) (q (q (q (q (q (w 0x2a62f18b03051e 0x1fec3008b1901ea 0x2b615580bf000e 0x10940c086370685) (w 0x215c68485790b8e 0x3594105869f1092 0xbf40988091015a 0x180c58186e10e02)) (q (w 0x29c2f1840108c6 0xaac06d80bf0056 0x1ba015c007001a 0x3464032c10300ca) (w 0x50410585e50dbe 0xcaa053c007001a 0x40c2f3832d04e6 0xac00580a7007e))) (q (q (w 0x2c5c25e40a7801a 0xaac04b85e5028a 0x15e41a14097801a 0x2b410588491ac6) (w 0x9c42d28d090302 0x2440538097075e 0x180c58186e10262 0x1c01585e30802)) (q (w 0xae00682ab01b6 0x277c256833708dd 0x359204bc2cf0896 0x34646748d090bca) (w 0x178c4e98b0300a6 0xaac06d80bf0282 0xa407a8007001a 0x82c032402b8056)))) (q (q (q (w 0x1960a086df1a32 0xe6c2c584e50825 0xd82053c6dd0d3e 0x6dc1bb80a700a6) (w 0x2b1c20482c50842 0xc2c19683a1026a 0x2bec340849f03b6 0xaac23186f30ff6)) (q (w 0xf3c1188234814f 0x174c1ef84ed0ab6 0xd84162837709c6 0xc2c005813506a2) (w 0x1bc0498b04815b 0x494056820b0d3e 0x76c3fd8681014e 0x1794196849f0742))) (q (q (w 0x340338065007e 0xec2032c0070056 0x5fc2f380938512 0x1ed468c820b03e2) (w 0x29e0a085e30c06 0x1c006802b0bca 0x304c2728088815b 0x25c40058235043a)) (q (w 0x1bc0f881c502fe 0x178c30188750416 0x11ba044c4630de6 0xb3c04b833d07b6) (w 0x1a041a48ac705da 0x25e1d487fb0d4e 0x124416385430959 0x2f423a862d067a))))) (q (q (q (q (w 0x10bc2c480970242 0x180428480890752 0x1fec3538afb0d02 0x13e42f186030262) (w 0x2c15584630de6 0x19405380ad007e 0x226006802b000e 0x87427281c104c5)) (q (w 0xea4480858b02fe 0x82c424869f03e2 0x178c301800b0112 0x2b415584630de6) (w 0x34015800700ca 0x49409180a28113 0x13e4056808900a6 0x1c03284630de6))) (q (q (w 0x142400682ab0016 0x1d84185806280cb 0x1b7c0a2810300a6 0x18e155800b199a) (w 0xcb417f821b0655 0x2c031803f0206 0x1c032802b001a 0x24c1c280f080c7)) (q (w 0x17ac05584210512 0x12f40728a611706 0x4d466681450f6a 0x1bcc27c87fb15f6) (w 0x22600582ab08c6 0x21d425f8af11889 0xaac005886f10b2 0x48413c409389e6)))) (q (q (q (w 0xaac3fd8afb0446 0x2f419e84748147 0x39404b82a70242 0xea421785890146) (w 0x180402985e50126 0x1fec3538afb0d02 0x13e452c84010dc2 0x22400584630de6)) (q (w 0xaac2f186030262 0x34015806500c6 0x6a442b4093800e 0x24c42885e50d3e) (w 0x1bcc09884f90112 0x180c37087010e22 0x18c2f1840108c6 0xac00682ab0016))) (q (q (w 0x141a015c00700ca 0x3aa031c10305ce 0x116c16182f7077e 0x1cc42f340658dbe) (w 0xc9c19084ed00ca 0x1b7c4a5802b00c6 0xd740144089801a 0x1b7c08180890127)) (q (w 0x9cc14f4089801a 0x22401f85e5065a 0xfc08180928113 0x23409e40898112) (w 0x236081800d0016 0x13942c8821d0479 0xb1423186f3063e 0x24e15583a9158e)))))))) (q (q (q (q (q (q (q (w 0x274c23a80390575 0x24a04bc7fb0d4e 0x2b1c162809701ea 0xac06d80bf0127) (w 0xaac00384bd0752 0x3aa051c089001a 0x1ed405182890496 0x2a2051c5e7001a)) (q (w 0x82c03740a792e2 0x29c1d4809280df 0xaac06d80bf000e 0x24e01f800d0056) (w 0xfc2053c97106b9 0xe5c1e98143037e 0x132429280ab0842 0xb1416d8ac7080e))) (q (q (w 0x1fec57d802b026a 0x2a600682ab0752 0xfc00d835d0125 0xcdc10384788037) (w 0x82c5158569166a 0x1c44370887510e2 0x178c30181310802 0x2c23186f309f2)) (q (w 0x16d41f781188127 0x4d416d80a90a4a 0x2ae006802b0bca 0x104c15b839314e1) (w 0x2ac10a85b6815b 0x13b404980ad0152 0x179404480070036 0x3401580a3007e)))) (q (q (q (w 0x2b1c16280968037 0x36c01480bf01ea 0x12f41d4801b0056 0x24e00682ab0112) (w 0x24c144824b1a8d 0x17aa049c00d0f6a 0x1b846668093063a 0x13e420087110e02)) (q (w 0x4c400584630de6 0xaac00d85e30c06 0x24e0038089001a 0x3424510806b1a89) (w 0x274c01c804103d6 0xa402480bf01ea 0x178c581813501b6 0x22415580070036))) (q (q (w 0xfc006802b0bca 0x3fc1ae40498126 0x181427140978436 0x4845e789f28147) (w 0xb1405184210692 0x1a9c09a83970992 0x1322054c2ab0ff6 0x1e7c1bb82e5058a)) (q (w 0x29c04b80a90416 0x24c2f2803f0092 0x6c20086e10056 0x22400682ab000e) (w 0xd0417486108037 0xae0818077071a 0xfac0ef85231961 0xac33a404980e6))))) (q (q (q (q (w 0x1e54006800b006e 0x14ac003801b0f52 0x1b842598b1d0ada 0x1ebc34089670c06) (w 0x1fec2f1840113ca 0x1b7c3d382ab0aae 0x1c00d820b001a 0xba410f84428057)) (q (w 0x162c2c8840706be 0x149c27282c505c2 0x1a041d4819d0602 0x118c37987fb15f6) (w 0x1cc540809c8113 0x2c09a80070092 0x3ec58989e68093 0x2a6c2728591043e))) (q (q (w 0x1e941d487950016 0xaac23186f30036 0x740244073801a 0x2c0448173051a) (w 0x1b7c4a587a90f2a 0x1cc01c87a50f6a 0x180c01b804b00a2 0x14ac3fd86810bc6)) (q (w 0xac10582ab13ca 0x1c06d87a10e0e 0x7600d800d0f4e 0x2e411283410959) (w 0xa9c21480d71436 0x743d98d2502f6 0x1fec20086810e02 0x36c01587a50752)))) (q (q (q (w 0x1e5400682ab0016 0x1c1c3d080070f52 0xd7200ec01b0f4e 0x74015c7a706c6) (w 0x19200ec01b001a 0x23419084ed0e62 0x3436f894b00c6 0x133c2b680ce806f)) (q (w 0xdb2024c5810966 0x1241bb84cd1a76 0x2a8c238830b005a 0x1e9c3d485471626) (w 0x259c3538afb0416 0x1c20086e10ff6 0xdc3d283a906a6 0xb600682ab0036))) (q (q (w 0x7dc07d831908dd 0x23dc05c80c10996 0x1ebc18f82c5081a 0x1e5406d802d09da) (w 0x1fec3538afb0f4e 0xdc3d283a9000e 0xac00682ab0036 0x742f3800d0036)) (q (w 0x1e9c1b18028803b 0x7600d801d001a 0x36ec3da828900f9 0x6c3d3800d003a) (w 0x1ad419b80d8803b 0x14e431b85f90c36 0x1c6c2e3842d084a 0x28743d982a30416)))))) (q (q (q (q (q (w 0x743d487950bca 0x6c20087010dc2 0x3600682ab000e 0x1d7a00dc07f10f9) (w 0xba00ecce90062 0xf040654029859a 0x72015c4ef0316 0x1c2c4c48c7300a6)) (q (w 0x76499820b0ca2 0x91c00380530141 0xbe4e8802d801a 0x4ec05280790d1d) (w 0x182c3e2875f07d2 0x1340298d190c26 0x1c2c3288655008e 0xc14093820b1266))) (q (q (w 0x27b405785b28063 0x24dc30b8159038a 0x34029895b1a0e 0xde003820b0a12) (w 0x1263af826f1011 0x31840038031006e 0x1ed4006802b060a 0x1ed401840378b7a)) (q (w 0x318400380370ffe 0xa42018c00d0056 0x3463080070132 0x173432581d4806f) (w 0x50c081849f07ba 0x842778135007e 0x179401b804b801a 0x3401583050062)))) (q (q (q (w 0xc657280068057 0x26c00340658f6a 0x9bc3cd40738092 0x19403980798ea2) (w 0x8fc2f140658f6a 0x1f61e8804280e7 0xac0328007003a 0x1eb40c481ba803b)) (q (w 0x743ca87a90f36 0x760158007001a 0x74024807d0131 0x7600e807900ca) (w 0x346c68f82cd069d 0x324418285e50ffe 0x7400582ab01b6 0x76003802b00ca))) (q (q (w 0x3427783230001 0x1e60e2830c8057 0xc4000c26b0001 0x1f600e800d0f6a) (w 0x1f4017820d0061 0x14c0374089803a 0xc340e28007048e 0x347c02d806f801a)) (q (w 0x1f404482ab0bca 0x99a00ec01d0056 0x3404c88090092 0xae0938305000e) (w 0x37c00384410085 0xcc2015c02b00ca 0xd9435e844b02fa 0xc4c31c8cdb01f2))))) (q (q (q (q (w 0x34243b181870746 0x2c0c36a808100b2 0x274c3e3868115f6 0x1fec2f187f10a96) (w 0x145409c87670eda 0xc142f280530ffe 0xfc06d81431922 0x34015800b0556)) (q (w 0xae0328007003a 0x1e6c3a8826f0061 0x2bec6ac89b28093 0x8643e787fb043a) (w 0xaac18285e51a36 0x1e6c13780490016 0x34032802b0ea2 0x1e9c22a80748057))) (q (q (w 0xb43ca87a90ea2 0x91c00387fb0c02 0xb63da802b001a 0xbc2f28d8315c9) (w 0x3430a80070016 0x1a024c02d0056 0x166006824709ba 0x19c3b688af0ec5)) (q (w 0x1c02c82ab0272 0xd7407a800d048e 0xb200ec01d0056 0x1ec183402d8bca) (w 0x35e410c87d70b46 0x743d1802d0f66 0x34015804906ba 0xe001880e803b)))) (q (q (q (w 0x34277809f041d 0xadc29f872a8057 0xa640e88cd10a0a 0xb6277817909de) (w 0x6e10587d10035 0x178c370809100c1 0x1dc45ad40498802 0x1d9c3a9876300b3)) (q (w 0x34400381e10eca 0xe400686850542 0x16e6c9842103ba 0x20444068059101d) (w 0x91c003805b0f72 0x1a1415080d106a6 0x10840ee8039001a 0x6f437440599b26))) (q (q (w 0x1d443cd8b130f4e 0xa84210820b00b2 0x1c06886851b26 0x3400e8353048e) (w 0x16e277822e80b3 0x6c1ff875300fd 0x49c2848bfb0416 0x34137826680cb)) (q (w 0xde43b24075800e 0x16c093806500ea 0x2342032c007001a 0x40203dca2b1506) (w 0x19f4512848913e2 0xe2414d816709ca 0x1cd4031830b00f6 0xffc2b485550ef6))))))) (q (q (q (q (q (q (w 0x1d6440788170416 0xd4c12380651022 0x1c006805b0b7a 0x1d44220879a80cb) (w 0x164182806500f7 0x3400e8353048e 0x15a408e4065800e 0x1c03a87530eda)) (q (w 0x1962f2806480fb 0x15b402680470e05 0x2f1c0cf82f10846 0x1d8c4af811d0d62) (w 0x1d43b287670ea6 0x4ec4074075800e 0x8403a8759101a 0xc14093850918c2))) (q (q (w 0xd4c123805900ca 0x252032c00d003a 0x1ec358807d008e 0x1942f186030262) (w 0x1c02c8127060a 0x3400e8353048e 0x9d410d40598a12 0x740068065864e)) (q (w 0x20600681fc80eb 0x34003807300f9 0x14bc324801280fb 0x37740b486fd101e) (w 0x115437085f90086 0x205440b85690802 0x1f43dc88110eb2 0x204093830500f6)))) (q (q (q (w 0x91c003807509e2 0x16f4006801d06a6 0x1cc3b5401380b2 0x1d600680070882) (w 0x13402386410c9d 0x1ac422a819f0c06 0x1d6440a880d0bc6 0x82c03a87b91022)) (q (w 0x9740c24075800e 0x2d4136864e80fb 0x34c120408999f6 0x4c404487590086) (w 0x1b84301804d0122 0x178c572804919be 0xd4c12380750802 0x1c105800d003a))) (q (q (w 0xd4c123800700f6 0x4c02c800d003a 0x4c3ff80308027 0x3400e8353048e) (w 0x127c33e88008027 0xb6c2924059801a 0x16400484e30146 0xfc15581350096)) (q (w 0x1ffc0a1839701b6 0xd4c12387b50bca 0x26009800d003a 0x347c0c48ad51a11) (w 0x36c15580070012 0x4c3da85e50ffe 0x3400e8353048e 0x347c56a855e8013))))) (q (q (q (q (w 0x243a882190166 0x1ed406d85e51a36 0x91c00380130556 0x26006801d06a6) (w 0x223c3f38d050375 0x1d5a009c00d000e 0x8fc428401d80a6 0x1c00685e312d6)) (q (w 0xa601480068097 0x1660068073000d 0x15a039c00d0865 0x51a02bc6c91162) (w 0x1d600680090222 0x1ee4c086510075 0x12e09380bf0095 0xd2015c0670055))) (q (q (w 0xac03a80070096 0x13ac29882b4806b 0x1e8402b8cdd190a 0x1ea43cd87a70f5a) (w 0x49c01580350f2a 0x11842a3800d00ea 0x21ea015c5e7000e 0x194015403580b2)) (q (w 0xcd410d402b801a 0xa015c00d0056 0x13403640038096 0x9b444187db10de) (w 0x99c02c86b11166 0x1ea025c00d017e 0x1eb4200880b0312 0x15e3ca87a90f36)))) (q (q (q (w 0x3427783c10435 0x244098814880cf 0xcec4c084270846 0x202c0b0826d0dc2) (w 0x2fc1058ae50802 0x49c630800700eb 0xb60068067005a 0x1aec0c986330395)) (q (w 0xcc4c08387008e 0x2f1c4af820b15ca 0x1ee4408880d1016 0x14242a38007005a) (w 0x34033812718c2 0x67c1368798805b 0x21a405f82670066 0xb440788770fa2))) (q (q (w 0x1c6308067024e 0x5a2016c02b001a 0xec1288a03068e 0x260413680910262) (w 0x2b9430086510dc2 0x151c3fd84011016 0xa7410d403b800e 0x203424780d501ea)) (q (w 0x24229803b101e 0xee016800d0056 0xec016802b0005 0x12e02580068007) (w 0x11c59389611545 0xe1c0248423009a 0x2f1c105895f0712 0x1ee4408880f101a)))))) (q (q (q (q (q (w 0x49c00183530096 0xb401585470076 0x1c0168057000e 0x2fc01b40038a8e) (w 0x1c0d88328805b 0xc00b4037801a 0x23fc03a88808077 0xdc09380070076)) (q (w 0xee001800d18c2 0xec40782b11019 0xde0158003006e 0xee6828d0710ad) (w 0x14c4c48ce904b1 0x9c4499870b0ca2 0x16201dc20b0076 0x1f9c440887500fa))) (q (q (w 0x1c47f8007112e 0x15c025812680af 0xe1c483861a8097 0x2f1c21b843115ca) (w 0x203c406881b12be 0x1c02587b91022 0x1c0018037019a 0x2672001c02b0a8e)) (q (w 0x3430a80090766 0xe00185e70057 0x255427d815d0be5 0x21ba01bc1890d42) (w 0x16444b887b18be 0x1794001404b817e 0x2fc01d800680af 0x10c02b802c8077)))) (q (q (q (w 0x34039812700b6 0xae4400402d8006 0x16e004800d089a 0x49c032803b0085) (w 0xc006802d00b6 0x15c00b402d80ae 0x1b6c1388d04802f 0xf1c2dd403b8e16)) (q (w 0x86c02dc00d0012 0x1d32032c009089a 0x194001406791fe 0xe403584ae80cb) (w 0x55c105803b0e2a 0xe5c45c822b086a 0x2fc010800902a2 0x1ce003800d024e))) (q (q (w 0x82c01d804100cd 0x34010800700e6 0xc02b802d002e 0x10c0328127017e) (w 0x179469240178006 0x31843d681890376 0x5c3ca87a90f36 0xe001800d000e)) (q (w 0xc10580011469 0x3aa000c00d000e 0x3400084ef07ae 0x5e1518d088007) (w 0x36c15584630bfa 0x4001814117ce 0x2e40af4003800e 0x1c0148cdd00a2))))) (q (q (q (q (w 0x2e402a4021801a 0x9c01082a304b2 0xaac1058dad11ca 0x29644c080070312) (w 0x118c40585fd131a 0x36c4a5805f0a8e 0x31843d687950002 0x58a001c00d0006)) (q (w 0x662010c0090186 0x8412a826500d2 0x3430a830d03a2 0x179400140218012) (w 0x3d414740038042 0xed2013c5fd13a6 0x3fc14740298a5a 0x36c23185fd0436))) (q (q (w 0x401f82ab0042 0x1ecc0c48028805b 0xc0168c610f5a 0x1c000802101b6) (w 0x97c37f4001801a 0x1a001c103001a 0x6cc1e18781003a 0x1e0200ec009001a)) (q (w 0x49c05f896b00ea 0x47200ec007003a 0x74010c7d11a1e 0xb5200ec509000e) (w 0x2b1c04881311892 0x3f43708981009a 0x109c211826d004a 0x22cc200880b0d62)))) (q (q (q (w 0x344b589dd04ce 0x1c081850908c2 0x14242de80070036 0x49c006810305d6) (w 0x1e32001c01d0006 0x20409380bf00b2 0x1c4a00dc00309e2 0xc2c03889bf1ac6)) (q (w 0x299416285a30912 0x190c39686ff0b86 0x1c00484530786 0x7600684f107c6) (w 0x1f6c43d80831125 0x7409380591106 0x1c00d810305d6 0xe0008003001a))) (q (q (w 0x1ee42de820b00fd 0x1424003801b902e 0x37740968100803b 0x100446e86e10712) (w 0x1ee42de820b0ad2 0x440b880f1022 0x740068815000e 0x13a001c0010006)) (q (w 0x3c37088530f8a 0x6cc105840115ca 0x1c28485bd0012 0x21c418d8a24801f) (w 0x4341a3817d0cba 0x17e40b486bf0cf2 0x180402380910262 0x1abc370898d1302))))))))) (q (q (q (q (q (q (w 0x25ac358826d0daa 0x1004231880b0ff6 0x49c05f82670fe2 0x1c284800d001e) (w 0x400380210002 0x162007c5090006 0x4c40458189000a 0x1b844c0804d0122)) (q (w 0x1004405804904da 0x16003820b15ca 0x3e000800f0b7a 0x142400380010035) (w 0x14bc20081008037 0x82c24785690226 0x203440885bd001a 0x6c40b8815000e))) (q (q (w 0x4001800f101e 0x1ea43ca81ac8007 0x1e9c3cd800d000e 0xe00080030f5e) (w 0x3400382d70651 0x25ac03a8290801f 0x1c0078127017e 0x42007c0070ac6)) (q (w 0x4cc43a804d00da 0x24432888ff0066 0x260409884010dc2 0x3c008c0071016) (w 0xd143dd400f8006 0x42c4cc85350912 0x3c001880f001a 0x3141e38abc8037)))) (q (q (q (w 0x76004800d0f76 0x134023893b0355 0x118c019898d0072 0xe1c00e81271332) (w 0x9a41bb8c6f0712 0x203c40d801b101a 0xc00787b91022 0x64254400f800e)) (q (w 0x25ac35888571aca 0x6e00384630bfa 0x2fc1ca8059112d 0x192200ec0bf006a) (w 0xe844bb84070596 0x1dec04282f700c2 0x14d457d80b70912 0x26643fd83950bc6))) (q (q (w 0x2044407881b102a 0x534093801d0f72 0x400384f1001a 0x17200ec003001e) (w 0x4c02c818504da 0x225c3f3888110ea 0x4e0258127111e 0x4da00cc0190d61)) (q (w 0x220c3ed886f0392 0x3401b80068043 0x8443d40258bfa 0x6405a80bb004a) (w 0x4c13884a9040a 0x118c2fe804b024e 0xc0078007003a 0x266402d87ba801f))))) (q (q (q (q (w 0x203c406895f0842 0x3e001801d001e 0x3c009cd250061 0x226412a40038006) (w 0x3430a8009018e 0x1c9422c89a6801f 0x31c65283991242 0x6600686150012)) (q (w 0x3b200ec02f0005 0x118400787a300f2 0x1ebc3d4800d048e 0x643d1400f8f66) (w 0x1e943d9895f0852 0x743d3802b001e 0x12c2001c0010006 0x1f4468c81f10302))) (q (q (w 0x3e40589810282 0x69423b801f0611 0x804075832106d6 0xbcc1bb800f00c6) (w 0x2b8c1058a2b0a56 0x16f44a580090a12 0xfc0a084010dc2 0x36c00084c1001a)) (q (w 0x5a007c0070006 0x118c2fe800f17ce 0xaac06d80070282 0x23c2a7400f8006) (w 0x1dc33181f0802f 0x14841e686bd02fe 0x1c00b84e502fa 0x14244058981001a)))) (q (q (q (w 0x82c29583570456 0x1f440058d0f15c6 0x1b5426084010dc2 0x3401f81410fe2) (w 0xc0078001000e 0xf3403b85f2802f 0x21c684821d04da 0x3c00b84f117ce)) (q (w 0x21dc3e884630bfa 0x1c00580bf0282 0xc15580db0002 0x2bfc11a400b801a) (w 0x1c6d681c50546 0x12c40c0800f86c6 0x30f45158ddd0712 0x1b843ca85bd0a12))) (q (q (w 0x118c2fe84c10802 0x4003880b1302 0x2c3d3800301b6 0x118c2fe800e802f) (w 0x624001880b1302 0x1e9c00b8ccd000e 0x2e00180db0016 0xd0c2fc8c230661)) (q (w 0x343c1058a2b001f 0x1fc436a84c1001a 0x400384010dc2 0x36c00585eb04e2) (w 0x6243e888770006 0x5041388d090302 0x118c2fe800b0bd6 0xc15580db000e)))))) (q (q (q (q (w 0x28ac29c8022802f 0x1ea43ca8c3d0416 0xaac3d3842911c2 0x349426084010dc2) (w 0x1c00585eb002e 0xdba001c0030002 0xe01f8003001a 0x3d41be400b8bca)) (q (w 0x53402d8166802f 0x66004800d089a 0x6c07a85690029 0x180405f84f5151a) (w 0x100432880c90ff6 0xc0218001000e 0x2c0018019024e 0xc021800b0022))) (q (q (w 0x1c47f80048023 0xc02180110002 0x142f28012800b 0xd8436e40058006) (w 0xddc1e984f7008a 0x5d44b48421036e 0xe841de830b1016 0xaac24f832d03b6)) (q (w 0x34002803f026a 0x118a008c0070006 0x36c15580bf004e 0x7ac0c14013800a) (w 0x214c68482070686 0x3594424820b1ac6 0x1b54009805310ae 0x4c423185fd0fe2)))) (q (q (q (w 0x1b84048880b1302 0x2fc00580110802 0x400280db0556 0x5c4e9400b800e) (w 0x2fc005806b0072 0x4d401f82ab01b6 0x340018009000a 0x16002800d125a)) (q (w 0x34942968207001d 0x1b8452485e50f66 0x1fc420088dd0daa 0x1ea43d78c3d0416) (w 0x3400380050f2a 0xe62001c0030002 0x1bc00140058206 0x714002803c800f))) (q (w 0x91c1a9803f061a 0x1c0008003001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h79 h95 h96 h97 h123 h125 h126 h128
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
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4031,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1181 u95 95) u119 119),Z2181,Z3337⟩,⟨⟨(R u1 Z423 1),Z4139,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1423,(R Z2324 u111 111),Z3686⟩,⟨Z651,(R u98 Z1837 98),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z922,(R u56 Z2019 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3949 u14 14)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4054 u29 29),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1256 u26 26) u29 29),Z2223,Z3491⟩,⟨Z489,(R u32 (R u30 Z1617 30) 32),Z2362,Z3735⟩,⟨Z725,Z1880,(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨(R Z967 u67 67),Z2064,(R (R Z2964 u123 123) u125 125),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z308,Z4093,Z308,Z308⟩,(R u82 Z1322 82),Z2249,Z3560⟩,⟨Z532,(R u98 Z1742 98),(R u63 Z2401 63),Z3784⟩,⟨(R u32 Z787 32),(R u98 Z1937 98),(R Z2695 u120 120),Z3909⟩,⟨(R u82 Z1011 82),Z2100,Z3087,Z3989⟩⟩,⟨⟨⟨Z361,Z4118,Z361,Z361⟩,(R Z1388 u95 95),Z2276,Z3633⟩,⟨Z605,(R (R Z1794 u67 67) u97 97),(R u128 Z2481 128),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),(R Z2749 u119 119),Z3929⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4038,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1190 32),(R Z2193 u59 59),Z3385⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1430,Z2329,Z3703⟩,⟨(R (R Z666 u69 69) u79 79),Z1850,Z2594,Z3863⟩,⟨Z935,(R u56 Z2028 56),Z2932,(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4058 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,Z2229,Z3498⟩,⟨(R Z510 u66 66),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2376 u126 126),Z3745⟩,⟨Z733,(R (R Z1900 u69 69) u97 97),(R (R Z2646 u119 119) u123 123),Z3886⟩,⟨(R u18 Z981 18),Z2076,(R u62 Z2971 62),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z315,Z4104,Z315,Z315⟩,(R Z1337 u94 94),Z2254,Z3577⟩,⟨Z554,Z1752,Z2446,Z3791⟩,⟨(R u32 Z797 32),(R u98 Z1944 98),Z2706,Z3913⟩,⟨(R (R Z1044 u22 22) u29 29),Z2109,(R (R Z3094 u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨Z385,Z4124,Z385,Z385⟩,(R (R Z1393 u95 95) u123 123),Z2285,Z3641⟩,⟨Z612,Z1799,Z2511,Z3830⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),Z1991,(R u62 (R u56 Z2755 56) 62),Z3933⟩,⟨Z1135,(R u98 Z2157 98),Z3317,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u56 (R u32 Z1202 32) 56),Z2200,Z3449⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1446 u96 96),(R u62 Z2335 62),Z3719⟩,⟨Z706,Z1860,Z2610,Z3873⟩,⟨Z940,Z2041,(R (R Z2938 u59 59) u61 61),(R Z3958 u14 14)⟩⟩,⟨⟨⟨Z287,(R Z4063 u29 29),Z287,Z287⟩,Z1273,Z2235,Z3524⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),(R u63 Z2385 63),Z3760⟩,⟨(R Z749 u31 31),(R u34 Z1906 34),(R u56 Z2654 56),Z3899⟩,⟨(R u82 Z997 82),Z2086,Z2995,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z319,Z4108,Z319,Z319⟩,Z1349,Z2258,Z3614⟩,⟨Z572,Z1765,(R Z2458 u64 64),Z3800⟩,⟨Z821,Z1955,(R (R Z2724 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨Z1058,(R Z2115 u97 97),Z3112,Z3999⟩⟩,⟨⟨⟨Z403,Z4128,Z403,Z403⟩,(R u32 Z1401 32),(R Z2299 u61 61),Z3651⟩,⟨Z616,(R u34 Z1810 34),(R Z2537 u97 97),Z3835⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R (R Z2801 u120 120) u126 126),Z3938⟩,⟨(R (R Z1154 u31 31) u55 55),Z2166,Z3323,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3465⟩,⟨⟨(R u65 Z452 65),Z4159,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2351 u14 14),Z3725⟩,⟨(R Z720 u94 94),Z1872,(R (R Z2620 u55 55) u59 59),Z3877⟩,⟨Z952,Z2052,(R (R Z2959 u123 123) u125 125),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z300,Z4085,Z300,Z300⟩,Z1282,Z2241,Z3540⟩,⟨Z528,(R u98 Z1736 98),(R u63 Z2394 63),Z3764⟩,⟨(R u32 Z783 32),(R u34 Z1917 34),(R u56 Z2665 56),Z3904⟩,⟨(R u82 Z1007 82),Z2093,(R Z3016 u126 126),Z3983⟩⟩,⟨⟨⟨Z336,Z4114,Z336,Z336⟩,(R (R Z1366 u31 31) u59 59),Z2267,Z3618⟩,⟨Z590,Z1777,(R u128 Z2473 128),Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),Z1962,Z2736,Z3923⟩,⟨(R Z1074 u69 69),(R u34 Z2122 34),(R u62 Z3194 62),Z4004⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4134,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1412 32),Z2309,Z3670⟩,⟨Z633,(R u98 Z1827 98),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R u82 Z912 82),Z2013,(R u56 Z2875 56),(R Z3943 u14 14)⟩,⟨Z1167,Z2174,Z3328,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2183,Z3339⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1424,(R (R Z2325 u111 111) u125 125),Z3688⟩,⟨Z654,(R u98 Z1838 98),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z924,Z2020,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3950 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4055 u29 29),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1260 u26 26) u29 29),Z2224,Z3493⟩,⟨Z497,(R u32 (R u30 Z1618 30) 32),Z2364,Z3737⟩,⟨Z726,Z1881,(R Z2643 u119 119),Z3883⟩,⟨Z970,Z2065,Z2965,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z309,Z4097,Z309,Z309⟩,(R u82 Z1323 82),Z2250,Z3572⟩,⟨Z541,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2402 63),Z3786⟩,⟨(R u32 Z794 32),(R u98 Z1938 98),(R Z2696 u120 120),Z3910⟩,⟨(R u82 Z1012 82),Z2102,Z3091,Z3991⟩⟩,⟨⟨⟨Z362,Z4119,Z362,Z362⟩,(R (R Z1389 u95 95) u123 123),Z2278,Z3635⟩,⟨Z606,(R (R Z1795 u67 67) u97 97),(R Z2483 u111 111),Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u55 55),(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2195 u59 59),Z3434⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1436,Z2330,Z3706⟩,⟨(R (R Z668 u69 69) u79 79),Z1852,Z2597,Z3864⟩,⟨Z936,(R u56 Z2031 56),(R (R Z2933 u59 59) u61 61),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4059 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1267,Z2230,Z3505⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),(R Z2378 u126 126),Z3750⟩,⟨Z735,(R (R Z1901 u69 69) u97 97),Z2647,Z3895⟩,⟨(R u18 Z982 18),Z2077,(R u62 Z2977 62),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z316,Z4105,Z316,Z316⟩,Z1341,Z2255,Z3579⟩,⟨(R (R Z559 u67 67) u79 79),Z1754,Z2448,Z3792⟩,⟨Z814,(R u98 Z1948 98),Z2719,Z3915⟩,⟨(R (R Z1048 u22 22) u29 29),(R Z2111 u97 97),(R (R Z3096 u59 59) u64 64),Z3996⟩⟩,⟨⟨⟨Z392,Z4125,Z392,Z392⟩,Z1394,Z2287,Z3642⟩,⟨Z613,(R u34 Z1800 34),Z2512,Z3831⟩,⟨(R u82 Z901 82),Z1997,(R u56 Z2756 56),Z3934⟩,⟨Z1141,(R u98 Z2160 98),Z3318,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1211,Z2205,Z3460⟩,⟨⟨(R u65 Z447 65),Z4153,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1490,(R u62 Z2337 62),Z3721⟩,⟨Z715,Z1866,(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨Z941,Z2042,Z2946,(R Z3959 u14 14)⟩⟩,⟨⟨⟨Z288,Z4079,Z288,Z288⟩,Z1274,Z2236,Z3525⟩,⟨Z522,(R u34 Z1720 34),(R u63 Z2388 63),Z3761⟩,⟨(R Z750 u31 31),(R u34 Z1910 34),Z2655,Z3900⟩,⟨(R u82 Z998 82),Z2088,Z3001,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z320,Z4109,Z320,Z320⟩,Z1355,Z2259,Z3615⟩,⟨Z575,Z1768,(R Z2459 u64 64),Z3801⟩,⟨(R (R Z826 u79 79) u96 96),Z1958,(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨Z1064,(R Z2116 u97 97),(R u128 Z3114 128),Z4000⟩⟩,⟨⟨⟨Z404,Z4130,Z404,Z404⟩,Z1403,(R Z2300 u61 61),Z3661⟩,⟨Z617,(R u34 Z1811 34),(R Z2538 u97 97),Z3837⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R (R Z2805 u120 120) u126 126),(R (R Z3940 u14 14) u79 79)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2170,Z3324,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1233 u96 96) u120 120),(R Z2220 u123 123),Z3467⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2356,Z3726⟩,⟨(R Z721 u94 94),Z1874,Z2623,Z3879⟩,⟨Z961,Z2055,(R (R Z2960 u123 123) u125 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z302,Z4087,Z302,Z302⟩,Z1285,Z2242,Z3543⟩,⟨Z529,(R u98 Z1737 98),(R u63 Z2396 63),Z3765⟩,⟨Z784,(R u34 Z1922 34),Z2671,Z3906⟩,⟨(R u82 Z1008 82),Z2094,(R Z3017 u126 126),Z3984⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4115,(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,(R (R Z1367 u31 31) u59 59),Z2268,Z3619⟩,⟨Z594,Z1778,(R u128 Z2475 128),Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),Z1965,Z2745,(R Z3924 u29 29)⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),(R u62 (R u30 Z3195 30) 62),Z4005⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1413 32),Z2311,Z3680⟩,⟨(R (R Z639 u14 14) u29 29),(R u98 Z1828 98),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u82 Z914 82),(R u56 Z2014 56),(R u56 Z2878 56),(R Z3944 u14 14)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2175,Z3331,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4034 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1187 32),Z2185,Z3341⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1428,(R (R Z2326 u111 111) u125 125),Z3691⟩,⟨Z663,(R u98 Z1839 98),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z926,(R u56 Z2021 56),Z2912,(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4056 u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1262,Z2226,Z3495⟩,⟨Z498,(R u32 (R u30 Z1620 30) 32),Z2368,Z3738⟩,⟨Z729,Z1886,(R Z2644 u123 123),Z3884⟩,⟨(R u18 Z971 18),Z2067,(R u62 Z2966 62),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z310,Z4099,Z310,Z310⟩,(R u82 Z1328 82),Z2252,Z3574⟩,⟨Z542,Z1746,Z2404,Z3787⟩,⟨Z795,(R u98 Z1942 98),(R Z2699 u120 120),Z3911⟩,⟨Z1023,Z2103,(R (R Z3092 u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z363,Z4121,Z363,Z363⟩,(R (R Z1390 u95 95) u123 123),Z2281,Z3637⟩,⟨Z607,(R (R Z1796 u67 67) u97 97),Z2488,Z3828⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),(R (R Z2752 u119 119) u125 125),Z3931⟩,⟨Z1129,(R u98 Z2152 98),(R u128 (R u127 Z3296 127) 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4040,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u56 Z1192 56),(R Z2196 u59 59),Z3437⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1440,Z2331,Z3716⟩,⟨(R (R Z670 u69 69) u79 79),Z1854,Z2598,Z3866⟩,⟨Z937,Z2033,(R (R Z2934 u59 59) u61 61),(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4060 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,Z2231,Z3506⟩,⟨Z513,(R u34 (R u1 Z1666 1) 34),(R Z2379 u126 126),Z3756⟩,⟨(R Z747 u31 31),(R (R Z1903 u69 69) u97 97),(R u56 Z2652 56),(R Z3896 u14 14)⟩,⟨(R u18 Z983 18),Z2080,(R Z2989 u26 26),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z317,Z4106,Z317,Z317⟩,Z1343,Z2256,Z3582⟩,⟨(R (R Z560 u67 67) u79 79),Z1763,Z2453,Z3794⟩,⟨Z816,(R u98 Z1949 98),(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨Z1051,(R Z2112 u97 97),(R u128 Z3109 128),Z3997⟩⟩,⟨⟨⟨Z400,Z4126,Z400,Z400⟩,(R u32 Z1399 32),Z2294,Z3644⟩,⟨Z614,(R u34 Z1801 34),Z2513,Z3832⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),(R u62 (R u56 Z2767 56) 62),Z3935⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3319,(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1214,Z2211,Z3463⟩,⟨⟨(R u65 Z449 65),Z4155,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1494 u94 94) u95 95),(R u62 Z2341 62),Z3722⟩,⟨(R Z718 u94 94),Z1867,(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨Z948,Z2044,Z2948,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4081,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1277,Z2239,Z3536⟩,⟨Z524,(R u34 (R Z1729 u2 2) 34),(R u63 Z2390 63),Z3762⟩,⟨Z777,(R u34 Z1911 34),Z2656,Z3901⟩,⟨(R u82 Z999 82),Z2089,(R Z3012 u126 126),Z3981⟩⟩,⟨⟨⟨Z322,Z4111,Z322,Z322⟩,(R (R Z1363 u31 31) u59 59),Z2262,Z3616⟩,⟨Z584,Z1769,(R Z2460 u64 64),Z3803⟩,⟨(R (R Z827 u79 79) u96 96),Z1959,Z2732,Z3921⟩,⟨(R Z1070 u69 69),Z2117,(R u128 Z3115 128),Z4002⟩⟩,⟨⟨⟨Z405,Z4131,Z405,Z405⟩,Z1404,(R Z2302 u61 61),Z3663⟩,⟨Z618,(R u34 Z1813 34),(R Z2539 u97 97),Z3840⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R u56 Z2871 56),(R Z3941 u14 14)⟩,⟨Z1156,Z2171,Z3325,Z4024⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4051 u29 29),Z184,Z184⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,(R (R Z1498 u94 94) u125 125),Z2357,Z3732⟩,⟨(R Z722 u94 94),Z1875,Z2636,Z3880⟩,⟨(R Z964 u67 67),(R Z2058 u120 120),(R (R Z2961 u123 123) u125 125),(R (R Z3965 u29 29) u79 79)⟩⟩,⟨⟨⟨Z305,Z4088,Z305,Z305⟩,Z1286,Z2245,Z3553⟩,⟨Z530,(R u98 Z1739 98),(R u63 Z2398 63),Z3773⟩,⟨(R u32 Z785 32),(R u98 Z1932 98),Z2681,Z3907⟩,⟨(R u82 Z1009 82),Z2096,Z3071,(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z4116,(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,Z1370,Z2269,Z3620⟩,⟨Z599,Z1780,(R u128 Z2478 128),Z3809⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,(R (R Z2747 u119 119) u125 125),Z3926⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),(R u62 (R u30 Z3196 30) 62),Z4006⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1414,Z2320,Z3683⟩,⟨(R (R Z643 u14 14) u29 29),(R u98 Z1829 98),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z3945 u14 14) u29 29)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2177,Z3333,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4036,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u56 Z1189 56),(R Z2191 u59 59),Z3384⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3697⟩,⟨(R (R Z665 u69 69) u79 79),(R u98 Z1841 98),(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨Z934,(R u56 Z2025 56),Z2922,(R Z3952 u14 14)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4057 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1264,Z2228,Z3496⟩,⟨(R Z509 u66 66),(R u32 Z1623 32),Z2370,Z3739⟩,⟨Z731,Z1892,(R (R Z2645 u119 119) u123 123),Z3885⟩,⟨(R u18 Z972 18),Z2070,Z2968,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z314,Z4103,Z314,Z314⟩,(R u82 Z1329 82),Z2253,Z3575⟩,⟨Z548,Z1751,Z2435,Z3789⟩,⟨(R u32 Z796 32),(R u98 Z1943 98),Z2700,Z3912⟩,⟨Z1039,Z2106,(R (R Z3093 u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨Z382,Z4122,Z382,Z382⟩,(R (R Z1392 u95 95) u123 123),Z2283,Z3639⟩,⟨Z611,(R (R Z1798 u67 67) u97 97),Z2499,Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z1985,Z2753,Z3932⟩,⟨Z1130,(R u98 Z2154 98),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4041,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2198,Z3445⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1442 u96 96),(R u62 Z2332 62),Z3718⟩,⟨Z704,Z1855,Z2604,Z3868⟩,⟨Z938,Z2039,(R (R Z2935 u59 59) u61 61),(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4062 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1271,Z2233,Z3517⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R Z2380 u126 126),Z3758⟩,⟨(R Z748 u31 31),Z1905,(R u56 Z2653 56),(R Z3897 u79 79)⟩,⟨(R u18 Z985 18),Z2083,Z2994,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z318,Z4107,Z318,Z318⟩,Z1344,Z2257,Z3613⟩,⟨(R (R Z564 u67 67) u79 79),Z1764,(R Z2456 u64 64),Z3799⟩,⟨Z818,(R u98 Z1950 98),(R (R Z2722 u55 55) u61 61),(R Z3918 u14 14)⟩,⟨Z1053,(R Z2114 u97 97),(R u128 Z3110 128),Z3998⟩⟩,⟨⟨⟨Z401,Z4127,Z401,Z401⟩,(R u32 Z1400 32),(R Z2297 u61 61),Z3649⟩,⟨Z615,(R u34 Z1802 34),Z2525,Z3833⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),Z2789,Z3937⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3321,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3464⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u62 Z2343 62),Z3724⟩,⟨Z719,Z1868,(R (R Z2619 u55 55) u59 59),Z3876⟩,⟨Z950,Z2046,Z2958,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4083,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1280,Z2240,Z3539⟩,⟨Z525,(R u98 Z1735 98),(R u63 Z2392 63),Z3763⟩,⟨Z782,(R u34 Z1916 34),(R u56 Z2664 56),(R Z3902 u29 29)⟩,⟨(R u82 Z1000 82),Z2091,(R Z3013 u126 126),Z3982⟩⟩,⟨⟨⟨Z323,Z4112,Z323,Z323⟩,(R (R Z1364 u31 31) u59 59),Z2265,Z3617⟩,⟨Z588,Z1770,Z2472,Z3805⟩,⟨Z830,Z1960,Z2733,Z3922⟩,⟨(R Z1072 u69 69),(R u34 Z2119 34),(R Z3121 u123 123),Z4003⟩⟩,⟨⟨⟨Z406,Z4133,Z406,Z406⟩,(R u32 Z1411 32),Z2307,Z3665⟩,⟨Z631,(R u98 Z1826 98),Z2541,Z3841⟩,⟨(R u82 Z910 82),Z2011,(R u56 Z2872 56),(R Z3942 u14 14)⟩,⟨Z1161,Z2172,Z3327,Z4025⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4053 u29 29),Z185,Z185⟩,Z1251,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨Z488,(R (R Z1499 u95 95) u125 125),Z2359,Z3733⟩,⟨(R Z723 u94 94),Z1877,(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨(R Z966 u67 67),(R Z2060 u120 120),(R Z2962 u123 123),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z307,Z4091,Z307,Z307⟩,(R u82 Z1316 82),Z2247,Z3559⟩,⟨Z531,(R u98 Z1740 98),(R u63 Z2399 63),Z3774⟩,⟨Z786,(R u98 Z1936 98),Z2682,Z3908⟩,⟨(R u82 Z1010 82),Z2097,Z3085,(R Z3986 u29 29)⟩⟩,⟨⟨⟨Z353,Z4117,Z353,Z353⟩,Z1381,Z2273,Z3632⟩,⟨Z600,Z1789,(R u128 Z2480 128),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨(R u82 Z1114 82),(R u98 Z2145 98),(R u62 (R u30 Z3197 30) 62),Z4007⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4138,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1418 u26 26),(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z650,(R u98 Z1836 98),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z917,(R u56 Z2017 56),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3947 u14 14)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2179,Z3335,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
