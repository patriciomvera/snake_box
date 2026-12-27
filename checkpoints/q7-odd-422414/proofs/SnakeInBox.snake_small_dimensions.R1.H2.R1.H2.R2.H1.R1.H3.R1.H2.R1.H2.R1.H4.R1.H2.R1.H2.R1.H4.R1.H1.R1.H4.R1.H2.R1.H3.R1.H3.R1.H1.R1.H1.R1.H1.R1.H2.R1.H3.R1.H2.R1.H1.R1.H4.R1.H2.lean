import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 7852433491) (lf 1523813) (lf 1161964990027153418)) (node (lf 120409073885339) (lf 1908841) (lf 120409073885339) (lf 120409073885339)) (node (lf 96218744414351) (lf 3178789) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679561) (lf 3375485) (lf 1679561) (lf 1679561))) (node (node (lf 24740957921293) (lf 5973401673) (lf 15369683030) (lf 24740957921293)) (node (lf 270365) (lf 59930564993069) (lf 270365) (lf 270365)) (node (lf 133053390684339) (lf 3359055) (lf 133053390684339) (lf 133053390684339)) (node (lf 1663051) (lf 10201096216) (lf 1663051) (lf 1663051))) (node (node (lf 5570224147) (lf 1810525) (lf 5570224147) (lf 5570224147)) (node (lf 1876149) (lf 68727597867123) (lf 1876149) (lf 1876149)) (node (lf 3825639449) (lf 3539291) (lf 3825639449) (lf 3825639449)) (node (lf 14027432139) (lf 1523747) (lf 14027432139) (lf 14027432139))) (node (node (lf 1761431) (lf 133056343867619) (lf 1761431) (lf 1761431)) (node (lf 15637749927) (lf 3162371) (lf 15637749927) (lf 15637749927)) (node (lf 102816283967642) (lf 3506539) (lf 102816283967642) (lf 102816283967642)) (node (lf 663625) (lf 1523894) (lf 663625) (lf 663625)))) (node (node (node (lf 1630351) (lf 14295916693) (lf 16241868914) (lf 1630351)) (node (lf 85837127663781805736280084) (lf 8121032745) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96218677297294) (lf 3309863) (lf 96218677297294) (lf 96218677297294)) (node (lf 125358554317000) (lf 3506557) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1187983) (lf 8120901657) (lf 138552827412566) (lf 1187983)) (node (lf 10805813401) (lf 1135037413527748780) (lf 10805813401) (lf 10805813401)) (node (lf 12416622771) (lf 3539279) (lf 12416622771) (lf 12416622771)) (node (lf 58829174300683) (lf 128653061865496) (lf 58829174300683) (lf 58829174300683))) (node (node (lf 10182981059645284720658) (lf 8389369941) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 100617059377319) (lf 1693419987324829752) (lf 100617059377319) (lf 100617059377319)) (node (lf 11511308765289616048152) (lf 3440993) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1504246261309063238) (lf 1523886) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 48929945346069) (lf 1941733) (lf 48929945346069) (lf 48929945346069)) (node (lf 1400875) (lf 3260675) (lf 1400875) (lf 1400875)) (node (lf 8389107741) (lf 3506545) (lf 8389107741) (lf 8389107741)) (node (lf 50033618231379) (lf 14631223386) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 891803995751956616) (lf 1540279456911376406) (lf 14362001475) (lf 891803995751956616)) (node (lf 10738679958) (lf 1630362445917470762) (lf 10738679958) (lf 10738679958)) (node (lf 97318524493969) (lf 3350935) (lf 97318524493969) (lf 97318524493969)) (node (lf 13893181639) (lf 11678122000) (lf 13893181639) (lf 13893181639))) (node (node (lf 1695887) (lf 1794139) (lf 128657491050586) (lf 1695887)) (node (lf 319523) (lf 1990771) (lf 319523) (lf 319523)) (node (lf 101717107957927) (lf 3424599) (lf 101717107957927) (lf 101717107957927)) (node (lf 128656686547147) (lf 10469531676) (lf 128656686547147) (lf 128656686547147))) (node (node (lf 1237015) (lf 139103053766813) (lf 1237015) (lf 1237015)) (node (lf 127005875364007) (lf 2072701) (lf 127005875364007) (lf 127005875364007)) (node (lf 136901614297257) (lf 3539297) (lf 136901614297257) (lf 136901614297257)) (node (lf 114363102478478) (lf 14631157850) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 119307817394313) (lf 1612345848116297766) (lf 119307817394313) (lf 119307817394313)) (node (lf 129205167055019) (lf 3547567) (lf 129205167055019) (lf 129205167055019)) (node (lf 466993) (lf 3506547) (lf 466993) (lf 466993)) (node (lf 63227757748243) (lf 15704965226) (lf 63227757748243) (lf 63227757748243)))) (node (node (node (lf 2885804043) (lf 118761685926038) (lf 16912449603) (lf 2885804043)) (node (lf 1318945) (lf 129758144315562) (lf 1318945) (lf 1318945)) (node (lf 102816619602099) (lf 3195205) (lf 102816619602099) (lf 102816619602099)) (node (lf 15503909063) (lf 133050571571216) (lf 15503909063) (lf 15503909063))) (node (node (lf 82209907429036952849055752) (lf 1558295504352788506) (lf 128658296356966) (lf 82209907429036952849055752)) (node (lf 1482921) (lf 134156727894194) (lf 1482921) (lf 1482921)) (node (lf 101167352135830) (lf 3391835) (lf 101167352135830) (lf 101167352135830)) (node (lf 7315497035) (lf 126454307012636) (lf 7315497035) (lf 7315497035))) (node (node (lf 12282175639) (lf 1859683) (lf 12282175639) (lf 12282175639)) (node (lf 7046832169) (lf 16980549821) (lf 7046832169) (lf 7046832169)) (node (lf 102816351084699) (lf 3457383) (lf 102816351084699) (lf 102816351084699)) (node (lf 5436465225) (lf 15704899690) (lf 5436465225) (lf 5436465225))) (node (node (lf 50029725442067) (lf 127558852821190) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992683) (lf 3277079) (lf 12684992683) (lf 12684992683)) (node (lf 680003) (lf 3424633) (lf 680003) (lf 680003)) (node (lf 133605361377491) (lf 1523779) (lf 133605361377491) (lf 133605361377491))))) (node (node (node (node (lf 1630345) (lf 14564368595) (lf 1876154) (lf 1630345)) (node (lf 14698373275) (lf 8121032807) (lf 14698373275) (lf 14698373275)) (node (lf 96768768688294) (lf 3195173) (lf 96768768688294) (lf 96768768688294)) (node (lf 1745097) (lf 3391869) (lf 1745097) (lf 1745097))) (node (node (lf 112161729937549) (lf 8120901719) (lf 126458199326806) (lf 112161729937549)) (node (lf 2214797329) (lf 8389501005) (lf 2214797329) (lf 2214797329)) (node (lf 7852171315) (lf 3440975) (lf 7852171315) (lf 7852171315)) (node (lf 50033081294923) (lf 119856968712216) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 15944596496403) (lf 8389369947) (lf 15944596496403) (lf 15944596496403)) (node (lf 125356406571176) (lf 68727329415253) (lf 125356406571176) (lf 125356406571176)) (node (lf 3825541145) (lf 3318163) (lf 3825541145) (lf 3825541145)) (node (lf 14832738507) (lf 14630469667) (lf 14832738507) (lf 14832738507))) (node (node (lf 14429905047) (lf 133056612303075) (lf 14429905047) (lf 14429905047)) (node (lf 12416589993) (lf 3187075) (lf 12416589993) (lf 12416589993)) (node (lf 1548349) (lf 3285391) (lf 1548349) (lf 1548349)) (node (lf 663569) (lf 1491011) (lf 663569) (lf 663569)))) (node (node (node (lf 1368215) (lf 1761367) (lf 16644522104) (lf 1368215)) (node (lf 85837127663781805736280076) (lf 1117020815994978472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450033) (lf 3162419) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 3383707) (lf 1630279) (lf 1630279))) (node (node (lf 11745239183) (lf 136903762043081) (lf 14630559834) (lf 11745239183)) (node (lf 10805813393) (lf 202317388120144) (lf 10805813393) (lf 10805813393)) (node (lf 12685090997) (lf 3342675) (lf 12685090997) (lf 12685090997)) (node (lf 99740291233316286277107722) (lf 11678220316) (lf 99740291233316286277107722) (lf 99740291233316286277107722))) (node (node (lf 10182981059645553156114) (lf 8389369885) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12282306727) (lf 16712114361) (lf 12282306727) (lf 12282306727)) (node (lf 101717107974297) (lf 3473761) (lf 101717107974297) (lf 101717107974297)) (node (lf 1504246261309030414) (lf 1425475) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 84628054144109948558278664) (lf 2007269) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 102816082665643) (lf 3293443) (lf 102816082665643) (lf 102816082665643)) (node (lf 103916399599773) (lf 3359091) (lf 103916399599773) (lf 103916399599773)) (node (lf 63228026200147) (lf 1491045) (lf 63228026200147) (lf 63228026200147)))) (node (node (node (lf 40133852274697) (lf 1540278906820018198) (lf 14630469699) (lf 40133852274697)) (node (lf 10738679950) (lf 1630361895557480490) (lf 10738679950) (lf 10738679950)) (node (lf 97318323159184) (lf 3522881) (lf 97318323159184) (lf 97318323159184)) (node (lf 15503794375) (lf 12214992912) (lf 15503794375) (lf 15503794375))) (node (node (lf 13892968591) (lf 1558296054712647754) (lf 15436914790) (lf 13892968591)) (node (lf 417827) (lf 1666395641519816786) (lf 417827) (lf 417827)) (node (lf 101717107957911) (lf 3473751) (lf 101717107957911) (lf 101717107957911)) (node (lf 128657491853515) (lf 117658213859356) (lf 128657491853515) (lf 128657491853515))) (node (node (lf 47830433718291) (lf 193520221224992) (lf 47830433718291) (lf 47830433718291)) (node (lf 15503581351) (lf 1711436585663037532) (lf 15503581351) (lf 15503581351)) (node (lf 136901614297241) (lf 3359079) (lf 136901614297241) (lf 136901614297241)) (node (lf 114363102445710) (lf 1425509) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 119309428072601) (lf 1612345848116068390) (lf 119309428072601) (lf 119309428072601)) (node (lf 128655344107691) (lf 3244303) (lf 128655344107691) (lf 128655344107691)) (node (lf 1441184869865881632) (lf 3539315) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 63228026183699) (lf 16241836146) (lf 63228026183699) (lf 63228026183699)))) (node (node (node (lf 5033287691) (lf 118761685827734) (lf 117661569302606) (lf 5033287691)) (node (lf 2214830105) (lf 129207784521898) (lf 2214830105) (lf 2214830105)) (node (lf 133602945179827) (lf 3293509) (lf 133602945179827) (lf 133602945179827)) (node (lf 7047028745) (lf 11678187544) (lf 7047028745) (lf 7047028745))) (node (node (lf 114909770817673) (lf 120960977617050) (lf 133056342933606) (lf 114909770817673)) (node (lf 1876137) (lf 134156727763122) (lf 1876137) (lf 1876137)) (node (lf 101167352037526) (lf 3440987) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241787981) (lf 128653330300956) (lf 6241787981) (lf 6241787981))) (node (node (lf 14429659287) (lf 63229100089443) (lf 14429659287) (lf 14429659287)) (node (lf 7046766601) (lf 16980484285) (lf 7046766601) (lf 7046766601)) (node (lf 103366643826858) (lf 3359083) (lf 103366643826858) (lf 103366643826858)) (node (lf 663631) (lf 16241770610) (lf 663631) (lf 663631))) (node (node (lf 1270030489893355530) (lf 127558852821158) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 11611234445) (lf 3522841) (lf 11611234445) (lf 11611234445)) (node (lf 811075) (lf 3449251) (lf 811075) (lf 811075)) (node (lf 119861130461395) (lf 13825949774) (lf 119861130461395) (lf 119861130461395))))) (node (node (node (node (lf 1237135) (lf 14832804051) (lf 15436562534) (lf 1237135)) (node (lf 119859250954395) (lf 7047274537) (lf 119859250954395) (lf 119859250954395)) (node (lf 96768768688270) (lf 3309861) (lf 96768768688270) (lf 96768768688270)) (node (lf 1745101) (lf 3416479) (lf 1745101) (lf 1745101))) (node (node (lf 1171471) (lf 5973401625) (lf 128657222615126) (lf 1171471)) (node (lf 270361) (lf 8389500973) (lf 270361) (lf 270361)) (node (lf 7852204085) (lf 3457359) (lf 7852204085) (lf 7852204085)) (node (lf 58829979639883) (lf 15369175064) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 29139004497941) (lf 6241869853) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368103) (lf 9298276040562678857908) (lf 1368103) (lf 1368103)) (node (lf 8120639513) (lf 3375457) (lf 8120639513) (lf 8120639513)) (node (lf 15906480331) (lf 15435874339) (lf 15906480331) (lf 15906480331))) (node (node (lf 14429905047) (lf 1876195) (lf 14429905047) (lf 14429905047)) (node (lf 15637815465) (lf 3195139) (lf 15637815465) (lf 15637815465)) (node (lf 4094074909) (lf 3457393) (lf 4094074909) (lf 4094074909)) (node (lf 114912858316945) (lf 13825917006) (lf 114912858316945) (lf 114912858316945)))) (node (node (node (lf 1630359) (lf 1540279456911474758) (lf 16912957564) (lf 1630359)) (node (lf 8117414155484147122316) (lf 1925227) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 401425) (lf 3277107) (lf 401425) (lf 401425)) (node (lf 56630151028807) (lf 83572547584016) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 13892722831) (lf 136903762043033) (lf 15369715802) (lf 13892722831)) (node (lf 10805780625) (lf 202317387923504) (lf 10805780625) (lf 10805780625)) (node (lf 16443187381) (lf 3359063) (lf 16443187381) (lf 16443187381)) (node (lf 129207314800843) (lf 12215091228) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 116560313385109) (lf 121510733455517) (lf 116560313385109) (lf 116560313385109)) (node (lf 127005875314855) (lf 136905641107641) (lf 127005875314855) (lf 127005875314855)) (node (lf 136901614297269) (lf 3490145) (lf 136901614297269) (lf 136901614297269)) (node (lf 1504245711217672206) (lf 13825851470) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 84628054252200188107210772) (lf 1892455) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 129204361732267) (lf 3326211) (lf 129204361732267) (lf 129204361732267)) (node (lf 139100906021037) (lf 3391859) (lf 139100906021037) (lf 139100906021037)) (node (lf 63228026216531) (lf 1876150) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 900812294652559497) (lf 119311441748167) (lf 15435874371) (lf 900812294652559497)) (node (lf 10738647182) (lf 129207851638955) (lf 10738647182) (lf 10738647182)) (node (lf 1466419) (lf 3547567) (lf 1466419) (lf 1466419)) (node (lf 14430101703) (lf 12483428368) (lf 14430101703) (lf 14430101703))) (node (node (lf 13892968591) (lf 1558296054712647706) (lf 16242221170) (lf 13892968591)) (node (lf 10773348927599370633250) (lf 1666395641519685682) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 828762948696850582) (lf 3539287) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5436448843) (lf 119857237147676) (lf 5436448843) (lf 5436448843))) (node (node (lf 152833727062034) (lf 193520221159456) (lf 152833727062034) (lf 152833727062034)) (node (lf 15503646887) (lf 1711436585662906428) (lf 15503646887) (lf 15503646887)) (node (lf 1116994424494424216) (lf 3408231) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 113813011087502) (lf 1876142) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 7969822186296669536392) (lf 1612345298024710182) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1417261) (lf 3522833) (lf 1417261) (lf 1417261)) (node (lf 581699) (lf 3252619) (lf 581699) (lf 581699)) (node (lf 102158438020455122562727954) (lf 16644489336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)))) (node (node (node (lf 15944059559947) (lf 118211594469526) (lf 119860592590926) (lf 15944059559947)) (node (lf 2214830097) (lf 1941613) (lf 2214830097) (lf 2214830097)) (node (lf 133603213615283) (lf 3342667) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564335817) (lf 12215058456) (lf 14564335817) (lf 14564335817))) (node (node (lf 114910844690577) (lf 120960977551514) (lf 114910844690577) (lf 114910844690577)) (node (lf 1482925) (lf 133605831098546) (lf 1482925) (lf 1482925)) (node (lf 100617260679318) (lf 3473755) (lf 100617260679318) (lf 100617260679318)) (node (lf 7315529805) (lf 1425443) (lf 7315529805) (lf 7315529805))) (node (node (lf 12282175639) (lf 133606435250403) (lf 12282175639) (lf 12282175639)) (node (lf 11879653543) (lf 2072825) (lf 11879653543) (lf 11879653543)) (node (lf 103366643826842) (lf 3441003) (lf 103366643826842) (lf 103366643826842)) (node (lf 5436465169) (lf 16644423800) (lf 5436465169) (lf 5436465169))) (node (node (lf 12550643867) (lf 127558852591782) (lf 12550643867) (lf 12550643867)) (node (lf 15906250925) (lf 3244315) (lf 15906250925) (lf 15906250925)) (node (lf 696397) (lf 3187075) (lf 696397) (lf 696397)) (node (lf 133055269994707) (lf 14362820694) (lf 133055269994707) (lf 133055269994707))))) (node (node (node (node (lf 1368207) (lf 16443416787) (lf 15704997994) (lf 1368207)) (node (lf 1286173) (lf 8121032777) (lf 1286173) (lf 1286173)) (node (lf 96768768655502) (lf 3211559) (lf 96768768655502) (lf 96768768655502)) (node (lf 1876181) (lf 3473789) (lf 1876181) (lf 1876181))) (node (node (lf 148435143614474) (lf 66526426882073) (lf 133055269191766) (lf 148435143614474)) (node (lf 270353) (lf 139104127639725) (lf 270353) (lf 270353)) (node (lf 7852171285) (lf 3490127) (lf 7852171285) (lf 7852171285)) (node (lf 50033081278475) (lf 126454038577176) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 46731190542357) (lf 68725718605853) (lf 46731190542357) (lf 46731190542357)) (node (lf 161630893957154) (lf 1693419988130136120) (lf 161630893957154) (lf 161630893957154)) (node (lf 66524279021593) (lf 3408225) (lf 66524279021593) (lf 66524279021593)) (node (lf 1695823) (lf 1491118) (lf 1695823) (lf 1695823))) (node (node (lf 1253401) (lf 1908965) (lf 1253401) (lf 1253401)) (node (lf 15637881001) (lf 3227907) (lf 15637881001) (lf 15637881001)) (node (lf 4094009373) (lf 3482023) (lf 4094009373) (lf 4094009373)) (node (lf 1728595) (lf 14362787926) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1630375) (lf 1540279456911474710) (lf 13825065027) (lf 1630375)) (node (lf 10805797015) (lf 1630362445917470794) (lf 10805797015) (lf 10805797015)) (node (lf 97318524526737) (lf 3211577) (lf 97318524526737) (lf 97318524526737)) (node (lf 56630687948871) (lf 9663963152) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1433743) (lf 1117012018828214424) (lf 126458467762266) (lf 1433743)) (node (lf 88521156264080) (lf 202317119488048) (lf 88521156264080) (lf 88521156264080)) (node (lf 16443220149) (lf 3408215) (lf 16443220149) (lf 16443220149)) (node (lf 119860593524939) (lf 12483526684) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 116560313417877) (lf 121510733389981) (lf 116560313417877) (lf 116560313417877)) (node (lf 12282355879) (lf 16712016057) (lf 12282355879) (lf 12282355879)) (node (lf 101717107875993) (lf 3514795) (lf 101717107875993) (lf 101717107875993)) (node (lf 114912858300559) (lf 14362722390) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 84628054252200188107210760) (lf 1612345848116297798) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 129205167038635) (lf 3482023) (lf 129205167038635) (lf 129205167038635)) (node (lf 139100906021021) (lf 3424627) (lf 139100906021021) (lf 139100906021021)) (node (lf 50033618214931) (lf 15436529766) (lf 50033618214931) (lf 50033618214931)))) (node (node (node (lf 5033271307) (lf 118761685926086) (lf 16643981379) (lf 5033271307)) (node (lf 10335993998) (lf 129758144512170) (lf 10335993998) (lf 10335993998)) (node (lf 1378130076700524562) (lf 3178821) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 15503843527) (lf 9664225296) (lf 15503843527) (lf 15503843527))) (node (node (lf 1187857) (lf 1558296054712582170) (lf 16644874360) (lf 1187857)) (node (lf 1417385) (lf 1666395090623021106) (lf 1417385) (lf 1417385)) (node (lf 101167352135846) (lf 3359067) (lf 101167352135846) (lf 101167352135846)) (node (lf 6241755211) (lf 15369207836) (lf 6241755211) (lf 6241755211))) (node (node (lf 1253527) (lf 193519952724000) (lf 1253527) (lf 1253527)) (node (lf 7046766631) (lf 1711436585126035516) (lf 7046766631) (lf 7046766631)) (node (lf 103916399648923) (lf 3424615) (lf 103916399648923) (lf 103916399648923)) (node (lf 1712209) (lf 15436464230) (lf 1712209) (lf 1712209))) (node (node (lf 1269787) (lf 127008828350631) (lf 1269787) (lf 1269787)) (node (lf 11879686315) (lf 3178773) (lf 11879686315) (lf 11879686315)) (node (lf 614467) (lf 3375481) (lf 614467) (lf 614467)) (node (lf 120410953392339) (lf 16912924796) (lf 120410953392339) (lf 120410953392339)))) (node (node (node (lf 24740957888523) (lf 1777753) (lf 119861129461846) (lf 24740957888523)) (node (lf 2214830097) (lf 8389501035) (lf 2214830097) (lf 2214830097)) (node (lf 133603213631667) (lf 3440973) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399305) (lf 12483493912) (lf 14027399305) (lf 14027399305))) (node (node (lf 3422740499) (lf 120410617757850) (lf 3422740499) (lf 3422740499)) (node (lf 1876141) (lf 2007157) (lf 1876141) (lf 1876141)) (node (lf 1515577) (lf 3490139) (lf 1515577) (lf 1515577)) (node (lf 100344827939109294114947084) (lf 1490979) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 1499287) (lf 128658297356515) (lf 1499287) (lf 1499287)) (node (lf 12416524455) (lf 2064632) (lf 12416524455) (lf 12416524455)) (node (lf 103366643761306) (lf 3457387) (lf 103366643761306) (lf 103366643761306)) (node (lf 5436465169) (lf 16912859260) (lf 5436465169) (lf 5436465169))) (node (node (lf 14698127515) (lf 127008761233574) (lf 14698127515) (lf 14698127515)) (node (lf 15906349229) (lf 3522845) (lf 15906349229) (lf 15906349229)) (node (lf 11953940565911115726914) (lf 3219847) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 133055538430163) (lf 14631256154) (lf 133055538430163) (lf 133055538430163))))))
set_option maxRecDepth 65536 in
private def p1871702 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72221ec10d0721 0x6740c4443f83b6 0xd4e1c58352833b 0xc4a02dc05b0431) (w 0xdec1bc42f185e2 0x11061bd83488627 0xdda1bcc25706f2 0xbbc1ac444386a6)) (q (w 0x672222c27506b3 0x420cec1d30382 0x4220cfc1cf033e 0x73e06781c181e2) (w 0x252223c11f02b5 0x6740ea444980ae 0x112e069827c833b 0x25a185c37d0615))) (q (q (w 0x4b4162444d80c6 0x113e068827a825b 0x11461c18385068d 0xc92229c34f0699) (w 0xd3c193432586ce 0xcde1c58336864f 0xdec1984455868a 0xcb61c5832c88af)) (q (w 0x4f222cc4570645 0x88c1fa445b81a2 0xcb41a2445d87ce 0xe0e1c2838288bf) (w 0x2d4187837f0605 0x11860a98138861f 0x25a231c4210185 0xd404b44658106)))) (q (q (q (w 0xc861c5832088cf 0x11ae0e58469868a 0xcbc19cc3850671 0xc8a237c23508db) (w 0x344084447186f6 0xeac0b483de88e7 0x526187814888eb 0xabc177c2ef06c9)) (q (w 0xd9611183dc861f 0xe2c1ad4477879e 0x11e60cb81d286b7 0xdaa1b7c37b06dd) (w 0x70c0d8436b8716 0xb220e1c23b047e 0x4ac0ae423f86ee 0xdf4170438b8252))) (q (q (w 0xdb41c2835486fb 0x21b6c2b704ea 0x3ca170c2e305c2 0xa7416b42e381ee) (w 0x9861328260870b 0x41211fc283047d 0xd9c1af447b81e2 0x24401680ae86bf)) (q (w 0xd9e15f82c6805b 0xab223ec29f05ad 0xdec1ab447f853e 0x1206007821c86f7) (w 0xd40e844838016 0x12160ca821c83a3 0xb1a243c0b702a9 0xc5a244c2c1044e))))) (q (q (q (q (w 0xc5e0bf800106fa 0x5821bec11f0279 0x99412f448b823e 0x12360f1825684bf) (w 0xaf21b4c34f06d1 0x9dc130448f823e 0x68c0d3831684ef 0x1246041815c8347)) (q (w 0x95a249c29f051d 0xc5a24ac21108be 0xb2218bc1ef03d2 0xde6141822906f2) (w 0x7de0c481f7035d 0x94a24bc243046d 0xd3224cc23508aa 0x47c15c434d86d2))) (q (q (w 0x126e02f809686d3 0x127612b84690391 0xcc6198844104a5 0xc22220c1dd0721) (w 0x35c06382eb0686 0x35e13a826f0002 0x9141ef816f0755 0x3410c43098486)) (q (w 0x2c09c4217842e 0x128622a8254893f 0x9ba251c11f0791 0x38c09d44a58506) (w 0x12a6066827a894f 0xf22166c2cd0271 0xc6c0bf44ab8106 0x12b601480948637)))) (q (q (q (w 0xcfa235c46b04ad 0x128c1e3433f869e 0x10fc2388356869f 0xa5614a81d486af) (w 0x4b2238c18f0391 0x9ac162412d84d6 0xa2e133828a858b 0x6aa134c2690551)) (q (w 0x2cc08b41ab82ee 0x31e05880c68167 0x67a08bc17903e9 0x5dc0d141918322) (w 0x68e0bc8316833f 0x20fac2eb0001 0xb9400042a985da 0xb9e173800085cb))) (q (q (w 0x2d2000c2e90001 0xc0c05a42e98602 0x2d618280b485d7 0x6fa0bfc31902fd) (w 0xc5417a41bf863e 0xbd618a82fa85db 0xb9217dc31505fd 0xdfc17542e586fe)) (q (w 0x5fe1bf817e85d7 0x2173c37505cd 0xd0c0fa400186c6 0xbfe1a1831a83eb) (w 0x98a154c3110551 0x694238426384ca 0xc0e22c81cc8603 0x81e15c82070579)))))) (q (q (q (q (q (w 0xaea182c46d0471 0x9404a431183ce 0xc5e0cc821c862b 0x5ca18cc1f3033d) (w 0x17c04a431b85e2 0xaae14f82aa863f 0x30a1a1c0090439 0xa7c169436387aa)) (q (w 0x6ec0db81c885a7 0x72400d82a8836f 0x10408b832b0396 0xc5a08bc20d0422) (w 0x7e410b41bb80ca 0xb542288252862f 0x64e0c9827e8657 0x8321bac1990435))) (q (q (w 0x58c16a437f831e 0x6c60d8823c88a3 0xd8a09bc11f026d 0x9340c4446d82da) (w 0x140484189849e 0x76c12a424d8126 0x4ec0948120849f 0x17c06a8471827a)) (q (w 0x12be03283748947 0xc6213cc28104f1 0x115411b41eb83d6 0x7b41bf431984a6) (w 0xb3616682b88963 0x12ce08f80ef02b5 0x11b2155c1db0555 0xd34156412b8256)))) (q (q (q (w 0x11b60188096869b 0x114225ac28104f9 0xc340594451857e 0x57422882ba861b) (w 0x12de10181fe88a3 0x83225cc1ed041d 0xa0c15744bb83da 0xc9e1938360897b)) (q (w 0xd360f1834d0919 0xcae125809f0655 0xb221b0c0590129 0xaba0a3c289028e) (w 0xf3a0f0c1e1050e 0x8240274289844a 0xe0412582d6809f 0xfbc12d829106b6))) (q (q (w 0xfc4131829f04fe 0x2c08480e901e2 0x5a41f08097001a 0xe72104c3c70562) (w 0xa4604c809b0892 0x86a224c4bd07dd 0x112c1e344bd832a 0xa0414183ef032e)) (q (w 0x5c416444bf855e 0x41c06983ef0506 0xc4c25f810b078e 0x95c1a5834905de) (w 0x41c1e341718522 0x9f41f742918216 0xbbc15782810506 0xfd422e82570696))))) (q (q (q (q (w 0xa7c14c83f0897f 0xb7422e44c1853a 0x130e07883f088bb 0x13161fa82dd07ed) (w 0xc3a263c02f078d 0x95c1f7834b0506 0x85c10e821f0332 0x34c17784488333)) (q (w 0x1c412b80110696 0x1c604c821f042a 0x2e4071804f00e9 0x42408380f70226) (w 0x1c410d800f0006 0x131c04a80990332 0xfd4057810d078e 0xdc263809505ba))) (q (q (w 0x13e04183e08007 0x79c11a807187d2 0x8b416f407580ee 0xcdc03a8219015e) (w 0x2641258255068a 0xeb401b84c7012a 0xf82001c00307ee 0xe001807580fa)) (q (w 0x12640d381b90345 0xeb41f48245046e 0xa1c1f0807d0106 0xd2c19b82ef055e) (w 0xfd412b834d068a 0xfac1df82dd08ba 0xa6205cc3e700ee 0xf1c0788169070a)))) (q (q (q (w 0x8dc0d081a507e2 0xd141a383370706 0x91c04c8255048e 0x1f404183ad07d2) (w 0x26405c83f700ee 0xc263809507c2 0xf1c00581068173 0x112c1f741138216)) (q (w 0x6940ea83e48333 0x7940d942158342 0x6620d9c1d303aa 0xc9415783010502) (w 0x8dc19e81db05de 0x8540d983e5048a 0x3c41d683e907e2 0xf84084807d0106))) (q (q (w 0x2c00683e7078e 0xe4c03b84c700c2 0x66426381128333 0x8a412584c48333) (w 0x6720f2c25704aa 0x12140ca821b0406 0x6cc23d83c6833b 0x3c14841b38216)) (q (w 0xa420d9c4c70366 0x85411b4217898e 0xd14078833707e2 0x76c1e381e5020a) (w 0x2140d983e5001e 0x2b41ce809900ee 0x2ac1d682450216 0x25402783e9042e))))))) (q (q (q (q (q (q (w 0x6ce1c984c70332 0x76c11a845503c9 0x67410c83e503ce 0xfb410f822507ce) (w 0x264056839d00ee 0x25405583ad048a 0x7961c984c70332 0xbfc0da81b90559)) (q (w 0x8040f08147016a 0x5cc0b28167058e 0xfac1df83e3028a 0xa7c26184c0828f) (w 0xfdc0b482d7078e 0x6840a383f505ba 0xe0c1898499046e 0xd24178833705de))) (q (q (w 0xd441a2834b068e 0x91404281e504a6 0x2b41ce80770462 0xe4c0d980ab075a) (w 0x131c0cc80950132 0x5960ed83e4828f 0x9520a3c14700e1 0xc0a3416783c6)) (q (w 0x5c15181a28333 0x125c16b82350116 0xbec19b838302d2 0x59c1a88345068e) (w 0xeb200bc3eb077e 0xfdc00b816780ea 0x6641f3845d0442 0x23c0a3807703c6)))) (q (q (q (w 0x5c405c83e4802f 0xb741fa810d03c6 0x12205cc147098e 0xcac09382e105ee) (w 0x22424c81ef03d2 0xd4417d808b003a 0x2e41fb816904a6 0x1d41d680af00ce)) (q (w 0x1dc1df83e307ce 0x5c0478147006e 0xf940ee8002802f 0x131c1f68017033a) (w 0x59a001c08f028e 0x1c40018017848a 0x12c01080b48007 0x1bc03581410286))) (q (q (w 0xb8400982f70072 0x7740d3819f03ea 0x7a40d081d507ca 0xfa424c823703de) (w 0xbb417a8337009e 0xf8c1298351068a 0x14403b83eb077e 0x89400681470226)) (q (w 0x15c1ce806107ce 0x5c2638003012a 0x15c1ce400380e2 0xc04c80950146) (w 0xf82001c4c7028e 0xb741fb847f0986 0xbbc1e38109097e 0x4340f1848d0696))))) (q (q (q (q (w 0x3400580930132 0xf9c02b839d044a 0x131c001809700c2 0x75c0e981648027) (w 0x131c0018097001a 0x114408e80c2802f 0x83c075811103ce 0xfcc1f08109020e)) (q (w 0xfb4104824b078e 0x2ac1d6800b00a2 0xd1419680130726 0x5c12b83470706) (w 0x26402b839d044a 0x25c03083e70126 0x12fa009c4c70006 0x5c00983f705ba))) (q (q (w 0x2c0498099042e 0xc04b8061001a 0x91424c4013898e 0x7612c8278802f) (w 0x8625d81ed08dd 0xe608382e30211 0x12612984550465 0x12e0c783030961)) (q (w 0x13e0f683050961 0xa6c14b81c5035d 0x1c61f680c280d7 0xa0c164844304e5) (w 0x2410d4075828a 0x23e005821a8117 0x252049c4b70435 0x34409d40a380c2)))) (q (q (q (w 0x1214101821a816b 0x24c10e40b9832a 0x5601d80148227 0xee003800904fd) (w 0x11e208ec05f0275 0x56409e41278062 0x2220a1c1090283 0xa6a0b2c0790086)) (q (w 0x72a0b3c297038a 0x77c1574171831e 0x666041815e832b 0x67612284a1046d) (w 0x2520d1c4030185 0xdc20d7c057005e 0x88c24c41b388a6 0x41400381028373))) (q (q (w 0x33c02e813c838b 0xae4103812c83a7 0x6940ee819c825b 0x77e0178106833b) (w 0x16c0f0c0730129 0x27e04f819c80b7 0x67607180df0205 0xd9a0f1c0ad0959)) (q (w 0x7b40dc41e58626 0x7a6222833c8373 0x7be08480ed0071 0x25a0fac2a7052d) (w 0x12d41644209805e 0x11dc12b83490626 0x11aa107c3dd06ea 0x86c1e78477031e)))))) (q (q (q (q (q (w 0x1c004820f07ae 0xe440ee820f804a 0x24404c80ad00e6 0xc41e68153027e) (w 0x15c00980970412 0x1ce0f3849880af 0x422001c00300ad 0x8560178003019e)) (q (w 0xf3c10f80730685 0x9140ee81b9041e 0xe441be809d07b6 0xc40148007079a) (w 0xf7402c8077027e 0x12ac1e8800302a6 0x15c1e4807d0756 0x110412a4073842a))) (q (q (w 0x8d419b834503c6 0x16e02c805a813b 0xd2408f81e50575 0x11dc0f6825307b6) (w 0x4fc0f3805b079e 0xf44122815307ba 0xeac00180a10956 0x78e02b83c900fa)) (q (w 0x87c23b84bd0799 0x2840f18499013a 0x1f41d58073048a 0x85425583c907a2) (w 0x1640a9805700ee 0x2840dc40738006 0xedc2168435048a 0x33c061837d086e)))) (q (q (q (w 0x20c03e836300b2 0x27603b84630346 0x91405084770931 0x20c1e8807703c6) (w 0x274075807d0756 0x52c0a9814f00e6 0xe420dcc0570006 0xc401483cd013e)) (q (w 0xf441d583d90372 0x20c03e80ef01d6 0x53c039809d00ee 0x15c001814b02a6) (w 0xf2406781de813f 0x53c04e80f7013e 0x15c001814b02a6 0x40409e409d80e6))) (q (q (w 0x1c0f0808e813f 0x1640ac813d001e 0x16c0fc8084811f 0x6bc01781210152) (w 0x23c1e4814b03a6 0x15c0018073013a 0xe6c11480168007 0x15e1ee83d10756)) (q (w 0x11aa02dc003015d 0x4a409e407383ba 0xc1e48155019e 0x37c0ef83c8811f) (w 0x18c047409d81c6 0x7bc0d1408f813a 0x5341e480cf005e 0xeba047c09d011e))))) (q (q (q (q (w 0x6940e440eb848a 0x23e04783e08203 0x486241800f0125 0xbc0308147012d) (w 0x52e0678142828f 0xbc0308097028e 0x1841044147811e 0x51c01b805a829f)) (q (w 0x51e067813c80b7 0x23c02d807d029d 0x16c01780a280b7 0xf44184849880b7) (w 0x79c10d8099043e 0x1c241800f012a 0x5840ad80770106 0xf1c031808f0262))) (q (q (w 0x80c04540a380b6 0x53e0d982b48117 0xf3416081dd04ae 0xf741c883df07b6) (w 0xc4004821b043e 0x5ac0b7836302a2 0x4541be81e7015e 0xa404880990252)) (q (w 0x18c09e8157012e 0x16c1e3808f0006 0x23c0ab80970686 0x16c1e38063027a) (w 0xbcc01381ca82d7 0x69c0f582e703b2 0xd141908337046e 0x5c12281f304a6)))) (q (q (q (w 0xf441ed83cd0756 0x62c1e983cb077a 0x86410e8485043e 0x96c14d83d8835f) (w 0x8d419d836f056e 0xf441ed83ab048a 0x7dc257826107ae 0x61c0c282030172)) (q (w 0x6bc0f381ff0306 0x20c03e80af006e 0x254226809900ee 0x4f408a808f06fa) (w 0xf1c03180030146 0x18c045418380b6 0x60c0cc834303fe 0x23c051837d02d6))) (q (q (w 0x22e02d83c700c6 0x11340ac84830279 0x28e031821d0012 0x2fc07d81890119) (w 0x5541b180af0456 0xb040a740fb8006 0xf6c1ef83dd04a6 0x8c046824104a2)) (q (w 0x87c04c822f0302 0x3ec05b8151015e 0x7fc08a8129009a 0x80c1be813d02d6) (w 0xa4004821b000e 0x79c0318091012e 0x16c1e3808b0146 0x15a011c003011e)))))))) (q (q (q (q (q (q (q (w 0x97a026c0990006 0x534166836301de 0x25410181ff009a 0x37c00780070436) (w 0x1f40ac813d01aa 0x79c01180770106 0xf1c031808b0146 0x12e2011c05b011e)) (q (w 0x3c4035404d8662 0x16e15f831080af 0x1ae10684590391 0x4ea045c0810475) (w 0xc2c174408d859e 0x28e11283a8811f 0x38607280e1020d 0x8e2072c18f0929))) (q (q (w 0x3ee0d2825b03d2 0xae20a7c0050685 0x11c20b5c207058a 0x7b400b4181819e) (w 0x9ec0c9828a802f 0x61e0ed80e48307 0x4720c4c0590121 0x91418c4193819e)) (q (w 0xa5c0b382688333 0x33c02f813482cf 0x6be0d28292826b 0x7120d9c0230271) (w 0x47c09641b981e2 0x72613280c2825b 0x4ea08cc1190185 0x127c09b41d3801a)))) (q (q (q (w 0x46409c4137823e 0x4ea005c00b0196 0xa5a0ecc007000a 0x4620b3c16701fa) (w 0x77e09c813b019a 0x16e11a805b05a9 0x2d208bc18f022d 0x5440e440b580c6)) (q (w 0x340ef41c9829a 0x33413d827f01ce 0x78e21980c283c3 0x7d20f2c02f0211) (w 0xb2c1b441e981de 0x2f4243412d825a 0x7ae0018192817b 0x59e07881670389))) (q (q (w 0xf3a0e2c07d0499 0x64a0f9c3fd02ce 0xb6c0ad811901c6 0x3c40dc829701fa) (w 0xff40f983e7079e 0x3f612c8421084a 0x26405081c50765 0x57404181fa82b7)) (q (w 0xb64097816a8373 0x47c24782070372 0x109c1fe83e706d2 0x3f612c80fd04b6) (w 0x96c213812d0325 0xff41e78167084a 0x96407e82dd07ce 0x17602e813a81fb))))) (q (q (q (q (w 0x3440c180b703c1 0x9ec0708182816f 0x4b6167811c81c3 0xf3c097c44f01a2) (w 0x3f4211825907ce 0xf9c05b83ce82d7 0x3f421182590842 0x2ca05bc16b07fa)) (q (w 0x3b40e4408f811e 0x3f606781068167 0xff402f80cf06f9 0x11ca0b5c3cf07ce) (w 0xff407883e7005e 0x9840b34183879e 0xf3c1fe816b0306 0x5ae02f837c82cf))) (q (q (w 0x6840eb81d10835 0x114c2498255049e 0x11f41c0838906b6 0x59c21283cf016e) (w 0x56e1fe815b05a2 0x60e24d800706f9 0x2041f381b980be 0xecc1fe8243083e)) (q (w 0x27c24d41c58496 0xadc08a816100be 0xd740e2836f084e 0x8f40f381a10926) (w 0x107c1d980810116 0x56c12082430496 0xf3c1f383fd016e 0x2061688167084a)))) (q (q (q (w 0xf3c1f3805f028d 0x27e017849a8117 0xf9c04583cf02b2 0x6740c940b787fa) (w 0x59e00180bc82b7 0x2dc0ad81190326 0xb741f383cf0116 0x27a045c3fd0842)) (q (w 0xff40b483b300fa 0xf9c04584290102 0x1dc04b4081879e 0xaf410381fa8117) (w 0xe0c19c805a816f 0x56e12d82b680b7 0x84a0cec0e70951 0x4220e2c17502f2))) (q (q (w 0x43c08240338066 0x4440648106820b 0x75e02884608223 0xf341ed84b107ad) (w 0x3bc14b41e187a2 0xb9c17e807a83e7 0xc84196811680f7 0x7d60c78274822f)) (q (w 0x7de0c7825b06d9 0xe9a07bc0f70185 0x120409d41fb844a 0x3ae07583fe8407) (w 0xff2051c0a30849 0x252103c39f044a 0x35408e420983b2 0x83e02f84ac841b)))))) (q (q (q (q (q (w 0x6c20d9c0630365 0x70c0fe8205030a 0x18c0418120830b 0x53c00480928243) (w 0x53e03182088127 0x6c61ff8247075d 0x84425c818f085d 0x7160e284108387)) (q (w 0x64a0fec0010619 0x21404842058046 0x53e011814e8413 0x6220b8c46902e1) (w 0x7b40ad40a98152 0x29c052838c82b7 0x2e40ff84848313 0xe7c04d83ae8173))) (q (q (w 0x24002821a83ff 0xe8c04d83b4842b 0xaac0c5801c842f 0xd6c1778101051e) (w 0x76c1c083870642 0x760d2847d053e 0x93a080c1db0839 0xa4057421988a6)) (q (w 0x5b60b684b2843b 0x24a0e9c00f03a5 0x2ac0484005800a 0x76c235409380fa) (w 0xb601680968443 0x23a114c1370241 0x23e15b82b30246 0x9fa115c00904f9)))) (q (q (q (w 0x8a409d422f81a2 0x7b411c406180c2 0x13c012808a8453 0x7b4109404b8096) (w 0x16e123805a809f 0x95a045c0ed0209 0x69402540ed83b6 0x41601d84728097)) (q (w 0xa62027c18f009d 0xa241cd423781de 0x37c1c580c28477 0x34401d81ee847b) (w 0x1f400b83aa8483 0x11b2125c3c900ee 0xf42126c15d0266 0x29412680830496))) (q (q (w 0x8c1cd823b079e 0xd92126c3c90006 0x1841e7824b05ba 0x1f41e883ab0142) (w 0x126a128c3c90106 0x93412882698062 0xb2126c3cd07b6 0x164236402d80be)) (q (w 0xb61e4816f005a 0xc1e7823b0495 0x55c12883d10366 0xeac050802d0106) (w 0xf341e4824d02de 0x9a41e6402d87b6 0x4ac14a844682af 0x35400780cb04be))))) (q (q (q (q (w 0x17c018837d0272 0x6cc0ab8083016e 0xf341e4802d023e 0x8ec0d08198805b) (w 0x6cc007800303aa 0x26408f837d026e 0x36404740cb812a 0x7cc1ec825b04e2)) (q (w 0xb5c0b28173053a 0x5341b1847501ea 0x3141cd848907ba 0x4f409f800301be) (w 0xf1c1e483bd0272 0xeac1ef824707a6 0x11d416b408f83da 0x96c1ec8297053a))) (q (q (w 0x23c08a8159056e 0xd64189836f0702 0xcec19b82f105f6 0x7b411a8341067a) (w 0xf7c12380b9079e 0xf5c1ed80950132 0x1f41d580cb04c2 0x20c1e8805f0062)) (q (w 0x23e1e483c700ee 0xc0c880e70029 0x35413e801103aa 0x2540938197041a) (w 0xf1c02f8031011e 0x5602f83c68023 0xf34016801108da 0x17c0094011878e)))) (q (q (q (w 0x38c09480c2805b 0x33c08381ef027a 0xc620180350326 0xcc00181590269) (w 0xc403e80af019e 0x4c0168467012a 0x212016c011006a 0x4240a080f3035a)) (q (w 0x74401a8467019e 0x254055810f007a 0xb407e805f006a 0xb60098011006a) (w 0x44009814b07f5 0x440178097005a 0x27a016c01300be 0x4ac1e440318106))) (q (q (w 0xd6039802c8067 0xb201ec0e50059 0x3ec0164073830e 0x76121801c810b) (w 0x129a047c22d062d 0x5141bc409581ba 0x6bc19381cc8173 0xebc0b4840c8197)) (q (w 0xadc08a845a81b3 0x376158825904c2 0xdfa071c0ab0729 0xa3a072c0ed08be) (w 0x172079c1b5037a 0xfc0fe405d82a6 0x39c08c403f8246 0x2f4133813b027a))))))) (q (q (q (q (q (q (w 0x71c01640bd8276 0x3ee0a6819281eb 0x2da07ec0650909 0xbc0e040b7823e) (w 0xec06980e0821f 0x33c0a180968077 0x48e02f80e1805e 0x8bc00680e10945)) (q (w 0x101c06c801c81c3 0xb4131805f06fa 0x102200ec0d105a2 0x34400e825d021e) (w 0x5ac1e4401d8026 0x4c00e83db01aa 0x47c0d980b6803b 0x116a093c3c907b6))) (q (q (w 0x340ce80c30236 0x99c117824103a6 0x8c05a40c3889e 0x3de09480f6816b) (w 0x340ce810708b6 0x99c0e981050012 0x49c068822f089e 0x261188013003a)) (q (w 0x9ec00682cf0179 0xac407083c904fe 0x3606a80030012 0x3406a81d304fd) (w 0x7606a813a801b 0x44a05ec02300c6 0x8c031813b04ee 0xa7411b81c8820b)))) (q (q (q (w 0x122416b81a107ba 0xcfc1bb83810466 0x45415b837106d6 0xc1cd80d5027a) (w 0x11d412c801d027e 0x7b413183ab048e 0x341e48105079e 0x2411882d10562)) (q (w 0x2cc081401d80be 0x5cc244810b0816 0xdcc1b582f106ee 0x7fc1cf81ed01ba) (w 0xc09f80d90102 0xb44158826300be 0x34405a811d021e 0xac40068263003a))) (q (q (w 0x382004c0130012 0x344087816b04c6 0x760178038801b 0x97406140b381a2) (w 0x3600680b30946 0x126402981a700f5 0x1260f6804d0092 0x2441ed80990476)) (q (w 0xf2c043802d0306 0x1f4054839b077a 0x17c026c3cf0792 0x4c004800d017a) (w 0x36017831e8013 0x3da004c2430011 0x41c0c9813d012a 0xbc06784030212))))) (q (q (q (q (w 0x5c412a407b80be 0xb412181dd014e 0x1ee03d83e0812b 0xe5c024c2250091) (w 0x2541cc838d071e 0x21c0408243005a 0x9404980a9040a 0x60c0488099012e)) (q (w 0x24e02f807b00fa 0x29402481830875 0x108c016805f0486 0xe9c00483c5082a) (w 0x4c10280930152 0x24043807b00fa 0x1ee10c83888093 0xe2043c1230025))) (q (q (w 0xf84017828d019e 0x1ec0164039810e 0x4940a4407b8132 0x19c0b98283050a) (w 0xe54057810d032a 0x26420083c1005a 0x2e407d840a8127 0x2b408881a3073e)) (q (w 0xbbc049802b0116 0x76c1a8834b05e2 0xb5c16a82a5049e 0x24202802d00f6) (w 0x36411881b107c2 0x101c04c804905a2 0x882015c0870072 0xcb41088051062a)))) (q (q (q (w 0x6c40ff8253068a 0x2040c782310092 0x81c0168009080a 0x21c1f0802b029e) (w 0x22403482128073 0xd0419d82fb08ae 0x860f68021046a 0xe41f080590411)) (q (w 0x8c402480870056 0xf1c0ec83608057 0xf3a01cc02b0006 0x1260f381ed0406) (w 0x25c0c680250395 0x8cc03b8079033e 0xb541618049046a 0xd1c19083370706))) (q (q (w 0xe440ee8255068a 0xf6c01c8099015a 0xb40018059026e 0xf2400483d7078e) (w 0xb4423a83bd07a6 0xe601583ab048e 0x24200ac02b0029 0xe400a8097043a)) (q (w 0xf1c0dc83da8093 0xd540fa40698792 0x6cc02d80c5079e 0x49c1a7837d04b2) (w 0xf5c016823107b6 0x1dc23a83ab0012 0xb441e4804900be 0x8202dc02b078e)))))) (q (q (q (q (q (w 0x182010c02d031e 0x16c01083cf0046 0xe6c04d804900ee 0xeac23a82470072) (w 0x241eb83c705a2 0x1132004c02b0792 0xac41e383cf000a 0x54026400580d2)) (q (w 0x1f4002820b0486 0xac1e383c90012 0x34c0f240058462 0x48c1f9400981e2) (w 0x4a00ac40907b6 0x8604c8189041e 0x52015c0050819 0x97400a403983f2))) (q (q (w 0x13615882628093 0x98202dc11f0029 0xdf400a40618562 0x1e615884a280d3) (w 0x5203dc2b108e1 0x4dc00a4087862e 0x22e1b480148113 0x482049c2b103c1)) (q (w 0x5b400a40958562 0x2a62458014814f 0x52056c2b10309 0xac425b40b38306) (w 0x23e0478014816b 0x38205cc2b10301 0x2dc00a40bd8562 0xf7c00283d0802b)))) (q (q (q (w 0xae01583fe816f 0xdfa061c1db0939 0xcb40ed81170402 0x116c0ac847281a7) (w 0x3760e0804c81b3 0x25c25d808307a1 0xd140128051065a 0x76c0768221092a)) (q (w 0x89c0c58011014a 0x33407383dd04fa 0xe6c1e383cf02a2 0x35409e40118006) (w 0xf54008811900be 0x17c0ef4011878e 0x461e383d50022 0xb74004804d0075))) (q (q (w 0x37405e40098022 0x46017801301a2 0xd8c06680e70455 0x17c0ef80970716) (w 0x2dc04183c707aa 0x392004c0090022 0x7ac1d28021044a 0x99c22781e3005a)) (q (w 0x994135808b03da 0x2fc201820508c6 0xc421680bb0182 0x2ec03883630806) (w 0x2e2008c0bf0182 0x44005402180ca 0x46008823c8017 0x7141d081d7082d))))) (q (q (q (q (w 0x1ac22b82250446 0x5d421f81db0646 0x10441f1817902ee 0xf8c02d802d0063) (w 0x294061403b87f2 0x21c047821f0742 0x19601d817702ea 0x105c25281bb0829)) (q (w 0x10fc191837b00ca 0xf8c0bd817702ea 0x103a032c03b0072 0xec01c806501fa) (w 0x1420c403987c6 0x1601c841305ba 0x16c018806307c5 0x1a2018c02d07c6))) (q (q (w 0xc61f1803101aa 0xc420a83570949 0x105c0bd817702ea 0x161fc802d000a) (w 0x77424e821f0429 0x24404c80ab072e 0x18c0bb8175089a 0x2d410d403187c6)) (q (w 0x1f403d8483001e 0xf8c031800500fe 0xe82002c02d0062 0xf8c1e5822503d6) (w 0x3c0ed806a801f 0x1420880f5081e 0x160bc817702ea 0x814208800f0185)))) (q (q (q (w 0x5dc0ba802d0796 0x141d880a107c6 0x3e046827a800b 0xf82014c029012d) (w 0x552006c3c9001a 0x4f4018c0030252 0x77407180ea8073 0xcb41a2825704a6)) (q (w 0x26401682310962 0x2ba01dc405001a 0x9c02a803700ce 0x25c17982f900fe) (w 0x14400d82e70002 0x1cc06181f1004a 0xec1ff80e50442 0x2641e0802d031e))) (q (q (w 0x60028405001a 0x861e4802107c1 0x9e1f080b90791 0x40138059040d) (w 0x61f080210102 0x92418e82d30355 0x45c1c182a902fa 0xd1c00d804101a6)) (q (w 0x3b4061803d068a 0x63c0ed822101ca 0x2041038005005a 0xac118840d0782) (w 0x41f0805d05ba 0x60068099080a 0x403180230275 0xf841e480cf07c2))))))))) (q (q (q (q (q (q (w 0xf8406783c88003 0x17c01c813a801b 0x61f08001001a 0x361e4812f07c1) (w 0x34400680490039 0x1e41f080010792 0x116a006c3e10002 0x34402f811d0062)) (q (w 0x341e483e10002 0x4064811c8003 0x404e83c907c2 0x254003844c8003) (w 0x4031813b0112 0x362328000800f 0x7b40fb81e907b1 0x45400680b707a2))) (q (q (w 0x17c09c81d90016 0xf3c000802d018a 0x83403083d7000e 0x2240004007823a) (w 0xfa003c193000e 0x56c0e682b30032 0x63c0d2825b035e 0x2e00281ed005a)) (q (w 0x1c00180230145 0xd7c1b7800a801b 0x2c419e833b064a 0x63c0d280850452) (w 0x5a005c1ed005a 0xeec00680178136 0x1f403b800b0752 0x20c136806100ae)))) (q (q (q (w 0xc01681c70002 0x9141dd400b800e 0xce411c8235034a 0x7b4005804f065e) (w 0x18402b807d00ee 0x71c000808304da 0xa840df400b805a 0x7c0d481b701e6)) (q (w 0xc1c172817f05d6 0x11c021819b018e 0x9d413780db008a 0xd641af806f00da) (w 0xccc22b82f5064a 0x63c13681c3066a 0x36002825b005a 0x1c00182250745))) (q (q (w 0x35a00cc0010106 0x12741a281a906a6 0x96c1e1802d04ae 0x402002c0050862) (w 0x14c002802d038e 0x85c2188019001a 0xf0c21583b50746 0x71c03080570016)) (q (w 0x20c0038003027e 0x63c136800100fa 0x16c0a34005805a 0x16000805f000a) (w 0x7241ee822700e9 0x54062825f014e 0x63c136802300d2 0x1c001839b005a))))) (q (q (q (q (w 0xe6a005c001016e 0x360038003002e 0x1c00180230475 0xeac005800d002b) (w 0x1dc002805f07a2 0x16000807d0106 0xf441d58015002d 0x1dc00380030736)) (q (w 0x2e000807d0106 0xee40d2809b0331 0x36421c83a7085e 0xb402f802f039e) (w 0x20c03b80070006 0x7ea006c00100fa 0x17c017800d01b2 0x1c00180010016))) (q (q (w 0x3541eb400b800a 0x16c02f8069028e 0x20400080050016 0x27c002c0070046) (w 0x1c01183cf0017 0xb40d280ca801b 0x66002849a802f 0x71c049832d047d)) (q (w 0x34003813f005a 0x884016401b87ae 0x63c00280910132 0x76016800d07ae) (w 0x96c00b80ad07a1 0x1c01181c707b2 0x17c059802501d2 0x14000800b0032)))) (q (q (q (w 0x5e016800d031e 0xd8c113815107b9 0xf5c00b80ef003a 0xc1cd800d0002) (w 0x6402f8025000e 0x13400740178016 0x8c004816701de 0x402f80b3000e)) (q (w 0xe2c00b400f800a 0x140038001001e 0xa401a8390801f 0x119404880250132) (w 0x5441ee82270036 0xc1cd80a906c6 0xb400683d7031e 0x3c0b081330716))) (q (q (w 0xe0038001000a 0xa4194843d0635 0x6840128099039a 0x3fc14c80970122) (w 0x57c09981630006 0x3c003813f02c2 0xf5c0c780050002 0x12a001c02d001a)) (q (w 0x71c05683d1002a 0x140038023005a 0x405483d9001a 0xc1eb800f000a) (w 0x360b080008007 0x59c04b812d0455 0x3409980030012 0x1400780a90046)))))) (q (w 0xe0058001000e 0x14000803302b9 0x1c001813101be 0x3e400840098016) (w 0x3400480b70922 0x1400181310016 0x98001000e 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1871702 : (runProg 5 (evenMask 217) (s1871702,get4 s1871702 0) p1871702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h67 h69 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u34 Z2125 34),(R Z4057 u29 29),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z654,Z2647,Z654,Z654⟩,⟨Z1167,Z3488,Z1167,Z1167⟩,⟨(R u98 Z1735 98),Z3873,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z261,(R u48 Z2228 48),Z4117,Z261⟩,⟨(R u48 (R u32 Z793 32) 48),Z2763,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3680,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1852,Z3926,Z1852,Z1852⟩⟩,⟨⟨(R u1 Z421 1),Z2329,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u82 Z914 82),Z2966,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u32 Z1406 32),Z3741,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u98 Z1932 98),(R Z3985 u29 29),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),(R (R Z2538 u81 81) u97 97),(R u79 (R u67 Z556 67) 79),(R u79 (R u67 Z556 67) 79)⟩,⟨(R u82 Z1000 82),Z3317,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3808,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u56 (R u48 Z2028 48) 56),(R (R Z4034 u27 27) u29 29),(R u56 (R u48 Z2028 48) 56),(R u56 (R u48 Z2028 48) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u98 Z2152 98),(R Z4062 u29 29),(R u67 (R u65 Z127 65) 67)⟩,⟨Z694,(R u56 Z2665 56),Z694,Z694⟩,⟨(R (R Z1181 u95 95) u119 119),Z3505,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3878,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),(R u48 Z2242 48),Z4123,(R u79 (R u67 Z331 67) 79)⟩,⟨(R u79 Z804 79),(R Z2805 u120 120),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨(R u82 Z1316 82),Z3688,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1868,Z3935,Z1868,Z1868⟩⟩,⟨⟨(R Z483 u2 2),(R u48 Z2341 48),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨Z948,(R (R Z3096 u59 59) u64 64),Z948,Z948⟩,⟨(R Z1418 u27 27),Z3760,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z1979 u47 47) u55 55),(R (R Z4018 u23 23) u29 29),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨Z569,(R u98 (R u82 Z2586 82) 98),Z569,Z569⟩,⟨Z1023,Z3323,Z1023,Z1023⟩,⟨(R u32 Z1516 32),Z3831,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2065,(R Z4040 u27 27),Z2065,Z2065⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z2195 u47 47) u59 59),Z4081,(R u67 Z139 67)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R (R Z2722 u55 55) u61 61),(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨Z1214,Z3613,Z1214,Z1214⟩,⟨(R u67 Z1779 67),(R Z3900 u23 23),(R u67 Z1779 67),(R u67 Z1779 67)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),Z2276,Z4128,(R u79 (R u67 Z344 67) 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2912,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1369,Z3719,Z1369,Z1369⟩,⟨(R (R Z1901 u69 69) u97 97),Z3947,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩,⟨⟨Z512,Z2365,Z512,Z512⟩,⟨Z961,Z3177,Z961,Z961⟩,⟨Z1429,Z3764,Z1429,Z1429⟩,⟨(R (R Z2008 u111 111) u119 119),(R Z4024 u23 23),(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨Z609,(R (R Z2616 u55 55) u59 59),Z609,Z609⟩,⟨Z1064,Z3339,Z1064,Z1064⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3840,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2080,(R Z4045 u27 27),Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z2219 u111 111) u123 123),Z4101,(R u1 Z206 1)⟩,⟨Z777,(R (R Z2750 u119 119) u125 125),Z777,Z777⟩,⟨Z1262,Z3633,Z1262,Z1262⟩,⟨(R u67 Z1792 67),Z3915,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩,⟨⟨Z379,(R (R Z2302 u47 47) u61 61),Z4153,Z379⟩,⟨(R u82 Z907 82),(R (R Z2960 u123 123) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3735,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u34 Z1911 34),Z3955,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u79 Z544 79),Z2488,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u18 Z983 18),(R u128 Z3216 128),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1490,Z3789,Z1490,Z1490⟩,⟨(R u48 Z2016 48),(R Z4029 u23 23),(R u48 Z2016 48),(R u48 Z2016 48)⟩⟩,⟨⟨Z625,(R (R Z2641 u119 119) u123 123),Z625,Z625⟩,⟨(R u82 Z1107 82),Z3427,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3860,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2102,(R Z4051 u29 29),Z2102,Z2102⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u98 Z2145 98),(R Z4058 u29 29),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u79 Z660 79),(R u56 Z2652 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3489,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z3874,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u48 Z2229 48),Z4118,(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z794 32),(R u56 Z2767 56),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u18 Z1297 18),Z3683,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1854,Z3930,Z1854,Z1854⟩⟩,⟨⟨Z460,(R u48 Z2332 48),Z460,Z460⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2971,(R u82 (R (R Z916 u66 66) u81 81) 82),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1411 32),Z3756,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u98 Z1936 98),Z3997,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2539 u81 81) u97 97),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u82 Z1007 82),Z3318,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1500,Z3823,Z1500,Z1500⟩,⟨(R u56 (R u48 Z2031 48) 56),(R Z4036 u27 27),(R u56 (R u48 Z2031 48) 56),(R u56 (R u48 Z2031 48) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z2170,(R Z4063 u29 29),(R u67 (R u65 Z128 65) 67)⟩,⟨Z695,(R Z2699 u120 120),Z695,Z695⟩,⟨Z1182,Z3553,Z1182,Z1182⟩,⟨Z1746,Z3881,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z334 79),Z2257,Z4125,(R u79 Z334 79)⟩,⟨(R u79 Z805 79),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u82 Z1325 82),Z3706,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1877,(R Z3943 u23 23),Z1877,Z1877⟩⟩,⟨⟨(R Z484 u2 2),(R u48 Z2345 48),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u67 Z951 67),(R u128 Z3110 128),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨Z1423,Z3761,Z1423,Z1423⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4020 u23 23),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z587,(R u98 (R u82 Z2587 82) 98),Z587,Z587⟩,⟨Z1051,Z3325,Z1051,Z1051⟩,⟨Z1534,Z3833,Z1534,Z1534⟩,⟨Z2070,(R Z4042 u27 27),Z2070,Z2070⟩⟩⟩,⟨⟨⟨Z159,(R (R Z2196 u47 47) u59 59),Z4083,Z159⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z2726 u55 55) u61 61),(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R (R Z1234 u96 96) u120 120),Z3619,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u67 Z1782 67),(R Z3901 u27 27),(R u67 Z1782 67),(R u67 Z1782 67)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z2297 u47 47) u61 61),Z4142,(R u67 Z345 67)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2933 u59 59) u61 61),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1370,Z3721,Z1370,Z1370⟩,⟨(R (R Z1903 u69 69) u97 97),Z3950,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩,⟨⟨Z516,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z516,Z516⟩,⟨(R u67 Z962 67),(R (R Z3198 u61 61) u64 64),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨Z1430,Z3784,Z1430,Z1430⟩,⟨(R (R Z2009 u111 111) u119 119),(R Z4026 u23 23),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨Z610,(R (R Z2619 u55 55) u59 59),Z610,Z610⟩,⟨(R (R Z1074 u69 69) u81 81),Z3385,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3841,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2083,(R Z4047 u27 27),Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z2221 u111 111) u123 123),Z4103,(R u1 Z207 1)⟩,⟨(R u32 Z789 32),(R (R Z2752 u119 119) u125 125),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨Z1265,Z3639,Z1265,Z1265⟩,⟨(R u34 Z1815 34),(R Z3922 u23 23),(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z397,(R (R Z2325 u111 111) u125 125),Z4155,Z397⟩,⟨(R u82 Z909 82),(R (R Z2961 u123 123) u125 125),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3737,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1916 34),Z3956,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R u79 Z545 79),Z2499,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u18 Z986 18),(R u128 Z3218 128),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3801,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u56 (R u48 Z2019 48) 56),(R Z4031 u23 23),(R u56 (R u48 Z2019 48) 56),(R u56 (R u48 Z2019 48) 56)⟩⟩,⟨⟨(R (R Z639 u15 15) u29 29),(R (R Z2642 u119 119) u123 123),(R (R Z639 u15 15) u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z1108 82),Z3439,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3861,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z4053 u29 29),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u98 Z2148 98),(R Z4059 u29 29),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z669 u69 69) u73 73),(R u56 Z2654 56),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3495,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3875,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z300,(R u48 Z2230 48),Z4119,Z300⟩,⟨(R u48 (R u32 Z796 32) 48),(R u56 Z2768 56),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u18 Z1303 18),Z3684,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1866,Z3933,Z1866,Z1866⟩⟩,⟨⟨Z471,(R u48 Z2333 48),Z471,Z471⟩,⟨Z917,Z3017,Z917,Z917⟩,⟨(R u32 Z1413 32),Z3758,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u98 Z1937 98),Z4005,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u67 Z558 67),(R u98 (R u82 Z2577 82) 98),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u82 Z1009 82),Z3319,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u32 Z1512 32),Z3829,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2041,(R Z4038 u27 27),Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z2191 u47 47) u59 59),(R Z4064 u29 29),(R u67 (R u65 Z129 65) 67)⟩,⟨Z722,Z2700,Z722,Z722⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3559,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1752,Z3895,Z1752,Z1752⟩⟩,⟨⟨(R u79 Z335 79),Z2259,Z4126,(R u79 Z335 79)⟩,⟨(R u79 Z808 79),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u82 Z1329 82),Z3716,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1892,(R Z3944 u27 27),Z1892,Z1892⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2362,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z952,Z3113,Z952,Z952⟩,⟨Z1424,Z3762,Z1424,Z1424⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z4022 u23 23),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨Z588,Z2594,Z588,Z588⟩,⟨Z1053,Z3327,Z1053,Z1053⟩,⟨Z1535,Z3835,Z1535,Z1535⟩,⟨Z2076,(R Z4043 u27 27),Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z2198,Z4091,(R Z193 u66 66)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2745,(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1235,Z3620,Z1235,Z1235⟩,⟨(R u67 Z1790 67),(R Z3902 u29 29),(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2299 u47 47) u61 61),Z4148,(R u79 Z346 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2935 u59 59) u61 61),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1388 u95 95),Z3724,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u34 Z1906 34),Z3951,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u15 15) u27 27),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R (R (R Z533 u3 3) u15 15) u27 27),(R (R (R Z533 u3 3) u15 15) u27 27)⟩,⟨(R u67 Z963 67),(R (R Z3200 u61 61) u64 64),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R Z1446 u96 96),Z3786,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2010 u111 111) u119 119),(R Z4027 u23 23),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z615,(R (R Z2620 u55 55) u59 59),Z615,Z615⟩,⟨Z1076,Z3399,Z1076,Z1076⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3854,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2089,(R Z4048 u27 27),Z2089,Z2089⟩⟩⟩,⟨⟨⟨Z249,(R (R Z2222 u111 111) u123 123),Z4104,Z249⟩,⟨(R u32 Z791 32),Z2753,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨Z1268,Z3670,Z1268,Z1268⟩,⟨(R u98 Z1836 98),(R Z3923 u27 27),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z399,(R (R Z2326 u111 111) u125 125),Z399,Z399⟩,⟨(R u82 Z910 82),(R (R Z2964 u123 123) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3738,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u34 Z1917 34),(R Z3981 u23 23),(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨(R u67 Z546 67),Z2525,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u82 Z997 82),(R u128 (R u127 Z3291 127) 128),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3805,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u48 Z2020 48),(R Z4032 u23 23),(R u48 Z2020 48),(R u48 Z2020 48)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z2645 u119 119) u123 123),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u82 Z1115 82),Z3445,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 Z1723 34),Z3866,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R Z2114 u73 73) u97 97),(R Z4054 u29 29),(R (R Z2114 u73 73) u97 97),(R (R Z2114 u73 73) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u98 Z2151 98),(R Z4060 u29 29),(R u67 (R u65 Z126 65) 67)⟩,⟨Z671,(R u56 Z2664 56),Z671,Z671⟩,⟨(R (R Z1180 u95 95) u119 119),Z3500,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1742 98),Z3877,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u15 15) u23 23),Z2233,Z4121,(R (R (R Z321 u3 3) u15 15) u23 23)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2788,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u18 Z1308 18),Z3686,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z1867,Z3934,Z1867,Z1867⟩⟩,⟨⟨Z472,Z2339,Z472,Z472⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),(R (R Z3094 u59 59) u64 64),(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨Z1414,Z3759,Z1414,Z1414⟩,⟨Z1958,(R (R Z4017 u23 23) u27 27),Z1958,Z1958⟩⟩,⟨⟨Z565,(R u98 (R u82 Z2583 82) 98),Z565,Z565⟩,⟨(R u82 Z1011 82),Z3321,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u32 Z1514 32),Z3830,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2064,(R Z4039 u27 27),Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z2193 u47 47) u59 59),Z4079,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u79 Z751 79),(R (R Z2721 u55 55) u61 61),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1211,Z3582,Z1211,Z1211⟩,⟨Z1763,Z3898,Z1763,Z1763⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R Z2275 u112 112),Z4127,(R u79 (R u67 Z343 67) 79)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1332 82),Z3718,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1900 u69 69) u97 97),(R Z3945 u29 29),(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2364,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u67 Z960 67),(R u128 Z3115 128),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨Z1428,Z3763,Z1428,Z1428⟩,⟨Z1988,(R Z4023 u23 23),Z1988,Z1988⟩⟩,⟨⟨Z590,(R (R Z2615 u55 55) u59 59),Z590,Z590⟩,⟨Z1058,Z3335,Z1058,Z1058⟩,⟨Z1536,Z3837,Z1536,Z1536⟩,⟨Z2077,(R Z4044 u27 27),Z2077,Z2077⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z2217 u111 111) u123 123),Z4099,(R u1 Z201 1)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2748 u119 119) u125 125),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1256 u27 27) u29 29),Z3632,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u67 Z1791 67),Z3904,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨Z353,(R (R Z2300 u47 47) u61 61),Z4150,Z353⟩,⟨(R u82 Z906 82),(R (R Z2938 u59 59) u61 61),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3733,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 Z1910 34),Z3954,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R u79 (R u67 Z543 67) 79),(R u79 (R u67 Z543 67) 79)⟩,⟨(R u18 Z974 18),(R (R Z3201 u61 61) u64 64),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1479,Z3787,Z1479,Z1479⟩,⟨Z2011,(R Z4028 u23 23),Z2011,Z2011⟩⟩,⟨⟨Z618,Z2636,Z618,Z618⟩,⟨(R u82 Z1103 82),Z3412,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3858,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2091,(R Z4049 u27 27),Z2091,Z2091⟩⟩⟩,⟨⟨⟨Z255,Z2223,Z4114,Z255⟩,⟨(R u48 Z792 48),(R u56 Z2755 56),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨Z1274,Z3674,Z1274,Z1274⟩,⟨(R u98 Z1838 98),(R Z3924 u29 29),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2328 u111 111) u125 125),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u82 Z912 82),Z2965,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1394,Z3739,Z1394,Z1394⟩,⟨Z1929,(R Z3983 u27 27),Z1929,Z1929⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),(R (R Z2537 u81 81) u97 97),(R u79 (R u67 Z555 67) 79),(R u79 (R u67 Z555 67) 79)⟩,⟨(R u82 Z998 82),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3806,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u56 Z2021 56),(R Z4033 u23 23),(R u56 Z2021 56),(R u56 Z2021 56)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z2646 u119 119) u123 123),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u82 Z1120 82),Z3458,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3868,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R (R Z2115 u73 73) u97 97),(R Z4055 u29 29),(R (R Z2115 u73 73) u97 97),(R (R Z2115 u73 73) u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1871702 ok1871702)
