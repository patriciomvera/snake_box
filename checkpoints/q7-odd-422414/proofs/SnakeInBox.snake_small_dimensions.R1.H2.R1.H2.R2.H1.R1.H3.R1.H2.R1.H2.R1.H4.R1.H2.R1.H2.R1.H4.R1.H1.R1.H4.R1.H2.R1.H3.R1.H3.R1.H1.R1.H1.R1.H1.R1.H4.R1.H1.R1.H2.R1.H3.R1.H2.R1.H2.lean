import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214640694) (lf 90119) (lf 90119)) (lf 11342766217) (lf 123709085573265) (lf 16712007864)) (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 53332287348821) (lf 3522871)) (node (lf 117110136316053) (lf 102816283967642) (lf 1585320401457348688) (lf 3375473)) (node (lf 157236471218198) (lf 120410416439435) (lf 199018853187658) (lf 15369175064))) (node (node (node (lf 4765048839) (lf 16644522104) (lf 4765048839) (lf 4765048839)) (lf 837765199746654370) (lf 63228026216531) (lf 3260675)) (node (lf 96216999387275) (lf 16443154611) (lf 103972048106303450790821912) (lf 3162439)) (node (lf 100615582834835) (lf 1876181) (lf 893029) (lf 3408249)) (node (lf 811043) (lf 15906513101) (lf 1657386792527921232) (lf 15436316774))) (node (node (node (lf 110512261177481) (lf 131955220676686) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899384334) (lf 981902380739747986) (lf 3326235)) (node (lf 114910844690577) (lf 101717107859607) (lf 990912328639266970) (lf 3408215)) (node (lf 10330573028832560988168) (lf 127008023060679) (lf 1044962122311188646) (lf 3506559)) (node (lf 1026919682631073954) (lf 114363102478534) (lf 1666395641519816786) (lf 14631067738))) (node (node (node (lf 13624270987) (lf 133055537627226) (lf 13624270987) (lf 13624270987)) (lf 3288670225) (lf 16443416725) (lf 3309867)) (node (lf 10403094675) (lf 101717107974297) (lf 1008927827197329612) (lf 3162467)) (node (lf 102814874558603) (lf 15638012103) (lf 132506789404873) (lf 126453501706256)) (node (lf 127005338427527) (lf 53331750395921) (lf 136905641320629) (lf 113261375242286)))) (node (node (node (node (lf 1335431) (lf 133053121708086) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 132505178579089) (lf 1794235)) (node (node (lf 43431850270727) (lf 136355548954736) (lf 43431850270727) (lf 43431850270727)) (lf 102816619602099) (lf 66526963769431) (lf 3375425)) (node (lf 1237015) (lf 614467) (lf 123709823778976) (lf 3482023)) (node (lf 88521223381137) (lf 1679437) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 102157552558725185994768402) (lf 3350935)) (node (lf 113811198713999) (lf 1098979476296319124) (lf 51133398212635) (lf 3195211)) (node (lf 118209782161559) (lf 56630151028807) (lf 1941733) (lf 3187075)) (node (lf 1859747) (lf 8707854109071898132620) (lf 132507057856721) (lf 11677319203))) (node (node (node (lf 1138699) (lf 123159664394326) (lf 1138699) (lf 1138699)) (lf 97318524477583) (lf 1744981) (lf 3473695)) (node (lf 7674638256168252850316) (lf 101167352135830) (lf 6510321755) (lf 3178841)) (node (lf 101715631349897) (lf 127008023044231) (lf 1908841) (lf 9663963152)) (node (lf 56628540153895) (lf 113813011087502) (lf 16443662563) (lf 1335397))) (node (node (node (lf 7453250302387237781643) (lf 126458870415456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 47834326425623) (lf 3457327)) (node (lf 12013723795) (lf 136901614297241) (lf 6510338127) (lf 3408231)) (node (lf 120409073868939) (lf 15638012041) (lf 136905372803273) (lf 10470227992)) (node (lf 8486322021408760414342) (lf 62127843385361) (lf 2039929) (lf 11677769774)))) (node (node (node (node (lf 89070240874630) (lf 14362820694) (lf 89070240874630) (lf 89070240874630)) (lf 8560118009301034123400) (lf 132506252353681) (lf 958557)) (node (lf 3154239499) (lf 102816619585683) (lf 66526426882073) (lf 3522881)) (node (lf 3691192343) (lf 696393) (lf 1859683) (lf 3391859)) (node (lf 88521156264080) (lf 7315529805) (lf 132507057627309) (lf 12215091254))) (node (node (node (lf 11208417415) (lf 16241279043) (lf 11208417415) (lf 11208417415)) (lf 1062946280693907596) (lf 133605092925651) (lf 3547567)) (node (lf 927820697673220230) (lf 31339772698647) (lf 12765570287955624935450) (lf 3178833)) (node (lf 963853893275631750) (lf 56630151012359) (lf 56631493189671) (lf 3416479)) (node (lf 1417379) (lf 44535523106831) (lf 132506990739632) (lf 1523747))) (node (node (node (lf 2885902347) (lf 131955757547606) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 6241853525) (lf 3195173)) (node (lf 1812111379) (lf 3825655849) (lf 6510321741) (lf 3473755)) (node (lf 828750302635278472) (lf 1646665) (lf 66527500755017) (lf 12483428368)) (node (lf 88859811084653856798556166) (lf 44535523155985) (lf 16309182643) (lf 16107462768))) (node (node (node (lf 95118293049483) (lf 15435874405) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849681) (lf 12617996332616565440534) (lf 3162419)) (node (lf 14161436819) (lf 1116994424628740264) (lf 778331) (lf 3178857)) (node (lf 86322065875085) (lf 6107537483) (lf 9150666052579048063176) (lf 100065759117336)) (node (lf 3825541159) (lf 101553901283135817486237712) (lf 1693419988130267224) (lf 133052584837166)))) (node (node (node (node (lf 2617368583) (lf 1876154) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 1728595) (lf 3162371)) (node (lf 5301723143) (lf 8929043885775664726162) (lf 66526963769417) (lf 3227973)) (node (lf 5838659603) (lf 1745097) (lf 133056209641634) (lf 3309941)) (node (lf 1335331) (lf 14832738507) (lf 1974385) (lf 14362574934))) (node (node (node (lf 84122371432583) (lf 123159127523406) (lf 84122371432583) (lf 84122371432583)) (lf 26941189316623) (lf 133605361377491) (lf 3490073)) (node (lf 88520417992841) (lf 1396146674501730326) (lf 121510733439131) (lf 3162451)) (node (lf 1253401) (lf 98531217821732469624815622) (lf 1612345298024710182) (lf 3383707)) (node (lf 1876137) (lf 12322848423588720590862) (lf 1990771) (lf 13825761358))) (node (node (node (lf 11476770955) (lf 14630559834) (lf 11476770955) (lf 11476770955)) (lf 3288719401) (lf 16443416787) (lf 3326245)) (node (lf 3422773267) (lf 3825541145) (lf 121510733455517) (lf 3440993)) (node (lf 6107127819) (lf 5973352521) (lf 108807456308923179341512744) (lf 119856431841296)) (node (lf 100616656707719) (lf 62128917192783) (lf 66528306159701) (lf 16644333688))) (node (node (node (lf 112711552966797) (lf 16241279077) (lf 112711552966797) (lf 112711552966797)) (lf 1080961229026328744) (lf 14430126230) (lf 3359031)) (node (lf 117108257235091) (lf 102816351084699) (lf 1843297) (lf 3359083)) (node (lf 990879889489084564) (lf 6107521035) (lf 9150666052578913616040) (lf 117657945423896)) (node (lf 7046832169) (lf 123709085573321) (lf 16712106216) (lf 113261912113206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 132505178595473) (lf 136905574121656)) (node (node (lf 1140973579) (lf 133056342933606) (lf 1140973579) (lf 1140973579)) (lf 63225610002451) (lf 66526426882133) (lf 3211577)) (node (lf 117110136348821) (lf 466993) (lf 1585320401457315920) (lf 3408241)) (node (lf 157236471218190) (lf 119860593524939) (lf 199018853187626) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 13825065027) (lf 9597689991) (lf 9597689991)) (lf 783720904639398026) (lf 50033618214931) (lf 3285391)) (node (lf 113809185431691) (lf 12416622741) (lf 1794139) (lf 3211591)) (node (lf 118207768879251) (lf 125358554317000) (lf 958565) (lf 3424633)) (node (lf 1368227) (lf 15906611405) (lf 1657386792527921200) (lf 16107405424))) (node (node (node (lf 756688309946753158) (lf 133054732320846) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 3359007)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 1810525) (lf 3424599)) (node (lf 101715094462613) (lf 127008023109831) (lf 1044962122311188646) (lf 3539327)) (node (lf 1368103) (lf 936862535504150670) (lf 1666395641519816754) (lf 15033172003))) (node (node (node (lf 11476885643) (lf 136354072559706) (lf 11476885643) (lf 11476885643)) (lf 7583703081) (lf 1761367) (lf 3326251)) (node (lf 12013707411) (lf 136901614297269) (lf 995415378645057692) (lf 3309923)) (node (lf 120407060603019) (lf 13490512009) (lf 132506789404841) (lf 131951059927056)) (node (lf 127005875298439) (lf 62127843418129) (lf 136905641074869) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 12416524425) (lf 132506252353737) (lf 16242131130)) (node (node (lf 3154255887) (lf 136355683172466) (lf 3154255887) (lf 3154255887)) (lf 100617462112403) (lf 53332287348761) (lf 3440961)) (node (lf 1677910035) (lf 680003) (lf 15101296800) (lf 3506545)) (node (lf 123705863938201) (lf 5436448843) (lf 925805) (lf 1277987))) (node (node (node (lf 10134610055) (lf 1876035) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 102158438002440724053245970) (lf 3449251)) (node (lf 113811198697611) (lf 1499191) (lf 50033349713947) (lf 3359055)) (node (lf 118209782145171) (lf 56630687899719) (lf 2007269) (lf 3219847)) (node (lf 335907) (lf 1695823) (lf 132507057856689) (lf 11678277678))) (node (node (node (lf 1812062219) (lf 14362124374) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 5973385299) (lf 3490079)) (node (lf 7674638256168252850312) (lf 101167352037526) (lf 6241869909) (lf 3211609)) (node (lf 720660063086346376) (lf 963883583378350214) (lf 66528037642343) (lf 10939924496)) (node (lf 56628540203047) (lf 1712209) (lf 16443662515) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 131956428636256) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 12617996333166656897094) (lf 3522863)) (node (lf 14161207443) (lf 136901614280857) (lf 794719) (lf 3424615)) (node (lf 981870491076804746) (lf 1044949476249747592) (lf 136905372803241) (lf 10200834072)) (node (lf 8486322024707295297670) (lf 62128917192721) (lf 66528306077785) (lf 15369355310)))) (node (node (node (node (lf 1105927) (lf 14631256154) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 8265082710607389065360) (lf 893021)) (node (lf 5301723147) (lf 133603213631667) (lf 66526963769429) (lf 3547567)) (node (lf 5838675991) (lf 696397) (lf 7718363235) (lf 3424627)) (node (lf 123156108116120) (lf 7315628109) (lf 131957302001868) (lf 1523868))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 118211795902611) (lf 3383707)) (node (lf 1187857) (lf 30239992635415) (lf 12765570287405265141786) (lf 3211601)) (node (lf 963870386017198226) (lf 56630687883271) (lf 1612345848116297798) (lf 3441021)) (node (lf 1482915) (lf 43435743043599) (lf 132506990543024) (lf 1523875))) (node (node (node (lf 5033385995) (lf 133055269191766) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 7852466261) (lf 3227941)) (node (lf 1812127763) (lf 3825655833) (lf 123709890978005) (lf 3490139)) (node (lf 828750302635262088) (lf 5436416071) (lf 66527500754985) (lf 9664225296)) (node (lf 88859811120682653817520134) (lf 53331750412361) (lf 1099011914909499570) (lf 16241279011))) (node (node (node (lf 95118293082253) (lf 15436914790) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 118211661586583) (lf 3277107)) (node (lf 7748434236364146507923) (lf 1116994424628740248) (lf 6376054863) (lf 3211625)) (node (lf 121506572230805) (lf 6107553867) (lf 9150666052579048063144) (lf 12483493912)) (node (lf 7046766631) (lf 123709085573325) (lf 1693419988130267192) (lf 136351119769646)))) (node (node (node (node (lf 4764852231) (lf 15436562534) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 50033618231379) (lf 3187075)) (node (lf 43433863536647) (lf 8929061900174174208146) (lf 53332287234073) (lf 3260741)) (node (lf 3691175943) (lf 1876169) (lf 1876069) (lf 3342709)) (node (lf 319523) (lf 15906480331) (lf 62129722695729) (lf 14631010394))) (node (node (node (lf 92919001325703) (lf 13825253454) (lf 92919001325703) (lf 92919001325703)) (lf 25841409253391) (lf 120410953375891) (lf 3522841)) (node (lf 97317584773263) (lf 1396146124410372118) (lf 14832853195) (lf 3277139)) (node (lf 48932092846103) (lf 118211393167559) (lf 128108608413863) (lf 3408255)) (node (lf 1482925) (lf 12322848423038629232654) (lf 64329148555347) (lf 14362001443))) (node (node (node (lf 13624254603) (lf 15369715802) (lf 13624254603) (lf 13624254603)) (lf 3288719377) (lf 14295916693) (lf 3162407)) (node (lf 5570256915) (lf 8120639529) (lf 121510733389981) (lf 3490145)) (node (lf 1270064574753816586) (lf 7047094345) (lf 108807751456828358694338600) (lf 123154966773776)) (node (lf 127005875314855) (lf 53331750412305) (lf 7852679253) (lf 100067235512366))) (node (node (node (lf 918828891648401546) (lf 16242221170) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080961229026328720) (lf 118211594469526) (lf 3424567)) (node (lf 99516339626131) (lf 12550824107) (lf 53332555800657) (lf 3391851)) (node (lf 990879889489084556) (lf 99739700883462732043010058) (lf 7315677259) (lf 119856968712216)) (node (lf 7046897705) (lf 132505178595529) (lf 136905574121656) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 12416589993) (lf 132506252353741) (lf 1990875)) (node (node (lf 43431850270731) (lf 136354877866086) (lf 43431850270731) (lf 43431850270731)) (lf 1378131176212152338) (lf 48934106603545) (lf 3277113)) (node (lf 954862087250813074) (lf 21475295280) (lf 123709890896033) (lf 3441009)) (node (lf 157236471185422) (lf 119860459298954) (lf 199018852991018) (lf 131951596797976))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 837764100167843978) (lf 63227757748243) (lf 3293443)) (node (lf 96216999387271) (lf 16443187381) (lf 52233044189259) (lf 3293511)) (node (lf 100615582834823) (lf 1630279) (lf 1876195) (lf 3449251)) (node (lf 1400995) (lf 14832738445) (lf 1657386792527724592) (lf 16241623154))) (node (node (node (lf 900812294115631238) (lf 136353267253326) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510375) (lf 1089990970819895442) (lf 3408159)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 53332555817045) (lf 3490135)) (node (lf 101715631349911) (lf 118211393151111) (lf 127558852591782) (lf 83572547584016)) (node (lf 30239724216359) (lf 114363102478478) (lf 1666395641519685682) (lf 15033720928))) (node (node (node (lf 13624369291) (lf 15033213024) (lf 13624369291) (lf 13624369291)) (lf 7583703057) (lf 48934106587207) (lf 3359023)) (node (lf 14161191059) (lf 101717107875993) (lf 6510338139) (lf 3342691)) (node (lf 120409073885339) (lf 15638077641) (lf 136904835915977) (lf 133050571571216)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 1117027414004498644) (lf 119858445107246)))) (node (node (node (node (lf 1335435) (lf 1523779) (lf 1335435) (lf 1335435)) (lf 15637881001) (lf 123709085524113) (lf 7852630109)) (node (lf 5301739535) (lf 133602945179827) (lf 66526426882121) (lf 3473729)) (node (lf 47830433718291) (lf 811075) (lf 123709823778976) (lf 3539313)) (node (lf 123705863938193) (lf 6241755211) (lf 893005) (lf 1335452))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 102158438020455122562727954) (lf 3482023)) (node (lf 113811198697607) (lf 31339772796967) (lf 12765570287955625001034) (lf 3457359)) (node (lf 118209782145159) (lf 56630687948871) (lf 1892455) (lf 3375485)) (node (lf 160535408869410) (lf 44535523139655) (lf 132506789224625) (lf 12214255651))) (node (node (node (lf 2885804043) (lf 15369683030) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 6241820755) (lf 3522847)) (node (lf 7674638256168252833928) (lf 100617260679318) (lf 6241869901) (lf 3359067)) (node (lf 828750302635278484) (lf 1035941177416278150) (lf 62129454243913) (lf 95667175669776)) (node (lf 56628003266567) (lf 53331750412365) (lf 134706483716307) (lf 15436374118))) (node (node (node (lf 95117487743115) (lf 133055940280416) (lf 95117487743115) (lf 95117487743115)) (lf 97318524493969) (lf 12617996333166656897046) (lf 3211569)) (node (lf 12013756563) (lf 136901614182553) (lf 6376087639) (lf 3457383)) (node (lf 981886983818403986) (lf 1663051) (lf 132506789159081) (lf 10939990040)) (node (lf 1384489) (lf 101553901350691461298487368) (lf 66528305946681) (lf 126455514972206)))) (node (node (node (node (lf 1006706695) (lf 15033909344) (lf 1006706695) (lf 1006706695)) (lf 3154468875) (lf 8855378520966094717072) (lf 208914994790492)) (node (lf 43433863536651) (lf 133602945163411) (lf 53332287332377) (lf 3178821)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 123156108116112) (lf 6241755149) (lf 131957302001836) (lf 1278019))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 133605361361107) (lf 3244303)) (node (lf 10035389090457605734408) (lf 1396146674501828646) (lf 121510733439179) (lf 3244369)) (node (lf 963870386017198214) (lf 98530627489893313900199942) (lf 1612345848116297766) (lf 3539325)) (node (lf 1417385) (lf 12322848423588720623686) (lf 132506722107568) (lf 1335363))) (node (node (node (lf 5033517067) (lf 136353804124246) (lf 5033517067) (lf 5033517067)) (lf 96218677297294) (lf 7852499029) (lf 3260709)) (node (lf 3422740499) (lf 8120639543) (lf 123709890977997) (lf 3318163)) (node (lf 1269787) (lf 5973286983) (lf 66528037642313) (lf 113259361976336)) (node (lf 100617059377319) (lf 62127843434569) (lf 2007157) (lf 16241680498))) (node (node (node (lf 112710479126669) (lf 16107044965) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 14430126278) (lf 3309875)) (node (lf 86321931657363) (lf 1116994424628641944) (lf 778327) (lf 3309929)) (node (lf 720662262378037388) (lf 50033081278475) (lf 8855486620552901755048) (lf 10201096216)) (node (lf 3825606697) (lf 132505178595533) (lf 1693419988130136120) (lf 12483739702)))) (node (node (node (node (lf 2617434119) (lf 16107651184) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 63227757764691) (lf 3195139)) (node (lf 5301985295) (lf 12416622771) (lf 66526963769369) (lf 3293509)) (node (lf 5838659591) (lf 1745101) (lf 827491) (lf 3252619)) (node (lf 352291) (lf 13758980237) (lf 62129722499121) (lf 15033663584))) (node (node (node (lf 92919001391241) (lf 15369617486) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417126) (lf 133605092909203) (lf 3244315)) (node (lf 114910844559501) (lf 101717107957927) (lf 14698569931) (lf 3342675)) (node (lf 48932092846089) (lf 127007486189767) (lf 127558852821190) (lf 3441023)) (node (lf 1876141) (lf 114912858300615) (lf 64329148424243) (lf 14362632278))) (node (node (node (lf 10403045515) (lf 126458467762266) (lf 10403045515) (lf 10403045515)) (lf 7583703087) (lf 16443482325) (lf 3162411)) (node (lf 5570453523) (lf 8120639513) (lf 123709890928797) (lf 3514795)) (node (lf 102814874558611) (lf 7047159881) (lf 108807751488355205353373736) (lf 9664503824)) (node (lf 100617059360903) (lf 62127843434513) (lf 13724918087124272316500) (lf 12483674158))) (node (node (node (lf 918828892453707914) (lf 16643981413) (lf 918828892453707914) (lf 918828892453707914)) (lf 1080961229026295952) (lf 14430027926) (lf 3473719)) (node (lf 99516339658901) (lf 12550824091) (lf 12986944728738600517712) (lf 3457387)) (node (lf 990878240020267148) (lf 120410416455883) (lf 7315677227) (lf 123155503644696)) (node (lf 11879653543) (lf 114912858284177) (lf 16712106168) (lf 119858981978166))))) (node (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 123709085556881) (lf 1990843)) (node (node (lf 1140973575) (lf 133057014022256) (lf 1140973575) (lf 1140973575)) (lf 1378164161560985618) (lf 53332287348809) (lf 3350935)) (node (lf 954862087519248530) (lf 581699) (lf 15101296848) (lf 3457393)) (node (lf 1288081172219478030) (lf 119860593516682) (lf 199018181902378) (lf 133051108442136))) (node (node (node (lf 11208302727) (lf 14630469699) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 63228026183699) (lf 3326211)) (node (lf 113809185431687) (lf 16443154581) (lf 51133398278171) (lf 3342663)) (node (lf 118207768879239) (lf 47834058006599) (lf 1908965) (lf 3539321)) (node (lf 1466531) (lf 15906480269) (lf 1657386792259289136) (lf 16644276344))) (node (node (node (lf 900812294652502150) (lf 119861129461846) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510351) (lf 1089990970954113170) (lf 3440927)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 53332555817037) (lf 3539287)) (node (lf 101715094462601) (lf 127007486173319) (lf 127008761233574) (lf 10470162448)) (node (lf 56628003282983) (lf 114363102445710) (lf 1666395090623021106) (lf 1876003))) (node (node (node (lf 13624500363) (lf 15369764960) (lf 13624500363) (lf 13624500363)) (lf 11216124826914795094032) (lf 48934106488855) (lf 3440943)) (node (lf 10403111059) (lf 136901614297257) (lf 6510338135) (lf 3359079)) (node (lf 120409073868947) (lf 14027399305) (lf 136904835915945) (lf 136349106503696)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 1103514964915290292) (lf 123156980039726)))) (node (node (node (node (lf 1335443) (lf 13825949774) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 132505178546321) (lf 958573)) (node (lf 43433863553039) (lf 102816485367955) (lf 48934106505241) (lf 3506497)) (node (lf 1677910023) (lf 630857) (lf 15101198496) (lf 3359091)) (node (lf 123705863905425) (lf 6241787981) (lf 7584194637) (lf 11678220334))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 120410953392339) (lf 3514795)) (node (lf 783705509597364358) (lf 31339772796951) (lf 12765570287955625000986) (lf 3490127)) (node (lf 819738705199775878) (lf 47834057990151) (lf 57731273482311) (lf 3391869)) (node (lf 1384611) (lf 44535523139599) (lf 132506990739664) (lf 12215148598))) (node (node (node (lf 5033287691) (lf 126458199326806) (lf 5033287691) (lf 5033287691)) (lf 96768768688294) (lf 7852433491) (lf 3178789)) (node (lf 1204243) (lf 1515577) (lf 6510321749) (lf 3391835)) (node (lf 828746454143238280) (lf 1035945575462789254) (lf 62129454243881) (lf 100065222246416)) (node (lf 56628540137479) (lf 62127843434573) (lf 134706483585203) (lf 16107044899))) (node (node (node (lf 112709673787531) (lf 136354475212896) (lf 112709673787531) (lf 112709673787531)) (lf 132503030849705) (lf 12617996333166656798742) (lf 3244337)) (node (lf 14161240211) (lf 833265998702641304) (lf 6376087631) (lf 3539303)) (node (lf 981886983818403978) (lf 50033081294923) (lf 136904835670185) (lf 95667712540696)) (node (lf 3288670247) (lf 101553310987325458780586000) (lf 66527500640313) (lf 131953073193006)))) (node (node (node (node (lf 1543626759) (lf 1523813) (lf 1543626759) (lf 1543626759)) (lf 1342097980609806346) (lf 8855446076609772716176) (lf 3129438)) (node (lf 3154239495) (lf 6863008549520194945170) (lf 66526426865689) (lf 3195205)) (node (lf 3691175955) (lf 1679561) (lf 126459139874978) (lf 3539315)) (node (lf 123156108083344) (lf 14027432139) (lf 130307430383788) (lf 13825704014))) (node (node (node (lf 7305658333200028598407) (lf 119860592590926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 133604958691475) (lf 3490065)) (node (lf 79724190736521) (lf 1396146674501828630) (lf 14832853203) (lf 3260753)) (node (lf 963870385950048390) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3359103)) (node (lf 1482921) (lf 12322848423588720623630) (lf 1085497268139327664) (lf 13825064995))) (node (node (node (lf 9597722763) (lf 123159932829786) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 14832804051) (lf 3309861)) (node (lf 5570224147) (lf 66524279136297) (lf 123709890977949) (lf 3375457)) (node (lf 6107127827) (lf 7047028807) (lf 66528037642281) (lf 117657408552976)) (node (lf 127005338443943) (lf 44535523123217) (lf 8121131123) (lf 16643981347))) (node (node (node (lf 112711552868493) (lf 16108003440) (lf 112711552868493) (lf 112711552868493)) (lf 797232803100295312) (lf 118211594469526) (lf 3326259)) (node (lf 99516071190675) (lf 1116994424494424216) (lf 778319) (lf 3342697)) (node (lf 8117288054694580748428) (lf 5302214667) (lf 9150634525732254580904) (lf 113259898847256)) (node (lf 3288670217) (lf 114912858316945) (lf 1693419987324829752) (lf 12214362166)))) (node (node (node (node (lf 4764917767) (lf 16241868914) (lf 4764917767) (lf 4764917767)) (lf 102816082649227) (lf 63228026200147) (lf 3227907)) (node (lf 81605370723237347941498886) (lf 12148170901) (lf 66526426767385) (lf 3342661)) (node (lf 5838921751) (lf 1876173) (lf 860261) (lf 3375481)) (node (lf 417827) (lf 14832771277) (lf 62129454063665) (lf 1278053))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417102) (lf 1089990970954121427) (lf 3293467)) (node (lf 114910844559497) (lf 101717107957911) (lf 14698504347) (lf 3359063)) (node (lf 10330573028832560988180) (lf 113812943986823) (lf 127558852821158) (lf 3473791)) (node (lf 1876149) (lf 114912858267791) (lf 63228563054643) (lf 14630469667))) (node (node (node (lf 11476787339) (lf 131956025983066) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 14832803989) (lf 3244331)) (node (lf 10134659219) (lf 11511308765289750265880) (lf 123709890863261) (lf 3539297)) (node (lf 120407060603027) (lf 14027399367) (lf 136905372803303) (lf 15369109520)) (node (lf 127005875364007) (lf 62128917192781) (lf 136905641320661) (lf 11677491246))) (node (node (node (lf 918828892453732493) (lf 16644874360) (lf 918828892453732493) (lf 918828892453732493)) (lf 1080961228892078224) (lf 118211594469526) (lf 3506487)) (node (lf 117108525703317) (lf 12550758555) (lf 1585320401457348696) (lf 3285391)) (node (lf 1812127759) (lf 113813212455051) (lf 6644391979) (lf 10201374744)) (node (lf 12416524455) (lf 132506252353743) (lf 136905574121656) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3221cc43908e9 0xed2446c26504ba 0x14ca447c3d909d2 0x14d2448c307061a) (w 0xf12449c19b0342 0x14ca44ac3c906be 0x22c11f4897864a 0x226e39c86e69133)) (q (w 0x1a24321c7390c85 0x1bac3928666913b 0x21a42a5886e8ccf 0x228624e8782913f) (w 0x2224435849d0f09 0x2a41fb83c49147 0x1a463188690914b 0x228443448a7860a))) (q (q (w 0x18bc34748a1910a 0x1c8a454c64b060a 0x1c9438248ab8e4a 0x1ce433247238e46) (w 0x22b627585028ccb 0x1b5a457c54b0be1 0x22ce0c288b18c86 0x18bc45ac7410c2d)) (q (w 0x61445cc64b116f 0x18cc39b86169177 0x1b5a45fc71f117b 0x1ce439b48c18e72) (w 0x231630b88c38dae 0x226c38f48c78a06 0x23262a588af0a66 0x232e44083eb0ec1)))) (q (q (q (w 0x6b434e86d50cad 0x22fc2fa48cd862a 0x234631686ec919f 0x7fc16448d38a72) (w 0x235e45f88ae91ab 0x15e246cc71f0be5 0xac1e348db8406 0x237e39c870091bb)) (q (w 0x185c2d388e18e6e 0xc5c1c248e38a96 0xfdc1fe832291cb 0x1936318864c91cf) (w 0x8f231bc6dd0c6d 0x97418248e98396 0x185c318874291d7 0x19a4384864891db))) (q (q (w 0x23c619283c691df 0x23ce29c81c30599 0x215a47ac3eb0a05 0x231a47bc4eb09e2) (w 0x204440a88210912 0x23ee2f785a691f3 0x1b5c38083050a06 0xd0c42e48fd8d12)) (q (w 0x1ca433848ff908e 0x240616a82b48ce3 0x240e1b0853b0aed 0x1684373c8df0dcd) (w 0x17dc39185a2920b 0xc8a391c58b0a96 0x241e1af834d07ea 0xa5a484c1110309))))) (q (q (q (q (w 0x1c7434c4297853a 0x24360ef853e9217 0x143a487c55f0c01 0x1ef4008491187fe) (w 0x18ce319872c9227 0x1a3c48ac6dd0db5 0x246638486ac922f 0x1aba48dc40b0a1d)) (q (w 0x18ac33d46af8dba 0x19ee45885008c57 0x22c60af81630021 0x204a366c7390d99) (w 0x42458c7b31162 0x5740b087c18f82 0x42458c8b102ca 0x1ecc00847c58f8a))) (q (q (w 0x24761fc83228f67 0x247248fc3430781 0x1cf430b491d89aa 0x23b647686808e7b) (w 0x5b2490c62d0cd1 0xc8a0b6c16f0016 0x13d441a416f87e6 0x1ce433c492389ee)) (q (w 0x249615c86890cf3 0x1b0a33fc62f0cfd 0x249e32386c38e4a 0x191a35fc7390d7d) (w 0x39c09b49298c56 0x1ebe3d780109257 0x185c33487090e7d 0x19aa496c2410cd3)))) (q (q (q (w 0xb5442a46318c62 0x77c166466b8ff6 0x1fec244880a925f 0x1cc439749318ffe) (w 0x18be317864a9267 0x192e3ff82d510dd 0x6b4341872b0ca1 0x24de17482c8926b)) (q (w 0x195414386230ce5 0x21343de81c08c47 0x1ef634a83148cab 0x18a60d686290cb1) (w 0x139e40a84e71021 0xb3232cc43b08f1 0x1aaa49cc1a3034e 0x1cc4367493b8e72))) (q (q (w 0x192249ec6c10d9f 0x184057493f9232 0x21324a0c3c70782 0x5b4034494389ea) (w 0x211a0b6c39909aa 0x15124a2c4f509e2 0x77c12a494783be 0xf141a780671293)) (q (w 0x93a4a5c0ab078e 0xffc13585b30452 0x253e2788862929b 0x21124a8c54b0a6d) (w 0x22a40c2495389ee 0x21f449a82de92ab 0x1eae3d58010926b 0x41a49cc9390021)))))) (q (q (q (q (q (w 0x5ce070845f02e6 0x41a3dcc7b90021 0x87c1284107853e 0x6124acc0ab12af) (w 0x16d2477c24111de 0x10cc23c4907920e 0x79e0d181e692b7 0x16cc2d883650aed)) (q (w 0xa842e5829a92bb 0x1d0636e87408b97 0x257e293852b0bf5 0x258609082910591) (w 0x1fca4b1c62d0e0d 0x105a4b2c7e30912 0x1be24b3c319063a 0x25a638f86f98e72))) (q (q (w 0xbca4b5c347078d 0xc12179c2f5036e 0x1c9438942f584b6 0xf241cb83848e27) (w 0x1ce4387496d878e 0x25be1a283c68e73 0x1c3a4b8c7390e01 0x1c7c2fb46338c66)) (q (w 0x25ce1e583c68e1f 0x1c824bac5290b2d 0x1c862f986151266 0x193c4bbc7290c31) (w 0x8544bcc1ad0006 0x25f6398871092f7 0x1ba24bfc2570b65 0x1602388c7110e62)))) (q (q (q (w 0xa04162498186da 0x186400149838386 0xd7c1a746198c36 0x1c0e49987028c37) (w 0x17124c2c033078d 0x186c1e249878bae 0x89c112461b8792 0xb4c16a87889313)) (q (w 0x26361fd83229317 0x19f24c7c1cb0a71 0xb54182467d8c5a 0x1c3e2a5870e9323) (w 0x1a32355c8df0d55 0xc14316c7070c5a 0x11de09184768d1b 0x94237ec7090df9))) (q (q (w 0x19f4376470783fa 0x1bb639886fa8cfb 0xf1a37dc4590885 0x16242d748df87f6) (w 0x1a5439486b89327 0x2476269891c8d73 0x141a4cac50b0a1e 0x95c129499787fe)) (q (w 0x1fbc12d87629333 0x2676119825d1337 0xb224cdc88d1335 0xcec23e499f8502) (w 0x268e01683c69343 0x1baa4d2c58b0b49 0x23540f346eb8e4a 0x23561a183c88e4b))))) (q (q (q (q (w 0xc8a4d3c05d0789 0xd41e149a989aa 0xcec1e049ab805a 0x26be01a847c935b) (w 0x15da4d8c1bb04fd 0x26ce2d785b30412 0xbda4dac2810599 0x115c19149b7836a)) (q (w 0x180415285e69373 0x134c4d449bb8bf2 0x26f624885f49353 0x9ee13e81b504f5) (w 0x15d213ec5490c01 0x26fe2fc85fd041a 0x5ba4e0c6fd0b09 0x248411f416f87f2))) (q (q (w 0x27161ff83c09387 0xb324e3c1ff03cd 0x1db400847258e4a 0xc4bb86948edb) (w 0x6bc0084695862a 0x25de2058322835f 0xb324e4c3650645 0xe7c28549cb8526)) (q (w 0x149428b49cd8a1e 0x6e402083228a2f 0x273e03283c88083 0x17f2385c6dd0e15) (w 0x1d3a4e8c5f9041a 0x27563ed89d38116 0x266a311c6230359 0x6024ebc25704a2)))) (q (q (q (w 0xb224ecc4f50226 0x175c46749db8516 0x277e46284fe93bb 0x12b44f0c6cf0e75) (w 0x139426489e38c2e 0xdbc1ba869493cb 0xd941af854486eb 0xadc494818493cf)) (q (w 0x142c0c684149253 0x27a618e83190a0e 0x16022cbc3a30b2d 0xd8c02349eb8b16) (w 0x27be10589ed8052 0x1ad24f8c55f0b69 0xfbe1f783151216 0x242e211841b0d29))) (q (q (w 0x17dc12b85490b69 0x25da4f9c2dd060a 0x8b42cb4977880a 0x7024fac5b50b5e) (w 0x7840eb80110436 0x27e61a1847e93ef 0x9524fdc4c90961 0x1944d347078e0e)) (q (w 0x1cee39d8616934f 0x1b6a45bc8b70da5 0xf942d046db8e16 0x23b415b470b8a9a) (w 0x19fe33f86c491db 0x1c2439fc73f0c2d 0x1c261dd86ad8d5a 0x22ea4fec8b90301))))))) (q (q (q (q (q (q (w 0x249c0c249ff811a 0xf642d04a0188da 0x76c2b1853e9407 0x281e1e98502940b) (w 0x1d0630b87410d89 0x1cc439d4a0988de 0x1cc630a872f8e5e 0x282e0ec82e50595)) (q (w 0xc52506c4c913bd 0xf2c280469f8d3e 0x14ca508c6d7141f 0x230427e4905920a) (w 0x1b7436247378e6e 0x230608f8a088d8b 0x11e2340c6930d01 0x17fa504c4750066))) (q (q (w 0xbc1e04a1385d2 0xac1e44a15878a 0x28661ff8a14942f 0x11d250dc6810575) (w 0xd3a50eca09069a 0x79a50fc3c1142a 0x288616382c90062 0x141a511c11f0301)) (q (w 0x185a512c3a30742 0x152c29948e191c2 0x14fc0ff8600944f 0x76c29f4a298ace) (w 0x1a6634c83149457 0x1c0e2d087030c29 0x14f429f80350695 0x28be1a38546945b)))) (q (q (q (w 0x236e29e88db0a8d 0x1402518c55f0bf1 0xc9423d4a338dae 0x28d6101857488f7) (w 0xf74286818d0e99 0x1a7418a4a378796 0x28e627886168d3b 0x14cc29c81f30ab9)) (q (w 0x11e4091876e83e7 0x1cdc30b4a3b893a 0x1ae635c83148e6f 0xada369c6dd0da5) (w 0x1ec0be4a3d823e 0x28e44618500947f 0x231428048c38992 0x185c4f084ae918b))) (q (q (w 0x28e619683b493c3 0x17c2520c32d111d 0xd0c23a4a438a92 0x291e2af85ae948b) (w 0xee2524c08d0305 0xb4c1824a4b864a 0xb2401882c6949b 0x1d36046874c949f)) (q (w 0x145a083c0e3020d 0x69c14d45178352 0x7960d181e48537 0x17920f5c1a303d5) (w 0x14ac2f345e58a56 0x14660d485188bcf 0x88214cc1a70531 0x6941124221834a))))) (q (q (q (q (w 0x88e0d28222844b 0x240a0f4c1a303d1 0x149c2b949038a4e 0x15c629385708ae7) (w 0x15e22bac5270ae9 0x14a42c945798a4e 0x165629485948b27 0xa5a2bbc5270aed)) (q (w 0x69c2e54297834e 0x26260d289888b97 0xce22acc51f0ab1 0xc241bd4339860e) (w 0x156e28f855a86f7 0x17722aec51f0ab9 0x67c14345dd8a46 0xa160cf8284850f))) (q (q (w 0x10a2216c30b0859 0xc2c21544298616 0x85e0ce82168857 0x7420e9c19b03a5) (w 0xc1c19b41d18336 0xcd61838334866f 0x242228ac1a10a29 0x48c4ad490989d6)) (q (w 0x282e0928a0a94a3 0x24d24fdc4e513f5 0x13744f449358fae 0x27de0d289f693d3) (w 0x25ea0b6c4df02d9 0xc241ba497b833a 0x28362728a0c86eb 0x230a485c30b1215)))) (q (q (q (w 0x189400148c389d6 0x189e31380028c4b 0xa30ec61d0005 0x1884001461f8c3e) (w 0x188632781ac8007 0x6b2327c6510359 0x195c0d646518ca6 0x194e34b8314835b)) (q (w 0x185a18ac69b0629 0x1b7431c46178e86 0x18ee349863a8c73 0x1a8232bc7290dc1) (w 0x1ca432d46938e52 0x1976394865c8cb7 0x187234bc72b0d51 0x1cac327461d8e56))) (q (q (w 0x194e39586528c9f 0x194230fc71d0c3d 0x1c7434c46518e3a 0x1a6e37f86b68d33) (w 0xc52001c6ff0005 0x1b5431f43158dfe 0x1a8636a86a48c7f 0x1a72312c6d50c49)) (q (w 0x1a1c320469d8daa 0x198e34386628c83 0x189a33bc6870ced 0x68c00846278d0e) (w 0x6ce0d980108347 0x420d4c1a90021 0x69400841998332 0x69e0d38010834b)))))) (q (q (q (q (q (w 0x420d8c1b10021 0x1f2400846878f6a 0x1aa63e680108d4b 0x4235bc7d50021) (w 0x1e3400846d58fa2 0x1b863ec80108dbb 0x702008c74b0021 0x340e040098012)) (q (w 0x3e00781c0801b 0x70628e830d0a29 0x240a28ac5250a31 0x13d451145198406) (w 0x5b61d2816c8dff 0x230238ec0051295 0x139c47c472989ea 0x1234241869c89cf))) (q (q (w 0x1d0e19283c08e57 0x12cc238817f0775 0x1cfc36786c31232 0x28e23a5c73b0e7a) (w 0x162c2d0478d86e6 0x1f261e585068f6b 0x8b40da85770b69 0x1f464d987cd92ea)) (q (w 0x17ca3eac6070fb9 0x1c7c2d187d98606 0x230639f88bd12c6 0x69a47cc02703cd) (w 0x1e3a481c00d0012 0x252e202850709be 0x2332511c3a30b65 0xb741824a3986b2)))) (q (q (q (w 0x15442a988cc94a7 0x1c075872494ab 0x296645e868894af 0x19d252dc8e10b49) (w 0xdf450f4a5d8c4a 0x298634082b694bf 0x298e1dd893f0305 0xe12532c2650b49)) (q (w 0xf1c1e08a6780c2 0x16d4116897494d3 0x1bf439f4a6b8b5e 0x1692536c7ef13d6) (w 0x29be1e58401111a 0x61408e81190c4d 0x29ce2ef8a3094e3 0xf2c208874d076d))) (q (q (w 0x238647085a08e9b 0x1e3a53aca590609 0x1ab41db4a37946e 0x29de0c6850c8d5b) (w 0x1eaa53cc6270d79 0x29ee006800f0012 0x296a53ec58b0fdd 0x13c43f24a5b8b16)) (q (w 0x22419883b894ff 0x2a0e21383749503 0x1cbc542c58b0c29 0x2a1e2eb87ef0e5f) (w 0x12b42e0857b0c29 0x24641dd457b9266 0xc8c26e878e9513 0xd3c1e34a8b8fd6))))) (q (q (q (q (w 0xe14546c061000a 0x2a46084847c951f 0x1562549c02d0345 0x1eaa54ac64f0de6) (w 0x25a44f54a9780c2 0x25a62eb8513115e 0x292254cc42f1439 0x1abc3a648b99172)) (q (w 0x162c537474d916a 0x2332537c8bd0e02 0xa042e14a9b8b1e 0x2a7e08988ba953b) (w 0x1fac19189e90f1d 0x189c35383369543 0x2a962af8a2c9547 0x17f2553c41908f1))) (q (q (w 0xdcc3a64aa98baa 0x2a2c28387e11542 0x29be53787ee8e9b 0x18b6182862d0b4d) (w 0x141c3a6899714dd 0xcb4299474d9516 0x2a2e30487dc94df 0x1d363a68aa18fca)) (q (w 0x1d363a68a8b14fd 0x3c452b4a8b939a 0x2234529876e94af 0x1a44529c18d0316) (w 0x1fba555c6170f1e 0x1d345458aab1296 0x15242d7494b8fe6 0x278e1b989e29517)))) (q (q (q (w 0x10aa53dc7eb14f5 0xeb427e46b98d72 0x1b3c48a846b095a 0x1cf439d88b50d86) (w 0x2ab600d83389557 0x1cda557c1c30a7d 0x7ec2ac473787b2 0x29ee1398a7a9563)) (q (w 0x1324559c5d71509 0x2ad63f9873b1266 0x2ade192841908e9 0x3ac2224ab9895a) (w 0x14f255dc47d08ea 0x2afe1a08abd8ac2 0x5641dd80990c4d 0x1ea43ef8475064a))) (q (q (w 0x1b4c1b984b10d5e 0x278c2138419116a 0x124c46283cd0d3e 0x1f7c3f489650932) (w 0x15244c94ac18fe6 0x22ac2eb85f10c2a 0xf2c39d89330e7a 0x2b0445a891509fa)) (q (w 0x264e55a87ef0fe6 0x79255ac5110b85 0x13244c94ac18252 0x2b0e1a0853c9327) (w 0xc540ab86bb0855 0x231436783cd0962 0x1fa41b989e30e76 0x126424484930fbe)))))))) (q (q (q (q (q (q (q (w 0xd841af85ae958b 0x1fcc4c98ac4958f 0x2b2612b8304958b 0x2ab61db8aad0769) (w 0x185239bcac50e6d 0xf3435c8589089e 0x12c427e80db07a6 0x22d43678933122a)) (q (w 0x1fa41b989e30e76 0x17c2565c4630fbe 0xf3435c844f1516 0x13f406d83cb07a6) (w 0x22ac36789150962 0x278c39e873b116a 0x1fa42318acb06e6 0x2b144c987f30fbe))) (q (q (w 0xeea227c7370fde 0x1cde197846f002e 0xeec2c3832d0381 0x1cdc30c804b00a2) (w 0xf3434e87bd0dc6 0x245425884fd07a6 0x1b0c36786ed0d5e 0xdcc39e873b116a)) (q (w 0x1f8c55584230836 0x1ea43ef87e9089e 0x113e2648ac51326 0xed239bc12908f9) (w 0x189a4c9c38f071a 0xee41da804f002e 0x2b16192853c9557 0x11ac23780d70859)))) (q (q (q (w 0x17c455885f4885b 0x2ad61408ab49563 0x10a2565c3d9118d 0x10a62e185c101ba) (w 0x1eaa566c39d0189 0x4240c04acf8876 0x113e2278aa095a3 0x1602569c32508f9)) (q (w 0x1bda56ac393071a 0x37453c4ad78c52 0x73c2e085c30852 0x14cc29c80490bd6) (w 0x4a419287ab0fb6 0x28ec23c84751412 0x124c24487a90fbe 0x53a214c49d0ede))) (q (q (w 0xd8429f47db820e 0x2a2c2994a3b8a8e 0x2a2e12b80ca94f3 0x60256cc34908f9) (w 0x1a24182467b8cf6 0x49c09187aa95b7 0x2b764bb85068f57 0x16da56fc11d08e1)) (q (w 0x135c3c74ae18b12 0x2b96196846a95c7 0x1682529ca530f1d 0x10143a64ae78b1e) (w 0x142a202c5070816 0x1a4420287ef14a6 0x1fcc22787e70c2e 0x113c3f38ae3080b))))) (q (q (q (q (w 0xc641af8aba94a7 0x2ba648d894a95c7 0x2bae18c83411575 0x185412b854915c1) (w 0x22ac49983050be6 0x185c39e873b0d22 0x138c0c5876f05ba 0x14144a583170632)) (q (w 0x175c22787e715d2 0x2a1c26187f30fe2 0x1fc452984050986 0x29aa202c7d50fe6) (w 0x2a9a227c3170ac2 0xa4c163494b8212 0x136c26c832294a7 0x136e2ea85fa89b3))) (q (q (w 0x14fc29e803503c9 0xb2c14e829a950f 0x2b242db4ae1859a 0x2bb6167830495d3) (w 0x16bc1028a7b0825 0x46423844138b62 0x15a41914a7b884a 0x2bc623285c095df)) (q (w 0x2b0a579c5650a79 0x4b456c4ac38aca 0x2bde22e89ba95eb 0x26ea57cc55f1462) (w 0x11d257dc3190ad2 0xd944dd4acf959e 0x197410b4afd8632 0x170257fc6210cbb)))) (q (q (q (w 0x144c580c73d0e26 0x2c1604689549607 0x17f2583c2910599 0xb9c3004b0985c6) (w 0x2c3601e81509617 0x2c3e18c831d0e99 0x2c461cb83990a0d 0x2c4e2ba81b70bcd)) (q (w 0xf642c585bb0e05 0x278c1b987ef14da 0x1c0e3f88aa10992 0xca4028858d0d29) (w 0x14cc2c385810662 0x1c0c2af87ed0a26 0x1b4c37586ed13f6 0x1cf439d841f084e))) (q (q (w 0x1f7c3f489e3116a 0xdcc3f884050f52 0x1c0e2a48aa10992 0x16242c584130fdd) (w 0xc742ea85e30c2a 0x26ec2fc86010632 0xeac3f588bd0e5a 0x1c0c55084c9080a)) (q (w 0x130c51b44138fce 0x278c2dd86148e07 0x1c0439685a10e06 0xdcc3f888bd14da) (w 0x1fbc2c584131542 0x1fac4dd85490abe 0x10162098b0f080a 0xc941968abb0fc5)))))) (q (q (q (q (q (w 0x25dc2c0858914f2 0x1cec53686eb0dda 0x10143f685130e7a 0xdcc3f884a30fd6) (w 0x10162098b0f1542 0x2b92209c41f1505 0x16ca2ddc7410842 0x178458447038796)) (q (w 0x28de5148a868e83 0x140a536c2e90bf9 0x29e6174876f0916 0x1012541c3d90f69) (w 0x15a453544058faa 0x1d0e1b6874295cb 0x14ca584c3430a79 0xc943f68b158a26))) (q (q (w 0x2c661e0891f162f 0x10645228b1708e9 0x2c641b689e5162f 0x1bac2a484050fc2) (w 0x17f258dc7f10e7a 0x193c3364b1d8bc6 0x237423e466d84ce 0x16bc53e48dd868a)) (q (w 0x22f439686150b12 0x2c6e58d85f90baa 0x2c641b68b170959 0x22f45088b1a962f) (w 0x157c0f34a118fce 0x2045384b1b8ad6 0x1f843d487df078a 0x1ed43f74b1f880a)))) (q (q (q (w 0x28da590c5490abe 0x29e6590860114f2 0x18642a483330a65 0x171c2ea80d90bf2) (w 0x1fb2590c5130b82 0x2c7c1e58b2114f2 0x14541b887bd0d3e 0x121c3d487df0fd2)) (q (w 0x22f438086d70902 0x1cf438986eb0c5e 0x12bc029836d13be 0x108445a86d3095a) (w 0x1cc0ba4b1f8fe2 0x284458f87e29643 0x283c58c4a118fce 0x152436b86eb06fa))) (q (q (w 0x2c2445e873d0646 0x291421785151586 0x1f843f887eb0fc6 0xba451b4ac3880a) (w 0x98c3144a378c02 0x168c591c69f163f 0x157c3f7858b07be 0x122c3b78a370a92)) (q (w 0x1f7c3f484870902 0x1b5c3808a790f52 0x2b0c28a89df117a 0x1ea650887e50fce) (w 0xc7430a8a6b14f9 0x1fac2fc89bb0baa 0xe041928ace8fd3 0x23742898b190a66))))) (q (q (q (q (w 0x29e42a487e894f3 0x1bac28083cb0fe2 0x22f439e86d70e5a 0x1f9420287e10fc6) (w 0x277c3078af094fb 0xc941e0836d0b02 0x1f843f485490a66 0x22f43968513080a)) (q (w 0x1bb439e87130dd6 0x1fb453e87f10e76 0x1ea445e86d7141e 0xf1a3d4c7e71422) (w 0xd0c48f88dd152e 0xcc014814e8fd3 0x7c19b4029869e 0x11f2508c46d08d6))) (q (q (w 0x29141a187e901d6 0xc6419d8aba8fd3 0x2a5e02f83c494fb 0x127423e87ab0edd) (w 0x10143f487e08f57 0x2b0e2eb85f08fd3 0x1f9c27e86d91156 0xf2c2a487f10fe6)) (q (w 0x145458487e90f52 0x2b023f4c4050fc2 0x1eac23e876f000a 0x151c10187e9093a) (w 0x1fcc3f383431612 0x10143f085150f52 0x1fa607c80f28f57 0x1eac4b2c96513bd)))) (q (q (q (w 0x2c5a3d5c7a90fce 0x10143f087ef0a96 0x1cf437588b50da6 0x2b063f287f10fda) (w 0x10642558ad108f1 0x17ac2c485c10b02 0x29f45608b171366 0x1f843f587e513be)) (q (w 0x1b4c3178513080a 0x1cf438986eb116a 0x1fcc3f6873b0dda 0x17ac53c4ac18fe2) (w 0x277c21484190b82 0x10143f08ac10946 0x1cf438986eb0a26 0x283c3f887f30fda))) (q (q (w 0x10a64b288bd0dae 0x10a23f6c6530d45 0x10a63d487e70f56 0x154e2a981c90a69) (w 0x6123d4c2ad0be5 0xdb41e247ab823e 0x1a7438c85dc92cb 0x10a63ea8428941f)) (q (w 0xf023eac453141d 0x4ac23c4a7986c2 0x1f5430a4ac1887a 0x2b3e1cd85ae8fab) (w 0x2b924c6c3f51319 0x26b2568c32307f6 0x3a414b49ad87f6 0x11e42fe85d30c0e))))))) (q (q (q (q (q (q (w 0x188406c8618852f 0x2bc610285b495cb 0xd0c48f8a67078d 0x2c5e19d8a6894cf) (w 0xe6c3e64b19862e 0x2b3e5678a6a8f9b 0x26e23e6c7cd1365 0x22fc2fb49b98732)) (q (w 0x2c963398284917f 0x29aa593c55f1611 0xc941be85330a92 0x14ca594c3c7078a) (w 0x13245504b2b86b6 0x28ba214c7e70852 0xd1c2a247e783c6 0x3ac5224aa183c6))) (q (q (w 0x27e2596c34308fa 0x1c52597c0ef01ce 0xcf457947158d8a 0x2cc60fe81e495e7) (w 0xc12599c39b0781 0x1a2428185f70b3e 0x1cf445e89151156 0x10842364b35916a)) (q (w 0x2ce6210846a966f 0x143a54fca9f0fc5 0x2cf65878b3b82de 0x6343f584050fc2) (w 0x10f423a4b3f8852 0x10845004b418676 0x5bc2834a018226 0x1f842148b0f1687)))) (q (q (q (w 0x1c3a5a2c7eb080a 0x2cf4214470f917a 0x2cf63f584050fc2 0x24f6256893d08e1) (w 0x24f421086070fe1 0xcec3f181130fba 0xf141e3836d064a 0x10143f08b0f02de)) (q (w 0x1dbc214874d0fd6 0xcec46e89408fbb 0x1dbc3ee8081153e 0x1d343f28b3d0316) (w 0x2d1426184df09ae 0x1f842148b0f02de 0x1e3c59f87eb080a 0x10a625d83c0880b))) (q (q (w 0x11d23a6c1091175 0x19dc34f476f8676 0x117419147dd850a 0x1fae2a485a68fc3) (w 0x68a54fc64b0be5 0x11f259ec03101d6 0xb744054b3f868a 0x2d1e16d81ac968b)) (q (w 0x292e49d8a4b08f9 0xfde1e483f70709 0xf125a4c49d13bd 0x9643104b4b8156) (w 0x55c0ac8624969b 0x137c26e8322969f 0x6b25a9c50716a3 0x343d74b5584b2))))) (q (q (q (q (w 0x2cc25abc803001e 0x2d5a598c02d0492 0x9ac1284b578012 0x2d6e302851496b3) (w 0x9525aec0ab0791 0x9525afc70703d2 0x262412a4b61806a 0x75c29f498984a6)) (q (w 0x2d5e4018b5696c7 0x5e25b2c4010a19 0x1c8a5b3c0fb02ba 0x80c0f4472384ba) (w 0x2dae0eb824e96d3 0x2db61a280a7078d 0x17e25b7c1c30481 0x2c4c4df4af795ee))) (q (q (w 0x25c42d04b139376 0x2dc61fd83c092e3 0x2dba388c7110b81 0xa8414c4b6f8c62) (w 0x11d459e847c96e7 0x2dde28a854696eb 0x19f615c867d0a71 0x13ac47b86091029)) (q (w 0x2de62d6825091ef 0x69a492c9250609 0x6d41124b7b81d2 0x18c4c48b5f03d2) (w 0x77c1654b7d96be 0x6940d1825496ff 0xd0c0338b5e9703 0x7925c1c3c7078a)))) (q (q (q (w 0x2e1629e85470406 0x96c43584030eb5 0xd0c2a34b8784ba 0x2e2e1a18b849713) (w 0x6dc0ff829b0591 0x25e25c6cae103ce 0x17020e3c1cd038e 0x97c3a84b8f8a26)) (q (w 0x2e4e19d8b129723 0x1fb618387ed0669 0x171220bc39f082d 0x18c411e4b9592fa) (w 0x149c5848872972f 0xd0c23e4b998a4a 0x2e761bf83c49737 0x2e7e186851d12f1))) (q (q (w 0x2b825d0c36108f9 0x151a5d1cb8d005a 0x17ca5d2c02d005e 0x84c0344ba78bae) (w 0x2eae1e585a49753 0x237a5d6c3cb12c9 0xd841e348df867e 0x14fa5d7c3fb14d6)) (q (w 0x13740b74bb18abe 0x2ed62858bb38a1e 0xfb632986b307d9 0x26d2359c50b11ed) (w 0xe641c249b58386 0x2ee61b0834e976f 0x141a5ddc2310019 0x170a5dec5fd08ba)))))) (q (q (q (q (q (w 0x15a42d74bbf8a26 0x27404587549783 0x2f1619683b89787 0x22ea334c6690485) (w 0x47c2364bc7813a 0x2f2e1ec83b69793 0x19825e6c25d0b45 0x1ada330c2170c4a)) (q (w 0x2f3e43d800d0012 0x206400680090f65 0x6940d1824e97a3 0x2a4a5e9c00d0012) (w 0x2a4e128824f00ba 0x2f42525ca4b0dad 0x181c14c4bd1801e 0x3c5e94bd58602))) (q (q (w 0x12e422b844497a7 0x2f5e35583b68973 0x16d45ecc3a112e9 0xbfc12a4bdb8b62) (w 0xa7415e82f097bb 0xd1c01b4bdf83fe 0x2f8e51d834a97c3 0x2f9610281ff049d)) (q (w 0x11025f3c3250a8d 0x18242224be988ae 0xf6c1f5884097d7 0x2fbe0ee825497db) (w 0x2fc63d3849d0ed1 0x2fce431849d0ef5 0x16d25facba10aed 0xdcc1da4bf792ee)))) (q (q (q (w 0x2fee1b983b697f3 0x1b425fec43d08f1 0x1b4625683251512 0xb32544c1dd0599) (w 0x13243cd4bff85f6 0x300e2eb88429803 0x2f52602c5d70ec9 0x2012603c30101d2)) (q (w 0xe9403d4c098a26 0xc5c18c84e2874b 0x3036600879c9817 0x2e94607c1e104a5) (w 0x181c28a853e9823 0x101c20683229827 0xac0188252982b 0xc6451a8600982f))) (q (q (w 0x28e260cc5fd0bce 0x18542d081f5071e 0xf6428041f58b46 0x94c02f82249473) (w 0x8140ff81b517ca 0x306e2a585a297cb 0xfc0a54c1d84ba 0xc644bb844e983f)) (q (w 0x308e2af85b09843 0x1ab627783730d59 0x277a612c08104a1 0x2bc2613c4f911ee) (w 0xdcc2584c298ad6 0x30b620783229857 0x14ca617c58b1209 0x1c1a647118e22))))) (q (q (q (q (w 0x2382618c4451576 0x159c29f48e18b16 0x100405483c49867 0xd3c1cc8a68986b) (w 0xb4c53a4c37943e 0x144c469873e9873 0x30ee210893c91a7 0x30f641084910ee5)) (q (w 0x30fe40584910ee1 0x1df2620c3650af1 0x21ba621c4890922 0x310e62187890916) (w 0x3116424849d0ef1 0x273428583650fc1 0xa6a3f0c6010a1e 0x173e15085cf01e2))) (q (q (w 0x15d24e6c2c304a9 0x10525bcc36516f2 0x311e2838319063a 0x31166218c4510a9) (w 0x2872624c2a1058d 0x21b2625c47506c2 0x93a626c7870916 0x3a414d4c4f80be)) (q (w 0x2e0a628c2cb058e 0x313c1294b838156 0xffc2088bc2989f 0x2cdc38a85c698a7) (w 0x80c12947158842 0x2de41e34c558412 0xc5c5d74b799772 0xc5c1c28894975f)))) (q (q (q (w 0x31662b58bda98af 0x316e23a83610c01 0x317629585270bf1 0x317e40383d90ff1) (w 0x54a630c05b00f9 0x2743fc4c6381fa 0x319e1758c6298cb 0x165a25cc0ef0971)) (q (w 0x149c51a45978a52 0x240e0078902946b 0x2f221fdc3fb1781 0x13b459b4bc189ea) (w 0x2a260968a88966f 0x29223c6c4ef0f19 0xc6c57d4a4989ee 0x29ee27a8a7a95f7))) (q (q (w 0x22d23d5c4f50f55 0x6845cf4bc989d6 0x1ae618586b8973f 0x16ea507c523141d) (w 0x145c145bb89de 0x19860ce86609707 0x297a62cc1b518b1 0x148454d4a5f862e)) (q (w 0x24f6276893c9537 0x71a500c4f11401 0x147c52a41c78336 0x29c627a8a7094ab) (w 0x4d23a5c4f70e95 0x2ce2099c133000e 0x13a45e5413589da 0x28e62748a389673))))))))) (q (q (q (q (q (q (q (q (w 0x30ea4f1c4ef13c5 0x1c1c5bc4bcb89da 0x187c31a809e96f3 0x18d640c8bd0813f) (w 0x14d25e8c1dd15c1 0x14ec5b44c3b8a26 0x8a41124c69806a 0xf02635c24f189e)) (q (w 0xc5c4ba4c6d9772 0x2040e1825298df 0x31ce2a48bda98e3 0x31d629385290b61) (w 0x11f263bc3bf0a8d 0x7544ae4c79869a 0x31bc2bb4c7b83be 0x31f662b834e98df))) (q (q (w 0x15e629f8a3b0af1 0xc7422b84150a0d 0x2b5c2ad4c7f8632 0x1d6c1ee883895af) (w 0x320e05689849903 0x3216441854b1115 0x1b82643c00f1701 0x21fc004800d001e)) (q (w 0x2f8e5f185469913 0x21b442b8b371091 0x32362eb88529917 0x174a647c3730b0d) (w 0x39c0b54c918baa 0x32561b480469927 0x325e1e084bb132d 0x2c07382230601)))) (q (q (q (w 0x326e09482c89933 0x21ea64ec4210b81 0x2f3a64fc87f0bae 0x3400786e10bae) (w 0x30da650cc9f0012 0x6a2651c50708f2 0x1494004800d001e 0x329e1448902994b)) (q (w 0x179a654c00f0345 0x175c4434cab88b2 0x67402a8afe995b 0x32c62eb880a995f) (w 0x1fea659c113166d 0x11745894c3f987e 0x29be2898a6e996b 0x29e62ba836514f1))) (q (q (w 0x189a65bc54b0be5 0x9c41284cb9821e 0x32f614483009977 0xb2265fc0330595) (w 0x33061498a530062 0xc40ec8ca70591 0x331609c82f69987 0x304a663c219049d)) (q (w 0x39c1804cc983be 0xb401582ca9997 0x333e1b28600999b 0x334614982890bcd) (w 0xb22669c1611979 0x3356148830101ce 0xb22637cc6f17b5 0x77c1634cd78256))))) (q (q (q (q (w 0x336e0b38a9299b3 0x337617182e71949 0x179c66fc4591411 0x337e66f8aba99c3) (w 0x12d623a84b50781 0x1e04006800f0ed9 0x692671c7810012 0x902672c00f0012)) (q (w 0xa2c16346678cce 0x2a1e2af8a8699cf 0x215a674c51310b9 0x1de2675c83906e6) (w 0x11e2676c11f0222 0x2d243b94cef8212 0x1e1a678c8f7102a 0x2d2647b886d1692))) (q (q (w 0x3400780090f89 0x1dcc089881099e7 0x1dc408987fa99eb 0x2fec3fc4cf799da) (w 0x33e6006801097f7 0x1aa2679c86719e5 0x21cc006800f0012 0x2f3e0078bce99f7)) (q (w 0x16d25cbcb970c2d 0x2744594cfd8806 0x13dc53148b39472 0xcb404e83ba94c7) (w 0x340608f82b899ff 0x90411e804d12f1 0x9743468c1c9a07 0x48c09381a48d1b)))) (q (q (q (w 0xbac171812e824f 0x1382682c00b000a 0x13860bc817500ea 0x322a683c35d0ab1) (w 0x22c4aa4c8b8d8a 0x15c5dd4d0984b6 0x81c13c4bbb80be 0x29d2685c0c9018a)) (q (w 0x6ec4db4a7585aa 0x34361ee8a5a936f 0x1a72687c4c302f5 0xf7c5734d11899e) (w 0x1344267869e95cf 0x281e24c8a069a27 0xb2a688c4d11a21 0x345e0f18d15824a))) (q (q (w 0x314268cc25d0fc5 0x7845174d1b8b72 0x34761ad85f0945f 0x347e29f8c550af1) (w 0xf1a690c15d1225 0x29c4b54d238102 0x259604089649a4b 0x746310865b03a1)) (q (w 0x160a4abc0a112ad 0x13242804d278dfa 0x34ae05582509a53 0x34b605681dd04a5) (w 0xf12697c3811679 0x10aa698c0a30702 0x157c2fd4d338896 0x30ce0eb8c329a6b)))))) (q (q (q (q (q (w 0x2f6a3a6c08d0e99 0x16ca69bcc230452 0x9ac32a4d398822 0xe2c34f4d3b84de) (w 0x34fe200850e9a7b 0x143c28584dd1829 0x350e38d85dc9a83 0x94a6a2c1c30575)) (q (w 0x70c1264d478102 0x34a61f58d289a93 0x18626a5c18f0299 0xf7c5914d4d8236) (w 0x35460168b689a9f 0x180a0e8c1ef03a1 0x2fda6a9c2ed0ad6 0xfac2d24d558ad2))) (q (q (w 0x225420b83c49aaf 0x35663028944882f 0x10446adc18f0a1d 0x14e41ab855c9abb) (w 0x45c6a64d5f8a6a 0x13f624c84fc9a9b 0x358604b80910c49 0x16d26b1c41114ed)) (q (w 0x1b2c2504d6587fe 0x164457746cb8ca6 0x30b2577c5b30b6a 0x359e5778c2d8812) (w 0x35a613a82730ca9 0xb1c6278c1716f5 0x30626b5c1df16fe 0x171a6b6c5fd0542)))) (q (q (q (w 0x8941274d6f8a26 0x4844894d71989e 0x28ae1068a2a9ae7 0xf0a6bac18902f5) (w 0x1bb42c34d7786da 0x357a6bcc5130e76 0x35f63148d7b8dee 0x35fe29983550be1)) (q (w 0x143a53bc4d714ed 0x306a6c0c401031a 0x31426c1c54b0fb2 0x25942c24d8583aa) (w 0x361e0c7850a92cb 0x362626e89770a1d 0x1e426c5c5d70f49 0x10844c34d8d85aa))) (q (q (w 0x364652e82869b1f 0x1eaa6c9c4c910c5 0xc942a24d95811a 0x187c31e815a9b2f) (w 0x18f605682528c3f 0x3666183830b08e1 0x70c11c82530809 0x36426cdc2570102)) (q (w 0x303a6c8c19f01b2 0xc941e14c0f815a 0x367e1c886149b3b 0xb446d0c2610609) (w 0x369605587069b47 0x369e04980990c3d 0x1126d4c0ad04a9 0xf643b1436986d2))))) (q (q (q (q (w 0x33426d5cbed0eaa 0x1a2417a4dad88ba 0xf6c41b4daf917a 0x140e27f85030992) (w 0x100c2b582750b69 0x86413482509b63 0x36d603a83229b67 0x2d164c58b450ee1)) (q (w 0x187a6cbc1c31b2d 0x2740c24db78f7e 0x94a6ddc1131b73 0x33926dec26d03aa) (w 0xbac2fe4ce5801a 0x3c006816a9b7f 0x24b60e5892c9b83 0x370e13982751205))) (q (q (w 0x11b217ac2cf05e9 0x277c4fe86c5094e 0x21ec5e744a7916a 0x1d9c16a874e979f) (w 0x371e0d182c69b8b 0x372651c86db1405 0x41a6e5c4c90eb1 0x245c475410788c2)) (q (w 0xf6c46149179472 0x2dbe5b782ca9b9b 0x199e0e586670a6d 0x2dba6e7ca710d3d) (w 0x2dbe45d86170212 0x3142341c68305bd 0x147c2f84c5183b6 0x1a2417a4dd18a46)))) (q (q (q (w 0xb2a17ac8bd16de 0x90418281c3059e 0x211c08f87fc96df 0x37560ab86949ba7) (w 0x12c26ebc355066d 0x1cec46286cf0716 0x78c5f04dd9898e 0x2f8601c8125014e)) (q (w 0x312690c1611a41 0x1c0b54ddb8796 0x23ac3d14ddd800a 0x37863148d129bbf) (w 0x33e6004800f19f1 0x371a17ac08b05e9 0x8041654dc7834e 0x1a6435a83f09bc7))) (q (q (w 0x379e2b586009bcb 0x532586c2e51619 0x97453a4de981fa 0xbd612d82f49bd7) (w 0x296a6f6ccd10bf9 0x70c5cb4def87b2 0x13f61e984fc9be3 0x104e2588413095d)) (q (w 0x37ce17585e10bf9 0x37d616a84890bed 0x36fa6fbc32d0a71 0x162c4204df98bc6) (w 0x36366c687a69bf7 0x37f63fc82d51089 0x37fe5ab82d51911 0x380624383d3118d))))))) (q (q (q (q (q (q (w 0x34004800f0da9 0x1efc41388cc9c07 0x80447c4e0590b2 0x23e611680c28403) (w 0x2f9a6f1cde302a1 0x107434a4e078386 0x5641bc84b2883b 0x382e1138ce49c13)) (q (w 0x326a706c1cb1875 0x203a3edc1290fb6 0x2e4440e4e0f813a 0x122c08984a69723) (w 0x3400487c0894f 0x21dc7014e11801e 0x384e19688809c07 0x38563bb849d1089))) (q (q (w 0x2082708c85b1c21 0x12743a24e17893a 0x140470a83db0ece 0x1d7c67c4e1989fe) (w 0x385e70b877299f3 0x41270dc4c91c31 0x4160ba817b08be 0x386c6e58bf30a05)) (q (w 0x11cc2a3445f9c32 0x1b406345038582 0x61404587509c33 0x4ac09681a89c37) (w 0x387e0b184c09c3b 0x388642183db0ec9 0x1e82711c9dd110d 0x247a6c5cd8b115e)))) (q (q (q (w 0x31045228aeb1a5e 0xd0c5cc8b0911b6 0x1a7a697c5790a5a 0x38961ef83e5092a) (w 0x2222628c1b718a1 0x22bc4394e239c46 0x380c6448ca71942 0x30144574e278512)) (q (w 0x232e3b388cb0ec6 0xd0c52284591575 0x340048ca89c53 0x38ae2b18bda9953) (w 0x276a6f8cdf1058d 0xd40f349db8242 0x221c6568bbe9c5b 0x38c61f589a49c5f))) (q (q (w 0x14fa719c06b1a1d 0x222271ac1db0412 0x20426abc7671aae 0x235a71bc7730916) (w 0x378c0224e398bae 0xd9c0234de382a2 0x325271dc0c30192 0xc6c6104c95841e)) (q (w 0x2f162798bc49843 0x38225fcc4ef17f1 0x3a464c4e0989e2 0x33fe2798cfe9933) (w 0x34a2503c4e9140d 0x31d44ae44e589ca 0x2bf618d8afc92bb 0x2bfa56bc51f15ad))))) (q (q (q (q (w 0xc646aa4aff833a 0x35560c48d409a53 0x36da279c4f31b75 0x31d44834db7904e) (w 0x13ae275867a920f 0x2bba33dc4e91165 0x6f46b348b3837a 0x2f1e27b8bc695df)) (q (w 0x1c2260cc95f1831 0x257c6b6470989de 0x22e627b88b89acf 0x30aa274c4e909f9) (w 0x13b438a44fd89de 0x1c561398aee89db 0x22ba209c4ef0825 0x13be420883f1806))) (q (q (w 0x2bbe4448e2f1101 0x168a465c3eb1195 0x4d44124c2b8b16 0x26f26b6c3071062) (w 0x1e144448851195a 0x36ee1148ce4937b 0x15ee367897d0af5 0x38f63b384910e89)) (q (w 0x217271fcccd12d5 0x162c60d4e41865a 0x39161ee8bc49c87 0x69a723cd991049) (w 0x77c2bc4e498522 0x204424488149c97 0x2c960018b249c9b 0x393e45f89dd1909)))) (q (q (q (w 0x16d2637cc6f12b9 0x393c7114e519772 0xfa61f4869c9c9f 0x8629a80210fd9) (w 0xc944d286e70a71 0x1b9e1e283c90796 0xcd2729c3251521 0xfac6e54e558d4e)) (q (w 0x6b41f183e89caf 0xfa65f8879c87c7 0x36125f8c2470789 0x2a6c0fa4d85836e) (w 0x2e6c1018d2e9537 0xc8a697cb091712 0x396626984d51842 0x1954644848919e5))) (q (q (w 0x2144244886a9cb7 0x39344104e5d9112 0x171c4da85389c9b 0x11e423e8419064a) (w 0x397e1488cd6936b 0x3392730c325144d 0x162c6ab4e638432 0x232c4634d579112)) (q (w 0x26d2465c73d1156 0x38e440f4e658a26 0x313a733c81d1036 0x152c5d34e6983aa) (w 0x2284451871f0f0e 0x39ae72788bd093a 0x1c8a32cc12b0cb1 0x30344ef4e6d85ba)))))) (q (q (q (q (q (w 0x31c03581929cdf 0x97411e41938196 0x39be27c8e6e847b 0x1e0c3c385d7115d) (w 0x22f416e871f0f0a 0x18144094e719cd6 0x39c627c8e709ce7 0x39d6148812b0e49)) (q (w 0x224c3bf858b03e9 0x124c45088a31122 0x1bac2f785ed093a 0x39ac73887010e5a) (w 0x7d627c88bd0e7a 0xb7438748a38c0e 0x1814264885d0ef6 0x228c0fa89df103a))) (q (q (w 0x1aa20fac8a31c2e 0x2c1a387c6b71c72 0x35d2451c961138e 0x362c45889c780d6) (w 0x130c45e871f141a 0x228a6bac8cb13be 0x35d438748a38242 0x217a451c1f51146)) (q (w 0x362e5068d758c12 0x389c18048a39146 0x13bc4d38da51b66 0x2b2c38f83cb0142) (w 0x87c45e88c71196 0x25841678e4e89df 0x389e07b814e9197 0x228c27788cb0e1d)))) (q (q (q (w 0x24e2277cd8b03ea 0x2c8c60d470f8252 0x2b9c3e988311106 0x148c2f585d70b16) (w 0x23022f5c4990926 0x213c2a588a38b16 0x228e64288a29197 0xc1458f8d131565)) (q (w 0x14741408c9b059e 0x17042e281a1061a 0x4a423c84191146 0x126424485eb1196) (w 0x22f439687010d12 0x39922e2c73b12fa 0x106458145eb8252 0x221c72e812908f2))) (q (q (w 0x13bc2e28881195a 0x13be30381f509f2 0x175c40f48a39cce 0xb340788ae09197) (w 0x228c2e281f49607 0x220446988868b8b 0xc9458181c30b8a 0x2044094847908fa)) (q (w 0x13bc0fa88a30912 0x17145068e728b8b 0x2c7c57645c589de 0x14740e1869f0596) (w 0x224c299895115ce 0x1bac40d854b1122 0x22f439e86890e02 0x11f419284990926))))) (q (q (q (q (w 0x171424488110252 0x13bc40e81f509de 0x13be0948d7283eb 0x20422e2c5b91719) (w 0x1db2449c48908f2 0x385a451c0e709de 0x4ac5834ae78252 0x1c3e387876c9647)) (q (w 0x3312642c18902e9 0x1c3c6e381af0366 0x28c1b68ba8998b 0x144c42289eb0b06) (w 0x355c035858b1bde 0x1cec38086ed0f4e 0x2214303888b117a 0x2ea63f9888904ba))) (q (q (w 0xc0416782131be1 0xa4445e868911d6 0x1fcc12e8ba90dc2 0x2ea60fa88211112) (w 0x2843838db31911 0x1b5c10f84e50ece 0x22243d38cd3117a 0x355e5d4821f03ea)) (q (w 0x355c6b9c60910c5 0x4ac0794d5783ea 0x12b4210841910aa 0x32241b6888b01f6) (w 0x36cc6de83c50c0e 0x1d9c1e588450152 0x132427288c51472 0x1b8414888890f4e)))) (q (q (q (w 0x22d436988bd0dae 0x2ea40fa8d571ae6 0x24d62a789349753 0x2ea60fa8ba91041) (w 0x22d43698aa7095d 0x32264fe8109154f 0x7d46abc1610f4d 0x35ce0fa88211752)) (q (w 0x35cc370815d0f4d 0x11e25d4cba903ea 0x20826b9c0e701de 0x5f20facba903ea) (w 0xc6463c4ba988c2 0x6842e34d8b888a 0x1a7c3138def833e 0x4d408e81190656))) (q (q (w 0x1f726f8c421166e 0x1cc42e184270722 0x1c4c39d8c8d0af6 0x214c42588250e7a) (w 0x214c28984c91186 0x12242498499109e 0x38e61558e17941a 0x3743ee4e4f8c0e)) (q (w 0x17c42e185c10aa2 0x1bb456a84cf0bae 0x1cec4ef871f0e26 0xaac45e85130e7a) (w 0x122442e8859104e 0x181c7278861108e 0x1da42f587a49c9f 0x1c4c60089df093a)))))))) (q (q (q (q (q (q (q (w 0x17ae39e87a10dd6 0x393a03fc3f500fd 0x19c54b45eb8bd6 0xf1419d87cc952f) (w 0x399e0518e65878e 0x20470a84031cc9 0x22ec5e387810e8a 0x144c4da81090252)) (q (w 0xbd439e87130dd6 0x115c0be4e15893a 0x4a423c844508b6 0x1d943c38e6580d6) (w 0x39943b04e6b8016 0xbd47358e151142 0x13e42028a0d093a 0x17ac727800b03ea))) (q (q (w 0x39ae0508cba9ccb 0x754738c26b0019 0x1e04040825504a2 0x39ce08481291176) (w 0xd344ac8da51ce1 0x11f422283190642 0x283424e8e7308f2 0x334c727800b03ea)) (q (w 0x181c2f58e65043e 0x2f1c08489b48bd7 0x369642e8861106e 0x231c6d283cb1ccd) (w 0x216c0fa8e150a26 0x1cf438986eb10c2 0x17ac42e82f50eb2 0xa041804da59c9e)))) (q (q (q (w 0x175c39e87130b86 0x36943f2821f0a26 0x181c2f5885d10c2 0x1f9673a8cc48bd7) (w 0x38e26b7c4211add 0x241a3f2c5eb0fca 0x296652c830504ae 0x4ac23c847d0866)) (q (w 0x7545fa8e5f059e 0x38e4662812b160e 0x181c2f581f50fca 0x170c2a887dc8fcb) (w 0x2b542eb84cf0be2 0x216441382ab13be 0x1c4c4558513019e 0x217439d86ed0e7a))) (q (q (w 0x211c27789b48fbb 0x1c4c3ee848917e6 0x2184289873d0dd6 0x1f942f587c110ba) (w 0x122450645eb8c0e 0x1f962f587dd9022 0x22ac09489f30ee5 0xf2c45e86890e7a)) (q (w 0x7d45c68bf3918e 0x2b9c5c64bf58016 0x17ac00587e517ea 0x362e6c5847897eb) (w 0x22d43628df1103d 0x131c262873d0e26 0x374440d804913be 0x1cf436288ab1ada))))) (q (q (q (q (w 0x35b64088489116a 0x5f43d288d30f41 0xb3c164829b053e 0x16c1928257060a) (w 0x70c1e283c704a2 0x362c57080ab152e 0x231c26183cb17e6 0x1a246b6800b13be)) (q (w 0x131c52a4bf3917a 0x94454b83cb118a 0xc342f7830504ae 0x1bac29c85370342) (w 0x124c45e86890e7a 0xb6c6d04da58156 0x70c6d2881a9b43 0x11f46c58ae1064a))) (q (q (w 0x35b40058bf315ce 0x2fce5fa81f50bd6 0x2b9c44985d10e49 0x28342f58bf30fba) (w 0xdb45a5880e8ba3 0x11e420c89e513c6 0x231472681290796 0x13e42648a0d19e2)) (q (w 0x39a22e8c5eb0ba2 0x2b0466247dd84de 0x2d2e50684891022 0xc5c18f839b1365) (w 0x29625f9ca690782 0x2c0c66b8519059e 0x224c23e843301e2 0x1f94662812b141a)))) (q (q (q (w 0x2d2c0fa85d10bd6 0x93a2e8c5eb0ba2 0x204a3f2c26f03aa 0x18242e8c5eb0ba2) (w 0x206c5c7881e8bd7 0xc346f04a599196 0x2c0416d819f06b6 0x175c4ee89870be2)) (q (w 0x1c7c6e8873d0e26 0x130420c881f117a 0x2d2e46389df0986 0x2b3c2a488cb0be1) (w 0x231c38f83cb1696 0x7d42e885eb117a 0x106457388929197 0x2966244881114b2))) (q (q (w 0x29625a5c5131035 0x17ac465873d0e26 0x232e52b8b8c8bd7 0x17462e886050bd5) (w 0x1062b6804106d5 0x39ba2f5c98d0781 0x5847374a5782ba 0x22c43cd4a598ba2)) (q (w 0x295c6624b8d9c2e 0x17441558a59171a 0x2966244879894af 0x296423c812907d1) (w 0x295c2e884f902c2 0x2e34451847887d3 0x12242e882ab07d2 0x1e6a1f4ca57093a)))))) (q (q (q (q (q (w 0x1c3c0b08c011912 0x12741f480ef088e 0x182c2e8815514ae 0x59c0b486dc87d3) (w 0x58c3c946dd82ca 0x1ecc0af87928e1f 0x17441f486dd0e1e 0x19402e861a82bf)) (q (w 0x1b76303815e87d3 0x1224451ca0d1025 0x228a52bc6dd1022 0x132455348a38dba) (w 0x295c2e8815515ce 0x181445186dd1026 0x144c647415f82be 0x1b7620188f08ba3))) (q (q (w 0xf1a451c0a91975 0x109420e48f18806 0x211404086dc883b 0x1b145e388bb08e2) (w 0xd8c54646dd916a 0x28c30d83c7018a 0x12043de43638806 0x33fc2dd8e0106de)) (q (w 0x47430c8363108a 0x1e240c486dd0232 0x1f5c42a8421094e 0x222c024887d1066) (w 0x1e9c03588b50d5e 0x4246dc4363910a 0x399a1b7c8451b16 0x1d9c1b1836f0806)))) (q (q (q (w 0x218c43f81f505ea 0x57c37088b50c5e 0x34c217ac15f0fe6 0x182441043638806) (w 0xbd617a815f06df 0xbd436ec6071041 0x329c18042f582be 0x1f7443f895904d6)) (q (w 0x373442247f3843e 0x87c73587670fe6 0xbd4370882110c6 0x57c1b7815f03ea) (w 0xc1998ade85eb 0x38242e382850ce6 0x1cf436286d30e26 0x1f5c1558513116a))) (q (q (w 0x221442a84211066 0x218c44582f5019e 0x2b4c469433382be 0x20840958b070386) (w 0x221417a888b0666 0xbd60af86dd02be 0x2042199c99511ed 0x13d6304836f89ea)) (q (w 0x1b7627884f7106d 0x2cfa3f9c20504fd 0x2b44c44995825a 0x13dc41e4a5783ba) (w 0x2a3627b883e94b3 0x4b400389af15c1 0x21024d7c60509ea 0x8147314aa789ee))))) (q (q (q (q (w 0x26ba569c25304aa 0x2b7e4a289af8c12 0x2b7a573c4f110b9 0x26be4d786dd132a) (w 0x1f0256fc4f110b5 0x13c442f4b8d89e2 0x300603083c697eb 0x181c662c4f11025)) (q (w 0x34c62ef89be99ff 0x11e267fc60519fd 0x36960b78d6d8862 0x371a346c58b0d19) (w 0x6bc0d9812905ee 0x2adc5c74dd1935e 0x1cb444d8739144e 0x13c44304ab78a26))) (q (q (w 0x2fd457389691be3 0x38060b1819092d3 0x21fc55bcab71565 0x21dc64fc87b193e) (w 0x385e27b88429c2b 0x2c4a71cc419171d 0x175c55b4e4f9532 0x18543198b8e956f)) (q (w 0x38e671c84748c67 0x37423a1c7431191 0x4a41de84c11c02 0x1964217847908ea) (w 0x142c283840109ea 0x141c40c816f11ee 0xc8a464c60911ee 0x12dc23a833b1c2a)))) (q (q (q (w 0x23dc26184d509a6 0x232627a8cff1192 0x23246e8c6091035 0xc9439c8e389193) (w 0xf2c2d089050e02 0x2adc2c584c30a0e 0x254c2a585130bae 0x23245468aa71c2e)) (q (w 0x232667f88f709ea 0xef426088b10321 0x10bc23c84750252 0x3174199840102de) (w 0x26bc47b84f50a0e 0x26ea199c8c90946 0x23dc4a1816f18da 0x11d462e8b929287))) (q (q (w 0x134c25b84bb1286 0x33fc4d788f70666 0x12dc62543339192 0x2bf44dd85071287) (w 0x248c52c8e4f0632 0x33fc47b88c90666 0x162c4b88b8e8667 0xf2c573854b0832)) (q (w 0x175c47b8bf50a0e 0x232667f83331be2 0x30ba4b8c3331989 0x232423a83250a26) (w 0x251447b85070796 0x2fd42a58cff1be2 0x2ada464c33315ce 0x2fd457388c90986))))))) (q (q (q (q (q (q (w 0xccc67f89451be2 0x1c40b080689193 0x2c2c0068191043a 0x144c2c589050a92) (w 0xef41df8b8d12e2 0x10040958129064a 0x1acc23c84750796 0x117422c85e30a0e)) (q (w 0x23244a789bf1626 0x2fd456f8df114fa 0xccc4a28ae70dba 0xcce67f89af11ee) (w 0x325a20acafd0829 0x251452f8a6b1772 0xccc47b83ff135e 0x1f342938ace8d67))) (q (q (w 0x29ac29387d08f9b 0xcec4d983a30fa3 0x149c19148c997e6 0x134c25d8a6b135a) (w 0xffc4cb897189aa 0x2c2e359833311ee 0x28c00682731c31 0x27bc1718191171a)) (q (w 0x11e42fe812b0252 0x29a4271845708ba 0x15a45a9856b1222 0xffc4d7899713ea) (w 0x1f6a271cadf11ee 0x2ec022819105d2 0x2c4451283c50b66 0x15a45a984e3063a)))) (q (q (q (w 0xffc46489f50ad6 0x2c2c4d78adf0d66 0x23dc19989971222 0x149c29485ae8177) (w 0x1ace05d892289c7 0x23da491c4f7101d 0x312c4fa49ef8a0e 0x296436e89ef096e)) (q (w 0x2c2e35980bb0666 0x296436e8a9912ed 0x2c2c20586b30176 0x251205dc8f70666) (w 0x6a45c4433389ea 0x102e1a18b2d16ea 0xd0c359c3c700c2 0xccc05d89af123e))) (q (q (w 0x2c2e16e88ea935f 0xd04588c4b708e9 0x27bc26a84d30646 0xccc05d88f714b2) (w 0x26be4d786dd135e 0x1b74491c6091245 0x26bc47b83ff1727 0x31b6217816e985f)) (q (w 0x2e644d788f7148a 0x325e5c980bb0a5a 0x291469785030bf9 0x325c714847d0a2a) (w 0x2e4c05d8c2f0686 0x10c452243338666 0x14b45cc816f0a07 0x23dc4d78b930176))))) (q (q (q (q (w 0x2ee1998d590666 0x1fe2199ca2b18a1 0x150a27bc0bb09ee 0x13da2a1c5490386) (w 0x72c49249af85aa 0x26746e887f505aa 0xef42608b7d161e 0x11e423a8109077e)) (q (w 0x182405d842f1412 0x248c2838401132e 0x20640b7492591ee 0x34bc2838609124a) (w 0x23dc49189970a2a 0x1b9a492c6091042 0x206c40e81cb0a26 0x2c3c4ce87f5103e))) (q (q (w 0xefc1de84c116fa 0x10bc5048a4508ea 0x2ec4928c5d02de 0x141c20089970c12) (w 0x18241b788f71246 0x2ec27887fc86df 0x1b744cb88f689e3 0x1d0c4b446e786de)) (q (w 0x144c5fa85d70dba 0x38123a1cdf115ce 0x27ac56a8355094a 0x226c37c85330aa6) (w 0x114416a85f30e3e 0x152c2898743156e 0x1b9c5fa8d2f15ce 0x175c27886dd128a)))) (q (q (q (w 0x14541b78df1129e 0x14d43d48bbe894b 0x1c1444d87391156 0x152c28985a10e02) (w 0x2fd4697858b15ce 0x145425283cb07fe 0x13c436e894511ee 0xdbc6f8894f0bae)) (q (w 0x1b9e12b824e894b 0x4ba37cc2d509e1 0x11f42fe8031028a 0xd0c7148b2d1712) (w 0x1d0e4a286dd0176 0x70c0e58ad314fd 0x19f430584f115be 0x24142a48601059e))) (q (q (w 0x11d40848325077e 0x144c22c85e308f2 0x162c3a18ae7137e 0x2bf42788df10a2a) (w 0x25140b78bf50796 0x265c36e88f715be 0x23dc25285070a16 0x18141b7c36f0dba)) (q (w 0x299c1bf840a894b 0xa04648467d923e 0x22ac16a82b70be6 0x168438687050d02) (w 0x34c42c5894f0a96 0x4245228ae70a2e 0x5bc6d28bf50862 0x27bc1e583ff07f2)))))) (q (q (q (q (q (w 0x13c456f86dd11ee 0xdbe1b784a5128a 0x15942c586331519 0x180455384190baa) (w 0x254c57d8c5b0bfa 0x385c1b784c3135e 0x150c2f944a5859e 0x1ccc34088ab0572)) (q (w 0x11f455981090e6a 0x23dc6108341154e 0x175c27b836f0986 0x13546258a6a89ef) (w 0x2ba22a1c8f706de 0x1a4438f85f30a92 0x18cc38b87390b12 0x2a9c2a18419171e))) (q (q (w 0xdbc2eb84c3156e 0x134c19184f7151a 0x23dc1b784d514b2 0x26ec2b2894289ef) (w 0x145470b84f712a6 0x29642698323094a 0x12961b788f709aa 0x21ca27bc97111ed)) (q (w 0xcec25a4543993e 0xd0c25a46338646 0x21dc62e8542896b 0x130c27b84b50c66) (w 0xdbc25284d309aa 0x2c42252c60511ee 0x134c26a832306be 0x129452c88f706de)))) (q (q (q (w 0x317464f8b98896b 0xffc261891d10ee 0x12941b784b511ee 0x299a252c4f50c0a) (w 0x232425ac91f0732 0x25141b788f707fe 0x13562528adf0dba 0x2fd46978ab715cd)) (q (w 0x253c261851509aa 0xdbc4a286dd1be2 0x129437c44f5894a 0x1be43468a7e89ef) (w 0x2dec2e94543894a 0x2e0c5c6843d1946 0x175428b80bb0a86 0x2b9c2a586f90e42))) (q (q (w 0x251436e84f50cfa 0x23dc26a8bf50b16 0xdbc26184a5129e 0x12944a286dd11ba) (w 0x129436e89451632 0x1c3427b8a6089ab 0x152c2e985a10502 0x29142c58ae70a2e)) (q (w 0x2fd4218845d0212 0xf2c1ff816f1b4a 0x1b741b788f709aa 0x13d44a784f115be) (w 0x2e3226ac4a5128a 0x29fc05582471996 0x2efc1568cc50482 0x95c318897d08f2))))) (q (q (q (q (w 0x1bbc37484190102 0x14cc38883c50b66 0xc941cc83a30542 0x117455d83230bce) (w 0x13c416785fd0baa 0x37c428986dd11ba 0x251426a8af70a92 0x13d61b784a515be)) (q (w 0x2041d1897f0481 0x26e422b83c50646 0x1a0415c810908f2 0x72c29a86ef0c62) (w 0x13c456f86dd06de 0x389a27bc4a5128a 0x1140c8812305d6 0x2e342d9800f04e2))) (q (q (w 0x2ec4a68b830b2e 0x2b7c5a9836f0a1e 0x23dc26a86dd11ba 0x150e53f84a5128a) (w 0x144c2b584f509ee 0x2da42a48ae71be2 0x19f41b78adf15ee 0x251436e84d511ba)) (q (w 0x26fa27ac0bb094a 0x2b7c27a84f7996a 0x135446e867d06de 0x13d625289450dba) (w 0x20412b86670a85 0x27141e285b3064a 0x2b9c27883990746 0x27d45b485490ad6)))) (q (q (q (w 0x237433e836f15be 0x251436e84d511ee 0xa5a2a1c0bb094a 0xdbc05d843108ba) (w 0xa5e252894509aa 0x13c40e5825d0481 0x642278c4a517ea 0x2e3421e84790246)) (q (w 0x13c453f88a50156 0x175430a87350c62 0x2fd44df80810b16 0xc8c1cc8543078a) (w 0x2b9c28b84f5052e 0x1b7426188dd0cfa 0x251426a8b530a1e 0x129447b836f15be))) (q (q (w 0x13c60c58c0a852f 0x268427888dd025d 0x143c14b8a7d1682 0x23dc36e836f0176) (w 0x26fa05dc4a5128a 0x5bc22b845d148a 0x135405d83ff07f2 0x12944a286dd15be)) (q (w 0x240205dc8f706de 0xa5e40388810396 0xdbe0d181af0af1 0x314065822b00f9) (w 0xa5e14b87ee80fb 0x3162252c58b0b09 0x157c29f84d583fa 0xbbc30044f1950e)))))))))) (q (q (q (q (q (q (w 0x28c4514855f0bc6 0x150e5a8850a89eb 0xf222d0c21f16bd 0xd7c23a4633870a) (w 0x19f605d88bc8ccf 0x11f2346cc6b0b65 0x1e4a36ec02f0056 0x4443c046e98c0e)) (q (w 0x10644f146ef9006 0x4441698b048df3 0x6343b9875104ca 0x11d2382c0bb0316) (w 0x1be6287835f0df2 0x6345d0874d0ea1 0x13744bb891b13ea 0x1c4605d881916a2))) (q (q (w 0x2341ee8bd71349 0x2ec0c6875104ca 0xdcc388881d0df2 0x2064409880f16a2) (w 0x1ba630384c30dd2 0x24ec3668ab917f1 0x2ec51980bb06e6 0x112c0ab86b88d9b)) (q (w 0x118c4f189df1912 0xf341e980bb0b72 0x203c40984c30d9a 0x181c3748815102e) (w 0x1ba605d88b68d9b 0x178451846f989fa 0x2ec0e586688e23 0x1c5e1cf8a228cd3)))) (q (q (q (w 0xb5e16b81c90571 0x26fa390c2e91935 0x162c435473398ba 0x20dc1ec885e8e6b) (w 0x1d0e1b989ea8e73 0x94a3a6c40d1ab5 0x48c0a547a984e2 0x2d1418247ef81ea)) (q (w 0x1d840e5874e9137 0x22de0da8e2a914b 0x5840ae81a51525 0x9cc13a8634917b) (w 0x23de20c847a9193 0x88a482c4930d71 0x1b42491c06b00e6 0x2ec23c847d0832))) (q (q (w 0xd240f085468da3 0x2ec1b983ba924b 0x5840ae87b89287 0x253e10f81a4928b) (w 0x201a4a9c4571439 0x1d424b4c8810396 0x4245254971811a 0x2ec1ec867b1472)) (q (w 0x1cf605d873c8cf7 0x27824bfc0bb14e9 0x254c61849af8176 0x21124a9c6cd143a) (w 0x2bac5a849bb9806 0x95c0408d48937f 0x1a0418281850572 0x271605d86910c9a))))) (q (q (q (q (w 0xb34544812b0349 0x60605d818093bf 0x11aa0c2c0bb0309 0x2ec27f446b8176) (w 0x60e05d818289ff 0x23d20c3c0bb030d 0x2ec25848f58176 0x12be05d84ae8963)) (q (w 0x1402256c0bb0959 0x2ec23745018176 0x11c605d847088df 0x12ca236c0bb08d9) (w 0x2ec47e44b38176 0xede05d83b691fb 0xed21dcc0bb0771 0x2ec1dd43b58176))) (q (q (w 0x22ee05d88ba8777 0x2552477c0bb11dd 0x2ec49449558176 0x277605d89dc9253) (w 0x233a476c0bb11d9 0x2ec46048cf8176 0x185e05d86169183 0x22d239dc0bb0e75)) (q (w 0x2ec39f48b58176 0x278605d8aac8e7f 0x10b24f7c0bb1555 0x2ec4fe442d8176) (w 0x282605d8a8093fb 0x10124c9c0bb1325 0x2ec50844058176 0x231e05d88c69423)))) (q (q (q (w 0x234a470c0bb11c1 0x2ec58048d38176 0x28a605d8c389447 0x235a462c0bb1189) (w 0x2ec5fd48d78176 0x1cc605d87309457 0x296a519c0bb1a19 0x2ec6bc4a4b8176)) (q (w 0x296e05d8b9694b3 0x366a496c0bb1259 0x2ec6ec4a618176 0x29d605d8d9894cf) (w 0x27fa53fc0bb1a11 0x2ec25349ff8176 0x2a0605d8dea894f 0x1cba543c0bb1c45))) (q (q (w 0x2ec70d472f8176 0x117e05d845e951b 0x391a45fc0bb117d 0x2ec2bd4aa78176) (w 0x57e05d815e8af7 0x7d2555c0bb1b5d 0x2ec56541f58176 0x2ade05d8b34955b)) (q (w 0x36e2471c0bb11c5 0x2ec17a4ab98176 0xbd60158bee8177 0x16cc50f839b151d) (w 0x26a44a94a8f87fe 0x2b2e128840492a7 0x32fa56fc6c508dd 0x2ba61e38ae7806a)))))) (q (q (q (q (w 0x2eda580c2530809 0x2c1661b8a1f000a 0x7a2493c92708e1 0x26a42834b0f805a) (w 0x313c05882529623 0x35441284b1983d2 0x22c3ab4b2d849e 0x2da60e18d5e966b)) (q (w 0x6125bec08d0309 0x8641184b8d8116 0x2e4e72983b8971f 0x28c448782a51955) (w 0x2f5e0358176972f 0x1a7a4dfc4d7137d 0xbba5f7c4950936 0x135460942ef854a))) (q (q (w 0x35ac20244d58abe 0xb8c62485fc97eb 0x78c1a38b7697f7 0x26de4db8d709817) (w 0x207a617c0a3078d 0x312e4308c398c12 0x256a145c28b19ad 0xe0435b495b8256)) (q (w 0x1692628c3c512d6 0x1b5c38085010726 0x1824430439387be 0x31ae13e85a298b7) (w 0x1402644c09d0771 0x9fa648c3cd098e 0x9943b24c97817a 0x328e1028d84993f)))) (q (q (w 0x31261718c491a69 0x32d6002800b0261 0x113622680db0d29 0x14400e81f112f1) (w 0x60c120823f01a6 0x32fe3268631030a 0x34c00e80510c4d 0x2ae40c18241047e)) (w 0x8fe04e86430cca 0x1996523822d13e1 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,487301631484064890391735115939970007236679),(20,69521130735134064464044180),(32,596751179678757247349001887889),(62,515044717463179285298995609736),(63,72845492303143909704466573),(79,1582191371073917348503010435743750),(93,74961887300266249642098785),(130,54407565547911714012545164),(131,134702188167317),(147,968367938397724810),(153,117659959230615),(154,12618090910408166268998),(175,9150620989088540336225),(182,68010231737543660301041803),(183,1026944424327389391),(185,121508115734677),(192,19193348118),(193,19193348110),(194,19193315342),(195,157231907782670),(201,554660008236408864685138469000),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(214,222108060024866),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,194621209362531),(227,31133529501154859706105866),(232,30831297969689458991448070),(233,10847144912192706764806),(242,819750800968704134),(243,1035923583082487942),(244,1035927981128999046),(245,1035927981531652230),(249,7302553858654636807934968194465862),(250,9150666050926625734753),(256,126455515504777),(267,163830319898634),(272,102266259734699),(273,95669055742090),(274,102266125508746),(286,1360149213027319846),(287,124836680667683414369230882),(317,131953275027600),(318,16711614569),(322,168228903346194),(323,168232929878034),(325,968375087236817043),(331,767595368392434672892147269682),(332,1089971177462849682),(333,1089973376486105234),(363,11437526317883373985814),(375,1103483625746530456),(377,136351858475160),(378,824254950485975175),(394,14794739153262386675778),(409,8929264587446643253417),(410,12027664488512367419398),(411,12027736546106405347334),(412,12027736550504451858438),(433,1085487920612253835),(436,1049431081818857606),(439,74962256293718157952106630),(442,2028466290842674116885172300431366),(445,12175256455500821782538),(457,1855545175393804336),(466,995390085313699978),(474,1504246261309063238),(475,1504246261309063182),(476,1504246261309030414),(477,1504245711217672206),(497,279804675123404140096159760401),(500,8486466158036507517062),(502,2271877492634163252127011237855298),(503,2028478670243140771177216585777168),(507,65894168840374084862853258),(509,1121528814205788361),(514,1425454),(517,1040449725315235974),(521,57491443542417847953778846112267059206),(522,75264561576121164908560528),(523,72543814313632103021019278),(526,19109680895795185690677187267669344262),(532,995415928132460742),(533,12470512451469814947858),(534,846853145309220565352855535686),(540,133605361377478),(550,16617236416925606785221221818539524102),(551,132506654998729),(559,106394622693045905977901153),(565,1540279456911474758),(566,1540279456911474710),(567,1540279456911376406),(568,1540278906820018198),(571,968389381894381715),(573,118211594076231),(594,199019188535338),(595,53332421566489),(598,1558296054712647754),(599,1558296054712647706),(600,1558296054712582170),(601,1558295504352788506),(602,8523391177432659263695),(604,133055739748507),(618,1121528813870080169),(620,1026942225773822109),(621,136904768422005),(624,554663031879159509960057061521),(625,16175112400),(626,1585329197751689233),(627,1117015867253014608),(628,12987052816778924777545),(629,436899746758737942),(630,34760233285634986286137366),(631,6752197464743073595478),(632,9187564043226314096814),(633,1288077327485755417),(634,75264524642109967161540760),(635,75264561576132711257186504),(638,1558296054712623130),(639,193520556802136),(640,193520556802128),(641,1094501717474189519),(650,1982691),(651,1884387),(652,136355079839911),(673,1026944423521681565),(681,13208413748962376736809),(684,13282160193960348811304),(685,13282196222757367775272),(686,13282196226605859799080),(696,1117024664621465800),(697,1117024664621465768),(698,1080992019110232232),(699,1117020816129196200),(700,9150666051479267508390),(701,15385107038258634383442),(713,16108069068),(714,16108069036),(715,15906611372),(720,69520134529876093897367686),(733,4243215057748501389391),(738,569508639874179046496250413171),(741,134702658117778),(743,134704335896755),(744,13355960679953819361322),(750,1675405039932162132),(754,136355885498580),(755,134706416484532),(757,8892357580805170086086),(779,432),(780,14351864145614343323654),(781,8486466158039661658246),(782,14499438098204019736582),(783,27203266064684118037315590),(784,213311967002658),(785,4206308036808745959442),(786,14942159955973048975366),(787,15089733908562725388294),(788,224856839094306),(789,3449143),(790,508963937866678320),(791,3514655),(792,3547439),(793,8043712773423704948874),(794,102266662387880),(795,3514641),(796,3514649),(797,3547417),(798,932341891634348167),(799,3318043),(800,3350811),(801,3383583),(805,1117015865104793657),(806,3547423),(807,216060746072098),(808,218259769327650),(809,14499591248083033849922),(810,963869287847886934),(811,3187043),(812,120410953146515),(813,3186983),(814,213858098962442),(816,2435177406953227894790),(817,3350827),(818,1121528813870252205),(819,118211594559689),(820,463901001343385614),(821,1117010367546572857),(822,33853612518726031995322384),(824,3186995),(827,3350835),(828,3383607),(829,64983932205346723190923278),(830,413),(831,2810167),(832,3547447),(833,14462787817083278524440),(835,80273610948675),(838,8892267494516890919078),(840,3547457),(841,3187015),(842,2028448957264014187361744988487686),(843,3219787),(844,14647165200672710262850),(845,3285329),(846,14942313105852063088706),(847,15052993570294320398402),(848,3318087),(850,80273610948709),(852,1035908187906162790),(853,3023183),(854,50033148420110),(855,3514703),(857,69823399119559065517736070),(859,1089951383434608754),(860,282280555275775397087943393298),(863,3383639),(865,3449175),(866,3514711),(869,2434136767347830231678982132613144),(870,1094496220117393614),(871,3416411),(872,64985297241889629805297678),(873,3514715),(874,1080944184179867760),(877,3023201),(878,14429577351),(880,1116972981198831736),(883,96218677297201),(884,347),(885,3449191),(886,3416427),(887,125906296438807),(892,50583642431514),(893,1103514963975757970),(894,3481963),(895,157236001693722),(897,132506990280785),(898,68008940267284170283802679),(899,96218677321870),(900,409871001766641678),(901,13577312604388663763017),(903,120409006760075),(904,1121529914053157045),(905,3449203),(906,1121528812594897041),(907,132505983885488),(910,64685206127272410331078795),(912,1121514516997619865),(913,4464621029226359226415),(914,8486326530506415587462),(916,48384350666807),(917,122408203798455938494070850),(919,7785554012),(920,7785513052),(921,1121530463741853896),(922,131956428611680),(923,118210789040281),(924,8855419053355559501905),(925,416),(926,420),(927,424),(928,136905506611381),(929,1630365194092503119),(933,3357699279667998572614),(934,123708548259985),(950,684627416971264024),(951,118211594543305),(966,12322888962033217830991),(980,1085463728604979342),(981,157236001693710),(983,819735405792378934),(985,102264380407942),(986,202317723664464),(988,927821796849270862),(990,14315123807345938333762),(992,981864992377716826),(994,1008886590141939808),(996,15101296721),(998,9150670554527931392200),(1000,9150670554527931400392),(1002,63140763971218915807341201539184787522),(1004,1693419988130267185),(1005,64987585052536518210691208),(1006,1085468127255666827),(1008,9187582055975489044640),(1010,1085468127255675049),(1011,1040455772629557383),(1012,64383048328715367900954771),(1013,1657452763560935472),(1014,247614002861602096447494873094),(1015,7932820613957418115208),(1017,1080965627274166416),(1094,95667176218673),(1095,12322934001327489499206),(1096,196819561537603),(1097,7748470262960195641433),(1098,113813011112078),(1099,1612398074985767010),(1100,1360113478899417105),(1101,1441288232415461424),(1102,2629919),(1103,9150621011627119288416),(1104,9150621011629736509529),(1105,1085481321395208337),(1106,8486322008206566809616),(1107,29058596912),(1108,19260702768),(1109,3449209),(1110,193520556769360),(1111,13872496542763753201752),(1112,86322065752154),(1113,9187564032779745624237),(1114,428),(1115,132506654736553),(1116,5301813265),(1117,180238),(1118,6899875013319594303622),(1119,66527433523256),(1120,544999334170427496),(1121,6510305360),(1122,6510313552),(1123,6510280784),(1124,1085469776858718353),(1125,599232500034115663481835536518),(1126,30226244885683271100596258),(1127,66528238829624),(1128,3481959),(1129,63228831383590),(1130,1040449725315760270),(1131,544999334170386520),(1132,1855549574715605048),(1133,74962256293719262832951494),(1134,118211460325511),(1135,1085481323139809415),(1136,7584153680),(1137,544997684231667760),(1138,119860392173706),(1139,1026937277300465809),(1140,11142297321521979711530),(1141,175929444204591),(1142,30790016974870),(1143,216198623187353614),(1144,1085481322938507406),(1145,108205613165563492789141574),(1146,1585329197751664657),(1147,118207566995527),(1148,71635238106271946609098888),(1149,111225640025567413313937456),(1150,15200662114420499546160),(1151,8043712770668483002454),(1152,1396182408629731366),(1153,1026919683100868776),(1154,20106885878558996460207921833785753618),(1155,72846340956976084891861126),(1156,1288082823433101326),(1157,2028466291749516060052333485178886),(1158,1044962122311065775),(1159,136905372786872),(1160,132506252337312),(1161,963850593868234838),(1162,3514721),(1163,4169401060405050540079),(1164,3481935),(1165,132506252288160),(1166,8412728729038447321295),(1167,1040449725382910154),(1168,3481903),(1169,783720353943920781),(1170,1040455773166362759),(1171,1292580927314640918),(1172,252231819058135054),(1173,963870386218524806),(1174,463901001410535438),(1175,1040432131183337622),(1176,9150593984536427307062),(1177,3416445),(1178,614054531429574150473113845784),(1179,1121496924475826326),(1180,824241204979908742),(1181,3383631),(1182,27808651550416138681237526),(1183,2744607),(1184,7674777888649368436870),(1185,1504252308622983182),(1186,7600900817820719300686),(1187,1044962120432017583),(1188,1040432130981970062),(1189,14429085719),(1190,8892344067255361183910),(1191,842269349062525062),(1192,13208413754460270542886),(1193,69521647356570215724466376),(1194,30789546983438),(1195,842269899086766219),(1196,932347939015483531),(1197,118211795673235),(1198,9150670557827942449320),(1199,16711983288),(1200,842274297670213779),(1201,3481969),(1202,13356379571894910009359),(1203,1080987070167130256),(1204,8855473083357954695207),(1205,1040445877024571527),(1206,981898531508961418),(1207,968388282986643591),(1208,102264245706767),(1209,113812742193233),(1210,15906472108),(1211,1085492869623087313),(1212,30225580640746137029001222),(1213,30225580672276283699380230),(1214,3416435),(1215,8120623152),(1216,199025228611682),(1217,828762946816860199),(1218,936862532081139847),(1219,1666398390298755122),(1220,837765749099577482),(1221,136349642858551),(1222,1085492868750647503),(1223,13208332681418425950255),(1224,175929981067312),(1225,1504253408134668358),(1226,118211393020039),(1227,132506252443855),(1228,96218408665137),(1229,131953073455153),(1230,131951059410991),(1231,101167351906355),(1232,118211393167510),(1233,936862535235461255),(1234,202317723467824),(1235,114363102093451),(1236,1026944424931451080),(1237,936862535503896711),(1238,1085485721589465289),(1239,50583642456090),(1240,1080963428250878096),(1241,74962293209726508034818248),(1242,916183835864961105634494570594),(1243,74960263838165128617181336),(1244,1026942225236975816),(1245,1117025762320228430),(1246,931005871872727186976910737464),(1247,73148535509391543813988509),(1248,233653469265962),(1249,1914056233065988110),(1250,15975668591229508444182),(1251,8117274542246364061835),(1252,1049464071731683532),(1253,1094477526070509718),(1254,6752314571529672384654),(1255,932353984919879819),(1256,16712106153),(1257,819734300642893839),(1258,819750799357165583),(1259,1080957378722119729),(1260,157236001456153),(1261,828762948898070675),(1262,66528171720760),(1263,64986515114354248252702858),(1264,827042477460455760500823244872),(1265,50583642456143),(1266,53332421525578),(1267,127007620407462),(1268,1080987619922919581),(1269,199019188731978),(1270,109412682498185),(1271,8296332496021207130562548075782162),(1272,1121528813870252208),(1273,113650834045464184061886489),(1274,1085495068847743184),(1275,69823878608786598065922194),(1276,1040449725517127830),(1277,1558298803491651610),(1278,213014),(1279,5301780497),(1280,4243161012903637884942),(1281,13577312604388730871887),(1282,1085494518957400233),(1283,1585333595798102089),(1284,12322888955985366491143),(1285,100616656593031),(1286,6510305368),(1287,36272091640008665385730114),(1288,846849518089030855946956030024),(1289,1121530463204597913),(1290,114363102478471),(1291,932356186828890247),(1292,1085491219147604103),(1293,1950088878576943126),(1294,1035946125889749192),(1295,8486466158589753508040),(1296,8486331036855090659496),(1297,63779392733266),(1298,15906644173),(1299,13208413754460270772294),(1300,3691380761),(1301,100952906816085069752877070),(1302,8560329705974331457736),(1303,1040455772629491847),(1304,136905574195431),(1305,62127708962833),(1306,1080992019110232231),(1307,9187523510829667696793),(1308,1585329197751697487),(1309,127008761258150),(1310,1396163716999209010),(1311,544755278848754778213436227722),(1312,100949475365906288218857546),(1313,1693481561117065304),(1314,127008023134415),(1315,1121528814205984976),(1316,157235464585233),(1317,7583957040),(1318,175925551824921),(1319,101167352135815),(1320,118211795427475),(1321,1094477526137757862),(1322,36573880323514957749043234),(1323,7637789816663504404615),(1324,63228831416362),(1325,26391433527334),(1326,11326598117525976858630),(1327,8486488679886492393677),(1328,3288653839),(1329,355825057190330382),(1330,1657386792527724561),(1331,53332421484570),(1332,981899081869263046),(1333,132506722107596),(1334,136905573720217),(1335,13208386727914704134223),(1336,123623216985055448723996682),(1337,1121529914053157077),(1338,188022327369750),(1339,1013430326641533073),(1340,8855486620551492485288),(1341,1540294300318351379),(1342,1089990971021189321),(1343,30789479874577),(1344,66528037232687),(1345,1657386792259428431),(1346,208914994831452),(1347,9150675063618673508408),(1348,968374537145409671),(1349,7674566190327676338225),(1350,1288131757673406486),(1351,596756620472197869228625821872),(1352,14430027799),(1353,792729753094414482),(1354,33853797224887238302957602),(1355,114363102224523),(1356,8486488680436583743688),(1357,34714767381635269648369680022214137009249588674594),(1358,1666430276203339874),(1359,931005871208383140415272714336),(1360,1044962121035997319),(1361,2068998919981883390543564107759622),(1362,75264524642109967228846280),(1363,188030850195478),(1364,16711614581),(1365,3758481425),(1366,62128917250127),(1367,127558852821031),(1368,931039717331005828323848421448),(1369,1711434386572714076),(1370,1666456668710273139),(1371,544997683829080120),(1372,157235464757270),(1373,1089990971021230278),(1374,1085494518957547718),(1375,1085494518957662409),(1376,133605092679827),(1377,1693419988063158360),(1378,127558852821063),(1379,132506990485703),(1380,21476286520),(1381,96768432914478),(1382,62871706699349633019265160),(1383,132506722107595),(1384,9187564041576107335884),(1385,68915671633582329186009230),(1386,199018182058061),(1387,4427691511731091472418),(1388,127008022642823),(1389,27649310768),(1390,1085492869623152852),(1391,1932092624492609558),(1392,8929061901822569136274),(1393,1089990971021205705),(1394,247607957014847754558186274822),(1395,109413756493959),(1396,7674777880953391005831),(1397,1089998118048161993),(1398,21476352048),(1399,111834788989416825252872242),(1400,1085495067505270953),(1401,1121523315976560841),(1402,127008022913159),(1403,1121529363693338845),(1404,9187568552323835527389),(1405,136905439977673),(1406,136905439715529),(1407,450385254390497290),(1408,96768164479022),(1409,8929174493463661822102),(1410,69521389070624137638699208),(1411,842273746773524627),(1412,1044962122311327951),(1413,1441218408795725849),(1414,6752269527285920612497),(1415,1035927981128999055),(1416,1026944424797143240),(1417,75264561576132711257112776),(1418,1612351895497400390),(1419,8043748804420351656137),(1420,569514684466392652439331405958),(1421,9187564044322335940742),(1422,136903493353653),(1423,1842034376712790050),(1424,6383294111765882896529),(1425,968376736504135827),(1426,19949268501703615915835398),(1427,9187564043226314367183),(1428,886437913989574825051809439842),(1429,13208332681419164295238),(1430,8597218666330316988586),(1431,1040449725315375251),(1432,100067437764751),(1433,1067467474789310662),(1434,963849490866233359),(1435,12618090910408166268950),(1436,12322934001327489499150),(1437,1026944424327372960),(1438,116009685147786),(1439,118211392749703),(1440,1094492920844198035),(1441,1026944424864284879),(1442,136351656902713),(1443,1819520776622514210),(1444,8929233021562958790748),(1445,126456320385123),(1446,1747451634289860642),(1447,14942272563556993163270),(1448,1026944424931295389),(1449,1026944424058880157),(1450,1819509228327788578),(1451,819754099772031030),(1452,1085463729074946190),(1453,1859803),(1454,932356186829086859),(1455,8486322025257252274310),(1456,896312544523829383),(1457,1044962122311000233),(1458,1013430876330262673),(1459,8117409665079062012051),(1460,891425033308082321392344514600),(1461,1040428282691272873),(1462,968388282986668167),(1463,96725208226832052948164622),(1464,1085481323207401670),(1465,1103514961828012178),(1466,118210788909194),(1467,133056410730662),(1468,576949579437753854169768378502),(1469,98416425255046),(1470,157235464552465),(1471,1040432681274695830),(1472,788210208669253766),(1473,7933036814229268979851),(1474,8523413684433464967302),(1475,8265082711149895884847),(1476,1040455773166624934),(1477,69823804979453883109982342),(1478,157233317068817),(1479,8707705472689995358348),(1480,1080966174814380079),(1481,12323393359143632035854),(1482,1878064824006098994),(1483,1121529364297343187),(1484,125908511481958),(1485,127008023109782),(1486,936862535705018507),(1487,445878354550276102),(1488,128107534688406),(1489,599232499111764944048062873743),(1490,127008760782983),(1491,1693419988063158328),(1492,9039895505144227512460),(1493,1657439569421631536),(1494,113808983597131),(1495,132505044328590),(1496,1121528813870399654),(1497,8412728729037641613469),(1498,1026944423991443613),(1499,121510666264714),(1500,1049465171377447046),(1501,71335035883305434088595595),(1502,1121520016569270456),(1503,1666395641519857714),(1504,1540279456911474743),(1505,113259361722383),(1506,12322888959833724805134),(1507,5301985302),(1508,3506273),(1509,34760011924705551143452694),(1510,1657386792527921199),(1511,1089970077414260850),(1512,73146875099735434166681735),(1513,8412526042313250930856),(1514,6899902037667010003090),(1515,66496823744058005491163275),(1516,15906513068),(1517,132506721845420),(1518,842269348727054478),(1519,136351858450599),(1520,8523328107792261324935),(1521,8523413693231168536710),(1522,102266997956777),(1523,127008760971335),(1524,995415378779332754),(1525,1089987672217706642),(1526,1080977166776803345),(1527,123314123386405014953541657),(1528,7674777890848593273003),(1529,74962293182698311858643142),(1530,1040432681274703918),(1531,8892375604000980631728),(1532,1504252308690165830),(1533,136901480063142),(1534,133605092409491),(1535,842273747109200022),(1536,936862535571259531),(1537,1089984367642452046),(1538,1089950282781990928),(1539,6899902037667010003095),(1540,1035927977571672118),(1541,1089998117309702279),(1542,123159933321309),(1543,1040445325188653191),(1544,1040455770549117063),(1545,127558852501670),(1546,1026944424327389329),(1547,96768768532615),(1548,75264561576132708304060583),(1549,13577348635934797389872),(1550,13577348635934797389871),(1551,7416311777694326096017),(1552,132506655137993),(1553,1121528814205984944),(1554,96768768688143),(1555,6510313560),(1556,1121528812326559913),(1557,202317723664432),(1558,1085492868750647441),(1559,936862535235281035),(1560,599232500292500700848365093064),(1561,1121523315976298665),(1562,1013423729169260689),(1563,569519219266552935536223912070),(1564,16242139250),(1565,1612351895497400358),(1566,1116994972370542679),(1567,9150548930945954291766),(1568,1117024664621293736),(1569,1117015863091470423),(1570,1117015867252736089),(1571,8855450586257318068368),(1572,9187564043223428407462),(1573,16241279066),(1574,8929233021562488823895),(1575,96768768655499),(1576,599232802560817564702544609394),(1577,1085491219280551951),(1578,128104850071694),(1579,981898531710288010),(1580,136905372336297),(1581,133053457252442),(1582,2040037),(1583,8855364996965891448886),(1584,918845935957803149),(1585,6789217058629136621704),(1586,927841582420713487),(1587,9187293788211378331784),(1588,128106460790951),(1589,13577925135720099184688),(1590,68917073739273562312286415),(1591,9150670554525783654568),(1592,96768767614991),(1593,132502963716201),(1594,16175112368),(1595,8523413690482456576143),(1596,8486470661089399062662),(1597,614091105974070521880817033383),(1598,569518312424582741825109966982),(1599,8855450582408893153424),(1600,8265069165717538734161),(1601,936862533691826311),(1602,5792971277609987088524),(1603,564555066033151200969620537478),(1604,1504246261309030447),(1605,1062225701984066208323351543830),(1606,1089988765688963158),(1607,1630356947285434410),(1608,1585320401255915597),(1609,981870491076845706),(1610,128103306305670),(1611,8855378505021028368525),(1612,842268799373861011),(1613,968375087236792473),(1614,13651113095330339184727),(1615,1089950282312196145),(1616,9150675030637351862389),(1617,8929061901823307538601),(1618,124806650757288),(1619,8412557571359201657000),(1620,1026919682631073959),(1621,134706416476340),(1622,1090003059340124272),(1623,450401197510451240),(1624,1116992770998689846),(1625,12618090910408166268953),(1626,117657945956491),(1627,13872496542763753201720),(1628,123615100178949695544115210),(1629,1085463728873414798),(1630,842273747780321434),(1631,1072086299601856633091863625742),(1632,1094477526137757831),(1633,68915671629080378624761991),(1635,842269899086995622),(1636,1044962119693820079),(1638,101167351849095),(1639,136903225057464),(1640,1103498469489172659),(1641,6899906541816393212043),(1642,842274297670353043),(1644,1040432681274720431),(1645,8080516174183870578843),(1646,1121521114201645228),(1647,9039994587088701407367),(1648,1103514964042612871),(1649,810742502202212376),(1650,1026919682631098536),(1651,828762948898177171),(1652,1035947768780972122),(1653,1008926177123631179),(1654,117657945169943),(1655,14430126103),(1656,1008908581313912924),(1657,1008905284121591904),(1658,117660227665943),(1659,117659959230487),(1660,810742502202146832),(1661,1035926881885814886),(1662,1085495067438088337),(1664,1396163716999208998),(1665,50180385245263533398840790894287929350),(1666,1121498024188764299),(1667,13282160193960348950568),(1669,594274089419844137426158207116),(1671,720662262377971805),(1672,14942313113000029519938),(1673,15052993577442286829634),(1674,828762947891437703),(1675,1040432681274515591),(1676,963865985352908849),(1677,6863017558368784269427),(1678,13872496542762075299913),(1679,74962256293718159898493070),(1680,7896048723000072126550),(1681,114363102445583),(1682,1040445877024596103),(1683,233653469462570),(1684,9187564041576979701936),(1685,932341891634380939),(1686,932345739992227975),(1687,74962330121229603585056975),(1688,75264598469620858676224200),(1689,12470512453119216607250),(1690,1121530463808970936),(1691,9187564043776405405867),(1692,1085497267669303441),(1693,8892294512816187367510),(1694,123314123327853821684154434),(1695,123708950970513),(1696,1026944420837302417),(1697,1837534626517499988),(1698,1396207697397170198),(1699,96768768655375),(1700,792729753094307879),(1701,8301863579623441465489),(1702,14351864157160289263626),(1703,2292159902540046377451316576657442),(1705,1121530463808463001),(1706,1026944420635943057),(1707,1116995522328092792),(1710,132506251894929),(1711,891425031574052344718489354278),(1712,14942159963120948363279),(1713,1085491220019650705),(1714,1085495068646301872),(1715,75264561576132708304052391),(1716,8892294512816187121750),(1717,1040432681274704047),(1718,133605092925590),(1719,13651108585133172252722),(1720,837766299459616934),(1721,14429675667),(1722,131953945608282),(1723,936862535235256395),(1725,1010267275345448851108805279782),(1726,7261399777570449931941734301089826),(1727,931039112868096016611281748041),(1728,123708950945937),(1729,113652604392412726822797415),(1730,8929061902373466005673),(1731,123709823328401),(1732,8892357587952934846621),(1733,599232500292500697545736077446),(1734,136351656935481),(1735,13651135613328006242354),(1736,4206154914420542750726),(1737,1117012562409168989),(1738,1288077327485820945),(1739,127558851551271),(1742,936862535503691847),(1743,1711431636249878605),(1744,175929980952593),(1745,175925551767569),(1746,73450656270314461604733078),(1747,27203745824149071456256015),(1748,932341341542989959),(1749,1080977169931051089),(1750,1103503417291497651),(1752,1121528812259319953),(1753,842269349196734606),(1754,8412670170694258139277),(1755,8043185754948442865670),(1757,1067478468093370536),(1758,824254950418817166),(1759,136905573703833),(1760,68916815309192502525001883),(1761,8892357563211104788625),(1762,1116992772810154000),(1763,828762946549137542),(1764,4169450606599229636687),(1765,981863890114289680),(1766,53332421500945),(1767,47521929305698064705450966838455418890),(1769,981902378725490711),(1770,16617195854582279560451134473835200518),(1771,12027736552154121953286),(1773,5903611203607747166289),(1774,119857237680263),(1775,1441283832623333423),(1776,30226724577590381214236706),(1777,495231633054083373942468378758),(1778,2271877489007275099306782794203152),(1779,136905372401833),(1780,6789217058629136621718),(1782,9187433414645045977267),(1783,203417369329699),(1785,136905506594969),(1786,13872496536165609562167),(1787,13208332681419566997542),(1788,136903493329049),(1789,131955220652110),(1790,1117005969499996217),(1791,9150404814659709632569),(1793,1080962878159519856),(1794,8043185786288417079336),(1795,127008760193063),(1796,190221619183627),(1797,1026919682966642856),(1798,13208386727914703872047),(1799,113262180294671),(1800,981883686357368922),(1801,8855473044873370263623),(1806,1022435325195247754),(1807,8117553796212875042955),(1808,8929151952371149709393),(1810,1010193227901060130431339872281),(1814,1035937327380496551),(1815,111834567619415312622739506),(1816,1657386791789264913),(1817,5903665253400680947805),(1818,1040455771018895529),(1819,963872585040011353),(1821,435805674616520401644369838214),(1822,9150269686874108518416),(1823,8523332624588108914823),(1824,8486484108109022879815),(1825,1657391190909968432),(1826,100949475365900790123339790),(1828,842273747645841542),(1829,74962256293718160435437736),(1830,1117015867253014617),(1832,72846267097939996992471174),(1833,14428987415),(1834,15052930516600733884422),(1835,8043428996612623147089),(1836,8892371100401353335003),(1837,74961665921321318558793817),(1838,9150666047630171045977),(1839,968376736571383955),(1840,13208765039629923311714),(1845,1085463728873414795),(1846,4464621029226359152665),(1850,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c56bc1fb15ad 0x1a4465f8304998b 0x4fc0688180997f 0x18c45b740d18216) (w 0x28d4165413f8d22 0xba423e860106c2 0x332e1e0884296df 0x52a66bc64d0c2d)) (q (w 0x1a220b9c50b02e6 0x1a046804cff8cfa 0x343650688609a13 0x3546323862b1a01) (w 0x18a212fc25f1131 0x36ca44cc30503de 0x2ac0d34d598142 0x1aac1dc4d5b9b52))) (q (q (w 0x35e6125896c8d57 0x1fe1e2807f00d1 0xb240ee82910345 0x77c2a34d998596) (w 0x36be01a896c9b37 0x10844d74bdd97ba 0x374636281349b73 0x10126ecc4210965)) (q (w 0x246434deb8482 0x2fc41114c87801a 0x89e1138a97070a 0x2fc617682eb19c9) (w 0x180a6f8c24f0809 0x180a614c56b1852 0x25fc3b3460385d6 0x30c421f4e018e9e)))) (q (q (q (w 0x38562b485b49863 0x60a56dc67d15b5 0x24b43fa4e178116 0x144c4044e199036) (w 0x386e29b85330396 0x11c2711c421095d 0x5544fe4e278842 0x38ae1678ada9c53)) (q (w 0x1e7271cc0811175 0x143194e47918a 0x393e58d80350c67 0x1c02731c7130e79) (w 0x14f2732c5a70cfa 0x2102733ca2d06be 0x1b1445a4e6984ba 0x2b6c4b188fa9cdf))) (q (q (w 0x398c2e348fb8e7e 0x39ce36284709ce3 0x2b6a73bc11f13f9 0xdcc1db4e7984ba) (w 0x2e565ca873a9cf7 0x132c2598e091ba9 0xcbc19386cf099a 0xdcc3a5873b13c6)) (q (w 0x148c28e8a22864f 0x6740d08586865f 0xcbc18383269bab 0x1bb46ea84210e96) (w 0x11c2193c3730e76 0x61e25981870766 0x16ca197c9190e7d 0x1bdc6834dd58806))))) (q (q (q (q (w 0x323431489dd0be6 0x341e42987bb1096 0x39f605280390195 0xa740ba89230601) (w 0x2c8464c49238546 0x27064e0873e9643 0x13fa2a1c91b0a85 0x4244fe491b8992)) (q (w 0x18a469e4e7f82aa 0x215424984990a02 0xbb448d84c913f6 0x1b5c0b981511092) (w 0x212c32286430d9e 0x211c0aa88250f76 0xec0f681b702ca 0xee73f88111a42))) (q (q (w 0x24c2028bdd1069 0x18840d68d4d1ac2 0x20441287bb1096 0x6040f687fb022e) (w 0x58401d81550306 0xee40881651a42 0x3320b9c8eb10a1 0x19525eec8511ad2)) (q (w 0x52c07e817111f2 0x60c0c080810212 0x39f420248f982aa 0xb44182825704b2) (w 0xd641c5869f0c52 0x246c280844b0796 0x12be26484b1095e 0x32c0b8802b0295)))) (q (q (q (w 0x214269ec039019a 0x1b5c2574d199a32 0x191432186cf0d12 0x20943dd884b11f2) (w 0x1fec0b2884702aa 0x204469080390076 0x12be4268d551092 0x4240158ddb09d5)) (q (w 0x14040408dda91f3 0x1a3c32189150306 0x54416783050d12 0x5540b884c911f2) (w 0x348401c8165108e 0xc1444e818091f3 0x54c0a582cf0212 0x348401c815511f2))) (q (q (w 0x21346aa88491022 0x2e3c6168d18913b 0x3f40b88655019a 0x348401c884d01fe) (w 0x1324275417184ae 0x52c69e81090796 0x12bc44e825702e2 0xec0b2884702aa)) (q (w 0x21244088d210072 0x214201dc84d1aaa 0x21346aa41659502 0x12be0c4803a82e3) (w 0x124c2eb8d9f0d3d 0x13fc28082870932 0x188431484c30ce2 0x33c49986d702f2)))))) (q (q (q (q (q (w 0x24a409b86450c86 0x4240158855030a 0x54c0a582cf05da 0x1fec41287bb1096) (w 0x59244ec08103da 0x1f8c42a8165985a 0x2841768205019a 0x4dc0d7815100d6)) (q (w 0x3d407f87fb109a 0x212401e84af113a 0x36d247cc18902e2 0x21540b280cd06d6) (w 0x5441768205041a 0x294015802f0fc6 0x213444e80ff11f2 0x5c442481890ff6))) (q (q (w 0x16d20b2c4af007a 0x1024066489d8ac6 0x180433548f980ea 0x12c5724b8f91d6) (w 0x61415b82b90032 0x13ac36f864d0d02 0xf2c0bc84c30a02 0xb3c10281090196)) (q (w 0x1eec42581530296 0x21240c487fb104a 0x12bc01e81ed02e2 0xd7c01b44eb82ca) (w 0x1ac03a81af0646 0x50c10281ff0186 0x3d407f803d0312 0x84403a89c88287)))) (q (q (q (w 0x190c55c40c38186 0x239c5c788350d12 0x30c13682090fc6 0x54408481370062) (w 0x213461688510286 0x3fc0b2803d0312 0xdaa061c4eb01ea 0x5440d783230066)) (q (w 0x814104806b00ea 0x3d406180cb018a 0x21340b284eb01fe 0x25fa061c03d0312) (w 0x215460b814384ae 0x195407e8c670296 0x30c3fd80391b66 0x2a2a0b2c1891022))) (q (q (w 0x51c4618adb0796 0xa3c07982a9059e 0x1ac22e84571226 0x3f40bc817509c2) (w 0x18246d988470caa 0x204406181711092 0x51e0b281890076 0x214441a82cf122d)) (q (w 0x130c61688e702a2 0x1954039817b018a 0x62442680ff01fa 0x1cc491865482cb) (w 0x8460c48175029a 0x195401c821d1225 0x3d407e816517aa 0x1f8c01d80c30422))))) (q (q (q (q (w 0x21244088189028e 0x3d4590416582e2 0x20d41e38033026e 0xf2c0b28109178e) (w 0xec30488471186 0x21240c481470fc6 0x341a01dc81102e2 0xa1c13385b90396)) (q (w 0x1a74338866f07be 0x7bc0d686210ca2 0x124c18282b70572 0x19ac27f85010932) (w 0x2dc32a8c6710aa 0x5e40ba84c300e6 0x22ac31586890dae 0x191c32180cf01ea))) (q (q (w 0xac0c28d21026e 0x20943dd884b0212 0x21240c487fb0166 0x20440880c302e2) (w 0x2dc0a541478076 0x51c01d818902ea 0xf2c1ec8bdc828f 0x334616885082cb)) (q (w 0x1b7c65f825704ba 0x1f8c41a81650a02 0x212c01c80a5014e 0x20442688250f76) (w 0x244c02f8bd482cb 0x1cc0bd84c302ca 0x3fc07a80fd0caa 0x30c01d84af028e)))) (q (q (q (w 0x20440c481711092 0x9e2061c7790077 0x18020a3c1b70376 0x1cfa0b2c5f905de) (w 0x32bc2c141718dfa 0xae2133c9eb0423 0x2c3c12742ef94c2 0x234439f44af84a2)) (q (w 0x211a328c53509d7 0x3894280466f8c12 0x245e0c5850e9227 0x2b6c3cc82d30185) (w 0x3c414c40c38ff6 0xae406a86229247 0x185c1318681056a 0xc0c63549c995b6))) (q (q (w 0x1c0433582cf0b16 0xc944694ae58cfa 0x2c860f08da8961f 0x1d5c15c803b19ed) (w 0x185c13286810f32 0x2b963fd8ae515b6 0x22b2489c913184d 0x38c25c7c3e50936)) (q (w 0x2e3c6f04bdd84ca 0x28a444c82631226 0x1d5c01d877905a6 0x1eec425879917ba) (w 0x1a2457287fb104a 0x56a44cc7010dae 0x6406c8b4f0096 0x33dc0c282b713fa))))))) (q (q (q (q (q (q (w 0x1de416981ad0c7e 0x1fec41287bb1096 0x1a0445a862f15ca 0x1e62489c2630c2e) (w 0x244c5264ae58076 0x1a243fd8ae50ef2 0x1de448b87989227 0xc144d282d30796)) (q (w 0x1fec489875704ca 0x226442487010d12 0xefc2a048998cfa 0x75c2a0c2530b6a) (w 0x244e32a8d3b0ac6 0x94248bc1f91529 0x244c4f88219077e 0x21542af853d1a76))) (q (q (w 0x293651888549227 0xa9457d89131549 0x2044526890f10aa 0x244e44c885110aa) (w 0xc02526c1430ff5 0xad43cc82811a42 0x19ac2f987270d02 0xb42f487fb1022)) (q (w 0x1c9e12781c304a2 0x16d429e83bf1ccd 0x214412887270a92 0x1c9e3fd81431132) (w 0x2362572c18b0a85 0x17a433588d98cfa 0x2e3e5ed85490cd7 0x32343938219149a)))) (q (q (q (w 0x226442888111226 0x204410c8b8e8e4f 0x2f6a489c89910a2 0x244c2578b2d036a) (w 0x1fec0a1889910a2 0xab46af41438e4e 0xb4431485c30dee 0x1cf456d88d10e26)) (q (w 0x1eec42585130e7e 0x293612b8913909e 0x22644288c59095d 0x29841598184971f) (w 0x234438985350b86 0x1cfc39e85490c9a 0x2f6c48985130c2e 0x1fec5268b8f0432))) (q (q (w 0x2264428881110a6 0x50c42a8727109e 0x20d41ff88488287 0x1a7c1e58329118a) (w 0x18342c685b30c52 0x14d42c181c90b12 0x152446886fd0a66 0x8645ed85130e7e)) (q (w 0x212c4088b8f0426 0x21443fd88250f76 0x21542ed884f1132 0x8442c049138bae) (w 0x2b6c37e82d10c1e 0x244c12b85130e7e 0x212c393884f0286 0x145411988530ff6))))) (q (q (q (q (w 0x1de43148bee8287 0x212c26887990076 0x1f8c12c88250f76 0x226442884111092) (w 0x212446388c50186 0xf2c44c88510822 0xdcc423403b8286 0x23c1db88350c12)) (q (w 0x22d4357803b0eae 0x50c3f18811106a 0x1324424403b8796 0x2044462866f07fe) (w 0xec1ff88490796 0x19aa01dc89910a2 0x179c614408f991a 0x30c42a8277036e))) (q (q (w 0x8b40a187fb12fe 0x21442da82570b5e 0x29ac18e803b1132 0xee01d889910a2) (w 0x23a061cb31078d 0xec2af88550a92 0x3832047c89910a2 0xec2a4885309d6)) (q (w 0x1f8c047884f0ff6 0xdcc4e0403b8286 0x50e06c815a811f 0xea108ccd70305) (w 0x12ca01dc8110c0e 0x1ff43fc842106e6 0x19ae1cc83c0845b 0x1a7a337cb910481)))) (q (q (q (w 0x1e32393c481090e 0x1c7c4f9478d865e 0xf3c34f47e38d12 0x2b7c45a43cf87aa) (w 0x25e244cc32d0ff7 0xc1406881f7002a 0x1cc200ac1850282 0x254c28340d18bae)) (q (w 0x8c0a480428283 0x15141e381ff0172 0xcf4287860106d6 0x144c51140238aca) (w 0x1c4c4da88508087 0x1e1439e84910dd6 0xb3c1708889150e 0x329c70182c905c6))) (q (q (w 0x2bba0a4c88710ee 0xa0415e8d671cc6 0x144c0a482190602 0x22040ea8607110e) (w 0x58436a414983be 0x5243d181f782ba 0x7fe165814983ba 0x93c1b5c25715b5)) (q (w 0x87c0ff8913859e 0x52448949798292 0x1c4c717491383fe 0x14545d2873d1102) (w 0xa24140887715a6 0x7fc4bc82910daa 0x25e60a489cb1112 0x244a4dacba51291)))))) (q (q (q (q (q (w 0x25e41738e030432 0x380a0ffc28903fe 0xb32489c2e105ca 0x520a4c14903fe) (w 0x12c31c862f0d12 0x22ec45a867d13fa 0x7fe43a87cf105e 0x2144126821f13bd)) (q (w 0x7fc45d84910102 0xafc16082cf0212 0x1e1444482050292 0x9fa4bcc9131c06) (w 0x87c62782550142 0x27ce08488ba9383 0x2b7e0a48a4d8102 0x7fa4e0c1b71381))) (q (q (w 0x9544ef88510922 0x22244bc8adf1382 0xafc16082cf0212 0x244e48987850292) (w 0x244c17182e71c05 0x7dc02e8c929227 0x182456982f50602 0x52415f82c110ee)) (q (w 0x7de48982190376 0x9541618e290601 0x1d8a489c1490212 0x2ac050884113fe) (w 0x42466a86d51226 0x244e0a482f503ee 0x214424882dd03fd 0x49409681ff8f0a)))) (q (q (q (w 0x222408482c716f6 0x244c0a481f7043e 0x48472f81fe92f3 0x4244bc81dd0daa) (w 0x5240fb821f1112 0xc9c42f41ff9226 0x329c62a860092f3 0xc40158219058e)) (q (w 0x7dc0a4887705ea 0x10846ba42f583fe 0x22042ea85131446 0x2dec16381df0bfa) (w 0x7fc0fb814905ea 0x1b520fbc607110e 0x21420ffc12b025a 0x5260a481ff03ee))) (q (q (w 0x5260a4821f1225 0x11ba0fbc1710b0d 0x208217ac1351ba6 0x1eac404491385aa) (w 0x286e50d86169383 0x1602569c26f16d5 0x1d9256fc309061a 0x2e6c4294b319556)) (q (w 0x2b325c7c109023e 0x62460f4acd872e 0x307e1328baa9723 0x532277c12509dd) (w 0x5d205cc14f0172 0x2741dd4c2982ba 0x23be04588ee98cf 0x249e08f89270f55))))) (q (q (q (q (w 0xafc3008209189d 0x36ac6404c8d8586 0x61432489630b4e 0x95c0a48c130a92) (w 0x2040848d6b121e 0x37b2683c0a10156 0x346630085750632 0x257c4814d21857e)) (q (w 0x341c690824f04d6 0xb0c15f8289191a 0x9ac4814c8d843e 0xa243f2824f1a0f) (w 0x36b46238cd09a43 0xafc4af8d210bfa 0x2ac64682c3043e 0xf645254c478142))) (q (q (w 0x34ee17d8254991b 0x210c41f8d6f1069 0x144c4344d3d906e 0x212427688569ad3) (w 0x9744d244ed90da 0x1c4c4b68d3c9aeb 0x14542a38bc70e7a 0x333416181090502)) (q (w 0xa4c3048033025a 0x10126cfc2bf1c92 0x33341618d9f1a76 0x142a6cfce49057e) (w 0x389a6dacb51031a 0xe746304ddb865a 0x1e845df87a498c3 0x17546f6c73b12fa)))) (q (q (q (w 0x243c1408e038bfa 0x3342712c2bf0526 0x17f45d4cdad1752 0x3894713c0711b5b) (w 0x18042b5890305fa 0x367c15f895f0512 0x1c60388ba89c4b 0x13b64368d6909d9)) (q (w 0x2ea643587351799 0x19f438085a70f45 0x38c63fd87989c5f 0x311c6cf821f1399) (w 0x116422249cd9b3e 0x398e4e68404988f 0x22ea10ec21d0461 0x5846d6806b1786))) (q (q (w 0xafc6cf8e630212 0x180414085671c06 0x1e726d6c293057e 0x1e5c04e87a30cf6) (w 0x14545f18609181a 0x584713467b800a 0x36b44818d190cf6 0x367c16182890526)) (q (w 0x398c15f895f1c4a 0x258c2d187a28cf7 0x2ae43cb46498c92 0x162c3d146498c92) (w 0x2f1a324c1090c92 0x15243248e690212 0xafc7128e630c02 0xafc2fe8cd113d2)))))))) (q (q (q (q (q (q (q (w 0x17f2324c67b1c4a 0x3204435467b988e 0x169c44349e99b56 0x14dc29982390a26) (w 0x2ae426488fe9573 0x22ec38086eb1752 0x23fe192867d0e7a 0x64a55cc5151711)) (q (w 0x14045d441938a0e 0x64c1e5840111fe 0x424231812908ea 0x22d448a86010a92) (w 0x64e33d867d0e02 0x11840a981891bd9 0x4c42fe8b130baa 0x257c00284f70326))) (q (q (w 0x22c61587628327 0x18240c9899d1176 0x15bc107867d0e02 0xa441408d190412) (w 0x18042a48d9f0212 0x19241498405057e 0x64e5268e25139a 0x22c3b284210eb1)) (q (w 0x22ec3628b3508e2 0x6ac16f456f916a 0xc5439386850c4e 0x168c1c980db0a42) (w 0x25c3ce8aa708e2 0x1e8c1ac86c50e02 0x19f445d89fd15b6 0x38c43cc8e2f116a)))) (q (q (q (w 0x117412b80711b0e 0xc8c10e85fd0892 0x1b4034837f0b26 0xbf419281390ade) (w 0x151c481813105f6 0x159c2b28ab90c12 0xaac28a8a4d0326 0xb0c08482910bd2)) (q (w 0x38946cf8049000a 0x18042a4895f0c92 0x101414482bf0526 0x22ac39e406d939a) (w 0x100441e832280e3 0x9742d34193881a 0x87632681808357 0x1fe216fca730e29))) (q (q (w 0xd6c56b440d9676 0x15be373840488bb 0x18022c9cd75134a 0x14ec300464985d2) (w 0x45608a846e8d0b 0xb2a373c6071805 0x25241f448ff9356 0x7546b843e980c6)) (q (w 0xe5c1e349ab97a6 0x239453c43978792 0x38b44d149cd946a 0x38f459a49a383ce) (w 0x14ec51a4a798116 0x2cd603682ca954f 0xd0c21e812b08fd 0x11fe24484fe887b))))) (q (q (q (q (w 0xb1a59dc4891159 0x15ac2da4b35966a 0x7641738b349753 0x320605388de9807) (w 0x2502668c5291b75 0x97440e4941985e 0x8e1fc8022985f 0x34a20c9c4070325)) (q (w 0xb844ed44078636 0x34660038e7493b7 0x27d2694c18f1a7d 0x138c4d949f589c6) (w 0x2bde62e8af69367 0x11e2698c3191a61 0x147c48b4d3f81e2 0xfa602e83e8922f))) (q (q (w 0x1024a0c0051281 0xc2c22640418632 0xbd623182f4889b 0x103220ec30b0839) (w 0x3174589440d9006 0x13de62e84f69627 0x34c20afc5e902bd 0x3a469f4d318642)) (q (w 0xfa600283e89a7f 0x2dba020c40f0081 0x274202440f8252 0x27c416f8bd896df) (w 0xe6c1c242df9846 0x351e12b8d4697b3 0x211a2e6c5cd08e9 0x35c673d83b91c82)))) (q (q (q (w 0x343a6cfc08d19f1 0x343e25984ad02aa 0x1942553c361154d 0x1946434886d1ad2) (w 0x140424584c90ef5 0x4443fe4dab915a 0xb744104dad8ef6 0x7f445b4dbb8ee6)) (q (w 0x8245b541e583ca 0x147436541fd96c6 0x224429b853506aa 0x1c00580b096c7) (w 0x380e51587fc9bdb 0x215c41c8735011d 0x389e1ed88c49c4b 0x1ae2717cd910575))) (q (q (w 0x99447d4e318896 0x21bc44f8a9e9c7b 0x244c3fa489f90d6 0x201c16a88889227) (w 0x390604e8840953f 0x20da731c12301e5 0x295448b4e758992 0x341e1378d069cfb)) (q (w 0x952740c32d08d5 0x1d40bd4d5b9ab6 0x2c7c16c83049d07 0x1b2c34e869f035a) (w 0x168c1ec8dfa9d0b 0x1a4c3784e878b4e 0x31c0c489ec9d13 0x19fc2384e8b8192)))))) (q (q (q (q (q (w 0x138c572467f8576 0x384e709884089c7 0x2072746c11f1009 0x9bc5d44e8f87b2) (w 0x22b41e98d129753 0x30044d64e9189fe 0x642600c33b131a 0x39bc59b4e938e42)) (q (w 0x4d409d84709cdf 0x38ac3004e958842 0xcb42898a269d2f 0x544151814a9d33) (w 0x1fe4524874e9d37 0x27f445a811f0c5e 0x3a7e24887e29d3b 0x15126b8c32f1ae1))) (q (q (w 0x76e0ed8a53041a 0x29922a2c7ab0f21 0x35bc4404a5387ba 0x3a86428888710be) (w 0x218c4238e9910b9 0x8ac062827a9d33 0x2374359891e84f7 0x8601085328d67)) (q (w 0x1da248fc6050d99 0x16e457d4ea385ba 0xe2c1c885809d4b 0x7ec0f885349d4f) (w 0x308c1d089f083e3 0xc8c4c68e149d53 0x3aae24488c69c2b 0xeea2aec6f70ab9)))) (q (q (q (w 0x70c50d4ead8d5e 0x14419886949d5f 0xd4c213841f191e 0x144c27e83bb1d4e) (w 0x24641b98e7b13c6 0x22d4369873f0dfa 0x3ac61e988c48d2b 0x3ace20083ff1339)) (q (w 0xda275acca70599 0xba468a420f841e 0x131c0bf8dce86d3 0x12b4238848702b2) (w 0x345621081350966 0x32fa44bc549112d 0x20c43b28dcf8116 0x373e12d8dce9d6f))) (q (q (w 0xe4105828905ed 0x3ae601b82cd0596 0x3aee4358e5d118d 0x3af64358d6913d5) (w 0x3afe1e1803311fd 0x170a760c2cf15cd 0x181c6054ec38bae 0xcfc1b28a689817)) (q (w 0x3b162ba8365862e 0xffc2b48b05132d 0x302c10686091d8a 0x15dc4728a18960b) (w 0x18240028b050ae6 0x2dc22b9c20d1816 0x1418b833f070a 0x16cc2c88384867f))))) (q (q (q (q (w 0x1d5a582c005142a 0x2aac48a8b871b56 0x2dc61e588b515b6 0x2c145b88d2d0809) (w 0xba4171800906d6 0x149c304833f0aee 0x15cc605820d059e 0x302c10686091d8a)) (q (w 0x300c4e68b34867f 0xd942b84573800a 0xe5c72743658ae6 0x2cd466681dd006a) (w 0x2e346e584fe8ae3 0x3114084828109da 0x13b650582cb058e 0x20b43e588711b9d))) (q (q (w 0x327442545738ec2 0x148c28e885910f2 0x2736244846a9097 0x22d4317891509d9) (w 0x80c62a8a8f080a 0x181c62b85770412 0x1460583650ae2 0xcfc6668609067e)) (q (w 0x1d646c78766867f 0xb3c4ce8ada86cb 0x94c10c87f289db 0x101405681dd1b52) (w 0x390c44544ed89da 0x2b9c4b645719106 0x13b43048005015a 0x20943dd8dce8fe7)))) (q (q (q (w 0x185c20287bb8eae 0x1fcc39d897d1096 0x23fa505c6070c12 0x15ca47fcebf0056) (w 0x373c3ac45739ade 0x282c2b987bf104e 0x25f44258617080a 0x182460587f30e76)) (q (w 0x1f4c75b45738c0e 0x185c4cd84050ae6 0x1fcc39d897d1096 0x293a2b9c6090c0e) (w 0x13b627685730502 0x322a2b9c08b0ec5 0x25b23f9c8b5118e 0x1824002802b0066))) (q (q (w 0x221459d88689417 0x1f0c6e74a4f909e 0xf2c463875b1052 0x1cec4be884b0c2e) (w 0x182430384ed07fe 0xb3c4cf8b94951f 0x21bc55584210bda 0x267e3ad885710da)) (q (w 0x20cc3b387d71b9d 0x282c547899f0912 0x1cec4be884b0c2e 0x182430384ed07fe) (w 0x1cec4be884b0f76 0x1eee30486070c2e 0x180416782e916e1 0xcfc30483ff0f76))))))) (q (q (q (q (q (q (w 0x2f642d747bb89da 0x1420287bb142a 0xcfe276833f0c12 0x25b40198d3b0599) (w 0x1419f80ad03ba 0x834653433f8c12 0x13b629382cb059a 0x21aa3ddc99b15b5)) (q (w 0x1df2391c86f0e46 0x3aec434886f1cda 0x100c2008c45118e 0x266e202833f0796) (w 0x21bc3be82dd0e45 0x1f3c22a8a548e47 0x17dc73685f5105e 0xe3c33e871f05ba))) (q (q (w 0x218a2fbc8c7184e 0x18242fb8855094e 0xf9434e8b468bef 0x1dd43c284c5156e) (w 0x17dc3bd87890ed6 0x1c8c4638c27071e 0x182439d897d1096 0xb7455b45f7988a)) (q (w 0x221444088690f06 0x1e0a2fbcc450bee 0x1c8e44288811616 0x1c7c16e8e6d1379) (w 0x185c34887230cfa 0x218c6598788933f 0xfba4dec8551116 0x22bc19583910bb2)))) (q (q (q (w 0x4d412e88e3183a 0x1de43ba87870f0a 0x2cc4de899f0ef6 0x1c7c38088b50d8a) (w 0x1cec4be884b0cfa 0x1c8c19f85f709f2 0xeac30486170d22 0x30741c883ee8bb3)) (q (w 0x1234241825d11c6 0xfbe3bc87750f0a 0xfbc24882dd02e5 0x2c9429885c682e7) (w 0x3a5402581571a06 0x23ac4ec8cbf05b2 0x1e24444842104ba 0x20cc44588630fae))) (q (q (w 0x1c8c2ec817310aa 0x18bc05980130556 0x18c434888b50d8a 0x212c33e87010c2e) (w 0x18241d5873b12fa 0x101419f85f709f2 0x6343b441738c0e 0x37921f7c33f0a1e)) (q (w 0x309c195838f098a 0x31143be8135118e 0x1e1c45a86c507de 0x1de43bf87830eea) (w 0xcfc05983ab0ef6 0x1f8a1f7c5990c12 0x96470244838cfa 0x22fc22a835b071e))))) (q (q (q (q (w 0x309c4638adb119e 0x3114241448d90ae 0x2f644d9448387de 0x18240028a1911be) (w 0x21ba298c33f014e 0x120c42a8863094e 0x266c0b983ef0a62 0x34520b9c6070c12)) (q (w 0x1b1436981350902 0x1f5c4378bc90c5e 0x21f4419888b10c6 0x62454543ef90aa) (w 0x11c40bf879d197e 0x1f0c43684211bb2 0x122448d44839052 0x24544be884b0906))) (q (q (w 0x185c39d86c50da6 0xc941b683ef116a 0x285401c8403078e 0x182419f80a70806) (w 0x1224760848c8907 0xdb41f7848310ae 0x100c1e38325142a 0x120e304833f014e)) (q (w 0x1624246c4c901a1 0x214c42388491366 0xc941b683ef0906 0x182446f83c7142a) (w 0x5cc3038405014e 0x1f21f7c33f0806 0x63c50c84e3159a 0x29c002840307de)))) (q (q (q (w 0x1f619f81730072 0x32c13d8b0d04f1 0x9ee0538039024a 0x141c28ae7072d) (w 0x95c18282cf11fe 0x29c30486170d22 0x318450a43ef867e 0x1dc1c28a148907)) (q (w 0x6241f780c70906 0x1f4304800504f6 0x5cc19f80a70072 0x238c49a8e6484f7) (w 0x293c75d825d11d6 0x1a4445a89150556 0x34a413d83cb0c2e 0xcfc0b9813900fa))) (q (q (w 0x76c3f9407d880a 0x100c2008c41188a 0x2f8455086090796 0x29c0f18eb90212) (w 0x25ac19f807d068e 0x1f619f80a700fa 0x26f414482dd19c5 0x311456d82cf058e)) (q (w 0x1b1412982571b66 0x1f40ee8dbd116a 0x5ce304833f014e 0x89c641831f1d69) (w 0x94c6de8da90802 0x76e0538db303ba 0x18240ed860702e5 0x89a0b9c07d067e)))))) (q (q (q (q (q (w 0x10040c78c35159a 0x329c17082c483b7 0x396c09a42279c16 0x6fc426887b10b6) (w 0xdc19281db044e 0x5cc09280391396 0x94c6d988b50d8a 0x1f40ee8da91b7a)) (q (w 0xde19f80a70c12 0x53c0c481070bf9 0xb2419f803902a2 0x1f601b82e9024a) (w 0x359c2018dc31609 0x2cd45108cc30512 0x300c19f86091982 0x9cc5824107806e))) (q (q (w 0x43410e41518806 0x2d34338828501b2 0x212c30b82ab1d42 0x1f3c428873b12fa) (w 0x9743c28adb04ba 0x240a8860715b6 0x182408382cf05c6 0xdc03e84051806)) (q (w 0x181c28a4009867e 0x3174605800880fb 0x95c7154009806e 0x240ee8253166a) (w 0x2619f80a7006e 0xde06080bd02e9 0x140ee80091311 0xe6450a40bd815a)))) (q (q (q (w 0x4366e78616820f 0xc8a083c39f020d 0x53c66785fd08c2 0x4944d1839718ba) (w 0x78c01680bd05d2 0xda4013803503b2 0xb66178ada804f 0x29c5744151880a)) (q (w 0x231c47a83cb0ea2 0x9c40e88151c6e 0x5ce00488b5122a 0x76646383cb15d1) (w 0x2f40b982cf02a1 0x157c55041518012 0x22ec048801482e7 0x1ec440a8e3719ea))) (q (q (w 0x1a4440b8773101a 0x9c16781db8c2e 0x101445a862f0c72 0x76a10ec009017a) (w 0x2440a8bc90c72 0x76e01380bd080a 0x33d40c2808103b1 0x9c00488151c6e)) (q (w 0x1f9a0ecc1db059e 0x387456c41db96b6 0x762113c7e7000a 0x9742d3870d0c9a) (w 0x2f42028aa10a92 0x89c004881d044e 0xf2c4b541d982e6 0x33d40c2427b83b2))))) (q (q (q (q (w 0x1a24321827b0102 0xf2c71f82cf11d6 0x2f4202800903b2 0x217a0ecc227004e) (w 0x7644358785094e 0x89c0048811004e 0x29a20ecc17303b6 0x1eea113c507020e)) (q (w 0x17f41e482cf015a 0x5bc1f985df070a 0xd1c0ec82270802 0x76c0028aa10a4e) (w 0x5ce3f3851502e6 0x172c17481250591 0x76600382e90bfa 0x35020edc00717a1))) (q (q (w 0x1e4c5468227831a 0x295a13dc8b50c5e 0x33d413d433f800a 0xcfc20281d918ba) (w 0x135c3c941d9932a 0x265400481d884f7 0xda6015898483b3 0x2b3c2b589a30596)) (q (w 0x87405e8173142a 0x205205ec99503b2 0x231c40a41739c6e 0x24013817382e6) (w 0x76405e83cb132a 0x7644ca8150817b 0x265401340bd817a 0x5464c68bf2804f)))) (q (q (q (w 0x1e411883a302f5 0x1405585a080f3 0x876716847c83b3 0x25641a68319120d) (w 0x77464d82891a0e 0x8c60948d990596 0x1f6c0c5815f19e5 0xc8443f80451bc6)) (q (w 0x39ac118831b037a 0xa2428c8d99043e 0xb2c0ea81dd1936 0x8c6094847d0252) (w 0x53c23c845b17d5 0xb2c72f82310402 0x80664d82930252 0x77410c826b049d))) (q (q (w 0x1bc54b80688463 0x1be05189a706fe 0x26c2149c26515b5 0x23ec463431b836e) (w 0x4a45bf437f84ba 0x2e940f08d1e8747 0x14fc106857887df 0xb6c2f78a9a841b)) (q (w 0x120e09281da87e7 0x17c40fd85551bc1 0x175c3ca878b0f3e 0xfca271c67d0e3e) (w 0x1c0439684e30932 0x1e543c5879f0cfa 0x1e9a271c4cf0bae 0x155c314451993ba))))))))) (q (q (q (q (q (q (q (q (w 0x344c33e871f0be6 0x1e7c27185190932 0x1e9c2eb87950f16 0x175c39744e38f3a) (w 0x138e27185198f4e 0x360c2a48cc90f41 0x1e4c30987911182 0x373c132878f12fe)) (q (w 0x1e2c3cf818f0e8e 0x1c7c38086170f2a 0x307c3a345318cfa 0x130c3098d870a1a) (w 0x1464298867d0e02 0x14363d385d709c6 0x10041c689e10f2d 0x2c7c3a386a70d3e))) (q (q (w 0x1e7c155889b1c7a 0x1abc34487950f16 0x32dc24f8497116a 0xf2c2eb867d0e3e) (w 0x130c3b484910a0e 0x143475189dd0a32 0x243224bc4e30f4e 0x1e446ef878f0a2a)) (q (w 0x17cc3d08549092e 0x1c7c2868ea3196e 0x16e42cc867d0d12 0x2afa24bc7a70bae) (w 0x29ac191835f0b9a 0x31d47548a731462 0x32945d8435f8abe 0x16b406144e39952)))) (q (q (q (w 0x30e1a18b091712 0x2e245c58031167d 0x14661cb83228a1b 0x263225ac4b50d99) (w 0x12d636684b50a06 0x140e2b58af10c01 0x1462298c6671439 0x291421883431732)) (q (w 0xcc5ff8ae08a33 0x14545bb8be3000e 0x6740d08c8e8b43 0x2e241a18d788b97) (w 0x176637c88388b9b 0x292a2f7c0ab0dc1 0x18e61e585f784ca 0x21ec6a0850f0eca))) (q (q (w 0x132c20d89e28ccf 0x1be60c68c9e8837 0x2592391c08d0d59 0x1d1e39f88bb0dfa) (w 0x11541ad83cd1cf9 0x2b6c46788bf118e 0x13e441887d31692 0x1e3e3c3849d05ba)) (q (w 0x126c1e682591199 0x309c4628a29092a 0x1fc443c88310fa6 0x350c398479f8f0e) (w 0x9646ea85890c52 0x309c514849504ae 0x13e443c87d31692 0x1fc41698e79110e))))) (q (q (q (q (w 0x2184264879f1086 0x3a123cfcc390f0e 0x97433e86890726 0x1fc443c88310fa6) (w 0x125624e849b092a 0x34fc1508b350535 0x243c51085fd03ce 0x31c05181b08537)) (q (w 0x207c3d280731a32 0x199467f830504ae 0xa6c16782e3179e 0x221c2018503008e) (w 0x222c53e8995092a 0x3434626849d10a6 0x202461c878709f2 0xf4c34f44958f3e))) (q (q (w 0x2fbc61388c7098a 0x127645a89151922 0x21e424e87d30c51 0x125442188611062) (w 0x2b6a24ac7871872 0x125424ec25905b2 0x2d224ac7870fe2 0x231c09e8bef072a)) (q (w 0x2d645a8637118a 0x2fbc34e84cf184d 0x6b405a83e107ce 0x20c43e98aab0c52) (w 0x1fc43b2825b10f2 0x2cc205ac4950f0e 0x1e1c24a80b505b2 0x89c3d240b58fe2)))) (q (q (q (w 0x21b430b8dcf0eca 0x21e441887d3016a 0x1d9205ac7f110f6 0x97412d88871aba) (w 0x210a09ec0b50fe2 0x3adc65f809d1a52 0x21e441887d3027a 0x4f630b80b50fe2)) (q (w 0xe564fe80d70965 0x2cfc5cd840f03e9 0x45c08c880910a6 0x21b40ab89fd0212) (w 0x125643080b5027a 0x1c9c74284531509 0x246c26488c306b2 0x22d448a81ad05b6))) (q (q (w 0xe4c344873b1266 0x218473c886d0cfa 0x358404b80910c4e 0x2744218c39092a) (w 0x20c430b8cbf0b32 0x1fc443c813d04ba 0x55c1ca44958fa6 0x222a1cac8b50da6)) (q (w 0xa424484610bfa 0x32045b6832310a6 0xd8c1be8c510d6e 0x21ec067839510c2) (w 0xf141b683c710da 0x2d424a88870806 0xa609e8adb059e 0x20c43de84c71895)))))) (q (q (q (q (q (w 0x18de09e886d10f2 0x243c44181c716c5 0x12641ae84871116 0xa430c8637061e) (w 0x4e428088c708a2 0x1bac45a891510da 0x2d424a88870e7a 0x25c0488adb059e)) (q (w 0x4f430b8831197e 0xc3e3f888790fa6 0xd1416a815f1011 0x4e442984a10686) (w 0x4e605a813d10da 0x4e423f85dd0e61 0x13ec1f883130722 0x245409e886d06b2))) (q (q (w 0x10b209cc3ab116a 0x21b427f86c50992 0xc4e09e88b5122a 0xd0c44181c70a6d) (w 0xc441ad831310a6 0x4e427f838f07e2 0x1c6435886c90d76 0x21b46b086190006)) (q (w 0x1bac45a89150166 0xf1c19283ab0e7a 0x2b6c24a88870806 0x20c465f80970122) (w 0x21e43e9813d0c2e 0x11ba09cc30f0fe2 0x1adc5b688530232 0xe54014886106c6)))) (q (q (q (w 0x22d43628139019e 0xf1c19283c506da 0xa624a88870806 0x13fc09cc4c91895) (w 0x4f445a891510da 0xc460358384861f 0xcec35b8a510645 0xc4e05a887b068a)) (q (w 0xd3c2a480271c35 0x27c45678baf1106 0xc4c42984891116 0x21b43f8836306fa) (w 0x4f41e38325078a 0xc42013c403016a 0x1e940c480c900ea 0xa412b830f004e))) (q (q (w 0x1cf437580b5078a 0x9e24a88870806 0x3d40a580b71851 0x2d440f87a50312) (w 0x42405180a70d6e 0x9e01380811176 0xbc0398041179d 0x23e406580cd0646)) (q (w 0xa60c4887b0072 0xf41918079179d 0x324066805f007e 0x30b401486b700d6) (w 0x21ec07a80ff01fa 0x112434f40298312 0x3ac41e6862909c2 0x5e426184d9118a))))) (q (q (q (q (w 0x21ec0c480291722 0x1254443886d016a 0x96412b8bc70212 0x1f4c30b8831197e) (w 0x2740c1815510f2 0x4f43f880271086 0x9e3d288b50c5e 0x21e441887d30219)) (q (w 0x9e3f880270eca 0x2c2444383cb0fd5 0x4dc0ec80c31706 0x19f438082570a2a) (w 0x2c013821f1a56 0xb0c1804029800a 0x87c05582550052 0xa60848e29004e))) (q (q (w 0x28e41ec86130b49 0x32ec4ab888704ae 0x1d9436b87010102 0x210c4ff867d1176) (w 0x9c10f81090052 0xc45bd83008053 0x22ec0aa808104aa 0xe6084802713fa)) (q (w 0x158c0eb826f0a81 0xfe1228bda807b 0x242c0c480870ec9 0x112c35c8177189a) (w 0x16344f28399073a 0xf143a3836d070a 0x20427c88790fa6 0xd641e588bb0096)))) (q (q (q (w 0x21843d28a0d1186 0x242c718404193fa 0x210c04c8c9113c6 0x283426483590082) (w 0x21e43e988611186 0x22ec025867d0dae 0xe4109860913fa 0x1adc06f80e7019e)) (q (w 0x221a020c1090052 0x210c7108a3904e2 0x9c46283cb1906 0x2fe203cc67d0dae) (w 0x1ef40e083d30652 0x210c30c86e303ee 0x131c5a784c50952 0x1f4c430896d02ae))) (q (q (w 0x22d435788791062 0x22ec03c804b0c12 0xcc0158c1713fa 0x42401380410026) (w 0xa601480390426 0x34ac3b28b7d1085 0x106013821f12ae 0xa0416182bb1011)) (q (w 0x95418081c30212 0x185c34088bb0102 0x39fc013821f0212 0x2d0a01cc03900f3) (w 0xf141c2831d0732 0x307c3b240a787fe 0x16141b68c35078a 0x21ec05388870b16))))))) (q (q (q (q (q (q (w 0xe41098079004e 0x1bf433e87010c12 0x29e014886d0e7e 0x1ef437183290381) (w 0x21404486190c4a 0x39ec5fc87650892 0x1f4c1e5841112ee 0x21643d88791062)) (q (w 0x16cc1388b7d0ec9 0x162c2c68887010a 0x210c647808f0b12 0x33c0848027014e) (w 0xe410980790d6e 0x1abc317860910c2 0x21b439f86fd116a 0xe60848e390052))) (q (q (w 0xb4c3c3818b18c5 0x1e61678b351012 0xb7440481250f0d 0x62c333408585aa) (w 0xb4c1378787110e 0x2cd403c8809179e 0xb3c3d280851116 0x95412b821915b6)) (q (w 0xa44368027182e 0xe401580250062 0x21840468e7a804b 0xe608481848053) (w 0x210c143809314b9 0x45c5308b8f056a 0x1f4c4fe81830236 0x185c340864d1062)))) (q (q (q (w 0x36440ac886080f3 0xae415a86090236 0x9c41882530386 0x56462d4085859e) (w 0xad2044c8311b22 0x22ec08d808903a2 0x21e43e980850102 0xb3c013852d0466)) (q (w 0x1e412b86170d02 0x216167880915b6 0x61a053c4910229 0x38ba05ac4230232) (w 0x12c04382530386 0x9c41888bb0102 0xee205bc73d0c56 0xa7449740cb88ce))) (q (q (w 0xf24033896c819b 0xd7458f8d1281ff 0x4f62af8d36822b 0x23120c3c4671c71) (w 0xd40af41398272 0x74623e8b7f0596 0x83c429834519bd 0x1e1c314814f0e4e)) (q (w 0xb244048a2905a2 0x18241f082a1054e 0x38845e785fd0c02 0x9c4135826f0eca) (w 0x9c43c88310fa6 0x9456d82cf0272 0x162c3ea4287903e 0x21e441888870726))))) (q (q (q (q (w 0x13ec1ac867d0e5a 0x1624398430f8272 0xa1c2fe85b30baa 0x13ec56d82cf0796) (w 0xa1e2f4830f0272 0x25fc42981d11011 0x9c143888b0912 0x207c0128adb059e)) (q (w 0x7445068c5a83a3 0xeb466541d1903e 0xa1e1b683cb064a 0x6b468887d5184d) (w 0x2a43b283e707c2 0x1f4c0e181ef04a6 0x19f439688791062 0x9c2d985890bd2))) (q (q (w 0x4e41e581d104ae 0x61c5068c4a861f 0x1d9422483e10fda 0x38e40548e15003e) (w 0xd4c1e083c70736 0xeac1878537064a 0x1cf4375887b10f2 0x15244f888830b66)) (q (w 0x4e41e580270b6a 0x22ea0c3c1d104ae 0x84c2c2430f9522 0xec418788528623) (w 0x27c44418325065a 0x210c1e581d104ae 0x2e7a187c139030e 0x60c45d8053003a)))) (q (q (q (w 0xeec05286b7019e 0x7bc5308c4f04a6 0xc3c29b85330386 0x15240c388431c42) (w 0x1bac4f885b51106 0x18bc39f89190e7a 0x95c09c83cb116a 0x187a0c3c02703a2)) (q (w 0x20c43e9811b06e6 0x77c583430f80a6 0x20240af881f0627 0x60c45d8039061e) (w 0x210c35b83bb019e 0x9c05480a1014a 0x22d4317873f1232 0xc3e04081871116))) (q (q (w 0x344434e8493184d 0x36841f383e1035a 0x57a194c67d0d12 0x220a1c8c1dd03be) (w 0x46c29b808900f2 0xae440f866d03f2 0xe4440482d51202 0x8cc18782530386)) (q (w 0x95c39e86eb0c56 0xca43b280270b32 0x4e40e881871116 0x1e63e9883110f2) (w 0x16140c1804d0cc1 0x46c08b860f0112 0x7bc2f989010572 0xb5440f866d03f2)))))) (q (q (q (q (q (w 0x8cc43c88310fa6 0x1cf431588ab004e 0x22d4317873f0dfa 0x484583881e8113) (w 0x29442186b70f1e 0xe4462782530152 0x1e414380891012 0x61c44583290eca)) (q (w 0x21e441887d30b32 0x74412b8139004e 0x9441b6831080f3 0x210c3b280a9078a) (w 0x221c1ec83eb0b3a 0x9c0e8825700f2 0x4e41e5873f0dfa 0x94c63483c680f3))) (q (q (w 0x14f209cc5b50113 0x61e4f8855f077e 0xb7440483a30f0d 0x746167802705aa) (w 0xb3c0e8890f1115 0xa1e12b885315b6 0x1c040e883d51989 0x19f456d8a4b0b16)) (q (w 0x95c421852d0fa6 0x2e6c4298287110e 0x746429881f004a 0xa2143c32f17f1) (w 0x1d9461c873f1232 0x141c42183cb0822 0xa603c886d132e 0x115c23c80250c15)))) (q (q (q (w 0x396438b8aeb0646 0x1e4436887b0052 0x1e92014c1d110a6 0x1e4436887b137e) (w 0x1be44d241d190a6 0x21b428386670796 0x221c39f896300f2 0xa63d281d10052)) (q (w 0x157c4f88d651ccd 0x1d94130862283a3 0x204054892912aa 0x2024044811f05aa) (w 0xffc35b80cf0626 0x1f4c6b28c0f12b2 0x222c40f802510f2 0xa4231851503a2))) (q (q (w 0x22603c886d004e 0x47c16a82ef12fd 0x193401488091382 0x93a130c6170d02) (w 0x22413081df0b42 0x1e443681d11116 0x14540148463004e 0x243466384ec8113)) (q (w 0x3dc6a542ef83be 0x272435b82d30f0e 0x8640e181e1179e 0x9441298c330eca) (w 0x2044458041016e 0x2704130811f0dfe 0x19341778809010a 0x9404488870c2e))))) (q (q (q (q (w 0x21b443c87d3103e 0x1454014802700f2 0x1e940c581308083 0x151c5bf8ae701d2) (w 0x1e443681df058e 0x14540148463004e 0x10412b8adb059e 0x1e1c0c587a48053)) (q (w 0x2b6c014880905a6 0x10412b807910da 0x207c0128b7e8053 0x95c0138adb059e) (w 0x1f842fe40278082 0x2b6c13082cf1116 0x10412b8029004e 0x9e03c886d10f6))) (q (q (w 0x21b443d8b510f49 0x394c429402980f2 0x2df404681130772 0x193443d8ae50f0e) (w 0xf2c45a86af0c2e 0x10443b283ff1086 0x1063d2807910da 0x207c0128ba114d5)) (q (w 0x1042838029062e 0x2bda012c07910da 0x1e1c74f888b0ad2 0x9442987a515ca) (w 0x19f402085070052 0x9603c886d10f6 0xb3c2b8858b18d5 0x221c33e870115b6)))) (q (q (q (w 0x3502013c027004a 0x21b443d87a50df2 0x221c132876500f2 0x341a012c027004a) (w 0x9e66c8d6b051a 0x92014c6050049 0x1e242eb80418c0e 0x2b1c3038aba80f3)) (q (w 0x1da45a884d709ba 0x1e0426186150b12 0x34c1bb861e810b 0x29244ff83b71cf6) (w 0x19343ba876b011a 0x282439f89190c2e 0x1ddc1e584110e8a 0x246404289970a0e))) (q (q (w 0x1e433e873f0e5a 0x10c429840798f06 0x2164cb850715ba 0x26cc044ca250fa1) (w 0x2d04600876c816f 0x1e603c877284c3 0x23452484a9076d 0x1cfc326891913c6)) (q (w 0x1d1420c877b0c2e 0xf2c2088531085e 0x1ddc3c0850715ba 0x254c48f8afa851b) (w 0xa3603c8781051a 0x1e0418c826115f5 0xbbe5a8876884c3 0x265c1ff88dd04c2)))))))) (q (q (q (q (q (q (w 0x1e63c08079051a 0x9861ff83430d65 0x2aea146c4390969 0x11d422b828d1cb2) (w 0xd04177428d8a0e 0x1e43c08507051a 0x9843918776851b 0x10443a283cb00f2)) (q (w 0x27fc3a242ef851a 0x9843bb81090822 0xbbc3bd842f08f2 0x1e0403c828d12ee) (w 0x9860ef8c4e80f3 0x1d0a146c6070ee5 0x1cec37682ef8a26 0x26fc53e87830eee))) (q (q (w 0x2d443bd828d004a 0x1e143c0876909ae 0x89c3b4428d80f2 0x1e143c085f70e8a) (w 0xa3428383cb00f2 0x2345c98b7c80f3 0xc3e1cf8414851b 0x171a188c1651885)) (q (w 0x131c3de439f81b2 0x2343fc43a3898a 0x23442243ad8e9e 0x124443143b18ece) (w 0x11bc23884210ef6 0xf9e088807887ab 0x2f0a20ac6f11abd 0x35da211c081078e)))) (q (q (q (w 0x173c23c442d864a 0x12462a48c3a8873 0x54224ac3ff0789 0x5462bb831906c2) (w 0x33b2250c4210cfd 0x23472243e787ce 0x1b840328b5c896b 0x25b2263cb2f0686)) (q (w 0x2b41e48005097e 0x87c3704345868a 0x11ea270cb2304aa 0x87c0d288d301de) (w 0x95c7158e5e88f7 0x1945878b5c89ff 0x11ec12884ff0dc2 0x181c01284e10386))) (q (q (w 0x84223dc4c7110a 0x138612a84c78102 0x25b462b847b069d 0x18bc0c1808116be) (w 0x2c0038155116a 0x11ee296816701ce 0x24bc42a8e771015 0x3b423d8885165e)) (q (w 0x1b82076c15501ce 0x9223dcb211aae 0x181c0e1832511a6 0x2ac032825516ba) (w 0x55473b44ff910a 0x161c1b68b5c8a83 0x144c19281f115fe 0x3354370804911a6))))) (q (q (q (q (w 0x1cfc16788d10dfa 0x70c0ee888515b6 0x94412a894904ae 0x181c012823310fa) (w 0x3b414883008ae3 0x15c405580ad0dc2 0xc9425088548ae3 0x2d7c4b681c313f2)) (q (w 0x3c40748e3904aa 0x942b8880b0016 0x218c18082810c0e 0x3abc6ad40e98c12) (w 0xa042b8880b01d2 0x36bc6d440e98602 0x3a400284a1815a 0x1a0430b40e98c12))) (q (q (w 0x15c42a0880a8aef 0x2d7c074834510aa 0x2a4c2b8824908f6 0x9521a2c0e901da) (w 0x3b41a28da90bde 0x2bfc2c140e981d2 0x56437e858b0a26 0x1824270873f10c6)) (q (w 0x940f6823310fa 0x9bc44488850c0e 0x93c1048c13049e 0xdb431c83c083db) (w 0x1cfc19286fd13d6 0x2f6c444851311a6 0x75c1248203110a 0x181c01281ed0386)))) (q (q (q (w 0x6d438380a90ece 0x368c1f1859283db 0x170c44487670bb6 0xa041478d070152) (w 0x202c2578b5f03d2 0x21f44198cd50602 0x1c0f6887f0fae 0x181c01285130a5a)) (q (w 0x1c4c30b869101da 0x82633e87010e7a 0x2154074c11f01d1 0x202c5bd80f113f2) (w 0x8244428cd50602 0x3c6076800b000e 0xc04148828f05e1 0x3b607681ed01e2))) (q (q (w 0x13fa078c4a10dc1 0x3b430480f108f6 0xdb44f588888413 0x1bf45ae83c707fe) (w 0x2ec39f832510de 0x22140ec851311a6 0x3102124c0ab000a 0xbc629e83c70b5a)) (q (w 0x21540ef80e91015 0x145469582f10686 0x70c104824903da 0x3b407880ab04aa) (w 0x3a63048607004a 0x288a076c6ad10c5 0x1bf42c089e30c1a 0xa1a078c3730e7e)))))) (q (q (q (w 0x197c19886991656 0xdcc0fb82170cc2 0x21ba0f6c73d0dd6 0x27ec07684c30f92) (w 0x7b4028804d09fa 0x16340788427083e 0x7dc36986fd0b02 0x218c1b988b50e7e)) (q (w 0x181c01286090a26 0x8cc43e8833110a 0x1b82078c0e9108a 0xf9a050c0a50142) (w 0x10a104c87f15ca 0x366c4f1888508aa 0x181c0128515083e 0x18643de82091016))) (q (w 0xc9400f87a702b2 0x222443783bb1492 0xf6c1e889190c5e 0x27fc1ca83dd07ae) (w 0x20cc076873f116a 0x218c1b987d710fa 0x10e30488450102 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,963884132261617799),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,435608955238972847604703857335122530582538),(16,59485062437019639940397353020015870024),(17,1121523315909451977),(18,1982578),(19,73451135912689120964960431),(20,1794162),(22,131953878040623),(27,7711536246266635911313),(28,19194372110),(29,14362787926),(30,8892371099300633370793),(31,8892375574860365389991),(32,1532018),(33,74961001716934724350312465),(54,1121499123834839191),(55,936862535705043083),(56,377),(60,123709487775768),(62,1859771),(63,40047192331988312521137636160897663115),(66,73451135908185524089356503),(68,74962293214230107460862152),(71,59379735453738),(79,1582191371073917348503010435743750),(80,9150373270768808222840),(83,12618117929805699014681),(90,856757880895007686586643202067),(91,9150670554529072283848),(92,6789090952341408063631),(93,74961887300266249642098785),(94,136903090692231),(97,72846304045475188767637681),(101,100948589850123809736286222),(102,8523229028602338467990),(104,66528171884636),(116,9150517408498885935224),(118,9150566911254771392526),(120,9150620991290315456632),(127,981898531509198990),(130,54407565547911714012545164),(131,121509928083591),(134,450396249775161361),(138,2292172282847613265363495274553378),(147,968367938397724810),(153,117659959230615),(154,12618090910408166268998),(156,72845455409661261185933454),(158,1121528813869990059),(159,15975704609030874193934),(160,69521647356566916719821000),(161,1270064576364503050),(163,131953543487662),(164,1080966727188471920),(168,614091105863399089379644924072),(175,1035928528602734689),(178,1121523862779265176),(182,68010231737543660301041803),(183,1026944424327389391),(184,363),(185,1008923976758657104),(192,19193348118),(193,19193348110),(194,19193315342),(195,75264524642109966758838415),(201,1013426478417846350),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,1657386792259289135),(214,222108060024866),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,194621209362531),(227,31133529501154859706105866),(232,75264524642109967967109296),(233,10847144912192706764806),(236,8486434621845811880075),(237,8929061901823173116039),(242,8892371075109162901638),(243,1035923583082487942),(244,1035927981128999046),(245,1035927981531652230),(246,140212952509275430030692416387721703079946),(248,1612345298024603689),(249,7302553858654636807934968194465862),(250,9150666050926625734753),(251,6577274922),(254,1040455770481967273),(255,8855405529915917942896),(256,614091105752651048400706789529),(262,9150666051479267647654),(263,128102769434758),(264,213006),(267,163830319898634),(270,8486470643495065673878),(272,102266259734699),(273,95669055742090),(274,102266125508746),(275,125359426347153),(278,856720401243530424248489656346),(280,8892172917275381571719),(286,1360149213027319846),(287,124836680667683414369230882),(303,1360149213027319825),(304,1040432131049119883),(307,109411956125728340584022056),(317,123709890977978),(318,16711614569),(322,168228903346194),(323,50033148420166),(325,968375087236817043),(326,12323713188934277783569),(329,7583760401),(331,767595368392434672892147269682),(332,1089971177462849682),(333,5050919227133993620111968058015878),(363,11437526317883373985814),(367,9187573055923462471825),(375,13355960685452182904911),(377,136351858475160),(378,103371201177185291808202822),(391,75264561576127762179670160),(392,70125962498741015371522135),(393,8523238035801190350995),(394,14794739153262386675778),(397,131953543487632),(403,63228026216527),(404,36573695829050972950511633),(407,335),(409,8929264587446643253417),(410,12027664488512367419398),(411,12027736546106405347334),(412,12027736550504451858438),(415,932347389729431687),(431,9187573055923462791344),(433,1085487920612253835),(434,916150590515426508145647042576),(436,114363102060679),(437,1450040),(439,74962256293718157952106630),(442,2028466290842674116885172300431366),(445,12175256455500821782538),(447,544997683829014575),(456,824254950284402785),(457,1855545175393804336),(458,6107512851),(459,113813212414094),(463,13651108582383788711955),(465,117269494288334069109948482),(466,995390085313699978),(470,927841588460568591),(472,1117005966950203407),(474,1504246261309063238),(475,1504246261309063182),(476,1504246261309030414),(477,1504245711217672206),(487,123314603015258981840576578),(490,846825948315481241548315213846),(499,123705259122711),(500,7896138809287613046923),(502,2271877492634163252127011237855298),(503,9150666051479267565703),(505,4237642503471852493875556038549682849250222114),(507,65894168840374084862853258),(509,1121528814205788361),(514,1425454),(515,1121528813467541680),(517,1040449725315235974),(518,8301989696356596957238),(519,9187559539076192723097),(521,57491443542417847953778846112267059206),(522,960749673774033640112840310822),(523,72543814313632103021019278),(525,50033618231375),(526,2332724718724998253256490438705158),(529,936857583808274447),(532,995415928132460742),(533,12470512451469814947858),(534,936862531476611143),(540,1103500118689472662),(542,8966158069548157690003),(550,2028471242300489109506482273075206),(551,132506654998729),(558,4427691511731695591458),(559,106394622693045905977901153),(565,1540279456911474758),(566,1540279456911474710),(567,1540279456911376406),(568,1540278906820018198),(571,968389381894381715),(575,1585333595798208599),(577,8929061901823173140615),(582,544998784078979163),(584,1612416767421636646),(586,1085491219147604110),(587,136349911769201),(590,3154452505),(594,199019188535338),(595,53332421566489),(598,1558296054712647754),(599,8486322025807343861928),(600,1558296054712582170),(601,1558295504352788506),(602,12322934004626561294353),(604,133055739748507),(611,1171482),(618,1121528813870080169),(620,1026942225773822109),(621,136904768422005),(625,75264524642111064458494120),(626,1585329197751689233),(627,1117015867253014608),(628,12987052816778924777545),(629,359),(630,8597025012095827361942),(631,824242854582894678),(632,9187564043226314096814),(633,1288077327485755417),(634,75264524642109967161540760),(635,9187568551774012547272),(638,1558296054712623130),(640,193520556802128),(641,136905372598441),(646,8523413693780991590574),(650,1982691),(651,1884387),(652,73450766905738508937314406),(664,1035946125889773774),(673,1085492869622661277),(674,1288129559455784974),(681,13208413748962376736809),(684,13282160193960348811304),(685,13282196222757367775272),(686,15053083657681976754216),(695,93469628833838),(697,1080943082922696719),(698,1080992019110232232),(699,311),(700,9150666051479267508390),(701,15385107038258634383442),(714,16108069036),(715,15906611372),(733,4243215057748501389391),(738,569508639874179046496250413171),(741,199017712181283),(742,571996610502402717420214378634),(744,13355960679953819361322),(748,8265069139327850340378),(750,1675405039932162132),(754,136355885498580),(755,134706416484532),(757,8892357580805170086086),(769,1121530463204581529),(779,432),(780,14351864145614343323654),(781,8486466158039661658246),(782,14499438098204019736582),(783,27203266064684118037315590),(784,213311967002658),(785,4206308036808745959442),(786,14942159955973048975366),(787,15089733908562725388294),(788,224856839094306),(789,3449143),(790,508963937866678320),(791,3514655),(792,3547439),(793,8043712773423704948871),(794,102266662387880),(797,3547417),(798,932341891634348167),(799,3318043),(800,3350811),(801,3383583),(804,136904768413849),(805,1117015865104793657),(806,3547423),(807,216060746072098),(808,8929260082742000615462),(809,14499591248083033849922),(810,963869287847886934),(811,3187043),(812,120410953146515),(813,3186983),(814,213858098962442),(816,2435177406953227894790),(817,3350827),(818,1121528813870252205),(820,463901001343385614),(821,995409880751382726),(823,91282754655808581957632014),(824,3186995),(827,3350835),(828,3383607),(829,9187568539678109270162),(830,413),(832,3547447),(833,14462787817083278524440),(834,1121523314164433063),(835,80273610948675),(838,8892267494516890919078),(840,3547457),(841,3187015),(842,2332732150294574988236856272109582),(843,3219787),(844,14647165200672710262850),(845,3285329),(846,14942313105852063088706),(847,15052993570294320398402),(848,3318087),(850,80273610948709),(852,1035908187906162790),(853,1661872248266997774),(855,3514703),(863,3383639),(865,3449175),(866,3514711),(869,2434136767347830231678982132613144),(870,1094496220117393614),(871,3416411),(872,64985297241889629805297678),(873,3514715),(874,1080944184179867760),(877,3023201),(878,14429577351),(880,1116972981198831736),(883,927844335696650318),(884,347),(885,3449191),(886,3416427),(887,125906296438807),(893,1103514963975757970),(894,3481963),(895,157236001693722),(897,132506990280785),(898,68008940267284170283802679),(899,96218677321870),(900,409871001766641678),(901,13577312604388663763017),(903,120409006760075),(904,1121529914053157045),(905,3449203),(906,1121528812594897041),(907,132505983885488),(910,64685206127272410331078795),(912,1121514516997619865),(914,8486326530506415587462),(915,123314123386405015691821122),(916,48384350666807),(917,122408203798455938494070850),(919,7785554012),(920,7785513052),(921,1121530463741853896),(922,131956428611680),(923,118210789040281),(924,8855419053355559501905),(925,416),(926,420),(927,424),(928,136905506611381),(929,1630365194092503119),(931,936862529194639382),(933,3357699279667998572614),(934,123708548259985),(951,118211594543305),(966,463920795237351503),(980,1085463728604979342),(981,157236001693710),(983,819735405792378934),(985,102264380407942),(986,202317723664464),(988,927821796849270862),(990,14315123807345938333762),(992,981864992377716826),(994,1008886590141939808),(998,9150670554527931392200),(1000,9150670554527931400392),(1002,63140763971218915807341201539184787522),(1004,1693419988130267185),(1006,1085468127255666827),(1010,1085468127255675049),(1011,1040455772629557383),(1012,64383048328715367900954771),(1015,7932820613957418115208),(1017,73148277209932459366023190),(1021,48384350666774),(1061,1666464917665529957),(1094,95667176218673),(1095,12322934001327489499206),(1096,196819561537603),(1097,7748470262960195641433),(1098,113813011112078),(1099,1612416773058781282),(1100,463919145969901590),(1101,1441288232415461424),(1102,1085494517749383337),(1103,931005871798895180185370263648),(1104,9150621011629736509529),(1105,1085481321395208337),(1106,8486322008206566809616),(1107,29058596912),(1108,19260702768),(1109,3449209),(1110,193520556769360),(1112,86322065752154),(1113,9187564032779745624237),(1114,428),(1115,132506654736553),(1116,5301813265),(1117,180238),(1118,6899875013319594303622),(1120,544999334170427496),(1121,6510305360),(1122,6510313552),(1123,6510280784),(1124,1085469776858718353),(1125,599232500034115663481835536518),(1128,3481959),(1129,63228831383590),(1130,1040449725315760270),(1131,544999334170386520),(1132,66528238960696),(1133,74962256293719262832951494),(1136,7584153680),(1137,544997684231667760),(1138,119860392173706),(1139,1026937277300465809),(1140,11142297321521979711530),(1141,175929444204591),(1142,30790016974870),(1143,216198623187353617),(1144,1085481322938507406),(1145,108205613165563492789141574),(1146,1585329197751664657),(1147,118207566995527),(1149,544997683292143664),(1150,15200662114420499546160),(1152,1396182408629731366),(1153,1026919683100868776),(1154,20106885878558996460207921833785753618),(1156,1288082823433101326),(1158,1044962122311065775),(1159,136905372786872),(1160,132506252337312),(1161,136351925583929),(1162,3514721),(1163,4132543606551738720290),(1164,3481935),(1165,193520556793944),(1166,8412728729038447321295),(1168,3481903),(1169,1089987120515678387),(1170,1040455773166362759),(1171,391858252256043022),(1172,252231819058135054),(1173,963870386218524806),(1174,463901001410535438),(1175,1040432131183337622),(1176,9150593984536427307062),(1177,3416445),(1179,1121496924475826326),(1180,824241204979908742),(1181,3383631),(1182,27808651550416138681237526),(1183,2744607),(1184,936862535235518603),(1185,1504252308622983182),(1186,7600900817820719300686),(1187,1044962120432017583),(1188,1040432130981970062),(1189,14429085719),(1190,8892344067255361183910),(1191,842269349062525062),(1192,13208413754460270542886),(1194,30789546983438),(1195,842269899086766219),(1196,932347939015483531),(1197,118211795673235),(1198,9150670557827942449320),(1199,16711983288),(1200,842274297670213779),(1203,1080987070167130256),(1204,8855473083357954695207),(1206,981898531508961418),(1207,968388282986643591),(1208,102264245706767),(1209,113812742193233),(1210,15906472108),(1211,1085492869623087313),(1212,8855419003328787046479),(1213,30225580672276283699380230),(1214,3416435),(1215,8120623152),(1216,199025228611682),(1217,828762946816860199),(1219,1666398390298755122),(1220,837765749099577482),(1221,136349642858551),(1222,1085492868750647503),(1223,13208332681418425950255),(1224,175929981067312),(1225,1504253408134668358),(1226,118211393020039),(1227,132506252443855),(1228,96218408665137),(1230,131951059410991),(1232,118211393167510),(1234,202317723467824),(1235,114363102093451),(1236,1026944424931451080),(1237,68915634731086982579347628),(1238,1085485721589465289),(1239,50583642456090),(1242,8523413676186657964167),(1243,74960263838165128617181336),(1244,1026942225236975816),(1245,1117025762320228430),(1247,73148535509391543813988509),(1249,1914056233065988110),(1250,15975668591229508444182),(1251,8117274542246364061835),(1254,12618117935304398225478),(1255,932353984919879819),(1256,16712106153),(1257,819734300642893839),(1258,819750799357165583),(1259,1080957378722119729),(1260,157236001456153),(1261,100617461899411),(1262,66528171720760),(1263,64986515114354248252702858),(1264,827042477460455760500823244872),(1265,50583642456143),(1266,53332421525578),(1267,127007620407462),(1268,1080987069696835665),(1269,199019188731978),(1270,109412682498185),(1271,8296332496021207130562548075782162),(1272,1121528813870252208),(1273,1237006),(1274,132506722214096),(1275,69823878608786598065922194),(1276,1040449725517127830),(1278,213014),(1279,5301780497),(1280,4243161012903637884942),(1281,13577312604388730871887),(1282,1085494518957400233),(1283,1585333595798102089),(1286,6510305368),(1287,36272091640008665385730114),(1288,846849518089030855946956030024),(1289,1121530463204597913),(1290,114363102478471),(1291,932356186828890247),(1293,30239925518358),(1294,1035946125889749192),(1295,8486466158589753508040),(1296,8486331036855090659496),(1297,63779392733266),(1299,13208413754460270772294),(1300,3691380761),(1301,100952906816085069752877070),(1302,8560329705974331457736),(1303,1040455772629491847),(1304,136905574195431),(1305,62127708962833),(1306,1080992019110232231),(1307,9187523510829667696793),(1308,1585329197751697487),(1309,127008761258150),(1310,1396163716999209010),(1311,544755278848754778213436227722),(1312,100949475365906288218857546),(1313,1693481561117065304),(1314,127008023134415),(1315,1121528814205984976),(1317,7583957040),(1318,1237135),(1321,1657386792527716369),(1322,36573880323514957749043234),(1324,63228831416362),(1325,26391433527334),(1327,8486488679886492393677),(1328,3288653839),(1329,355825057190330382),(1330,1657386792527724561),(1331,53332421484570),(1332,981899081869263046),(1334,136905573720217),(1335,13208386727914704134223),(1336,123623216985055448723996682),(1337,1121529914053157077),(1338,188022327369750),(1339,1013430326641533073),(1340,74961296707196870690463759),(1341,1540294300318351379),(1342,1089990971021189321),(1343,30789479874577),(1344,66528037232687),(1345,1657386792259428431),(1346,208914994831452),(1347,9150675063618673508408),(1348,968374537145409671),(1350,1288131757673406486),(1352,14430027799),(1353,792729753094414482),(1354,33853797224887238302957602),(1355,114363102224523),(1356,8486488680436583743688),(1358,1666430276203339874),(1359,1117024661197946937),(1361,2068998919981883390543564107759622),(1362,75264524642109967228846280),(1363,131957033328807),(1364,16711614581),(1365,3758481425),(1366,62128917250127),(1367,127558852821031),(1368,931039717331005828323848421448),(1369,1711434386572714076),(1370,1666456668710273139),(1371,544997683829080120),(1372,1089998117846769830),(1373,1089990971021230278),(1374,1085494518957547718),(1375,1085494518957662409),(1376,133605092679827),(1377,1693419988063158360),(1378,127558852821063),(1379,132506990485703),(1380,21476286520),(1381,96768432914478),(1383,132506722107595),(1384,9187564041576107335884),(1385,1085494515534741673),(1386,199018182058061),(1387,4427691511731091611682),(1389,458800),(1390,1085492869623152852),(1391,24294293571),(1392,8929061901822569136274),(1393,1089990971021205705),(1394,1085492869622636697),(1397,1089998118048161993),(1398,21476352048),(1399,111834788989416825252872242),(1401,1121523315976560841),(1402,127008022913159),(1403,136905439903965),(1404,9187568552323835527389),(1406,136905439715529),(1407,450385254390497290),(1408,96768164479022),(1409,8929174493463661822102),(1411,842273746773524627),(1412,1044962122311327951),(1416,1026944424797143240),(1417,9187568551774012473544),(1418,1612351895497400390),(1419,8043748804420351656137),(1420,569514684466392652439331405958),(1421,9187564044322335940742),(1422,136903493353653),(1423,1842034376712790050),(1424,1040445325121503367),(1425,968376736504135827),(1426,19949268501703615915835398),(1427,9187564043226314367183),(1428,886437913989574825051809439842),(1430,8597218666330316988586),(1431,1040449725315375251),(1433,1067467474789310662),(1434,1121499123901980838),(1435,12618090910408166268950),(1436,12322934001327489499150),(1438,116009685147786),(1441,1026944424864284879),(1442,136351656902713),(1445,126456320385123),(1446,1747451634289860642),(1447,14942272563556993163270),(1448,1026944424931295389),(1449,1026944424058880157),(1450,1819509228327788578),(1451,819754099772031030),(1452,1085463729074946190),(1454,932356186829086859),(1455,8486322025257252274310),(1456,896312544523829383),(1458,1013430876330262673),(1459,8117409665079062012051),(1460,891425033308082321392344514600),(1461,1040428282691272873),(1462,968388282986668167),(1463,11677589519),(1465,1103514961828012178),(1466,118210788909194),(1468,576949579437753854169768378502),(1470,157235464552465),(1471,1040432681274695830),(1472,788210208669253766),(1474,8523413684433464967302),(1476,1040455773166624934),(1477,69823804979453883109982342),(1482,63779392602162),(1483,1121529364297343187),(1484,125908511481958),(1485,127008023109782),(1486,936862535705018507),(1487,445878354550276102),(1489,599232499111764944048062873743),(1490,127008760782983),(1491,1693419988063158328),(1492,1121528812326477993),(1493,1657439569421631536),(1494,113808983597131),(1495,132505044328590),(1496,1121528813870399654),(1497,8412728729037641613469),(1498,1026944423991443613),(1499,121510666264714),(1500,1049465171377447046),(1501,71335035883305434088595595),(1502,1121520016569270456),(1503,1666395641519857714),(1504,1540279456911474743),(1505,113259361722383),(1506,12322888959833724805134),(1507,5301985302),(1508,3506273),(1509,34760011924705551143452694),(1510,1657386792527921199),(1513,8412526042313250930856),(1514,6899902037667010003090),(1515,66496823744058005491163275),(1517,132506721845420),(1518,202317723607057),(1519,136351858450599),(1521,8523413693231168536710),(1522,102266997956777),(1523,127008760971335),(1524,995415378779332754),(1526,1080977166776803345),(1527,123314123386405014953541657),(1528,9187505471138766872729),(1529,74962293182698311858643142),(1530,1040432681274703918),(1531,8892375604000980631728),(1532,1504252308690165830),(1533,136901480063142),(1534,133605092409491),(1537,1121499123834757255),(1538,1089950282781990928),(1539,6899902037667010003095),(1540,1035927977571672118),(1542,123159933321309),(1544,1040455770549117063),(1545,127558852501670),(1546,1026944424327389329),(1547,96768768532615),(1548,75264561576132708304060583),(1549,13577348635934797389872),(1550,13577348635934797389871),(1552,132506655137993),(1553,1121528814205984944),(1554,96768768688143),(1555,6510313560),(1557,202317723664432),(1558,1085492868750647441),(1559,131953877983279),(1560,73148498570860252624437448),(1561,1121523315976298665),(1562,1013423729169260689),(1563,569519219266552935536223912070),(1565,1612351895497400358),(1566,1116994972370542679),(1567,9150548930945954291766),(1568,1117024664621293736),(1569,1117015863091470423),(1570,1117015867252736089),(1571,1103514964244193426),(1572,9187564043223428407462),(1575,96768768655499),(1577,1085491219280551951),(1578,128104850071694),(1580,136905372336297),(1582,2040037),(1583,8855364996965891448886),(1586,927841582420713487),(1587,1504245711217672239),(1588,128106460790951),(1590,68917073739273562312286415),(1591,9150670554525783654568),(1592,96768767614991),(1593,132502963716201),(1594,16175112368),(1595,8523413690482456576143),(1596,8486470661089399062662),(1597,614091105974070521880817033383),(1598,569518312424582741825109966982),(1599,8855450582408893153424),(1602,5792971277609987088524),(1603,8412526041763293757582),(1604,1504246261309030447),(1606,62128917176368),(1607,1630356947285434410),(1608,1585320401255915597),(1609,981870491076845706),(1610,128103306305670),(1611,8855378505021028368525),(1612,842268799373861011),(1616,9150675030637351862389),(1617,8929061901823307538601),(1619,8412557571359201657000),(1620,1026919682631073959),(1621,134706416476340),(1622,1090003059340124272),(1623,450401197510451240),(1624,1116992770998689846),(1626,117657945956491),(1627,13872496542763753201720),(1628,123615100178949695544115210),(1629,1085463728873414798),(1630,842273747780321434),(1631,130869909619362316912181262),(1633,68915671629080378624761991),(1640,130304208887976),(1641,6899906541816393212043),(1643,287),(1644,1040432681274720431),(1645,8080516174183870578843),(1646,1121521114201645228),(1648,1103514964042612871),(1650,1026919682631098536),(1651,828762948898177171),(1652,1035947768780972122),(1653,1008926177123631179),(1655,14430126103),(1656,1008908581313912924),(1657,1008905284121591904),(1658,117660227665943),(1659,117659959230487),(1660,810742502202146832),(1661,1035926881885814886),(1662,1085495067438088337),(1664,1396163716999208998),(1665,50180385245263533398840790894287929350),(1666,1121498024188764299),(1667,8892357563211104788655),(1668,1950106471165780006),(1669,594274089419844137426158207116),(1671,104577987061911124087291978),(1672,14942313113000029519938),(1673,15052993577442286829634),(1675,1040432681274515591),(1676,8486470650642897944723),(1677,6863017558368784269427),(1678,13872496542762075299913),(1679,74962256293718159898493070),(1680,596756014607177867081553363110),(1681,114363102445583),(1682,1040445877024596103),(1683,233653469462570),(1684,123708950913169),(1685,932341891634380939),(1687,74962330121229603585056975),(1688,1121529913986040021),(1689,12470512453119216607250),(1690,1121530463808970936),(1692,1085497267669303441),(1694,916148777569752264777151397938),(1695,14429872275),(1698,1396207697397170198),(1699,96218407903247),(1700,792729753094307879),(1701,8301863579623441465489),(1702,14351864157160289263626),(1703,2292159902540046377451316576657442),(1704,1292580925569687590),(1705,1121530463808463001),(1706,1026944420635943057),(1708,842269349196734603),(1709,7637758287067730985106),(1711,891425031574052344718489354278),(1712,14942159963120948363279),(1713,1085491220019650705),(1715,75264561576132708304052391),(1716,1035951067315855456),(1717,1040432681274704047),(1718,133605092925590),(1719,13651108585133172252722),(1720,8486484176278274039822),(1721,14429675667),(1722,202317723467823),(1723,936862535235256395),(1725,1010267275345448851108805279782),(1726,7261399777570449931941734301089826),(1727,931039112868096016611281748041),(1728,123708950945937),(1730,8929061902373466005673),(1732,8892357587952934846621),(1733,599232500292500697545736077446),(1734,136351656935481),(1736,4206154914420542750726),(1737,1117012562409168989),(1738,1288077327485820945),(1739,127558851551271),(1741,1040455772025577647),(1742,936862535503691847),(1743,6641602578039987363855),(1744,175929980952593),(1745,175925551767569),(1746,73450656270314461604733078),(1747,27203745824149071456256015),(1749,12987489696179685089360),(1750,981884784526180375),(1751,8043712753078981705863),(1752,1121528812259319953),(1753,842269349196734606),(1754,1026944423521656977),(1755,8043185754948442865670),(1756,517964540790104090),(1757,136351925338169),(1759,136905573703833),(1760,68916815309192502525001883),(1762,1116992772810154000),(1763,828762946549137542),(1764,4169450606599229636687),(1765,981863890114289680),(1766,53332421500945),(1767,15975330764082246860817),(1768,15827824379233628250182),(1769,981902378725490711),(1770,1085497266461343889),(1771,12027736552154121953286),(1772,12765664862997775466522),(1773,103367400792108542871592982),(1774,119857237680263),(1776,30226724577590381214236706),(1779,136905372401833),(1780,6789217058629136621718),(1781,1360182748199043086),(1782,113259563843727),(1783,203417369329699),(1784,96768433111086),(1785,136905506594969),(1786,13872496536165609562167),(1787,13208332681419566997542),(1788,136903493329049),(1789,131955220652110),(1790,1117005969499996217),(1791,9150404814659709632569),(1792,1116992772810080272),(1793,100953349646079257618071566),(1795,127008760193063),(1796,190221619183627),(1797,1026919682966642856),(1798,13208386727914703872047),(1799,113262180294671),(1800,981883686357368922),(1801,8855473096552094556231),(1803,157233317101585),(1804,8486340043495864393742),(1807,8117553796212875042955),(1809,12765664863547799822362),(1810,8855446081557708406826),(1811,53332488609809),(1812,1269782),(1813,1515568),(1817,5903665253400680947805),(1818,1040455771018895529),(1819,963872585040011353),(1820,1171478),(1821,435805674616520401644369838214),(1824,1080977167783157775),(1827,123155772047440),(1828,842273747645841542),(1829,74962256293718160435437736),(1830,1117015867253014617),(1832,72846267097939996992471174),(1834,15052930516600733884422),(1835,8043428996612623147089),(1837,74961665921321318558793817),(1838,9150666047630171045977),(1839,968376736571383955),(1840,13208765039629923311714),(1841,64987511238522682488291475),(1843,8560329705974331482318),(1844,1080977165501472815),(1845,1085463728873414795),(1847,517963990832963606),(1848,63228495937586),(1849,1932092074401251350),(1850,981897974974750798),(1851,5838921754),(1852,7583760431),(1853,1504252308690165774),(1856,12618036865563303231567),(1857,8117490718327281238161),(1858,435581370370897907093481593329918889443362),(1859,111230030769504917283151920),(1860,2957639),(1861,515043206896254627164032450700),(1862,1035927976699158551),(1863,1080966171660525647),(1864,123323420558933362301591618),(1865,75263565195218960382132368),(1867,16712007728),(1868,7261716725888061932480330596040783),(1869,815239503753166984),(1870,927841588460838938),(1871,15201202598604196995097),(1874,136905372541043),(1875,199018181959757),(1876,1121528813870227632),(1877,66526963753040),(1878,1932087675817869326),(1879,91812912316438),(1881,1013424829015400495),(1886,109416642148230388211515466),(1889,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce434a8bfd0049 0x20cc4f1846910aa 0x7c08487d710fa 0xdcc39f89190776) (w 0x132c3de4209908a 0x189c3538209071e 0xd4c00f81590c32 0x246431783bb0306)) (q (w 0x3b439f88b51176 0xdcc3eb887d1066 0x284067884510c6 0x20430480430ece) (w 0xb941708ce48087 0x202c3c48291058a 0x42443f811f0226 0x3cc07a87a68143))) (q (q (w 0x14e415985c70832 0x2ac05686e1064a 0x3b608887890212 0x22242f5843308ed) (w 0xbfc43f80ed0b16 0x2c8c40581110f12 0xdb439e87130dd6 0x7dc39f86fd0b06)) (q (w 0x2e2444280250a26 0x2b437080a110aa 0x145412582190156 0x10c07482130c0e) (w 0x22ec02180e905f6 0xe945b340438102 0x6ec0ae80fb02ea 0x199438884e28143)))) (q (q (q (w 0x82604e821081db 0x1084108c5d71445 0x13342c787308493 0x2d60ab80b48567) (w 0xb161c084d91c3d 0x92172c5e10049 0x16e42f242f18ba6 0xd162dc85e68673)) (q (w 0x921d2c5b90a29 0x16e414c43d18b92 0xf5e2dc84448533 0x921f1c4310049) (w 0x10dc0124431886a 0x10de2dc843e886b 0x111a21fc5b90885 0x16e430544438b72))) (q (q (w 0x111e2ef8024888b 0x1bea14ac2950049 0x16e455d44558b72 0x11de539802488d3) (w 0x2baa23dc5b915f1 0x16e457e44a18b72 0x13fe2dc8ae289c3 0x29f228ac7410049)) (q (w 0x16e457045418b72 0x161e2dc8b128ae3 0x2bda2c9c5b91745 0x16e425c459d8b72) (w 0x16862dc8c188973 0x32b22e4c5b91809 0x16e465045cf8b72 0x177e2dc8ce08ba7))))) (q (q (q (q (w 0x2a1a2f0c5b91acd 0x16e469745e58b72 0x17be2dc8aee8bcf 0x922fbc5b91b09) (w 0x16e446546059a62 0x182e2dc8b028c0f 0x362a306cda50049 0x16e419946378b72)) (q (w 0x18e636680248667 0x26ea27bc5b909ed 0x16e45cb465f8b72 0x19b62dc8ca28ccf) (w 0x2dca33fc5b91861 0x16e465546958b72 0xb7e16f80248d5b 0x34f233dc5b90cf5))) (q (q (w 0x16e432846b18b72 0x1ace2dc8ab88ca3 0x9235bc5b9188d 0x2b04012443d887a) (w 0x1b262dc884a8d73 0x120a0edc5b903b5 0x146401244838b72 0xa6e2dc829a8a33)) (q (w 0x248a366cd6d0049 0xd7c01246e38b72 0x1be62dc87f286bf 0x9237dc5b9137d) (w 0x2140124027804e 0xc3e2dc830e810b 0x92076c0ed0049 0x22346f540259be6)))) (q (q (q (w 0x1c8409484388b73 0xf5a21cc2e90bfa 0x33ac75e471198fe 0x1c8663985f28e33) (w 0x2b6a391c3cb0a01 0x144c6934741968a 0x1da641f87658e7e 0x1bf40478ce90b05)) (q (w 0x1224431476b8e7e 0x16243b5476d90ae 0x2d2c2c147878426 0x1e1c304873f0dfa) (w 0x84c3b482130b12 0x19fc50e47878b12 0x16ac5fd8e4a8f1f 0x2434199825319a2))) (q (q (w 0x88402f83a503be 0x3ec0be479f8452 0x2ec4122813c8f4b 0xfe01f853e827b) (w 0x20842eb891311b1 0x1e7c09e803f0a92 0x8843c383a50b2a 0x23c40942218452)) (q (w 0x3443d3479f901e 0x1f2628387bb981a 0x3a2c22f850719d5 0x18243e4817d01fa) (w 0x1bf42c288b5122a 0x158c2d58cd10e7e 0x13c40f28b850a7e 0x1e1c1d282130b12)))))) (q (q (q (q (q (w 0x17c02c8063000a 0x25d41d08597043e 0x117e11482210b2a 0x25d41d085970a0d) (w 0x16243dd47d38452 0xb8c14d47bb8c12 0x1eea14dca05154a 0x2814668829b0fa6)) (q (w 0x16544ba831708be 0x14110821f0452 0x108a14dc3a50f0e 0x2f6c06382430a76) (w 0x296c30b82570c62 0x11c16384050386 0xa6c0be80fd0546 0xe8422f8a0519a2))) (q (q (w 0x165c4ba8595062e 0x17c11082fb043e 0x84c002806300b2 0x17e3c383a50452) (w 0xe8430485890f91 0x30440d287a5027a 0xfc2b18cd10b56 0x16543c383a50446)) (q (w 0xbfc2cb8975074e 0x17e114805f044a 0xa410985890f3d 0x1e8202fc05f0082) (w 0x88639f88d1162a 0x5f407280df08f1 0xc5c2cb834f0442 0xc742f58325074e)))) (q (q (q (w 0xbfc50a81a50a52 0x2f6c2a482250082 0x88c1cd83c5048e 0x17c4ba83f5152e) (w 0x24bc2a240e58452 0x8860c287990212 0x122449785070ffd 0x11c409a89270212)) (q (w 0x191c36187990842 0x374a110c0410442 0x303214dc109125e 0x191449986150a0e) (w 0x8842eb829b030a 0x22dc0218cd10f4a 0xe9407285cd027a 0xbfc304804105f6))) (q (q (w 0xc940408247034a 0xf1450a82250446 0xe6c1d38a970bd6 0x165c4ba831d07ea) (w 0x17c11485890a52 0x886469881a81cb 0x39611480e50b29 0x168a111c54b1875)) (q (w 0x11e2112c5a508ba 0x2044b942298c16 0x206c70687f48537 0xe861f28d4e8737) (w 0x207440a8aad101d 0x108e10981f6874f 0x5640c1804f1bb1 0x309c1a983a30c32))))) (q (q (q (q (w 0x39bc08c811d118e 0x117645a86d30c5e 0x38e222fc803044d 0x39bc020456399ee) (w 0x30fc01d8cf70fea 0x165e30487f48b2b 0x201a2cac5950ffa 0x16963a789970526)) (q (w 0x2d4426f83f9162d 0x16542cb8b450b4a 0x11a22cac45f1006 0xee401d8597864a) (w 0x10341d684b507ba 0x1d3c26b84dd1766 0x201c401845f0a16 0x103640288b50d5e))) (q (q (w 0xb64604858b04cd 0x1d3c0868265060a 0x10340c5818d0ee2 0x19f439f86890dfa) (w 0x201c3fb87ad1002 0xb3c13e85a684cf 0x141c1e5828c881b 0x33dc31786af096b)) (q (w 0x1fe41d688bb116a 0x28aa2d2c74f132e 0x12522d5c3ab011a 0x16ac3fc89ad0ac6) (w 0xe0a2b1c8b50d5e 0x12b4210803b162e 0x1fe21c1c7fd06da 0x30244d68ea703da)))) (q (q (q (w 0x564210841f0076 0x20041ca84b1095a 0x22d436988050fee 0x1fe20f6c73f0dfa) (w 0x121450044b186e6 0x12541f6803b0102 0xe2c25883ab135a 0x1b4c1c1856303da)) (q (w 0x1eb440088b5021a 0x1d3c2cc84f90fee 0x14143fe83510ee2 0x130c5a884df09ae) (w 0x117c401818b0b4a 0x200c133854304ce 0x33dc37d84b483db 0x117c3a78b7d15ca))) (q (q (w 0x18bc3fc81ed1006 0x39ea133c8b50d5e 0x22d435787f9075a 0x117c3fc874f07ba) (w 0x99e3fe8267100e 0xe0e13384d70a0d 0x142c146818b19ed 0x135c3fc874f16fa)) (q (w 0x22d422f86af0c5e 0x99e1c183cb04ce 0x9942ca840d15b5 0x19f4380850b0316) (w 0xfe43a7880716a2 0x200c1e5840107fe 0x8c2ca438384ce 0x200c2878b530316))))))) (q (q (q (q (q (q (w 0x7b6133838303da 0x1fd2133c18b0a15 0x1e3a1c1c1ed0082 0x2b1c55e438b89fe) (w 0x10362108b9487db 0x34aa22fce070571 0x72c52d44b18436 0x137e12c8d7c896b)) (q (w 0x14160da8219095d 0x28422a1c6f51561 0x32c42a145638842 0x202c3fb88011a22) (w 0x165662a8c868a87 0x10da2d2ca0d0ffd 0x27c44f445ab88ae 0x42409f45cd8796))) (q (q (w 0x28c415284e28bd7 0x1bee137826b121e 0x21ba3b8ce7910d5 0x39cc45a47879b26) (w 0x1e7e18e83388f33 0x2a923ddc37310c5 0x162c3b247c99d4a 0x16dc2088cf88fa7)) (q (w 0x6e40df825704b6 0x21dc2948527037a 0x144c12445b784ba 0x317443f885b0082) (w 0x6fc0de865519f6 0x289a3edc8190372 0x21fc19085130b2e 0x1cf437587db18ba)))) (q (q (q (w 0x6f467d88190082 0x31d22cbc1bf0372 0x8043c047e184ae 0x1f8418282cf05ba) (w 0x185c348859710ee 0x317443f87db1032 0x31d420882768403 0x149c0de81b90b5e)) (q (w 0x4343af42778a52 0x165e41587c70a36 0x2741208d971911 0xc841e585970326) (w 0x149c48684050b6e 0x2abc12041938a4a 0xc862938525013a 0x342c063818f13d9))) (q (q (w 0x9e60de81b904f2 0x33e413c805b0709 0x904040808b078a 0x20f429f853d0386) (w 0x248448c81930642 0x10142db82770e7e 0xc7c2928201121a 0x6f40df81b90a4e)) (q (w 0xb3c2ff8dfe8327 0x14ac39e862b1a02 0x6f40df81b90a4e 0x6e458486551006) (w 0x70c0c981bd037e 0x80629285270a7e 0x63c27e84c30a11 0x1b3c15c86ef02fe))))) (q (q (q (q (w 0x1cf439d83cb0c56 0x6f46cf885b17f2 0xcbc40181b9037e 0x80441e8c5d1bfe) (w 0x70c0de81bf0372 0x149429381930a7e 0x8062938525158a 0x31746ff8a910571)) (q (w 0x200c0de81bf0372 0xb3c4af8dfe84ef 0x9e60de81b9037e 0x2e6410089431079) (w 0x25fa100c85b10e6 0x317443f88030fc2 0x21dc4a88200863f 0x1cfc3758919063e))) (q (q (w 0x213413b83250e7a 0x21fc13c85771a02 0x8060c9880318ba 0x21ca13bc0411031) (w 0x9dc2e98cb70a7e 0x6e413c85270a4a 0x8040e181bd037e 0x317443f873d1156)) (q (w 0x18240c9831f10ee 0xf2c46141939032 0x14a429385af0403 0x182442d819310ce) (w 0x122455b42779032 0x4b40ed427985aa 0xc7e1d088c483b7 0x162c58f870b1a25)))) (q (q (q (w 0x219c41587c70a36 0xc8613b88770326 0x2ab451c81151505 0x20ac3e3851b191a) (w 0x19f4380819310ce 0x18a208ac27710ee 0x344c56d85a303f6 0x20ac3e3851b0642)) (q (w 0x162c33e87010e16 0x64c433827710ee 0x114c1ef8e848643 0xc843978c270a02) (w 0x45441e8b990e16 0x20ac3e3851b0b16 0x219c5e4891508c6 0x19f438086890326))) (q (q (w 0x146e2f4827710ee 0x2e6402083211565 0x146c43f8115107a 0x2f2433e89150e5a) (w 0x9dc43b819310ce 0xfac53241159032 0x1324304885a84ef 0xc8640c819310ce)) (q (w 0x6e40df8c5d1cb5 0x309c08a8193037a 0x456190819310ce 0x64e02086090885) (w 0x1ccc2fe82c10d65 0x42471c83c88373 0xb3c12b8954837b 0x6940578dc7049e)))))) (q (q (q (q (q (w 0x22c45d40af967a 0x7dc04b897a834b 0x144c45d849d072a 0xe043ac87510082) (w 0x1d4c3a280110ec2 0x6960d2836d0eba 0x14b435989e70a31 0x93e12d88ee837f)) (q (w 0xb0c12783010ea1 0x19c03281bf0386 0x6f41e381a50816 0x42407589950252) (w 0x65c22d816e834b 0x1e4c2618d0f02fa 0x1ba408a8419095a 0xf1c02d83011026))) (q (q (w 0x19c03282550586 0x3ac4ca8b810702 0xdb409481a5080a 0x18405741a5837a) (w 0x3ac08481a50102 0x7fa030c1bd132a 0x2e0420184051cf2 0x3ac4ca82cf078e)) (q (w 0x2be03081091c72 0x116439980bb0ee1 0x100c1fe81bf080a 0xf1c12a840111ce) (w 0x28c16082cf132a 0x2bc032838100c2 0x2bc0338115037a 0x15240d540af837a)))) (q (q (q (w 0x1b42ff881d034b 0x1c4c2e38d6903ea 0xa0433e873d0e02 0x9540df82c7080a) (w 0xf8c1e589950832 0x152c32841ab88b2 0x2ec437886b10d2 0x6fe0e18a350bfe)) (q (w 0x6ac0df81b90bcd 0xf8c1d28459132a 0x1004473840307fa 0x18405180af078e) (w 0x6f403280670702 0x348c45d4061822a 0x2bc0308dc68357 0x3112030c0eb132a))) (q (q (w 0x1b0c2368a790802 0xcfc20288bb0e7a 0x2f400483691022 0x3ac20c81090262) (w 0x15d450940af80c2 0x100c1fe8e5b08b2 0xf1c236840111ce 0x43404086c30022)) (q (w 0x6bc20c88bb0e7a 0x6c434381990d4a 0x2e02008c1150366 0x4420241319c72) (w 0x2bc09284ef0262 0x4603080eb0212 0x2a3462284010a0d 0x22d4361862f08da))))) (q (q (q (q (w 0xcfc20288110e7a 0x2405e841917d2 0xc8a057c5470352 0xe5c1d289e70862) (w 0x454015854706d2 0x151c0d48125015e 0x18407581090022 0x1940bb4011967a)) (q (w 0x5f43c940af80b6 0x116c5f4805b00ca 0x18400881930882 0x335c546405b81d6) (w 0x5da098cb5d080a 0x4c40c4806b1c52 0x116c0c9805b0f26 0x32d40848be90882))) (q (q (w 0x16e07580610022 0x4402d83810379 0xc9420c87988023 0x3ac08481931022) (w 0x2f5a008c01108e6 0x22c700405b8312 0xf22030c4011d66 0x4dc0158033097a)) (q (w 0x1d82098c01101d6 0x18ca0c9c74f1c1a 0x4409b802b0066 0x3ac0988441063a) (w 0x1d6c6e585008057 0x231426488128263 0xac23981bc826f 0x3fc6954199897a)))) (q (q (q (w 0xe945c580c30156 0x244c4e28616835f 0x3fc6a981b98fea 0x7ac0f481d90156) (w 0x7aa0d7cb75035e 0x34142fe41bf9716 0x75c6ac85e7001a 0x45401881bf03b2)) (q (w 0xf24032805b0f26 0x29a40d789670146 0x4245ba8031025e 0xe9407586b70022) (w 0x11a422b845b063a 0xc60cc802b08e6 0x19605580ff04a9 0x6be546805b0f25))) (q (q (w 0x5dc05780570791 0x6bc02e89ce815f 0x19420288b50c5e 0x3ac0848005025e) (w 0x11cc234845708b6 0x4401580310332 0xe1450b87b280cb 0x11a418e80eb00ca)) (q (w 0x196015819908e6 0x11a418e83850379 0x5de0cc802b08e6 0x1b4c60684ad0f35) (w 0x2041e4836d116a 0x17fc6e241af9176 0x64c0a282b90a92 0x16c05789d5114a)))))))) (q (q (q (q (q (q (q (w 0x22ec0aa808b035e 0x1cf434086eb13fa 0x76409784050c2e 0x2e240328177000a) (w 0xe9422d84570062 0x106408484690d6e 0x664239801101d6 0x6aa018c0410056)) (q (w 0x4dc40a40658212 0x66401880650796 0x25b2018c02b08e6 0x31b41e340658102) (w 0xac2398a4d12da 0x22ea057c1150062 0x4244a0840500c2 0xc400880af08e6))) (q (q (w 0x11cc4a040618056 0x142a0bbc02b015e 0xf8c22b867b028a 0x1840bb816f085e) (w 0x1409780310056 0x4540758011015e 0x179c0ec81b880c3 0xe9428581450bfa)) (q (w 0xffc4dc83e308b2 0xf1c03383f902de 0x4bc03080ab16ba 0x11cc01880af000a) (w 0x3ac08480110056 0x10fc0144011822a 0x1392018c4410057 0x1861f589a50db6)))) (q (q (q (w 0x97a057c51705e1 0x31ba075c969046a 0xc8a097c95d0b22 0x4540b74177822a) (w 0x66608a89f682df 0x25da0d5c11511b5 0x45400741af822a 0x3608a800c801f)) (q (w 0x11ea0dcc11515a1 0x45426c41bd822a 0x7fe08a8b52837f 0x3052127c1151205) (w 0x45456e425f822a 0xc8608a891c85e3 0x26e2191c1151319 0x4545fb4369822a))) (q (q (w 0xff608a8bd2872f 0x31ea205c115194d 0x4546614431822a 0x110e08a8bba8883) (w 0x370223dc1151aa9 0x454672449d822a 0x139608a860c89b3 0x2d42277c1151351)) (q (w 0x4545f84517822a 0x146e08a8c2c8a33 0x2b92292c115190d 0x4547054527822a) (w 0x50608a81408a53 0x36d2295c11511cd 0x4544d54577822a 0x16de08a8ca88b2f))))) (q (q (q (q (w 0x2c422e9c1151a41 0x45468345ff822a 0x89e08a82268c1b 0x2d0a271c11509c5) (w 0x4540424633822a 0x54608a8150810b 0x3b2013c115004d 0x4546c440ed822a)) (q (w 0xb1608a82c48ca3 0x165232ac1151769 0x45437d4595822a 0x1a1e3258a3c822b) (w 0x6ec17184411669 0x1a961588ada8883 0xc240b8c17113d5 0x445cd46db861a))) (q (q (w 0x30941dd46e9948a 0x22d40fb86af0426 0x1bbe1868309060e 0x16244bf8a471065) (w 0x1bb41da8adf0796 0xc1c45a873b0d5e 0x1bbe37782570612 0xc1c45a86af18cd)) (q (w 0x1d1620286fb8612 0x1702377c8230dde 0x24f4360897d0c22 0xc24183811f14ea) (w 0x209c020830b061a 0x1ba441246c18c12 0x203437786c10ebf 0x1bbe37d88228d83)))) (q (q (q (w 0x846185830d0421 0x1dc618583070f31 0x1cf4375827d0a65 0xc3418382d51066) (w 0xc1416786c1105a 0x16c412b86170d22 0x1cf437585330a92 0x1bf42c08589060e)) (q (w 0x1b04416830d0e7e 0xc1c4e6427d8612 0x1b6c41746c18616 0x9bc129427d84fa) (w 0x1f1e020880c8f03 0x1f1c185830d1ce1 0x23ca3f0c2810fb7 0x1f6c39e82810dd6))) (q (q (w 0xb3c59a880c8fc7 0x1bac29c81c315b6 0xc3413e87f70e7a 0x1f7a3f5c82d060e) (w 0x1fac12b823904a6 0x4b40e1815f1066 0x1bac04088250a72 0xc1c39e88bb0f32)) (q (w 0x9f43fb830b061a 0x1f8c084882d1052 0x1fdc1868307105a 0x1dc43af47e384fa) (w 0x20ca3f5c7e30212 0x1b6c4178b270422 0x1b6e3e383a50fc6 0x1dd436089371065)))))) (q (q (q (q (q (w 0x1f6c08986c50502 0x1b6c4128771116a 0x9f43fb88290fd6 0x351c0c246c18dde) (w 0x1b6e348864d060a 0x1d4a377c08112a9 0xf6c040882f0f52 0xc1c1da83bb111e)) (q (w 0x77c414832f0612 0x1b043ef827d0fee 0x1f84497432f8fc6 0x1fdc3f186c10fbe) (w 0x1acc41247db84fa 0x208c3ed81090ee2 0x1b043ef81df065e 0x1f8c13e87f70f8e))) (q (q (w 0x1e541138752865f 0x1dd2359c32f1556 0x17b409d883314da 0x1b142ea846b0d66) (w 0xc1c3b888b51446 0x1fdc3e3830b061a 0x1bec411875f04fa 0x84610887c68277)) (q (w 0x2b7a09dc13b0fbd 0xcbc1ff85af0b12 0x289c2fc8832865f 0x22442a4832f105e) (w 0x1cf437685d50dd6 0xc34183873b1446 0x4ec41687c70616 0x4ec3a288228277)))) (q (q (q (w 0x84610888328277 0xe945d88171105d 0x77c3e3830d0612 0x84413e87f70276) (w 0x5c62a485f88277 0x1cf42ea86eb1122 0xc3409d882d1446 0x4ee10887c70616)) (q (w 0x8462208c0309b1 0x9f604981590305 0x42e09d810b1971 0x16ca183c1d70f01) (w 0x23dc2e343098a36 0x22a40c1430b8a66 0xcbe12c8628861b 0x2043dc8b8116dd))) (q (q (w 0x16be21987e88883 0x11b22f6c40316d9 0x4ec18f46b3889a 0xd0c394803a863f) (w 0x37f473c46c1864a 0x200465f46fb9082 0x274120819b0d4a 0x1cfc4908617178e)) (q (w 0x1bec12e87298276 0x26c04a86188e8b 0x1446a640958276 0x90c04dc13b0412) (w 0x25fc06a8b4d012a 0x222454f82b9056a 0x21d43e7880712d2 0x1cf431586fb0e8a))))) (q (q (q (q (w 0x60a04ac73f1242 0x35346b0824300a2 0xae406a8b4d16aa 0x18ac490862f052e) (w 0x1cf439f88b512fe 0x1f3c43a823312d2 0x4ec54f8889100e 0x4245cd803a852f)) (q (w 0x18bc40388bb0f56 0x353431046fb916a 0x1bec11c80910572 0x1cf44bf862b04b2) (w 0x222440387cf10ea 0x1bee09d8297153e 0x12c0ab801b1545 0x22ec4fe8799090e))) (q (q (w 0x1d1609d84211cde 0xa0425584230601 0x25f40aa85c30b82 0x384c42844238e76) (w 0xc64270846914d2 0x14cc1928733062e 0x128c2eb888902e2 0x1cf437588810a26)) (q (w 0x15446bf41718baa 0x6846fb87ca862f 0x122c45644ab8336 0x9f46a683a28917) (w 0x231c613862f07a6 0xa1a2a8c13b116a 0x4ec27d83a306aa 0x1d4e6738d1a89f7)))) (q (q (q (w 0x62c3f7820b0299 0x1d464240f581ea 0x53654f85e480eb 0x2072105c6091039) (w 0x27fc42045e58082 0x1954420475f8caa 0x19560c586548ee3 0x1f3c08682270ec5)) (q (w 0x524202813b10ea 0x62c3b84775903a 0x47c23d876313fe 0x143a3b8c775100e) (w 0x1fbc07a804506ce 0x11ec3b888510246 0x1d7a07ac0070316 0x1d8c3ba880707ce))) (q (q (w 0x27f21b3c22701ea 0x22040b885130846 0x20744ff88410dd2 0x6343b1820b10be) (w 0x201c07a83e706ce 0x520b8c5e50eea 0x20c348864d0c76 0x4ec59b8a010d8e)) (q (w 0x13341b88bca802b 0x25b430c83250f7a 0x5644208081010e 0x2c4ec8b7d0f56) (w 0x217c43a87cf019e 0x121466b813b0416 0x1d8c1698015091e 0x201c1f38367031a))))))) (q (q (q (q (q (q (w 0x82c42f85e50eea 0x3d43c287cf10ea 0x563d1817110a2 0x1bfc32186d71235) (w 0x9f404183f081eb 0xe8c34c8d4d0d6a 0x11e20b8c13b098a 0x4ec4bd41238246)) (q (w 0x108e09d872a86cf 0x1892001c13b0005 0x4ec313447b8276 0x123e09d8a70890b) (w 0xc52262c13b0d31 0x4ec34e43158276 0x189609d87bc8bcb 0x194a313c13b0d3d))) (q (q (w 0x4ec30c463b8276 0x187609d861c8c33 0x1f52329c13b13dd 0x4ec50746998276) (w 0x1a7e09d8b4e8d3b 0x71a330c13b0cc1 0x4ec52a41c78276 0x1d7e09d8d108e57)) (q (w 0x344a3b8c13b1a05 0x4ec6b047758276 0x1e5609d8d4c8f03 0x364230fc13b0c3d) (w 0x4ec6d347bd8276 0x1f5609d8cbe8f8f 0x8fa3edc13b17dd 0x4ec365423f8276)))) (q (q (q (w 0x1c9e09d87268d97 0x27a1e7c13b079d 0x4ec1d0409f8276 0x1f7e09d8e908743) (w 0xfca086c13b0219 0x4ec6e743f38276 0x1f8e09d8b248fc3 0x3782194c13b0651)) (q (w 0x4ec1d147e98276 0x4ee09d845c8747 0x11764bf89990809 0x142a050c00b0141) (w 0x7940f546518ca2 0x7ae19e894083cb 0x1ec440b810d0809 0x313c2d683c48fd7))) (q (q (w 0x1fb60ef80ab121a 0x1fb41b187eb0ea1 0x18241c08029074a 0x2ac52685c48fd7) (w 0x2c00284630c36 0x164a2e2c0290702 0x164e31781850212 0x2c04080ab116a)) (q (w 0x1e4a3f6c7eb0052 0xf14191842f058a 0x171440887ef935a 0x18243f683810fd6) (w 0x19b6336827e8b8b 0x186a3f5c2e30c01 0x20523f6c381000a 0x10bc319858703ea))))) (q (q (q (q (w 0x4430581df0fda 0x2ac44a82c5037e 0x17140148381000a 0x1dbc16247f18f26) (w 0x1dbc00886068edf 0x164a303c029000a 0x181c3f688b50102 0x14f22c9c0290016)) (q (w 0xcf457983c11882 0x204051866e8c0f 0x267447d88208cdf 0x310a3b7c3cb080a) (w 0x17e43b7822700b6 0xf14192853b08d6 0x116c0e1866f0792 0x4421f84550c16))) (q (q (w 0x181c16281bf0832 0x22d430b86c50c62 0x20441d283330416 0x58c01483810016) (w 0x1e4c3f88593080a 0x1fc42c986e90b8a 0x1fba21fc6090f26 0xe0446a843f03b2)) (q (w 0x6fc3c945938156 0x269440e45c5912a 0xf2c2c9867d0e02 0x10fc46a81d9078a) (w 0x164e12b80ab0702 0x164c62781c30441 0x7645ae83250052 0x10fc055838111aa)))) (q (q (q (w 0x164e08f87988443 0x1302303c1690e1d 0x2c4b384170062 0xe040558031878a) (w 0x2f6a387c6070442 0x24c23b7cc4f18d2 0x1b1c2358471023e 0x53c5a2446b8076)) (q (w 0x11ac45386c7859e 0x40c20c80110cce 0x16b401f807f058a 0xc94006876f04ae) (w 0xa41d2843f16ba 0xc1c02283c50646 0x1444a82210c36 0xe043038363092a))) (q (q (w 0x9ac258403f8156 0x8ac034403f807e 0x1c1c64b407f8436 0x1a6055807f00d2) (w 0x17f415181750f25 0x9fc29580c10bc6 0x14fc68f85670b2a 0x1fc0348059048a)) (q (w 0x1824002861b078a 0xe0401483a50442 0x16601f80ab0c0e 0x16c67b83110ff5) (w 0x1e4c01d81bf0206 0xc9444a8c350a56 0x10fc6348609078a 0x313c0cc81d716ba)))))) (q (q (q (q (q (w 0x14110861b0016 0xe04303805904a2 0x164c3fa40598156 0x13bc260841900d3) (w 0x182401f80590e1e 0xc94110803b0c0e 0xe040558b5d112a 0xc94034403f887e)) (q (w 0x10bc304803b0792 0x10fc26984c10832 0x5bc1e240598702 0xc202cc38100b2) (w 0xc602c84630702 0x1fd44bf85871041 0x22541e289670c12 0xc401d88d50052))) (q (q (w 0x267402c843f0702 0x1712018c03f080a 0x1d9a034c3810c12 0x19f438f8aab174e) (w 0x5e40cb814f059e 0x199c2a4820f0f26 0x116c21787ed0a7e 0xe9403484c10022)) (q (w 0xc8c304802903ca 0xe040028031078a 0x16401f8405087e 0xf141e58e468063) (w 0x130416284c309de 0x69451b40698702 0x101475587a30f4e 0x1fe33e8701074a)))) (q (q (q (w 0x16c03f811f0ffd 0xec3f6847119ee 0x22d422d842f0d8a 0xf1419283cb0a56) (w 0xd8c21f83810792 0x1a420c803f0062 0x225402c8069096e 0xb12018c0290702)) (q (w 0x7aa015c00b0056 0x16601f84ef0642 0x2e1402dc99d1c31 0x10fc00283bf07fe) (w 0x28c040803f080a 0xa41d286090062 0x27d402d40698a0e 0x1014304842906c2))) (q (q (w 0x13bc0518081007e 0x1a402c843f0642 0x1bac1cd40598062 0x3ac452405b8e7a) (w 0x16a034c0a30cde 0x1a419185b50a92 0x185c3188e1904ae 0x10bc30483a51716)) (q (w 0xfc202843f000a 0x16e01480310102 0x22d4317803908f1 0x16e018808100b6) (w 0x208203fc3bf1ca1 0x1304261859d01a2 0x1fc1e085a90b12 0x1a41c0800504ae))))) (q (q (q (q (w 0x185c31880811c32 0xc4304805b0052 0x3ae21f803f080a 0x175c7558d690b81) (w 0x106422a85f91042 0x16400585a901d6 0xf041e5873d0e26 0x386412b806900fe)) (q (w 0xec01486170c62 0xfc2028081087e 0x14018805b0c12 0x96c0c940598702) (w 0x1a402c85b10a92 0x18c43758e1904ae 0xfc20286170e7a 0x182401880a30102))) (q (q (w 0x151202cc43f0052 0x5f2034c8b50c5e 0x6fc162802b08b6 0x1a402d803100ae) (w 0xcf402d803b0102 0x1401f8059170a 0xc401483a5087e 0xc608f88ba8057)) (q (w 0x234c3b040578102 0x22d43178e17114a 0xd8c1e483250052 0x1740aa843f0702) (w 0x16601f84050056 0x1e4202dc11f0fe9 0x1a621f802b02c6 0x12142a68e5511a5)))) (q (q (q (w 0x206c3d8839b0396 0x16c0348117103a 0x18bc3758183002e 0xa445a873d13fa) (w 0x10140aa80490756 0xac0b48059007e 0xa0c15d403f887e 0x16e73b879080b3)) (q (w 0x235401d816302aa 0xac02e8381007e 0x70c61d402b887e 0xfe30087530a92) (w 0x312202ec661191d 0x13ac61d406983be 0x3ae3ea861680ff 0x1bd2081c9930e4d))) (q (q (w 0x16f415b41638bca 0x18820b4c2d50bea 0x1dca0bacadb05b6 0x1ea20bcc80f09e6) (w 0x29ec3e340a5814a 0x3420c9cddb065a 0x162c6e441998986 0x7962c5808e834b)) (q (w 0x1d2c243848106e9 0xcb42dd8421016a 0x22d436986c50c5e 0x7ae0e188d2816b) (w 0x8861968ead1169 0x94648782a51461 0x17ca066c0cd16fd 0xe3446242a3922e))))))))) (q (q (q (q (q (q (q (q (w 0x22d435783cd076e 0x22ec04c87e2854b 0xb1645a862f04fa 0x104a13ac2751139) (w 0x1012183c1830132 0xcc41dd4311928e 0x1ce41dc43218132 0x5c418343639286)) (q (w 0xe8a0b8c9fd0306 0xedc00d83550c32 0x9f40ab84a9076a 0x154424986248703) (w 0x22d4317827d0f2a 0xf4c1ec8170871b 0x22d4369862f079a 0x78c1a4854682e3))) (q (q (w 0xd2603c877c83c7 0x1e8a1cdc61d0d45 0xd040bb43b7892e 0xee64c484048683) (w 0x94c12a82050a51 0x3241038046840b 0x24fc6444047818a 0x3261268404818b)) (q (w 0x2ba103c5d50e65 0x9361f180af888e 0x268419d801108e9 0x1424129c5170023) (w 0xeee45184048677 0x10121e0c0a90809 0x2a9c2b844139cd6 0x4a439b82e90c02)))) (q (q (q (w 0x10fe13884048853 0x38ea22ac41913c9 0x3aa0a3c1b7028e 0xd1c1fb445b84ba) (w 0x26ba1a3c0051a4a 0x15621fbc9fd1296 0x27f2235c5e50dea 0x6c469449782ae)) (q (w 0x14c0fb44b78032 0x47c15d44d380a2 0x464233865289d7 0x1426135840489e7) (w 0x101210cc2190809 0x2cdc43142318462 0xfbe1f784048a8b 0x153643183271089))) (q (q (w 0x18ac361816908d9 0x4ec6e841699156 0x134c0c1413b9792 0x12c1c786b288db) (w 0x309c36283530036 0x22d43fd89fd1176 0x1efc42c86f910ae 0x6c04f45519cde)) (q (w 0x158c34983a28ab3 0x231c362813506a6 0x27c209ac8b5184e 0x10121a9c3cb04ae) (w 0x2ea4202456396b2 0x60c02982208acf 0xf4c740841d0126 0x193436189191326))))) (q (q (q (q (w 0x1cfc61388c7023a 0xcb444c86170e7a 0xbae1758de88b2b 0x5a636181690a89) (w 0x1d82199c3331c95 0x28322a2c8051b2a 0x12122d8c8131c9a 0x299c3938119023a)) (q (w 0x141209ac1350e8a 0x3a343a2426b84d6 0x1072282c7cb10ba 0xcb404c87991326) (w 0x21143eb887d1472 0x1abc33e86d71cba 0x12c2438489116a 0x22022ddc8bb13fa))) (q (q (w 0x28e22e2c83f155a 0xf6423384f30206 0x16ec42287d710fa 0x1abc33e86d71cba) (w 0xa4a081c489116a 0x147c3124467859e 0x144c04c85330c32 0x264c53d8377178a)) (q (w 0x28e41968a4107b2 0xe4c20e44ab8956 0x14ce1f288c689e7 0x1f522ddc6190de1) (w 0x187630b8405133a 0x1e42329c3270ff9 0x66c121466f8706 0x1d1440a46a3833a)))) (q (q (q (w 0x25f46f787f5023e 0x1ace01d84210e76 0x8b2030c0610e9d 0x8145bf422d8dfe) (w 0x28e423f88448d87 0x1c3e6a887aa8df3 0x145a3a5cc2f0481 0x334361477d8ad2)) (q (w 0x42404080cd83be 0x22d431789fd0306 0x33c409482288d87 0x77c41085b10992) (w 0xe32114c813102a 0x205c41087f5140e 0xe3645a89151922 0x175c56d8a070545))) (q (q (w 0x20543d889131042 0x19f438f88b5122a 0x8a611485990a5a 0x283431484930c4d) (w 0x324450387d504b2 0x245440a88171042 0x101404e86a3116a 0x204c30b86310452)) (q (w 0xe361c688148453 0x11fc274890513c5 0x132448d88171042 0x13a640a81571922) (w 0x13a44fe86c30719 0x1cec37682290b96 0x8221c6c8b5122a 0x24541c6840509d2)))))) (q (q (q (q (q (w 0x8a64098229116a 0x27742f9849f122d 0x1ec43b98dbb15b6 0x20842eb867d0e3e) (w 0x127e2938792871b 0x8a42cc852d071a 0x77c4db80268b63 0x23b404c87bc8f53)) (q (w 0x1fd41f388bb13fa 0x36ec56d82570f52 0x18bc13e87930a4e 0x89c3a847a9916a) (w 0x101408687930fdb 0x1bb42e588170f52 0x204c11485b10e76 0x16c637488108453))) (q (q (w 0x1ea6410891313b9 0x1ef23f7c6551879 0x27f44768083010e 0x19ac53440879176) (w 0x8a6114880e8cd7 0x1fc605580ff1291 0x69a3f9c6e90451 0x95c4978c4f052a)) (q (w 0x1a4436d83050212 0x393448d41a783be 0x1bbc4c447f7902a 0xffc346871d04ae) (w 0x253431a82e119ea 0x69c36f87f71842 0xcfc01382cf17ca 0x3a7c3b942e183be)))) (q (q (q (w 0x1fdc2018d290d1b 0x19f408686d70ea2 0x1fcc40882e1080a 0x8a440b87b11042) (w 0x1fc40d442e1888a 0x188a377c33f1b36 0xc1451e8df503f2 0x55c34886811156)) (q (w 0x1fdc07a86df0db2 0x205c40888151c9a 0x265a07ac8210f62 0x29a335c3ff0cd6) (w 0x149c3b98e9f0d7e 0xffc33583250f26 0x20843fa891301ea 0xb844088229088a))) (q (q (w 0x10f437740a78fe6 0x29c40940f58686 0x8243618404814f 0xb861ec88c28453) (w 0xcca21ec7950c41 0xb1420285c30a22 0x8a40ab82ab178e 0xccc55a892e858b)) (q (w 0x4240bf845b080a 0x25f411485d7058a 0x203c410881d0e76 0xb1605388170f62) (w 0x278406884a913f9 0x167c2cd84230f2a 0x6b431086a70aaa 0x175c31482b30be6))))) (q (q (q (q (w 0x98c38f827d0f52 0x25fc33e862f0d5e 0x1fd4489881d116a 0x205c3d8880f1042) (w 0x204c053852d058a 0x9941f588fc8567 0x14b43a285b0858b 0x3321f5c7b10756)) (q (w 0x5fc22d84050152 0x1ec440b83eb0212 0x208433e82c50ea2 0x2e6c09a881087d7) (w 0x60c20281090122 0x18bc1f586c313fa 0x205c1d5852d116a 0x1ba472643eb8f62))) (q (q (w 0x20741f588148953 0x35ac18d8d1a87d7 0xa4c20282cf03be 0x1ec440b8751021a) (w 0xe941994511903a 0x39e46948dba8aab 0x20742888555080a 0xacc053881307d6)) (q (w 0x15560c68b6487d7 0x20522cdc0a71039 0x167e4108913156e 0xeac29686e90d65) (w 0x167a335c3eb0566 0x9e42d8459f8952 0x218c42f88570ffa 0xfac15980a70cd6)))) (q (q (q (w 0x1e4c261855484f3 0x2044210811f127a 0xf1c374836d064a 0x1d4420080a9186a) (w 0x244c54084050526 0x9e42cd88210fea 0x9e640982b307d6 0x5d2066c0cd0809)) (q (w 0x7043728657163e 0x172c40b837313d6 0x2084376880f0a5a 0x204c13c859b0e76) (w 0x20542548a0c8567 0xf2c3a343eb8566 0x2bfc2c589a50212 0xb3c16d830316fe))) (q (q (w 0xcfc36181a702b2 0x19f438088170466 0x34a43a845558c2e 0x9743ea808b1b76) (w 0x185c2aa84051cf2 0x207440b87b11042 0x29c13c82b307d6 0x147c29085a287d7)) (q (w 0xfae1f588128aab 0x28f22cdc59f1039 0x1ba41ca88110c46 0x98c3a88c3506da) (w 0x25fc14984050d02 0x2074540859f0c2e 0x1ec441087f51226 0xacc13c80a7102e))))))) (q (q (q (q (q (q (w 0x1402053c81307d6 0x1f7a13cc3cd09a2 0x9e431482b38fb6 0x134632c8e4c87d7) (w 0x22d432686af0519 0x1264151459f8c2e 0x1ec433e87a90e3e 0xa8e41085d71226)) (q (w 0x90a1bfc3d906fd 0x116a028c1d300a2 0xa0c3e345a3813a 0x20741ec88c48b63) (w 0x205232bc80f102a 0x1b5c335c82108fe 0xe9455f88110cfa 0x1b0e6cd84048d67))) (q (q (w 0x1b6623f86f91111 0x207451c8ab310dd 0x19f436b872d101e 0x29c3c981bf0d66) (w 0x271c3d946b38986 0x389c268875115ea 0x8a40aa8815184e 0x1240a189868ddf)) (q (w 0x224c57a87b30832 0x190437a8ab109a2 0x4a437787750ebe 0x205440b84a30a5a) (w 0x19f438f82290bae 0x50e410873d0e26 0x50c7268a431459 0x245438f8a07071a)))) (q (q (q (w 0x20545e485d70cfa 0x1664296880f1042 0x11cc3054143874a 0x25240338988871b) (w 0x1acc0a1879288e7 0x399c2274143814e 0xe940a18abf0ac2 0x1fd4151897e8287)) (q (w 0xf6c2cf42a3902a 0x14b41518820889f 0x20720a1c1430b32 0x2084407881506fe) (w 0x50c1d28333080a 0x25fc13187e88547 0x20743fa8657140e 0x205c3d8880f102a))) (q (q (w 0x280a1bfc67d0dae 0x2082268c51f0a42 0x50e0a182a306fe 0x281c31384930fbd) (w 0xd6c23542a384f2 0x277426785f105b6 0x309c463838f0bae 0x14b440b88150952)) (q (w 0x208433e871f0b32 0x34742a1435b8286 0x19ac1f287e886ff 0x205c3d8881509ce) (w 0xb6c33e86d71022 0x29c1058e791042 0xccc20281430bce 0xd6c2cd83a506b6))))) (q (q (q (q (w 0x1d4c6e341438286 0x50c014435b83be 0x46c0c24143814e 0x66c11e87ce871f) (w 0x29c13d81428337 0x11e421781ae84f7 0x1012235c1290a0e 0x614629844104c2)) (q (w 0xbc421784790212 0x2b6c12b85070cb2 0x78c235807905ba 0x78e45a862f074a) (w 0x1d4404680cb13fd 0x104445a86af101e 0x1c7c56185070796 0x204451685490cfa))) (q (q (w 0x2084610827b03c6 0x32e0538143074a 0x1ec440e8e0f08b5 0xccc20281e3902e) (w 0x29c01483a50196 0x308427789968197 0x29c0a180cb04c3 0x14442008a7684f7)) (q (w 0x32c05381430f26 0x32e053802904f6 0x27f43d885b1101d 0xf9a13dc8ed1176) (w 0x208416a827b04ce 0x128c3c984d703da 0xa40658143014e 0x98405341ed814e)))) (q (q (q (w 0x1ea2130c1ed0286 0x179c40881430fde 0x9841db83a503da 0x29e05380290196) (w 0x1da2065c5d910ad 0x352420241438ed6 0x298471582ca83db 0x11f419289510386)) (q (w 0x27a130c73d0dd6 0xf24024836d072a 0x2041d5823312da 0x9ee325829284cf) (w 0x124c24c83f30be5 0x235c380871f0e5a 0x206c2a585d70cfa 0x205c3d88821103a))) (q (q (w 0x163419483f08667 0x1d7c15180d1118a 0x19cc33a86770d36 0x1cac75388c487e7) (w 0x1ea42f987e90926 0xa1415582d50aa6 0xc5c2e180dd07e6 0x1c7c37587130dda)) (q (w 0x1cf439d8599122a 0x175c45a8a230cfa 0x208440d8b4b0666 0x205405388170f62) (w 0xfce24f8dba8667 0x1cac2c68ad501a1 0xfcc4ee85f30896 0x1cec511871f0dda)))))) (q (q (q (q (q (w 0x1ec440d8b4b0cfa 0x29c19988210bae 0x25444c189868667 0x1cdc23c83250832) (w 0x6b421188110252 0x244c6dd82db0b1e 0x1c4c2f988c1059e 0x1cf42a5871f0dd6)) (q (w 0x206c40e88d70cfa 0x20842eb88170f62 0x1012199c0a70666 0x26540af425584aa) (w 0x108e0e4890087e7 0x2392096c12d02bd 0x27c30d834f0092 0xeac119833f04ce))) (q (q (w 0x121435e446b8102 0xcfc202442b8856 0x12a61998028867f 0x135e29383ff0d19) (w 0x28f40ac81cf0f79 0x1fd448986ff1a02 0xccc053881b1026 0x23c1318afe89cf)) (q (w 0x20740f1858b1836 0xeac2748639010a 0x1c0436b881b102e 0x204c0ac88210cfa) (w 0x306c13287ec811f 0x94c042881d0b16 0x23c40783f3102a 0x1c0440d88210f26)))) (q (q (q (w 0x132c215408f8cfa 0xdcc27e83950966 0x60c00b86d30126 0x94e4fe88b50c5e) (w 0x2072215c7cd0929 0x2684272842b04c2 0x94c40783f3102a 0x27f40c181090102)) (q (w 0x204c45a862f011e 0x29c3d888211036 0x2072047c4630666 0x30f4130c3cf0a4e) (w 0x5fc04c8899090a 0x1e341b9841b0442 0x55c0ac87b1102e 0x16141b68c348443))) (q (q (w 0x98c1328aff0ea2 0x162c60e8c1b080a 0x88440784d7103a 0x205c380879302b2) (w 0x88633e88211026 0x106c3c9848504c1 0x1ec440b878d04fa 0x10aa130c9d90ee6)) (q (w 0x11aa1e7c3ff175e 0x307460d840504ca 0x203c1e7881d0b16 0x46408e808104c2) (w 0x1fdc11089fd0306 0x1ec4410881b1026 0x19f438086d71022 0x1cec37688b50c5e))))) (q (q (q (q (w 0xada047c0a7011e 0x1882110c2d70c46 0x46c3ca87bd0846 0x8860ac81570442) (w 0xcea130c4c907ed 0x98440a818b09ca 0x424088880f0ee6 0x1e4c11089fd04a6)) (q (w 0x206c40987f51226 0x18ac40b87b11042 0x118c04780a70e7a 0x139c40842218666) (w 0x1cf4317862b0442 0x5d2047c08f116a 0x2443c0861916aa 0x23e254808e82eb))) (q (q (w 0x23b445d80d90f8d 0x94e1388dd48443 0x23c076c50301d9 0x203c146813085af) (w 0x1a3c321893b122a 0xd7c12b83050d12 0x399a199c90f059e 0x157c518833307a2)) (q (w 0x23c22282d70796 0xb9471585fa85af 0x27c413a825709c6 0x23c222855f0cca) (w 0x11dc28d427585ae 0x23c22282d704ea 0x18c435187d484eb 0xb96747880e85af)))) (q (q (q (w 0x1ed2131c2630609 0xb9409b43338a92 0x9d613a88150677 0xfce31d835d0f69) (w 0xe3a131c2d104c5 0xb94461438f8132 0xebc22a8a1c87ef 0x230c6ed88bb1022)) (q (w 0xdd220dc8b50d8a 0x19fc1a684490026 0xdd650e847d0da2 0xdd4408811d0169) (w 0x55c20d810902fe 0x1b4c1e983071d4a 0x132445a88c30c5e 0x205c3d8881b101e))) (q (q (w 0xa2e171828a816b 0x16ca183c0b5011d 0x1d4428a85891192 0xf2c1e683d30d32) (w 0x230c5068e270e5a 0x205c40784c90cfa 0x23c13a83070bd2 0x12aa183c3f71026)) (q (w 0x204a1bac811090e 0x16ca183c815060e 0x2d440943cd81ca 0x2d613a833b011e) (w 0x118c5068d3313c9 0x47c393846e8677 0x1aec19d8811065a 0x9f41c78003090a)))))))) (q (q (q (q (q (q (w 0x18bc36283951922 0x19f445a83730dae 0x1ec440d880f0fea 0x2d4001c813102e) (w 0x2d640a830704ea 0x9d651886ad08f1 0x2ec43f586010582 0xe943e4855f074a)) (q (w 0xcee014808f060f 0x366c19983250d55 0x1f543864333921a 0xccc202825d1aea) (w 0x1302199c7b1102e 0xe3403181a50986 0x252423989890a92 0x10140ef890d1b36))) (q (q (w 0xe9419980811c1e 0xcec172881d101e 0x271c1ad4063816a 0x101417484830f26) (w 0x78c0aa84c31c6e 0x8a428888c5118e 0xb94407808f00c6 0x2d401480b50676)) (q (w 0x6961d287c880c7 0x1fa114c2cf121d 0x86c0e18bdb0a92 0x9c43d98e6b189e) (w 0x42c6bd433383b6 0x10e42b887730386 0x42412c8b4b09a6 0x383c1048bc70faa)))) (q (q (q (w 0x113c3a88333080a 0x205c2cc85e90cb2 0x1cf437586170f62 0x144c0f943339036) (w 0x1204243863b0de6 0xccc4088595065a 0x1cf436b86eb04f2 0x205c3d8881b0cfa)) (q (w 0x2d404785990bd2 0xe7c242433380c6 0x6144fe8099089a 0x2d2c56a87db0216) (w 0x1ecc3b980490936 0x205c32c81db0852 0xb9446388c50f62 0x1cf438988b50c5e))) (q (q (w 0x1b1437586ed06ea 0x101422886d70d5e 0x19f445a873d0e76 0xb940f188c5118e) (w 0x76e047881b103a 0x76a19dc2e70bed 0x18e03180b50666 0x42437b8b690595)) (q (w 0x22d431788bb091e 0x203a0edc73d0dd6 0x205405a802900c6 0x42411089fc80c7) (w 0x243c1288275059e 0x6943fa880f0f62 0x1bfa0d2c08f0946 0x1fd408f87ab0326))))) (q (q (q (q (w 0x18bc3d8881b101e 0x2bfa110c8b50d8a 0x160403f83770392 0x16d42c485490eca) (w 0x205c11982710612 0x26c20a41c98a36 0x19a43948bc704b2 0x7242028e0f0396)) (q (w 0x1fd422787511696 0x17a43d8881b101e 0x2a6439e86eb0b32 0x884408409b9d4a) (w 0x1cec376809b0393 0x18c05a808f034a 0x193c3ed86828137 0x88603187f4834b))) (q (q (w 0x1bcc470835d0ab5 0x98c51c84cf07e6 0xe9c40e82e504f2 0x1a2429685e9102e) (w 0x26c33e87010dae 0x8864078221011e 0x1fa41a88a990b0d 0x1ec440e82631472)) (q (w 0x19f436b8689102e 0x8840e4880f0fea 0x18c05a808f0136 0x2d601480b48393) (w 0x886456891b0e71 0x11e423e842f0681 0xb961ce817c84e3 0x1b0445d829b118d)))) (q (q (q (w 0xc2622385fc8537 0x29a2199c32505e9 0xd062018dd51666 0xd461e48b6116bd) (w 0x21721bac3df0d31 0x6c4a8438d84c2 0x1bac08d81cf1176 0x1264299439f8e7a)) (q (w 0x100c0548138874f 0x22ec63882ba8153 0xcd209cc73d0c56 0x47c08d81170736) (w 0x25c141836687e7 0x1cf431588bb0576 0xe014800287ef 0x72c04b87bd0575))) (q (q (w 0x14c59c44158096 0x612049c0930306 0x19343408181082a 0x1e1c2448220882b) (w 0x10ec091441b8db2 0x21142eb8bbe8247 0x1a4c4f04423907e 0x1ba4450442989f6)) (q (w 0x5546dc442b988a 0x1d441ee88e0885f 0xf741da4439901e 0x1d441b987430a5e) (w 0x2074409880f0872 0x141c2b489f4876b 0xeda21cc3ff0bfe 0x6a41b7443b8caa)))))) (q (q (q (q (q (w 0x7560ea84048353 0x10120eec1dd0809 0x78420240ad815a 0x9be137840483c3) (w 0x101210fc21f0809 0x92c20241df83be 0x2ae05584048497 0x1012123c2470809)) (q (w 0x9b420241d783ae 0x9a6134840484db 0x1012122c2450809 0x2564202421b8436) (w 0x79e11981e686df 0x1012226c71d0809 0x2d7c20244518e0e 0x11ae119872488ab))) (q (q (w 0x2e12237cb810809 0x2dac20244738466 0x125654984048907 0x101224dca890809) (w 0x10c420243fd87fa 0x12a61198b1a8863 0x1012255ccbb0809 0x8cc64c44b3982e)) (q (w 0x132e4a484048987 0x101226bcb790809 0x8cc51044e5921a 0x13a666d840489cf) (w 0x1012277cdb30809 0x8cc68c44fd9c96 0x146e3f284048a07 0x13c2297c7dd0809)))) (q (q (q (w 0x22f420244f18466 0x150e4e284048a67 0x10122adcc330809 0x277c2024561924a) (w 0x163e59684048b03 0x10122cdcb190809 0x24bc20245258a4a 0x5260a484048b3f)) (q (w 0x10122d8c9b50809 0x2b4c20244af895e 0x17c659084048bb3 0x10121f4c3e90809) (w 0x165c20245f79a56 0x17ee66c84048b2f 0x10122e9c5d30809 0x356c202460b92ae))) (q (q (w 0x183630684048c77 0x14320fec1fd0809 0xf4202450d8466 0x19066088404807b) (w 0x101210ec2330439 0x18f420241d983b2 0xc4e18984048c7b 0x1012078c0f10809)) (q (w 0x3a420240438086 0x9e013840481d3 0x10122dcc2330b71 0x253c20243918722) (w 0x195e68f84048c87 0x101208ac1150809 0x9ac202466b945e 0x12c6258840484d7))))) (q (q (q (q (w 0x101209ec13d0809 0x19b420246758db6 0x19de3b784048cdb 0x1872034c0690809) (w 0x814202461d8466 0x2960528404840b 0x10120a3c233028d 0x4e420240a98152)) (q (w 0x8ce19d84048273 0x10120d3c1a70809 0xd6c202426784ce 0xd461a884048677) (w 0x101207ac0f50809 0x70c12a425384a6 0x148c28e85c286b7 0x2e542a484da880b))) (q (q (w 0x11e419284190a6e 0x1a0415d810908fa 0x106639e86eb0c2e 0x143c28584e109ed) (w 0x14de382879289b7 0x11e439984590b0d 0xb4c08886748cff 0x2a621f80a88d07)) (q (w 0x1a360c8877d02c9 0x1d4204dc09b1029 0x5041e58411051a 0x2052146c80f1d4a) (w 0x37e4708468f8392 0xc943cc46938ef6 0xf2c08a89f08d33 0x32bc4f54137826e)))) (q (q (q (w 0x2d2c40e82630fa6 0x19f434488171036 0x220234dc73b0dda 0x17443db46ab8a26) (w 0x203a359c19d0f7e 0xecc1e580810786 0x35d43a5832506da 0x20740e5898f13d6)) (q (w 0x19f4380881b1696 0x1cf437586170c62 0xece34d873b0dda 0xf0e1d986e90d1d) (w 0x1e642de87e90e5d 0x27c00c801b0576 0x121c01587b3019e 0x1d1414d804b1026))) (q (q (w 0xec08f87ab0dfe 0x2f741d5866b0786 0xe9415588150d1e 0x1a0432687010a5a) (w 0x98c40b87b10c2e 0xecc33e8689103a 0x97c26e87928033 0x294c287850b0ea2)) (w 0x1ba412fc80f0a6e 0xa6e2c5867d0e02 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8486430117696428195937),(4,963884132261617799),(6,98967590600843),(7,98967590600851),(8,14430101705),(10,131956496031856),(12,8855446063959415119918),(16,59485062437019639940397353020015870024),(17,1121523315909451977),(18,136901345615986),(19,8892371076209278074926),(20,1794162),(21,14698537099),(22,131953878040623),(24,5838921742),(27,7711536246266635911313),(28,19194372110),(29,14362787926),(30,8892371099300633321518),(31,886440330623620845860467662951),(32,1532018),(33,1116995521522630702),(35,515043508537341656271311437958),(40,50184320121860138040179832348880232454),(43,9597280311),(44,11437499269896189689875),(45,100066027823130),(46,896298210482859108517422383110),(47,15906488491),(48,55011437963718946114158640),(49,123159128260791),(50,981898531508928527),(52,9187564043223428407342),(54,1121499123834839191),(55,936862535705043083),(56,377),(58,7563872220035077537937),(60,123709487775768),(62,1859771),(63,63228898762790),(66,8892366595152122929266),(67,513441147536982033),(68,74962293214230107460862152),(71,2031802),(73,12323713132860325617675),(74,9150666050928169631791),(77,1085490669324550259),(79,193132550029904561722414415878),(80,6899897523071393882256),(82,1085458779393286190),(83,16644890810),(84,1085481321864765486),(85,113809051181102),(86,113809051148334),(87,9187514493733734596722),(90,123159128260722),(91,9150670554529072283848),(92,6789090952341408063631),(93,74961887300266249642098785),(94,136903090692231),(97,72846304045475188767637681),(98,1292577078822617135),(100,792727004046802990),(101,8265123242996786757658),(102,1040432129304018990),(104,66528171884636),(114,1941675),(116,9150517408498549981230),(117,450386354170511374),(118,1121528813870252146),(120,9150620991289979502638),(122,571994192540046983378253004846),(127,981898531509198990),(129,41210936202299091192696040981495750743),(130,54407565547911714012545164),(131,121509928083591),(133,1841990940970115082),(134,54978735783953),(138,1121528813869998126),(145,120410952900755),(147,968367938397724810),(150,8486470648441726771297),(151,9150670554527729844392),(152,12987516754064487088144),(153,117659959230615),(154,19109721492805065809276456314427621386),(155,75264524642105567302393902),(156,792663774342791190),(157,34760307099634528223420450),(158,9187564043226314006574),(159,15975704609030874193934),(160,8486515702034012422344),(161,8486484171882576576554),(163,4868226487533263457290449174183983),(164,1080966727187955758),(166,9150666024533783085144),(168,74962293196215708481609896),(175,1035928528602734689),(177,1625854446699905096),(178,1121523862779265176),(180,1042420474522404676952757035030),(182,68010231737543660301041803),(183,123709286916303),(184,2332724721747607972720090565328922),(185,1008923976758657104),(186,36573695603845149837352966),(187,14228750536),(188,10552465453949884489775),(192,19193348118),(193,19193348110),(194,19193315342),(195,75264524642109966758838415),(201,6936868841790956866801777521115151),(204,121504155983980),(205,1360219032015683619),(209,91819019944070),(210,67793061921800475310609493513449308194),(211,130874743193278068713521198),(212,9150666051473898553478),(213,9150666051479267770566),(214,222108060024866),(215,132506252378321),(216,95117554827398),(217,99515601338502),(220,1121528812595175628),(222,1121528813870358643),(223,121510733349021),(224,194621209362531),(227,3800479664988045328394),(228,1008919578711842913),(232,75264524642109967967109296),(233,10847144912192706764806),(234,100616656707630),(235,127004935774254),(236,8486434621845811585070),(237,250478230578380771200092570461841291067402),(238,100616522227758),(239,127005875298350),(240,127004801294382),(241,131955221282863),(242,62128514523178),(243,1035920284480225327),(244,1035927981128999046),(245,91816939282502),(246,792727002435403815),(248,1612345298024603689),(249,7302553858654636807934968194465862),(250,9150666050926625734753),(251,6577274922),(254,1040455770146414638),(255,123709018407069),(256,14026547291),(258,833264898251276334),(259,1121528264047263861),(260,5301985306),(261,16107921520),(262,9150666051479267647654),(263,128102769434758),(264,9187320822454533054599),(267,163830319898634),(268,102815948431406),(269,95119232557102),(270,8486470640196463542319),(271,102815813951534),(272,12987588811662685904984),(273,13208413755560453529638),(274,911160140858078926698029908002),(275,15100780689),(276,136905372786745),(278,856740953425293853940064641050),(280,8892172917275247042606),(281,9187316318854703898670),(286,1360149213027319846),(287,15238852620565615075362),(290,97318256042030),(291,97318255845422),(292,544998783407841367),(293,94019452526638),(294,9187514494833447551090),(295,98968060395688),(296,136905372786869),(297,1085497266461089838),(298,93469629595694),(303,111229477367222838775087159),(304,118204010291226),(305,175929444196393),(307,4422077860617513885384143934709766),(308,97318390079534),(309,8892366574258851520558),(310,97318121644078),(311,132503030800430),(312,1040451924875903126),(314,75264524642103917632733299),(315,1657386792527863825),(316,193520556695629),(317,9150593966939610808337),(318,157236270325771),(322,168228903346194),(323,50033148420166),(325,1121514516997644435),(326,55501070209733867902742054021990137971),(329,7583760401),(330,100617327632498),(331,9150666050926558445615),(332,819754100241612915),(333,8523409190179954368567),(337,15054128497742993694799),(338,53331616178190),(345,123323420558933361697587225),(354,1855549574514221073),(363,1950113617454424078),(367,9187564043222958350450),(368,62128917274703),(370,8117490741966781235348),(373,9187293788211378331798),(375,13355960685452182904911),(376,132506252443860),(377,136351858475160),(378,103371201177185291808202822),(387,9187564043224971927667),(388,136903493353586),(389,7505377983404543734616880419979314),(390,30789547016206),(391,75264487703576477149823091),(392,1044962120432017454),(393,8523238035799512604718),(394,1805998431794724936),(395,113652235457531251960594505),(397,131953543487632),(399,34155844189827763123134498),(400,1504258905692782599),(401,132505379938511),(403,63228026216527),(404,4464562479132198584337),(407,1842027226464641058),(409,103371201253783320924979287),(410,12027664488512367419398),(411,12027736546106405347334),(412,136355885252723),(413,571984519989683820992238870574),(415,932347389729103918),(416,8892312542059513118865),(418,134704402956403),(419,8523377660581765038215),(420,118207701319704),(424,69520872489714884996612142),(425,1121528813869211697),(429,93468018196519),(431,9187564043225575850098),(433,827016489835519112375316299790),(434,916150590515426508145647042576),(435,3689560507566581235718),(436,121510196502728),(437,1450040),(439,932347939015188526),(442,517249138452237740112278799983782725820488),(445,12175256455500821782538),(447,34348054017426506419979866338128772192913794408502),(448,454664764135704246773196207125198964801563),(449,123707273224246),(453,69521278376647797054750835),(454,8486484176829506396186),(455,157235464822791),(456,824250549150687278),(457,1855545175393804336),(458,6107512851),(459,1085495068646342832),(461,1472695771055865862),(463,544997684231462919),(464,34155844189823364875296802),(465,14315123814493904920648),(466,1859699),(467,66528037576777),(470,927841588460568591),(472,1117005966950203407),(473,1080990366889304119),(474,896369542603972193924586537063),(475,136355549249651),(476,837760799686606894),(477,1085481321059459118),(480,113809185431598),(486,132505111232683),(487,9150670554529072275598),(488,16443531378),(490,846825948315481241548315213846),(491,981901281160478835),(497,118211795902578),(499,123705259122711),(500,7896138809286270738478),(501,106389161911794706533335065),(502,1085497268072366281),(503,9150666051479267237934),(505,23576710133417695477161994),(507,284756434210481369888887980054),(509,1121528814205788361),(510,810744701494034478),(514,203417369485362),(515,1121528813467541680),(517,842273747646120104),(518,522480784801194034),(519,9187559539076192723097),(521,1085460978416574510),(522,15975393834818532139030),(523,72543814313632103021019278),(524,616559126115843452928707149862),(525,871584749913169902095523651671),(526,2332724718724998253256490438705158),(529,111834788935354930308956210),(532,3724363299977635378856914285085582288791093320),(533,9150593980686123450457),(534,936862531476611143),(535,698121170335785047),(536,74962293209700666021568558),(538,117112149532786),(539,981902380739747955),(540,1121528813467689167),(541,9150666048179457433715),(542,3689596534713930145802),(543,132503030603822),(544,927821796849270799),(545,8707673947492133757067),(546,14631256179),(547,136905641074802),(550,64685206127272410330783790),(551,118204010192913),(552,93469830922286),(554,8486322022506594091054),(557,508961736628649998),(558,747675611589697582),(559,93700274433748367059640342),(563,12416065553),(564,981902930495455347),(565,8486326530504804843567),(566,157236739555339),(567,657603620183785518),(568,1540278906820018198),(569,8523413684433464639535),(571,1121528813870293106),(573,1823976541990764550),(575,1585333595798208599),(577,1040428282355720238),(578,1841990940500246534),(581,1585320400987488281),(582,544998784078979163),(583,15090724729618878808074),(584,1612416767421636646),(586,792727003308638254),(587,6107086867),(589,968374537145081902),(590,8043591158639566749851),(591,132506252165273),(592,1040451375120064627),(594,199019188535338),(595,53332421566489),(596,9187564044321865908271),(597,1085460978416599086),(598,1558296054712647754),(599,8486322025807008301102),(600,932341891499909166),(601,96767157788718),(602,463901001410535466),(603,63228830932999),(604,121510196109427),(609,842267698452914223),(610,1787984033285242952),(611,1171482),(613,1040432130646196270),(616,1657386792058101839),(617,6576889867),(618,1121528813870080169),(619,576949579437753851419110195246),(620,98967590625448),(621,9187559539076863623283),(623,59485386977857125842466692342934192162),(624,136903225057395),(625,9187564043223227007144),(626,1044962122311065646),(627,8486331036855090610223),(628,8080516174183534911534),(629,1396163716932059174),(630,8597025012095827361942),(631,842268247806033966),(632,9187564043226314096687),(633,4594110059563465920458517808717843849694756870),(634,75264524642109967161540760),(635,9187559539076595515507),(637,117269494288334069110087759),(638,74962256293718160435380270),(639,981902930294153331),(640,193520556802128),(641,8486470650642897723439),(642,569518311243576736612646314062),(644,132503030833198),(646,8523413693780991590447),(648,8855477589161370845299),(650,136901480063090),(651,123709890822301),(652,1121498023584948377),(653,1085468126920122414),(658,810742502202130478),(659,132506251927705),(660,98967926169768),(661,116562259992721),(663,1085468126852767790),(664,1035946125889773774),(665,6899875003423855263790),(672,981902930159935603),(673,15975646010559141625878),(674,86446682424454196249681999),(678,9150566958536456036439),(680,67707889642668919230226454),(681,13208413748962376736809),(682,202317723639856),(684,193140106259071069617402273802),(685,1121523315976249390),(686,15053083657681976754216),(688,1040455773166034990),(689,1085462629361762350),(691,1121528812326428718),(695,93469628833838),(696,6863013045421294633075),(697,1080943082922696719),(698,1080992019110232232),(699,123708481183889),(700,9150666051479267508390),(701,15385107038258634383442),(704,64986515114352048893673518),(707,9187559539075991535731),(711,8597218666330316947502),(713,47834259308599),(714,284757342565278252218163257378),(715,6863013053119621070894),(717,569514684466392648589430013998),(718,136904768725107),(719,1040432131183132718),(720,75264487744095128156168307),(721,508961738776240162),(722,1008906378196746294),(725,995415378779332723),(727,64987621918987124745617555),(728,8523413676186322133038),(731,98967590600871),(732,11142482000992471924750),(733,1625818158386462726),(738,8855473096551423549528),(740,648584874647511056),(741,199017712181283),(742,75264155675692297979297873),(743,1080930438875078768),(744,13355960679953819361322),(745,72844680538322124657705006),(748,1085494515199189038),(750,1675405039932162132),(751,1103500118286458995),(752,75264487744095128089059443),(754,1824012830304206920),(755,74962256293718162583183475),(757,15975704552955713871886),(758,1085485721588998279),(759,111834788980404120722473010),(760,1040445324785672238),(763,932341891298582574),(765,1040432681274720302),(767,123709756670152),(769,1121530463204581529),(770,1121528264047370354),(771,14698111115),(773,842269897073451054),(774,1085466478256726062),(779,432),(780,1751918947952836614),(781,8486466158039661658246),(782,8855085728705661911054),(783,3320567070499664904198),(784,213311967002658),(785,4206308036808745959442),(786,1747451636638908488),(787,1837523629186318408),(788,224856839094306),(789,3449143),(790,508963937866678320),(791,3514655),(792,3547439),(793,123709823811791),(794,102266662387880),(795,569518312461471699435135221875),(796,995415378846400626),(797,7637758284318683316270),(798,932341891030114350),(799,3318043),(800,1040455770548789294),(801,842267148361449518),(804,136904768413849),(805,1117015865104793657),(806,3547423),(807,216060746072098),(808,132506251952285),(809,8043600134497303650358),(810,123708950945945),(811,74962256293718159294316590),(812,120410953146515),(813,3186983),(814,213858098962442),(815,1117005965138223182),(816,207189223567081478),(817,3350827),(818,1121528813870252205),(819,1121528813870276723),(820,463901001343385614),(821,1040455772629164078),(822,594267440659900174887608541230),(823,15100985398),(824,3186995),(826,1950149901875003414),(827,72845123255674644926128174),(828,3383607),(829,9187460449436949430387),(830,413),(831,75264487744112171928436851),(832,3547447),(833,1950149901807894553),(834,1121523314164433063),(835,767597786022712930382746411058),(838,5050916746418433122806339611066512),(840,3547457),(841,75263676010788093394894872),(842,1103481976277581939),(843,3219787),(844,109407246106646),(846,4427745561524495286344),(847,1824007879146037254),(848,3318087),(849,166029410197518),(850,30239791308823),(852,1035908187906162790),(853,1080990362124550243),(854,134704335847539),(855,3514703),(856,916145150349553544317935140914),(857,13356424607341898162211),(859,1103501769634365555),(860,118209782112370),(863,3383639),(865,1040455772025577518),(866,3514711),(867,9150404798165424341049),(868,1666451723256750181),(869,297135835857889432578000748568),(870,118211795402866),(871,3416411),(872,64985297241889629805297678),(873,3514715),(874,1080944184179867760),(878,14429577351),(880,1116972981198831736),(881,950359589014364275),(883,927844335696650318),(884,15503909071),(885,3449191),(886,3416427),(893,9150666038282174726191),(894,3481963),(895,157236001693722),(897,132506990280785),(900,409871001766641678),(901,13577312604388663763017),(903,391843957598109710),(904,594279228978066643760893263987),(905,3449203),(906,1121528812594897041),(907,132505983885488),(908,896341132478303396860965838944),(912,113647919167146770964578360),(913,193528073035868),(915,15052993577442018517068),(916,100060860121135),(917,4464585000429071990818),(919,7785554012),(920,7785513052),(921,1121530463741853896),(922,131956428611680),(924,8855419053355559501905),(925,416),(926,420),(927,424),(928,136351656902704),(929,1630365194092503119),(930,284757040223115861970487885846),(934,123708548259985),(946,63229167198250),(948,8486430078658799058986),(949,8486484121854327513130),(950,9150593986729276547159),(952,6125535302819505553570406605144070),(954,1837523630058872904),(960,1823983689890152463),(963,1117015867520909405),(967,69521278376647796853375091),(970,1751930493898776586),(972,47834259308566),(975,136355885195379),(978,8117382630286755520652),(981,157236001693710),(983,819735405792378934),(985,102264380407942),(988,927821796849270862),(989,1117012562409021515),(992,981864992377716826),(994,1008886590141939808),(1000,9150670554527931400392),(1001,63229502742570),(1002,15975330754186642210830),(1004,1693419988130267185),(1005,15052993577442018426905),(1007,15054128486197920202831),(1008,1950113617387208721),(1009,1992478062234533183494),(1011,1040455772629557383),(1012,3689785715037888118818),(1099,1612416773058781282),(1101,1441288232415461424),(1103,931005871798895180185370263648),(1109,3449209),(1112,86322065752154),(1113,9187564032779745624237),(1114,428),(1115,132506654736553),(1116,5301813265),(1117,180238),(1121,6510305360),(1122,6510313552),(1123,6510280784),(1124,1085469776858718353),(1128,3481959),(1129,63228831383590),(1136,7584153680),(1137,544997684231667760),(1140,11142297321521979711530),(1141,175929444204591),(1142,30790016974870),(1144,1085481322938507406),(1146,1585329197751664657),(1150,15200662114420499546160),(1152,1396182408629731366),(1156,1288082823433101326),(1159,136905372786872),(1160,132506252337312),(1162,3514721),(1163,4132543606551738720290),(1164,3481935),(1168,3481903),(1172,252231819058135054),(1173,963870386218524806),(1174,463901001410535438),(1176,9150593984536427307062),(1179,1121496924475826326),(1180,824241204979908742),(1181,3383631),(1185,1504252308622983182),(1186,7600900817820719300686),(1192,13208413754460270542886),(1194,30789546983438),(1197,118211795673235),(1200,842274297670213779),(1204,8855473083357954695207),(1206,981898531508961418),(1207,968388282986643591),(1208,102264245706767),(1212,8855419003328787046479),(1214,3416435),(1215,8120623152),(1216,199025228611682),(1219,1666398390298755122),(1221,136349642858551),(1223,13208332681418425950255),(1224,175929981067312),(1226,118211393020039),(1227,132506252443855),(1235,114363102093451),(1239,50583642456090),(1249,1914056233065988110),(1256,16712106153),(1257,819734300642893839),(1259,1080957378722119729),(1261,100617461899411),(1265,50583642456143),(1266,53332421525578),(1268,1080987069696835665),(1269,199019188731978),(1272,1121528813870252208),(1273,1237006),(1274,132506722214096),(1276,1040449725517127830),(1278,213014),(1282,1085494518957400233),(1283,1585333595798102089),(1286,6510305368),(1293,30239925518358),(1294,1035946125889749192),(1295,8486466158589753508040),(1297,63779392733266),(1299,13208413754460270772294),(1300,3691380761),(1301,100952906816085069752877070),(1302,8560329705974331457736),(1304,136905574195431),(1305,62127708962833),(1308,1585329197751697487),(1309,127008761258150),(1310,1396163716999209010),(1311,544755278848754778213436227722),(1317,7583957040),(1324,63228831416362),(1327,8486488679886492393677),(1328,3288653839),(1329,355825057190330382),(1331,53332421484570),(1334,136905573720217),(1335,13208386727914704134223),(1341,1540294300318351379),(1343,30789479874577),(1344,66528037232687),(1346,208914994831452),(1354,33853797224887238302957602),(1355,114363102224523),(1358,1666430276203339874),(1359,1117024661197946937),(1362,75264524642109967228846280),(1364,16711614581),(1366,62128917250127),(1369,1711434386572714076),(1371,544997683829080120),(1375,1085494518957662409),(1380,21476286520),(1381,96768432914478),(1383,132506722107595),(1387,4427691511731091611682),(1389,458800),(1398,21476352048),(1401,1121523315976560841),(1407,450385254390497290),(1408,96768164479022),(1411,842273746773524627),(1422,136903493353653),(1428,886437913989574825051809439842),(1431,1040449725315375251),(1434,1121499123901980838),(1442,136351656902713),(1445,126456320385123),(1446,1747451634289860642),(1450,1819509228327788578),(1451,819754099772031030),(1460,891425033308082321392344514600),(1466,118210788909194),(1476,1040455773166624934),(1482,63779392602162),(1485,127008023109782),(1486,936862535705018507),(1487,445878354550276102),(1490,127008760782983),(1491,1693419988063158328),(1493,1657439569421631536),(1494,113808983597131),(1495,132505044328590),(1496,1121528813870399654),(1499,121510666264714),(1500,1049465171377447046),(1502,1121520016569270456),(1504,1540279456911474743),(1505,113259361722383),(1507,5301985302),(1509,34760011924705551143452694),(1510,1657386792527921199),(1514,6899902037667010003090),(1517,132506721845420),(1518,202317723607057),(1519,136351858450599),(1521,8523413693231168536710),(1523,127008760971335),(1526,1080977166776803345),(1529,74962293182698311858643142),(1530,1040432681274703918),(1532,1504252308690165830),(1533,136901480063142),(1539,6899902037667010003095),(1540,1035927977571672118),(1542,123159933321309),(1545,127558852501670),(1550,13577348635934797389871),(1552,132506655137993),(1553,1121528814205984944),(1555,6510313560),(1557,202317723664432),(1563,569519219266552935536223912070),(1565,1612351895497400358),(1577,1085491219280551951),(1580,136905372336297),(1583,8855364996965891448886),(1586,927841582420713487),(1587,1504245711217672239),(1591,9150670554525783654568),(1593,132502963716201),(1595,8523413690482456576143),(1596,8486470661089399062662),(1598,569518312424582741825109966982),(1608,1585320401255915597),(1609,981870491076845706),(1610,128103306305670),(1624,1116992770998689846),(1626,117657945956491),(1630,842273747780321434),(1640,130304208887976),(1641,6899906541816393212043),(1646,1121521114201645228),(1653,1008926177123631179),(1655,14430126103),(1657,1008905284121591904),(1658,117660227665943),(1659,117659959230487),(1661,1035926881885814886),(1662,1085495067438088337),(1664,1396163716999208998),(1668,1950106471165780006),(1675,1040432681274515591),(1684,123708950913169),(1690,1121530463808970936),(1692,1085497267669303441),(1695,14429872275),(1698,1396207697397170198),(1701,8301863579623441465489),(1711,891425031574052344718489354278),(1713,1085491220019650705),(1716,1035951067315855456),(1719,13651108585133172252722),(1720,8486484176278274039822),(1721,14429675667),(1722,202317723467823),(1723,936862535235256395),(1725,1010267275345448851108805279782),(1726,7261399777570449931941734301089826),(1728,123708950945937),(1734,136351656935481),(1737,1117012562409168989),(1738,1288077327485820945),(1742,936862535503691847),(1744,175929980952593),(1745,175925551767569),(1749,12987489696179685089360),(1750,981884784526180375),(1751,8043712753078981705863),(1752,1121528812259319953),(1755,8043185754948442865670),(1756,517964540790104090),(1759,136905573703833),(1762,1116992772810154000),(1763,828762946549137542),(1765,981863890114289680),(1766,53332421500945),(1769,981902378725490711),(1770,1085497266461343889),(1771,12027736552154121953286),(1772,12765664862997775466522),(1773,103367400792108542871592982),(1774,119857237680263),(1779,136905372401833),(1782,113259563843727),(1783,203417369329699),(1784,96768433111086),(1788,136903493329049),(1789,131955220652110),(1790,1117005969499996217),(1793,100953349646079257618071566),(1796,190221619183627),(1798,13208386727914703872047),(1800,981883686357368922),(1803,157233317101585),(1809,12765664863547799822362),(1810,8855446081557708406826),(1813,1515568),(1817,5903665253400680947805),(1818,1040455771018895529),(1824,1080977167783157775),(1828,842273747645841542),(1835,8043428996612623147089),(1839,968376736571383955),(1840,13208765039629923311714),(1841,64987511238522682488291475),(1843,8560329705974331482318),(1844,1080977165501472815),(1850,981897974974750798),(1851,5838921754),(1852,7583760431),(1853,1504252308690165774),(1857,8117490718327281238161),(1859,111230030769504917283151920),(1860,2957639),(1865,75263565195218960382132368),(1867,16712007728),(1868,7261716725888061932480330596040783),(1869,815239503753166984),(1870,927841588460838938),(1874,136905372541043),(1875,199018181959757),(1876,1121528813870227632),(1877,66526963753040),(1879,91812912316438),(1886,109416642148230388211515466),(1889,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c3b986550f25 0x1e4c6c087508787 0x20741e1829309bb 0x162c00c825f0a6f) (w 0x6633e8701103a 0x35d45e683e515ad 0x1ec440e858b11d6 0x19f438086890a5a)) (q (w 0x20541d980a70bd2 0x6740cd40a78032 0x6429b81e28337 0x162c1124019814e) (w 0x309c22985dc814f 0xd7447041e38e5e 0x78c3f483e5118e 0x23c2f486290e36))) (q (q (w 0x78e40b87b1102a 0x1d441da83c30525 0x22d435782270052 0x6439d86ed103a) (w 0x98c0f187931036 0x6440e867d0d12 0x1bfc0298afe84bf 0x70401d89eb0b06)) (q (w 0x162c12f852d0536 0x1cec37688b50c5e 0x18a437282ab03c6 0x98c3d888170032) (w 0x14e40e867d0d12 0x18c404b81170ee1 0x116c0e5841505a2 0x1ec440d8e790c2e)))) (q (q (q (w 0x8920e0c25d102e 0x97473c867d0e02 0x70429681e39502 0x1ec400c80530b16) (w 0xcf40bb4019903a 0x7063448ac880a7 0x97e463835315b5 0x185c326808308d9)) (q (w 0x1e5414188ec8107 0x1bdc6af81cf08f6 0x1bac31481ad0c42 0x2aa42e141cf8e7a) (w 0xcf639e87130537 0x6146af84b70b75 0xcf414182af055a 0x368c04181cf059e))) (q (q (w 0xaac04d80a90ea2 0x193433e86890b32 0x17a439e86eb0c2e 0x205c3d88019011e) (w 0x16ca04dc81b1696 0x1d942c486130e46 0x95c62c84af0426 0xd4e33e86d715b6)) (q (w 0x1cf437584df15b5 0xecc1688d7c8767 0x2d2c40d81cb076b 0x642cc87b1102e) (w 0x17a404d873d0dd6 0x20c0e7409b811e 0x19440c687511b46 0x1a2400c85990f26))))) (q (q (q (q (w 0x17a440b87b10cfa 0x127c3b943c3811e 0x26c1e1845385a6 0x26e40d8b4b0032) (w 0x6b4409869f04c1 0x46c01d81ef0052 0xaac4768a3d056a 0x205c3d886170d02)) (q (w 0x188a0f7cadb0136 0x1a246d18087022e 0x2a400143c38cfa 0xaac0f783c30ea2) (w 0x6440b87b10136 0xf0e28488b283df 0x159c1e180250c69 0xb4c3b983090646))) (q (q (w 0x26c40a81ef059e 0xaac001808f0032 0x12ba0f7c8150136 0x1d42184c567079a) (w 0x149c0c683e7010e 0x26c00c87930ca2 0x7bc043c01908a6 0x9438a863483df)) (q (w 0x36c401d87730d9a 0x424001811f0222 0x23c3f084150ea2 0x185c04d80190556) (w 0x7bc40d88170f62 0x6e2001c087102a 0x399a012c32314be 0x3aa413884c1077a)))) (q (q (q (w 0x199c0de88b113e2 0xae43c982570212 0x1a042af853d15b6 0xe945d881c30c2e) (w 0x128c04780030032 0x78440a81370452 0x23c00c83a51762 0xdf41e240878006)) (q (w 0x121c6d187e88137 0xec3a885890c2a 0xd7c16f8c230baa 0x97c56d82571462) (w 0x23c00180190556 0x1ec433e872d0d12 0x20541148137902e 0x21c00c8003011e))) (q (q (w 0xb3c1e88d34810f 0x13c41d28815026e 0xaac0018019010e 0x51413a4087811e) (w 0x243c1cb825109ea 0x142c08a855f03a2 0xaac1d281bd09e2 0x640018087011e)) (q (w 0x11dc0d780ec826f 0xc047813701db 0x1fd4001c0870032 0xf1412b8baa8033) (w 0xdb43a883c11596 0x1f4c4f58bdd0426 0x206c40a8b4b0b16 0x1bb433e8701103a)))))) (q (q (q (q (q (w 0x1c2c1ba40878e76 0x162c26488c3141a 0x207440d88151026 0x19f43968701102e) (w 0x5162588596826f 0x4da0dccbdd0eb1 0x23c04385e90052 0x2fc0608152810f)) (q (w 0x19b429582e90202 0x86c54b8cb50a52 0x33426583b91602 0x77c1d28b890466) (w 0x2fc1e08510817f 0x30604780870032 0xd641ef84810d39 0x13244618a0d0e5e))) (q (q (w 0x17a440e88151026 0x30401480f51022 0x21e0438019011e 0x30612b84d71d2d) (w 0x3362a0895b0b0d 0x118415e82c101e5 0x13842ba87330c02 0x12f425d85070c66)) (q (w 0x11bc32c861b097e 0xcfc222802b0772 0x1eca07ac0870466 0x119c01f41018156) (w 0x1cf4375881b0ea2 0xf04222820b0202 0x6419f808f01ea 0x5dc54b816c807f)))) (q (q (q (w 0x44237863302de 0xfc19f86b90c0a 0x46043808f0032 0x30207acc7d12d9) (w 0x186c07a814500ce 0xa428a833f0022 0x4600c803f011e 0x2ac19f86b90f65)) (q (w 0x1e4c32a8cf480cf 0x4404080671176 0x460438019007e 0xba40ff81910a1d) (w 0xf0405583bf0676 0xcfc1d280bf0d86 0x21c04780230032 0xc0c11240238022))) (q (q (w 0x19f42c581a70e02 0x14b43d8881d0c2e 0x4404785e90046 0x5da008c019067e) (w 0x5da011cea5163a 0x53a01fcea512b6 0x18041a2820f01f2 0xba453689db0242)) (q (w 0xf2c201817300cf 0x2ebc01f834f078e 0x23c222802b08de 0x21e00c833f0022) (w 0x111404383f50135 0x27cc2b840878022 0x1114015833f0346 0x22ea04dc0810032))))) (q (q (q (q (w 0x19c01f80bf99ea 0xf0c145800e8183 0x30418e83f5004a 0x21c04083c10136) (w 0x23c2228233067e 0x111421c80190022 0x512012c011011e 0x44297800d0a12)) (q (w 0x21e21a80ae801b 0xc8c1e18567001d 0x1ecc28a8295010e 0x23c05e8515001a) (w 0x3600c8011004a 0x4404783a51761 0x9600c800d03be 0xc4410283bf0cc9))) (q (q (w 0x157c0348bb119ba 0x77c0128027011e 0x360088019001a 0xf1a008c3cb0859) (w 0x13c2012c1ab07f2 0x1f8426e4027874a 0x343d888170c2e 0x33c04b836680d3)) (q (w 0x1ecc22d81f10fa6 0x1bac40b881b1696 0x66c0068e790e7a 0x82c00686170c62) (w 0xac00c808f017a 0x6b42ed85e4810f 0x1324398870b07be 0x204c2c58d7503e2)))) (q (q (q (w 0x207440d8b4b005a 0x18c4375819b102e 0x185c39e88150e02 0xb6043800d0cfa) (w 0xa404785e9026d 0x5fc3a2402d805a 0x29c73c4087826a 0x17a440e809b84ba)) (q (w 0x66c33e87010a5a 0x23c00686170c62 0x1bc029402d805a 0xb2029c52b078e) (w 0x260450f402d80d2 0x375432c85690b12 0x20416b825719fa 0x4343a884031652))) (q (q (w 0x205c40d8b4b0f66 0xb400c80bd0f62 0x1cec37686170056 0x34047873d0dd6) (w 0x112c2ed857a8057 0x3a9c1f886b5098a 0x230c50684c906b2 0x20545a58813021a)) (q (w 0x341d587b1102e 0xb42cc873b0dda 0x20416b402b8056 0x33f45678257078a) (w 0x185c08687510806 0x1a600687b1102e 0xac047806f8abe 0xafc23c402b805a))))))) (q (q (q (q (q (q (w 0x2ee42fe824d07c6 0x232438a8341088e 0x4342b587510c6a 0x1ec428a80bd00d2) (w 0xb40068029102e 0x1bc015808f0032 0xf12015c08f005a 0x3a942ff406f959e)) (q (w 0x15dc3c940af87fe 0x1a408685690ea2 0xb401587b1102e 0x287a006c00d011e) (w 0x29642c4836d07f6 0x7243ff402b8eca 0x18a001c00d0006 0x2d2001c003001a))) (q (q (w 0x1ff2001c003001a 0x89c3c9402d9186 0x1a6113876080c7 0x28ca05ac0630005) (w 0x34407875104ca 0x142a05ac81d016a 0xb2a060c50f061e 0x29207cc12503ba)) (q (w 0x212052c15f0722 0x127c05a40858c72 0x87416541018006 0x203a092c2e91bce) (w 0x341464137801a 0x1934001808f016a 0x51639f89190c2e 0x340a280290109)))) (q (q (q (w 0x2fa014c003016a 0x4dc080806312e2 0x5e2014c0290006 0x204400688b50c5e) (w 0x641d284e480c7 0x1d52042c0b50abe 0xc9453f8185018a 0xb3c23c84750212)) (q (w 0x199c1e5841118a6 0x340de8507121e 0x23c0148003010a 0x643248063016a) (w 0xa4047855f010a 0x23c00180ed016a 0x1f12001c0b50052 0xf6c755400d82be))) (q (q (w 0x1dec6ed87828033 0x182400140298eee 0x22243e9888480c7 0x21a439a8764810b) (w 0x2d61448002811f 0xa05fc28f0005 0x59c00140c585fa 0x40617c800281db)) (q (w 0xa09bc1610005 0x574001414585fe 0x54e1808002829f 0xa020c0410005) (w 0x87c001415d8432 0x59e17d800282c3 0xa0b6c2910005 0xdbc001417392c2))))) (q (q (q (q (w 0x69e583800282f3 0xa0decc070005 0x304c00141c997aa 0x7be205800283a3) (w 0xa107ccbd0005 0x1f400142198986 0x86e669800280fb 0xa10ec4e90005)) (q (w 0x140c001421f89de 0x8ce72f80028453 0xa126c9450005 0x135400142518a66) (w 0x5260a4800284bf 0xa132cb350005 0x174c001406d80da 0xa3637380028513))) (q (q (w 0xa147c60b0005 0x764001429189da 0x26004800283b3 0xa118c2310005) (w 0x28400142958626 0x3c607880028143 0xa021c0430005 0x190c00140e981d2)) (q (w 0x9ae1358002857f 0xa165ce490005 0x114429240038422 0x35c60485c68423) (w 0x7b216fc11701aa 0x47c3d582bb0102 0x220f6c6810c9a 0x75413242f9932a)))) (q (q (q (w 0x32c42e042e785ce 0x144c44242fb9812 0xbfe16a830c85fb 0x95c1088b570102) (w 0x34370421184de 0x2b46d7863c801b 0x2c0401a8b748603 0x240440243038dba)) (q (w 0x372c559430f8446 0x21742c5848c8623 0xf0458081c30446 0xc4e39682c50622) (w 0x17cc2498ea70e55 0x2a7c0a686ab1186 0x1f3c440885f0b9e 0x1cfc37e867d0e3e))) (q (q (w 0xcee3e98804829b 0x534189825712fe 0x1cfc468867d010a 0xc4e109808f00c6) (w 0x53219fc58b0ed5 0xd060a180850b16 0x18c109808f0626 0xf041ad830e8627)) (q (w 0xb140a983110502 0x1cb430b8681029a 0x3c439f88d10cfa 0xb142eb889e858b) (w 0xb16078867d0e3e 0xf640e1856f11f9 0x54c1408423061e 0x185c340867d029a)))))) (q (q (q (q (q (w 0x3c439e871311a2 0xb1438c82c50e7e 0x18c39f86fd0626 0xe541318b9e858b) (w 0x21bc3ff839f04fa 0x185c326869110d2 0xc4e268883a8623 0x2112016cc5f0059)) (q (w 0x38921a2c4a50f76 0xb14020435b8426 0x144c730896c858b 0x19340c1838d0102) (w 0xec39f88d10c2e 0x1224199435f83b2 0x60c040835f12da 0x1b1430b864d03b2))) (q (q (w 0x5141624333916a 0x18c199814c86bf 0xd7c07482c502aa 0x17443fc414d8082) (w 0x2102199c8050ffa 0xd7e440885f0ba2 0x46c02682df0cc1 0xb41a089fd0306)) (q (w 0x185c39e864d0e26 0x534162815500c6 0x29844a8414d8082 0x25b4325832515b6) (w 0x193446881830102 0x55403186170e7e 0xb140ec886910de 0x172162c14d10d6)))) (q (q (q (w 0x193437e827d0622 0x185c39f839f072a 0x21bc43587ff19d6 0xb1441c885710d2) (w 0x374a0a6c063029a 0x22d44fe86d31bb2 0x13cc42f42c58076 0x95c3cc84210f7e)) (q (w 0x25b40098301064a 0x204025848701ea 0x19f408f87ab0aa2 0x1c4c36486170c9a) (w 0x1c9c47a43118e7a 0x201c04f848514ce 0x374c08c811d0f5a 0x60437f8183009e))) (q (q (w 0x185c326803b058a 0x1c4c364867d0dae 0x172c1c0404f8e7a 0x19341ec8aad1472) (w 0x1abc33e86d70c2e 0xc4c39f86fd116a 0x36da04fc67d0e02 0x60c45d80d30236)) (q (w 0x1541b683510102 0x144c3e989eb0426 0x19343fe885f10ba 0x15639f86fd0c2e) (w 0x162c26482070e61 0x7ca0c0c54100aa 0x1e541f982078de2 0x18641928206858b))))) (q (q (q (q (w 0x22ec04084b712da 0x230c5068359058a 0x21d444088070d56 0x55c0ac81810f9e) (w 0x23440ec83ab0bd2 0x15413080550e7e 0xdc433886248303 0x27ac2438481050a)) (q (w 0x201c60485a51ade 0x13c282831102ae 0x1540c0803b0d92 0x1cfc37e81d90756) (w 0x534031873d0e26 0xe5402e404f8082 0x1c2c32e862480ab 0x24c3e9858b099e))) (q (q (w 0x217c42e82791472 0x185c326883710b2 0x1abc33e87010dae 0x37ec3b4414d916a) (w 0x6041ec835e8303 0x2bfc2a78020840f 0x1cc428980218bb6 0x27c1ef883f1bf6)) (q (w 0x234433e87010626 0x56426488c30e7e 0x21041c7805c858b 0x55c0ac82c50d56) (w 0x185c326846304c2 0x1562188c73f0dfa 0x5642568471075e 0x108408f87ab02ae)))) (q (q (q (w 0x674188803b045a 0x13245f68359040e 0x1bf4110814d1186 0x193436b86c50da6) (w 0x19f445a873f005a 0x18c02780410c2e 0x3af41bc8afe809f 0x215c0208865011e)) (q (w 0x21ac131873f0dfa 0x1ffc03186170d22 0x554130404f809e 0xc5c3ba88c4840f) (w 0x175c6d083290c52 0x216442e87590a26 0x185c34888630f7e 0x1cfc468867d0e3e))) (q (q (w 0x2f6c2a48ba68443 0xb544bf82570623 0xca6135867d0e3e 0x84c4618bad03ed) (w 0xca402180e905fa 0x2f6a110c0a90442 0x13a1a0c26b0b1e 0x18a2110c0630442)) (q (w 0x124c31386911b42 0x230c1f086170932 0x202c3fe874f141a 0x2a411087ad1002) (w 0x8860208063009e 0x234c45d832500c9 0xb3c19e82ad055e 0x76442e851306a6)))))))) (q (q (q (q (q (q (q (w 0x148c290873080cb 0x108420f86ca86a3 0xdb41c289e50712 0x5645cf829a86df) (w 0x60c16f811b055e 0xdbc1e280811176 0x28a416782d106a2 0xd64184825715b6)) (q (w 0x283426488c30796 0x185c32685e903b2 0x18c032873d0e26 0x692032c04f0442) (w 0x230c1f081f10c52 0x30243a78353141a 0x1eb440088050ffa 0x2a439f88d100ca))) (q (q (w 0x13c11085e900c6 0xc4402040658082 0x21bc325897f04ae 0x19f438f87ff04d6) (w 0x1bd400d869e82b3 0x357c29c89fd1176 0xb3c19e82ad055e 0x1046b48083039e)) (q (w 0x23446d181590bd2 0x1d6c30b873f0d22 0x21a443287c310ae 0x166403180650ffe) (w 0x18a2032c04f0152 0x217428982a30aa6 0x20dc43187bf10b2 0x234433e86d70ffa)))) (q (q (q (w 0x109c02e41598e7e 0xbf44f1838f04fa 0x19341948d93108a 0x56439f86fd0c2e) (w 0xa8c3318216834b 0x202c3fc833304fa 0x19340ac81a51002 0x1bf433e86d70c2e)) (q (w 0x194031804f0e7e 0x174402041598082 0x1bf41c7827d0cc2 0x185c39f83950c9a) (w 0x21a442b883919d6 0x19403181590ffe 0x374c0c987aa82b3 0x1ff441b87bf10ba))) (q (q (w 0x193401d822d0d8a 0x64e45a86d30c2e 0x17f43c785e31c21 0xd4c1678ea51bce) (w 0x9ac020885d0326 0x3a94224878e8327 0x1042f4803b0d96 0x12dc24241a59076)) (q (w 0x1eac39384d302ae 0x3a9c16981a5045a 0x2834461835306b2 0x20fc3db883b0a26) (w 0x22d436986170c9a 0x1040c9873f0dfa 0x73e20f89e2834b 0x5c40ab84850c4e))))) (q (q (q (q (w 0x1324461835107a6 0x172c13e8c91071e 0x1b5c30b864d034a 0x10439f86fd0cfa) (w 0x7c457f41578326 0xccc1a9827d034b 0x20044028c090ff2 0x185c326819302ae)) (q (w 0x10439f86fd11a2 0xe3c675805482af 0x215c41c8d6904fa 0x193437e81570ffe) (w 0x56402086170e7e 0x13e032804f00c6 0x19617c815f01d1 0x16040abc32503d5))) (q (q (w 0x2214080896d01ea 0x57c05d81610086 0x342032c2f900ca 0x19cc18a84cd0b1a) (w 0xc5c20f8427050a 0xaac2eb8a230b86 0x1cfc468867d0e3e 0x2194434873d0e26)) (q (w 0x1944378d6910ae 0xc2a032c04f00c6 0x152c096849b0502 0x218c42e8e990a26) (w 0x1c4c39f88d1106e 0x4060fa81490e7a 0x4ea096c12d08f9 0x1982081c8350206)))) (q (q (q (w 0xdcc2e88093072a 0x289c192812d0206 0x185c32685130d66 0x1bf446888b50d5e) (w 0x1c040a483130e7e 0x40e0fa80130cfa 0x28e41ec84890851 0x40c41f85c506e6)) (q (w 0x22d435786d7074e 0x19f438081490626 0xdcc04980548207 0x1934081884505fa) (w 0x1bf445a86af0c2e 0x7d400981490e7e 0x6442340558202 0x4ea00cc8370eb2))) (q (q (w 0x1edc41a80938912 0x189c1d181ce8203 0x281c1ca84850c32 0xdcc2e58c9104fa) (w 0x193436480190202 0x1bf433e86d70c2e 0x6639e87130e7e 0x126c181826f03dd)) (q (w 0x64002c231000a 0x4e0af80a50026 0x6609b814f0365 0x21142e8821301e1) (w 0x1cfc37e888510c6 0x13c03180550026 0xcc4384401380ca 0xe5413e805d0132)))))) (q (q (q (q (q (w 0x215c6b48ceb1072 0x193437e801310d2 0x18c03286170e7e 0x55c12a40138082) (w 0xf041b682130792 0x144c0dc89eb0fa6 0x1e2c133405590ba 0x234c45d8325096e)) (q (w 0xafc0e181090436 0xa2c13282c91b8e 0x87c29281ef05c6 0x2f417380b30782) (w 0xdc41f2802080cb 0x230c3e98a8506f2 0x19f439684c913d6 0x144c39f86fd11a2))) (q (q (w 0x148413b875c8043 0xeac23180650042 0x54a052c67d0e02 0x3d40f7816107d2) (w 0x2f417383c1043e 0x4060aa81528167 0xa044d781038426 0x35bc21084c90fa6)) (q (w 0xeac05286c90042 0x1bf402a873d0e26 0x52433e87010e7e 0xe841128ada8043) (w 0x230c2c58a850bb6 0x843e588710992 0x1c0439686fd00aa 0x5242f4867d0e7e)))) (q (q (q (w 0x1561e0821e8043 0xf0412980e51595 0xf0c00740a5887e 0x4b6173828b12b6) (w 0x4ee18e83f50785 0xb8c01183f51739 0xb9c12a85630b6e 0x56615f81578156)) (q (w 0x5741258bfb09b1 0x225c1e3419385ce 0x5643e041b980de 0x4ec70841cf817a) (w 0xb9c0e7828b007e 0x4240968938839f 0x2f405580811176 0x6e628981b883d7))) (q (q (w 0x4b415f81570d51 0x234410081eb0372 0x840e780bd0e7e 0x14242fb87c0839f) (w 0x36ac349806702ba 0xb9c1e583230916 0x1dea033c0a5017a 0xb2c0848113126e)) (q (w 0x6e404080ab1176 0x1b5c05e884700ce 0x19e39f88d10cfa 0x185c32681010305) (w 0x2ac16581018102 0xf2c01581b90426 0x8405e80671186 0xae0e7873f11a2))))) (q (q (q (q (w 0x1c9c704817f091d 0xf8421087451b72 0x213c2648a0d1186 0xac3e5885d0ec2) (w 0x193436987130d92 0xeac30b88b50e7a 0x4c0e78021014a 0xa4a010c063009e)) (q (w 0xae39f88d1034a 0x23a032c0650165 0x20c43281490056 0x1f12015c8691ad2) (w 0x33ca033c0bd02b2 0x19c145803f0276 0x1424679406785ce 0x1f1415f81790436))) (q (q (w 0x3d40c981008107 0xa043ce80830016 0xac03388491ade 0x1cf438980650eb6) (w 0x2f4010886910ae 0x13c009806305ce 0x57400182be8043 0x98438582c48007)) (q (w 0x1c042318dfb0302 0x1bf428987430cfa 0xe32015c14d0e7e 0x534015883f013e) (w 0xa040818e228057 0x20d43588e750302 0x172c00d861880cb 0x28e473d84fb072a)))) (q (q (q (w 0x2ab41b9828704fa 0x1c4c189806507b2 0x1c0435786d30dfa 0xac0a6864d0dae) (w 0x19f445a873f0e7a 0x8403181490c2e 0x1c5c1d4401b809e 0x3c204859100ee)) (q (w 0xe1c3e0828b007e 0x113c3ac843f051e 0xae00282e7106e 0x83c08082c10409) (w 0x2874001806d0cf6 0xf2c0aa812d08fa 0x3a941a688c304c2 0x172015c02b000a))) (q (q (w 0xfe1b985130642 0x1204243816303e5 0x144c13c832d0b2a 0x20dc3df885d108e) (w 0x1cfc468867d0dae 0x17639e87130d92 0x1ddc51185d514d9 0x20d428984a70842)) (q (w 0xc9c4274065907e 0x9f41b98395007e 0x1bf4015805d00ca 0x22d439f864d0d5e) (w 0x6c2cc85e90c2e 0x84027801300c6 0x6e13e803e8027 0x1cfc31786af0dfa))))))) (q (q (q (q (q (q (w 0x33ac41c88b5072a 0x84009886910ae 0x202a009c04100c6 0xf12010c80512a2) (w 0x10cc0b7863306d2 0xfe3e9885c8057 0xb543d0829300d1 0x1cfc46880210446)) (q (w 0x840e1845c8043 0x21400980ff064a 0xf9a010c2130676 0x8404081850876) (w 0x5445a862f0676 0x18c15f82130026 0xec67b83d48043 0x1764bf866e809f))) (q (q (w 0x841808257010a 0x584109801300c6 0xf3c12383cc8043 0x86009802107fe) (w 0x50a033c3e70f21 0x8410980150b16 0x1a615f80630026 0x2f6c63782031601)) (q (w 0xaa42d7833880ef 0x49c07b82cf017e 0x9bc44d830509b2 0x1a240b0815d04ae) (w 0x22469c40838cfa 0x1dc2b68ded0822 0x2260098bdb18de 0x37f46e28d950665)))) (q (q (q (w 0x10fc04183050076 0xafc034808904ae 0x19f4344815d0426 0x1cfc37e88b50c5e) (w 0x217a034c0630042 0x162c1af403f807e 0x1cfc37e82130286 0x18bc03381848113)) (q (w 0x149c6c64067916a 0x19f4344889b060a 0xf2c08f8a2a811f 0x11f42d9803b1ba6) (w 0x204017818500be 0x23c12b80770966 0x18bc35780690112 0x18c0ae8021116a))) (q (q (w 0x19546c640218026 0x37c412b889b060a 0xa042f7830f0386 0x1a24078801302a6) (w 0x234430b86810cfa 0x8439e87130e7e 0x201417787fc805f 0x70c6f8825712fe)) (q (w 0xa042f78423061e 0x1bf4389802f02a6 0x1cfc39e868111a2 0x8407880630c2e) (w 0x17e4fa8996805f 0x95c02e406982a2 0x84078802f0682 0xf9c47640218026))))) (q (q (q (q (w 0x1eac337402f968a 0x17645a862f0076 0x201a010c0210081 0x2b44b740898676) (w 0x27e07786b6811f 0x89c3a68ddd18f1 0x2ce0a28020815b 0x11544b6803504a9)) (q (w 0x554263803583b2 0x3be03180b30042 0x25fa080c71108f1 0x20405683b113ae) (w 0x60c01d810907ce 0x4c116866f13fa 0x18bc059802102aa 0x18c07788b50da6))) (q (q (w 0x7a42938ddc815b 0x2b2c1d6826f07ce 0x60c04084ab04aa 0x18bc0aa801313fa) (w 0x18c07780ad116a 0x3d2010c0210166 0x1bfc04083831bba 0xec0ec81550306)) (q (w 0x2ce73b803a815b 0x22d431786ff0cdd 0x8402040ef8076 0x11c4192896c8043) (w 0xeb46a280c88207 0x185c34088bb0102 0x47c04081028193 0xfc044842100ba)))) (q (q (q (w 0xec0ec88b50d8a 0x100451f81908207 0x116428382bf1cc6 0x178c23085df063a) (w 0x136c399858709ee 0x5740b381030a82 0x8403181d90426 0x42433f41038026)) (q (w 0x20402e88bb0a82 0x840098103006a 0x1164399410380c6 0x4b627f85310716) (w 0xc642ce836108d1 0x4b609681410a0e 0x4ee01f83270301 0x84c2a182d115fd))) (q (q (w 0x17408f804b0276 0xec30b866f01de 0x84081812d0d92 0x18c39d897d0026) (w 0xd41df84748207 0x13dc0a2809f0a0e 0x18bc05685410e66 0x4b407740ad916a)) (q (w 0x4c0818155015a 0x398a056c0630042 0xafc0b380f70056 0x54a081c24709b2) (w 0x11e422b83d71a7e 0x40c01a808113e6 0x324c23c40358026 0x7fc18480350972)))))) (q (q (q (q (q (w 0x141c287808f0d1a 0x76413580630a82 0x4c1ff85670152 0xe1201ac0ad0042) (w 0x265c61b8a1f020e 0x23e03183ff1d4a 0x2b4009802103b2 0x5841814035806a)) (q (w 0x27442d6858f0b36 0x1e3c20884590bf2 0x40e7528141143a 0x1a0c2f186030051) (w 0x9bc2d682450a4a 0x16dc6fc8164820f 0xd0412a826f0b5a 0xb4c680412d84d6))) (q (q (w 0x2c046fc81c30052 0x4b40838c5907fa 0x1b141358013035e 0xa630b8681116a) (w 0x1e5c2a48a6f0a89 0xc240ff859d087e 0x18bc75280290a0e 0x19bc39f88d1116a)) (q (w 0x174077817f0102 0x18c05681030076 0x8601a80130042 0x102014ca850f45) (w 0x3ec07940218042 0x75412582f70056 0x1604119812b0a82 0x58400986550082)))) (q (q (q (w 0xae01082f9057e 0x92c0c28109034d 0xafc01580f50102 0x18bc031816102ce) (w 0xae01082f9116a 0x1de43bd8d6f0f05 0x95c18282dd0692 0x54c14082cb02f2)) (q (w 0x13e432a802b01d2 0x1a4403182f90026 0x10439e87130c2e 0xae02083b70042) (w 0xafc0c980cd01e9 0x8402082f902c2 0xac0318153006b 0x18ec15e85e0815b))) (q (q (w 0xac01a80ad02da 0xae03180210082 0x4c2c0824b079d 0x8417c81610596) (w 0x2ee412385b4806b 0xbe40b0803501ea 0x4c1ff8bf30042 0xd428d8068806b)) (q (w 0x4c1ff802100c6 0x136414580f4806b 0x5740b082bf0326 0x1a601082e705f2) (w 0x143c0ff82cb1d25 0xffc17c854102ae 0x4c0578069014a 0x4a034c0210082))))) (q (q (q (q (w 0x1132047c041011e 0x1a404780ab175e 0x4c01583ff006a 0xd943ab402b8042) (w 0x2341ee8d70806b 0x23e19f804080d3 0xb3416781090ce9 0x23c0c040a5858e)) (q (w 0x52403182130082 0x18da047c0210056 0xb741a480f90252 0xb0c31b40ad859e) (w 0x2b6c12b8df103ba 0x3c40a9816d015a 0x9a40f740ad8082 0x77416540af84da))) (q (q (w 0x2be057828f1be2 0xa043588069006a 0x1cf438980ad02a6 0x13e4031808f0082) (w 0x840a4802b0026 0xfc00d884e80d3 0x18bc35786fd0276 0x60445a873f00c6)) (q (w 0x136406780410516 0xb9c109815d0006 0x1784132401b8042 0xaf42b78ada807f) (w 0x1040a9803f059e 0xac01080690036 0x7541228c6e8037 0x29430b403f82ba)))) (q (q (q (w 0x16cc2c4814280d3 0x2043588d710796 0x18341658077000a 0xfc0348281016a) (w 0x84c0ae816100c6 0x6c020873d0e26 0xbc2002c02b0042 0xf2c3e883190332)) (q (w 0x162404086b11ae2 0x10c40978acb0c6e 0xa2430681dd0586 0x54c14080b502da) (w 0x14078851b00c6 0x104015873d0e26 0x1601080130036 0x16cc15485e3035d))) (q (q (w 0x994164824501be 0x1364072816705c6 0xb9c009815d0006 0x140a980038042) (w 0x2ef40bb402b8036 0x6c422185910b52 0xaf42038acb0c02 0xa2430681ef03ba)) (q (w 0xc01580b502da 0x4c00d800505ce 0x5c4fe40038042 0x1645a862f0306) (w 0xa009c25715d9 0x4c5654017828a 0x60c08480810592 0x5c001815513fa))))))))) (q (q (q (q (q (q (q (q (w 0x185c34888b50c5e 0x181c35440138042 0x314009401781da 0x10842c940038006) (w 0xec17a876d1262 0x151a009c8b50d8a 0x4c19280ff0496 0xc03183a50bce)) (q (w 0x2d1422f804e8037 0xedc1c1865519ee 0x22d430b86c50d02 0x18c1d280030bce) (w 0xafa00dc0410036 0x861d2800307de 0x2042f983630519 0xc0e886570a92))) (q (q (w 0x1fa418f402b80c6 0xac0e18901033e 0x124c25081ab064a 0xc4c13183a7156e) (w 0x22d435783a50006 0x1c0430b86810d22 0xb54031867d0e3e 0x1214151402b92fe)) (q (w 0x217c420827d071e 0x18bc01587cf10ea 0xfe03188b5122a 0x222442282e110c5) (w 0x106c016803b007e 0x22d448a806306b6 0xfe01080cf0036 0x1a63aa81e50eb1)))) (q (q (q (w 0xa4c0348227076d 0x18c337834505aa 0x1bf4109803f002a 0x104010801b0e7e) (w 0x1ffa010c1530037 0x395c42f403f8d0e 0x12247558c27141a 0x4c694804e80d3)) (q (w 0x6ac19288b50d8a 0x2ac18d80530632 0x179c0d4829902f2 0x21aa027c3a50006) (w 0x286a03bc75b04f6 0xe942f3803b023e 0x15403480770cde 0x70c02780bf001e))) (q (q (w 0xec03181fd0af2 0xc2f880e90bce 0xe9400d80210502 0x14040158786809f) (w 0x37f454f83d9005a 0x22d448a83050c96 0x380a015c6170d22 0x20402189e91202)) (q (w 0xac12b8acb051e 0x185c34088b50d5e 0xe9400185790386 0x2d140848d4a8057) (w 0x1a633782b50576 0xc6c064871119dd 0xa6414f802b00d2 0x185c34082810352))))) (q (q (q (q (w 0x15e45ef81c307de 0xae69f83a50006 0xe0a01fc41b007d 0xec1db803f09d6) (w 0xc2bc81c30056 0x18c1d280210502 0x1a0445a89150036 0x37b2015c04f0c2e)) (q (w 0x120c14c825504da 0x13c01581b703ae 0x10400d80210006 0x2e2412580fe8037) (w 0x14ec07f40218686 0x92c63b402b9602 0x5745ed85b30056 0x42474d8cf6807f))) (q (q (w 0x654606879b1796 0xe643d282f10076 0xdb41c2839d063a 0x74419285ad078a) (w 0xfc123824501fe 0x3941f68021008a 0x1364054816100c6 0x19ac15f815d007a)) (q (w 0xf6001801b074a 0x1fe2027c26f116d 0x1e7c03d40698ca6 0x145c17987a50552) (w 0x1de07d82270a4e 0x19f4041871f0e41 0xc2b082bf02ba 0x6c16a85d7074a)))) (q (q (q (w 0x20c38188c280f7 0xafc3fe87ff0107 0x23e1d280030ac2 0x1ec437808310c5) (w 0x13640b08077011e 0xfb4031815d009e 0x158415f801b01ca 0x1e9a027c3a50006)) (q (w 0x13e027879100f6 0x1a416a8071174d 0x28b42a4854d0076 0x3941f6804f0076) (w 0xe9400d800300c6 0xa01ec167007a 0xf40a9404f8dd2 0x1b8c0de847880e3))) (q (q (w 0x11f4084892880ef 0xdac56586770102 0x37343a7407b85aa 0x1ec3fc87fd0ffe) (w 0xbc1c1407b8826 0x3734437402f8a4e 0x1ec43188450ece 0x2fc0d98413005e)) (q (w 0x158414080770376 0xc01e8063009e 0xbe00d83a500e2 0x95c15a81c31be1) (w 0xb5430b897f0d02 0xa0401787910f4e 0x1c3a017c03d00e2 0x24c3ff407785aa)))))) (q (q (q (q (q (w 0x1eb440087fd00f7 0x1c3a03bc03b00ee 0x1dc2938383168a 0x158c6f880810386) (w 0xc2ec824f0c1a 0x264203bc0e90076 0x47c15d86790d12 0x1eb403d803a8107)) (q (w 0x1ff41c1807b9002 0x5e40e182570106 0x1dc05f81b30c76 0xc2f8803b0502) (w 0x704565407781d2 0x24a415b80810cf2 0x1e44041c11f05aa 0xec14080e900ee))) (q (q (w 0x1534041806880ef 0x18c017803b00ee 0xf400d80710502 0xbe0a2801b8082) (w 0x1db201ec05b0075 0x191c0b486cf1c46 0x16e37f811f0c8a 0x16c405807b0ff9)) (q (w 0x1a202dc03b181a 0x1a0c3c840719cee 0x2cc3d740778c2e 0x4dc1d285f10bce) (w 0xc1db8155029e 0x6a203dc02f0036 0xedc001814f026e 0xc116803b0ac2)))) (q (q (q (w 0x18c1d2801b02aa 0x1ec45a86d30c5e 0x20e058846e80f7 0x8740d981b10421) (w 0x17c40aa80ed0c0e 0x1c3c3c8408f8006 0x16c16a866e8127 0x2cbc01d80e90126)) (q (w 0x125412881c30102 0x17c40aa8df11596 0x1ec074808f0006 0x1ba049c01b005e) (w 0x29612a83c70a76 0x29404086c70619 0x1144d3816b01c2 0x6402d8c2107fe))) (q (q (w 0x142410880c31256 0xeec047809304ae 0x6c0aa85f101d2 0xc017807b0bb2) (w 0x3a7401d405b874a 0x87421f80830ac2 0x6c0aa80ed0c0e 0xe94001802f00f6)) (q (w 0x35cc24a408f80b6 0x24c038803a8127 0x16c017801b02aa 0x25fc3d34071811e) (w 0xbfc03440938f22 0x95401d80810086 0x4dc04181e10ac2 0x95c21f8093029e))))) (q (q (q (q (w 0xe9402d808f00e2 0x6c0aa800300f6 0x2fd200dc041005e 0x77c27e820d1c6a) (w 0xbe001801b00fa 0x22ac1ea8ba710a9 0xc14344868b0d7e 0x18c072803f04ae)) (q (w 0x4245f18121059e 0xcc0d985fb0b02 0x7bc2a48291064a 0x281429f86c309b2) (w 0x77c0ae8161074a 0xce001801b005e 0x17ec08482cf12a9 0xa2404082570b3e))) (q (q (w 0x77c01984cb1be2 0x104001801b005e 0x180428c81648037 0x18c0ae855b0056) (w 0xae1d280030036 0xaa407985e3086d 0x146407b802f817e 0x20445d810919ee)) (q (w 0x136403180210056 0x57400183a50ab6 0xa9c2fe40218036 0x156c26c847d005e) (w 0x6c031815d074a 0xc00d86850006 0x4c40468e748057 0x62c71285cd118a)))) (q (q (q (w 0x22d448a80750142 0x26423d81ac8067 0x1b2416880330f2e 0x1c4c0cf804b0572) (w 0x4e44fe88bb0d02 0x4cc30b873d00d2 0x15940bb84690076 0x18c06782130a7a)) (q (w 0x178c06f81090042 0xc1d2855b09b2 0xaa4342801b02ba 0x136405f802b01be) (w 0x57400183a50ab6 0x1a2015c1c30036 0x592019c6171a12 0xcc01d8b750a76))) (q (q (w 0x70c01582cf0a32 0xe942ad806302c2 0x8400d815d0006 0x36b44a187768057) (w 0x18bc357802d1212 0xce45a835b1176 0x19c019403f844e 0xa9c05c8033807e)) (q (w 0xe942ad84d90bfa 0xc00d806302ba 0x49c019403f8102 0x2040318161007e) (w 0xfc28c8032807f 0x2f8c19280810162 0x8401585471602 0xe9415f816100c6))))))) (q (q (q (q (q (q (w 0x860ae80030036 0x178c0bb80750635 0x2fc01782a90266 0xb941c2402b81f6) (w 0xdc07983c50b56 0xac28c831b0266 0xae03180bf01f6 0x1cb42fe85d50051)) (q (w 0x38ac0318c0d0cfa 0xf145db85068053 0x19f438085a70796 0x18c0158029002a) (w 0x156c26c82bf02c2 0x152451d825702ba 0x1ba41d282450a7e 0xc01082470036))) (q (q (w 0x5fc16882b68053 0x1a7c4f185bf035a 0xe3c1b181710992 0x217c1b981f717f2) (w 0x3a1c3e788751082 0x1abc3408701005a 0x185c33e835b0c5e 0xae12b8213116a)) (q (w 0xd22016c22704fd 0x143c18d8077031e 0x19f438085a70796 0x5401684f904ae) (w 0xa45f180630056 0x14fc2a38549064a 0x136415f8021048a 0xc00d83a50ab6)))) (q (q (q (w 0x30ac42f401582ba 0x1a408f87990842 0x1524192867d0e02 0x151c031803b04ae) (w 0x19ac2b086410a7e 0x541d2800303c2 0x860e48015828a 0x1a54014c29d0bf9)) (q (w 0x5400d802102a6 0x6f437189f88043 0x2f743a7402b82a6 0x7b438088070ffe) (w 0x1ffa016c6170cfa 0x47c6e9880700c2 0x2edc20b80811176 0xb412b822b02fa))) (q (q (w 0xec0a9828100aa 0x8ac7578df0805f 0xe0c28b8cf702fa 0xa04071802f0caa) (w 0x7f4579800f02a6 0xc00d802b074a 0x840058063002a 0x54c140802c8057)) (q (w 0x25b429d8e96805b 0x52c67b402f84aa 0x38c01780811176 0x95c0ca8153037a) (w 0xec02a800b005a 0xe940fe800f009e 0xb6001801b002a 0x2b2c019c08100b9))))) (q (q (q (q (w 0x95c019802e806f 0x114027802d006e 0x7f4579800f00aa 0xc00d802b074a) (w 0x840058063002a 0x3c05f8152801f 0x1a2007c0150042 0x70c30b868109d6)) (q (w 0x1b8c23c803b17c6 0xe940a981bd0502 0x3c03180150006 0x54c1508028801f) (w 0x3e00a801b001e 0x1ebc23780570075 0xc0a781370dd2 0x1ba401e4021801e))) (q (q (w 0x3c0aa80030042 0xdcc5f38a628043 0x22c412681a30882 0x554001814f026e) (w 0x162c3a482248053 0x1e8c56d87971172 0x204565821f04ae 0x1c0445a862f0306)) (q (w 0x7f4014849d0cfa 0xc2f4852d074a 0x3c031802102aa 0x1ce2014c01b002a) (w 0x303406588c504c2 0x1e404f8dbe8057 0x424088802b08f2 0x1bfc01d815513fa)))) (q (q (q (w 0x5543c888b50c5e 0x8403180290032 0x2e92007c01b001e 0x3c0f0825500fa) (w 0x3e0208003002a 0x9d40de80e70929 0x158c2708187154a 0x97c27186650a12)) (q (w 0xc02083a5027a 0x6ec08a8bda802b 0x6c007855f002a 0x4040cb400f8006) (w 0x18ec11581050696 0xa541668291015e 0x28ec36185b105d2 0x37c41d284e500c6))) (q (q (w 0xb8c10281930082 0xc00d81df04ca 0x1b40a94015801e 0xb8c1028193002a) (w 0xc00d81df04ca 0x3044f44015801e 0x2bc31d81910c5a 0x25540848295059a)) (q (w 0xe942728549002a 0x20417482cf0082 0x8140c98df104ae 0x77c00d826505c6) (w 0x5600781490006 0x95c16780810619 0x540aa81931be2 0x6c13282e3040a)))))) (q (q (q (q (q (w 0x56001800f03be 0x37c400a850909c5 0x99417182050326 0x6c00781df05ce) (w 0x2a0437d40038006 0x3e0428089012a 0x2f3200ac2130006 0x3c2c5836703f6)) (q (w 0x1f540e48097019e 0x39e412e819b0aaa 0x1cfc30b87011242 0xa5c00a80030cfa) (w 0x33c0e440158006 0x72c47487710426 0x15543ea8097014e 0x97473c819b04c6))) (q (q (w 0x19f438086890c2e 0x319200cc73f1242 0x8ec46980810022 0x22422d8d7513d6) (w 0x1eb440088051812 0x1c0439d86ed0032 0xed2008c5e90cfa 0x1cfc46880198d56)) (q (w 0x21d4403888112d2 0x17a400180110f9e 0x8d416b4011802a 0xbb46f340158476) (w 0x1e5415c401b8f06 0x20ec3db897f169a 0x27439e862b1bfa 0xd7454a40218122)))) (q (q (q (w 0xb5438f85f30bea 0x154c28f81ac8053 0x8542898e0d08f6 0x1a8c33482df0236) (w 0x1cfc46889211176 0x35ea015c73d0e26 0x46c0fc8215090a 0x22ec496866905be)) (q (w 0x72c29a873d0e26 0x17ca016c73f11a2 0xb540ba802f8a3e 0x1c4c33e871f05be) (w 0xac04b85d70e7a 0xb5415c82b5033e 0xce0e5873d0c56 0x20404e88f11089))) (q (q (w 0x263c0168767064a 0x21f43eb82fd021a 0x1cfc46885990066 0x25fc12c80288067) (w 0x1f2c43888850bae 0xc33e85990066 0xf606e87e2806f 0xf40e6801f11a5)) (q (w 0x18bc45d818309a6 0x1cf438985c3116a 0x25c04887e2807b 0x32c42e180dd007a) (w 0x1eb440282fb1812 0xc39e8713006e 0x106401d403f8022 0xad415d82cf023e))))) (q (q (q (q (w 0xc39e862b0396 0xcd40fd8d008087 0x263c29a8d5f06ae 0x100c09840458396) (w 0x6a025c3cb18a6 0x1d8200dc8bb0222 0x274045883f1b62 0x1a8c289802c809f)) (q (w 0x112016c73f1242 0x1bd435380458a26 0x67c1418781090a 0x23442f485990086) (w 0x25c39e862b0e7e 0xb40018091013a 0x10e00185e90b32 0x1a7c0bd81bf10b9))) (q (q (w 0x1e845aa818900e6 0xb3c0868adb0ec2 0x3a9423c86ad0bfa 0x46c088803b0f06) (w 0x1eac0c18cfb0212 0x22d4317801b1176 0x10c43887cb0006 0xd3c09183848037)) (q (w 0x31c003800b192a 0xc74668822f0392 0xf141e3806f0b66 0x2ebc20182730e2a) (w 0x13c41f876119f6 0x6c040809d0116 0x4401f80030086 0x7e4242855c800f)))) (q (q (q (w 0x1fc120801f06ae 0x2d5416b401b91a6 0x134c00d81cd08f6 0x166445d818305be) (w 0x185c40087ad0bd2 0x1cfc49088b50c5e 0x3024402873d0e26 0x15620181b8809f)) (q (w 0x15e0408c6513a6 0x201439f88d1009e 0x44001803f000e 0x461ab83f2800f) (w 0x153c2d183f307ed 0xd5c28f8215033a 0x234c39f88d11c1a 0x1bec010403f8396))) (q (q (w 0x3c01f88890056 0xfc11e400f8396 0xae0e5873f1242 0xac3e788750031) (w 0x23440e5800f0bd2 0xb54053400f8e7e 0x1f2c440825d11d6 0x19f43808689001e)) (q (w 0xf2c6bb81f6801f 0x289c471823b064a 0x20439f88d10446 0xdb46ce88d28033) (w 0x35d44f580150796 0x116c0408c650112 0x200440288071812 0x1c0437e800f0f5a)))))))) (q (q (q (q (w 0xc33e873f0c2e 0x564e1873e801f 0x10f201fc11700b1 0x90445d8215038a) (w 0x5639f8921002a 0x1e0c07e80750045 0x2b6c16782d30f42 0xc00a808b0ec2)) (q (w 0xbaa00ac8710f96 0x4443c187a10312 0x1e02011c8bb0212 0x1d840118239007e) (w 0xdc00a810d16aa 0x1cf4315800f000e 0x5643887cb0006 0x121435386f70089))) (q (q (w 0x166401f8097013a 0x1340ce85e90396 0x1cfc46884b5125a 0xc00a873d0c56) (w 0x14d2011c00f006e 0x24412c8b9f18e6 0x6ec01f802d012e 0x18ac39f88d10b32)) (q (w 0x8c12b81cb0e7a 0x3c00380370bd2 0x15a003c003002a 0x6a00ac73f11a2) (w 0x16642f48023838e 0xf2016c8010f5a 0x134c01682fb1962 0x5445d818305be)))) (q (w 0x1cfc49088b50c5e 0x20143d6873d0e26 0xc00780071812 0x3e2eb8028800f) (w 0x1d243ae81750ecd 0x158116 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,46),(2,212999),(3,126456052269171),(4,117661637206151),(6,74961887327287846869483654),(7,8356652372954745120708034094759970),(8,31737180776745326921048074),(9,74961665939354409436602438),(10,9150233604746010288134),(11,1035948321221427302),(12,4198758404206189581789494646267919),(13,3367575879624170469147984912335671576689229834),(16,614080525880418578377375793167),(17,3367575879624170469164003511486958740026015754),(18,614090803558139193378997846158),(19,9187564043223360757807),(21,517976086467239983),(23,1693419988130242616),(24,5838921742),(25,614091105752502390025148096559),(26,916150590515741776064360628240),(28,19194372110),(29,14362787926),(30,2353044271366085197384715308646414),(32,114),(33,75264524637582171701043255),(35,515043508537341656271311437958),(37,871582633481261277198852161551),(40,50184320121860138040179832348880232454),(41,8523350638984000815243),(42,108207753118477686129188967),(47,1085495068646310095),(49,219),(50,5050889508412469442652308587110478),(55,1085495067505451150),(67,19109721492805065809276456314427531274),(68,8855473083358156079146),(77,13577344132334766907426),(83,111225603132086411176837154),(91,9150670554529072283848),(93,74961887300266249642098785),(94,136903090692231),(104,66528171884636),(117,450386354170511374),(130,54407565547911714012545164),(133,1841990940970115082),(134,54978735783953),(146,616566985831221806749401137199),(154,19109721492805065809276456314427621386),(155,10537361547),(159,15975704609030874193934),(163,4868226487533263457290449174183983),(169,11946770586),(175,1035928528602734689),(185,101167351931027),(186,36573695603845149837352966),(193,19193348110),(194,19193315342),(205,166042362306595),(212,9150666051473898553478),(213,9150666051479267770566),(214,222108060024866),(223,121510733349021),(227,3800479664988045328394),(233,10847144912192706764806),(237,250478230578380771200092570461841291067402),(241,4169450605496899067938),(243,1035920284480225327),(248,1612345298024603689),(250,9150666050926625734753),(251,6577274922),(259,118207902654555),(260,5301985306),(261,16107921520),(268,94568134631471),(275,15100780689),(276,1035946124077326383),(287,15238852620565615075362),(292,544998783407841367),(294,927827845304074318),(305,175929444196393),(306,136901547188390),(312,1040451924875903126),(316,193520556695629),(322,168228903346194),(337,15054128497742993694799),(338,53331616178190),(345,123323420558933361697587225),(357,100617327558790),(363,1950113617454424078),(367,13651626542522639245331),(380,13893034119),(382,1117019159479083107),(387,9187564043224971927667),(403,63228026216527),(407,1842027226464641058),(410,12027664488512367419398),(411,12027736546106405347334),(419,8523377660581765038215),(433,827016489835519112375316299790),(435,3689560507566581235718),(445,12175256455500821782538),(447,34348054017426506419979866338128772192913794408502),(454,8486484176829506396186),(457,1855545175393804336),(461,1472695771055865862),(466,1859699),(467,66528037576777),(473,2434166482140530021330243679469602),(475,136355549249651),(501,106389161911794706533335065),(514,203417369485362),(518,522480784801194034),(519,9187559539076192723097),(526,2332724718724998253256490438705158),(533,9150593980686123450457),(535,698121170335785047),(557,508961736628649998),(565,8486326530504804843567),(569,8523413684433464639535),(573,1823976541990764550),(575,1585333595798208599),(584,1612416767421636646),(587,6107086867),(596,9187564044321865908271),(617,6576889867),(627,8486331036855090610223),(632,9187564043226314096687),(646,8523413693780991590447),(651,123709890822301),(672,981902930159935603),(678,9150566958536456036439),(680,67707889642668919230226454),(682,202317723639856),(697,1080943082922696719),(720,75264487744095128156168307),(721,508961738776240162),(732,11142482000992471924750),(740,648584874647511056),(755,74962256293718162583183475),(757,15975704552955713871886),(758,1085485721588998279),(779,432),(782,8855085728705661911054),(783,3320567070499664904198),(787,1837523629186318408),(788,224856839094306),(791,3514655),(792,3547439),(799,3318043),(804,136904768413849),(806,3547423),(807,216060746072098),(813,3186983),(815,1117005965138223182),(823,15100985398),(824,3186995),(830,413),(832,3547447),(840,3547457),(843,3219787),(844,109407246106646),(847,1824007879146037254),(848,3318087),(849,166029410197518),(850,30239791308823),(853,1080990362124550243),(855,3514703),(866,3514711),(868,1666451723256750181),(872,64985297241889629805297678),(873,3514715),(874,1080944184179867760),(884,15503909071),(885,3449191),(886,3416427),(895,157236001693722),(905,3449203),(916,100060860121135),(919,7785554012),(925,416),(926,420),(927,424),(928,136351656902704),(930,284757040223115861970487885846),(946,63229167198250),(950,9150593986729276547159),(952,6125535302819505553570406605144070),(960,1823983689890152463),(963,1117015867520909405),(972,47834259308566),(981,157236001693710),(988,927821796849270862),(1002,15975330754186642210830),(1004,1693419988130267185),(1005,15052993577442018426905),(1007,15054128486197920202831),(1009,1992478062234533183494),(1011,1040455772629557383),(1012,3689785715037888118818),(1114,428),(1117,180238),(1128,3481959),(1129,63228831383590),(1141,175929444204591),(1159,136905372786872),(1160,132506252337312),(1162,3514721),(1163,4132543606551738720290),(1168,3481903),(1176,9150593984536427307062),(1181,3383631),(1212,8855419003328787046479),(1215,8120623152),(1219,1666398390298755122),(1221,136349642858551),(1223,13208332681418425950255),(1226,118211393020039),(1278,213014),(1283,1585333595798102089),(1297,63779392733266),(1317,7583957040),(1341,1540294300318351379),(1358,1666430276203339874),(1375,1085494518957662409),(1389,458800),(1446,1747451634289860642),(1450,1819509228327788578),(1460,891425033308082321392344514600),(1482,63779392602162),(1485,127008023109782),(1496,1121528813870399654),(1500,1049465171377447046),(1504,1540279456911474743),(1505,113259361722383),(1507,5301985302),(1510,1657386792527921199),(1529,74962293182698311858643142),(1540,1035927977571672118),(1550,13577348635934797389871),(1552,132506655137993),(1565,1612351895497400358),(1580,136905372336297),(1586,927841582420713487),(1587,1504245711217672239),(1624,1116992770998689846),(1675,1040432681274515591),(1684,123708950913169),(1711,891425031574052344718489354278),(1713,1085491220019650705),(1716,1035951067315855456),(1722,202317723467823),(1728,123708950945937),(1756,517964540790104090),(1763,828762946549137542),(1771,12027736552154121953286),(1783,203417369329699),(1789,131955220652110),(1796,190221619183627),(1803,157233317101585),(1817,5903665253400680947805),(1824,1080977167783157775),(1844,1080977165501472815),(1852,7583760431),(1857,8117490718327281238161),(1860,2957639),(1877,66526963753040),(1889,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xa613182b10ee1 0x21c444088eb04ba 0x4429a402d8f96 0x23443e786ab131e) (w 0x21a2008c1cb0e7e 0x17b46948017071a 0x20fc01687610f06 0x1cfc490867d0d12)) (q (w 0xc70b80050412 0x27f408888b50c5e 0x10c019401782aa 0x18bc37f803b002e) (w 0x5544fe82df116a 0x1c001873d0e26 0xb40158010805b 0xb7c048803b002e))) (q (q (w 0x8244fe81830dfe 0x22d4317800702aa 0x46001873d0e26 0x97411d81f10ee1) (w 0x1a24403808911d6 0x1bac30b86310cfa 0x20043d68c090e7a 0x1cf43758055100a)) (q (w 0x1d3c3fc8081100a 0x824002818305be 0x1c4c00889fd1c2e 0x55430b873d0c9a) (w 0x23aa002c003000e 0x20ec4208e690052 0x42408b803b1736 0x27404b89fd0dfe)))) (q (q (q (w 0x66c326867d0d12 0x25fa003c6170c62 0x27442280210472 0x5e11c82b88023) (w 0x116a010c6a50481 0x201c00188010f5a 0xae018803a8053 0x109453d8dd71781)) (q (w 0x15540d686a10f02 0x1b1431887010336 0x22d430b867d05a2 0xb604b825d1cf2) (w 0x185c3a08681002d 0xbc00740179316 0x187a007c2d50bae 0xc94633837706e6))) (q (q (w 0x45c08486a308fa 0xec0c186af0236 0x22ec45a862f0f56 0xbe00186170c62) (w 0xbc41d845b1081 0xc30b86310d46 0x1edc6fd81e2805f 0x14b4017809d1c82)) (q (w 0x3a0a017c003000a 0xc63d38189037e 0x9c2019c3670485 0x2d5434f88630062) (w 0x1a8c43e87890ece 0x55408d81110212 0x96c45a862f0306 0x185c31888bb0042))))) (q (q (q (q (w 0x8412c800f0006 0x22ec33e871f0a5a 0x185c31880030d46 0x1e1c1b986d0801f) (w 0x1664007402190c6 0xec55f800309e2 0xe9445a862f0f56 0x1401784f10022)) (q (w 0xaa007c003074a 0xeac01640118dd2 0x108434c402b8006 0x82c1a3885f08e6) (w 0xec0bf802b0ae6 0x2041d286e9000e 0x3c29680030022 0x37bc1cd4007800a))) (q (q (w 0xd542328497066e 0x1c4c2a880130eda 0x47c1d5803b0e7a 0x4604b80910076) (w 0x63c3ac84970029 0x18c0088911002e 0x14b445d80970116 0xec08f800709e2)) (q (w 0x1400783a50a1a 0xcbc39440078006 0x202c40087ad0546 0xe9427888b5122a) (w 0x19bc3ff400f8ff2 0xc6328029001e 0x11fa007c007000a 0xf9405385570fd2)))) (q (q (q (w 0x9746ba88eb179a 0x185c34888b5122a 0x462c5867d0e02 0x20043d6852d0ffe) (w 0x19bc374803b100e 0x1c002800f0006 0x3aac1bf847e8027 0x202c01d87ff1262)) (q (w 0x1b5c38f866f1962 0x4c2cc80270cfa 0x14b4003800f0dd2 0x2f1a002c003000a) (w 0x1e04e86170bd6 0xcbc151400f84ba 0x9742aa85a28027 0x16e200bc67d0e02))) (q (q (w 0x99411381c31786 0x1c0405340278006 0x1edc734867d1cf2 0xc002852d001e) (w 0x176c31340298bd2 0x7c43f486290e5e 0x144c1c986eb07ca 0x19f439e8e791496)) (q (w 0x20fc41d87b71072 0x14014825d001e 0xb6c3f440298006 0x197c73c83a70e5e) (w 0x20ec3db8839108a 0xc0028029001e 0x192429d82648053 0x1f6c3c2847d05d2)))))) (q (q (q (q (q (w 0xae43588750fbe 0x1f6c01581290f09 0x21ac13c88750fbe 0x21d436f86290057) (w 0xb600182590f9e 0x217c1b1801f0d3d 0xac36b893b00c6 0x6140c1862916aa)) (q (w 0x1f3c43a802d0c9a 0xc12c886b1082 0x4a429d847c805b 0xb6413287850c92) (w 0x1a241828629059e 0xb5c36f802b047e 0x1f3c43a8003005a 0x18c4bc402b9082))) (q (q (w 0xaca016c84110a2 0x1e1448a84d30216 0x22d415288bb0412 0xc01586ab081e) (w 0x21ac42087cf10ea 0x3ac48a80128057 0xb40158889116a 0x1f3c720884110d6)) (q (w 0xc002802910ea 0x193401c813e8027 0x1c01387968053 0x39e412e8631059e) (w 0x4c00180050c2e 0x1cbc1268e32804f 0x345c2eb87970f72 0xb743bb8173031e)))) (q (q (q (w 0x43473c8755059e 0x3c41d87b7108a 0x9c0098003000a 0x21146fd8c1c801f) (w 0x1c040cd8017107e 0x3c30b867d0c62 0x1e8a007c003004e 0x9e30e8017844e)) (q (w 0x9a015c03d1445 0x3c43a87cf1c82 0x12007c0030026 0xfaa009c00f060e) (w 0x2172013c8b5122a 0x494427832700c6 0x21c443480270f06 0x1c12c8bc70212))) (q (q (w 0x27430b86310d46 0xecc26981c6804f 0x18c435180d30a26 0x43c3f1402d8c2e) (w 0x1474202877f09a6 0xbe069873d0e26 0x134c13281c30035 0xbc0168513059e)) (q (w 0x2f1c06985e90556 0x185c31886a30412 0x1244300402d813a 0xb417482650386) (w 0x166439e86eb004e 0x196c0e98032804f 0xcd2016c259169a 0x30ec6af83571d12))))) (q (q (q (q (w 0x144c04b823911a6 0x8e2698022805f 0xbc45d818301a6 0x22d4317851304b2) (w 0x1cf437586170c62 0x9943798b68805f 0x2b6c16781f10c9e 0xc639e86eb0bd2)) (q (w 0x134c3bb82e903b5 0x17a445d81830226 0xce45a862f0f6e 0x16341bd86970de5) (w 0x8e43b281f71abe 0x1940198091046e 0xc412c802f08c6 0x20e439e85130dd6))) (q (q (w 0x9c41f883b0f6e 0x1e82013c5e90b32 0x1d92019c761044e 0x170c01bc2350c1e) (w 0x6c0e182cd0502 0x1a8c019851309a6 0x1c4c08480d304b6 0x2f1c10480070c62)) (q (w 0x2742f486170e7a 0x1e5a00dc0030b32 0x1edc0868755044e 0x4c013801b1076) (w 0x4e00780050006 0x2d3423d865b00a1 0x6e351825916aa 0x1f62010c0630041)))) (q (q (q (w 0x22d448a8a07122e 0x9e2eb867d0e3e 0x319c121857f0b85 0x19c400f801d050a) (w 0x219400fcb4d005a 0xaac01085d7004e 0x22d4357852d0b32 0x34c084873d0e26)) (q (w 0x18c43518bc70412 0xc003809d0c2e 0x2154031854c8043 0x212408e802c8067) (w 0x84019802710ca 0x18c406986a3000e 0xaac30b8bc70412 0x3c29680130b32))) (q (q (w 0x86001809d000a 0x1e9a013c4c902b5 0xce0098767044e 0x1c4c45a86af003d) (w 0x185c31886a30e7a 0x147c3ec401f813a 0x96c01985d7003e 0x824003871f01a6)) (q (w 0x14b4155867d178e 0x1e00280210006 0x5d406d80d9130d 0x1c4c4fe88bb012e) (w 0x15f406840218e7a 0x742e180270486 0x34c01682850002 0x18fc39e871302fe))))))) (q (q (q (q (q (q (w 0x65a6867116aa 0x7606a80d71729 0x2d5400087810305 0x5d2000c021003a) (w 0x40758027812e 0x18c43268021003a 0x14b415580030c2e 0x21142eb87b71076)) (q (w 0xce00280070026 0x1044287818d0f2d 0xcc41c810d0eaa 0xc003883b0f6e) (w 0xbf40114007801e 0x274351887d110a 0x82406986170c62 0x7c3ea4023978e))) (q (q (w 0x18c404e86a310e2 0x2f1c10480d30c2e 0x1a8c289802a803f 0xae2eb86170c62) (w 0x27401185d7003e 0x8400e8026803f 0x1edc422865f0056 0x1c00f883f1076)) (q (w 0x1415580030026 0x357a003c00f0b32 0x17a432786f3006e 0xc412c873d0dd6) (w 0x21ac043885e801f 0x14845e688748027 0x474428401f8a3e 0x185c318802d0dd2)))) (q (q (q (w 0x1c0400f845b0a5a 0x18bc0c180d30cfa 0xaac01488bb116a 0xc30b86310336) (w 0x9e08c84968047 0x19f438085e90135 0x5c00940338006 0x18c019876310a2)) (q (w 0x43401180910dd2 0xeac001819b003e 0x19f438086170c62 0xaf40a940178a5a) (w 0x90c0aa8213121e 0x2ec40e186310306 0x12c0374023874a 0x18c01180810116))) (q (q (w 0x185c00180170abe 0x1c45a89150c5e 0x3c54e4017800a 0x42444086ab08d6) (w 0x1cf438988bb08b6 0x7c30b86310336 0x1682011c67d0e02 0xb3c13281e7036e)) (q (w 0x1072019c0031cf2 0x234c3b2832b0b1a 0x8e411b802f1446 0x22043558031001e) (w 0x8c04880970066 0xeac001819b003e 0x185c31880bd0bd2 0x1e0a007c67d0e02))))) (q (q (q (q (w 0x11ec08e810f005e 0x12413282e916aa 0xa0416581e7080a 0x34c12b846b18b2) (w 0x60c35180290212 0x18bc2f480031176 0x1c4c30b8631116a 0x1612011c5990e7a)) (q (w 0x95c11b85b30b12 0xdb413282cf15b6 0x12c03783c50952 0x18c01180810116) (w 0x24543768017001e 0xeac00188b50e76 0x3e0028007017a 0x96408e869f0359))) (q (q (w 0x116c075885110be 0x22ec0c180630d92 0x1cf438988b50c5e 0xc30b86310336) (w 0x8400e8174802f 0x8e04b88550bae 0xb2421581090aa1 0x14b40d482cb02e6)) (q (w 0x4600888568053 0x1e640bf86111b71 0x14c18c81ab064a 0x1cf43898035081a) (w 0xbe21080810bce 0x4401780270fc5 0x4c73c82cf0052 0x25c04883ab0556)))) (q (q (q (w 0x18c364808b0046 0x1f9c00b873d0e26 0x185c318819b0a5a 0x4600183a50bce) (w 0x1f8c01a8d81076d 0x29ec04b80910556 0x2040088025064a 0x22c01188b50d8a)) (q (w 0x1cf438980630d92 0x185c318819b002e 0x1c00183a50bce 0x62008c00f000a) (w 0x21bc6b4845b04ba 0x1c0400f886910d6 0x34a402340138cfa 0x5e200818d00d6))) (q (q (w 0x1d642e4801d092d 0xedc00b80150ece 0x20404b82cf1b8e 0x434114845b1cf2) (w 0x150433e8701003e 0xc0cd81f50026 0x6630b863100c6 0x1b5405180170f45)) (q (w 0x4c2a080190ec6 0x1c04114801f021a 0x7d4001819b0cfa 0x5e30b863100c6) (w 0x11ac27381b50431 0x6600182cb1b8e 0x1ac69481470209 0x4dc0058003031a)))))) (q (q (q (q (w 0x5401387588017 0x2c00c4015812e 0x8c16783b7002a 0x43422d8e790102) (w 0x1b240cd81f50026 0x18c39e8713002e 0x2e00186170c62 0x214442f86ab0491)) (q (w 0x18c00b800b1112 0x14003800f0022 0x2e002800705f2 0x5d40c1801b01d5) (w 0x18bc0108119023a 0x4630b8631116a 0x4740bf802d01d5 0x21bc3a281350232))) (q (q (w 0x38243eb86170c62 0x218c45a86d30842 0x308428b8d628027 0x4343b387a70026) (w 0x14b400187d710aa 0x4e39e87130d92 0x2124011800101d5 0x18c445a862f0022)) (q (w 0x3b0a000c5d70c2e 0x200ac19f0342 0x1cf438980150d92 0xb408787788003) (w 0x1d5c00e80eb1a52 0x175c00880210046 0x4c00a810d0002 0x1c4c37480630d92)))) (q (q (q (w 0xc30b873d0c62 0x1429683ab0556 0x6003800b001e 0x21bc43182070175) (w 0x743f185c28023 0xac2eb8021012e 0x1f0c6b4886910ca 0x34024801102be)) (q (w 0x8a439e87130556 0xffc2a080b6801b 0xc0318995001a 0x1c00780010016) (w 0x10bc05d4003800a 0x2154437878710c6 0x215c1248848801b 0x24006815f1ad2))) (q (w 0x2fcc5dc805e801b 0x24031800d07fe 0x1400580010006 0x20800f000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h30 h31 h32 h53 h55 h59 h61 h62 h79 h95 h96 h97 h108 h117 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4042,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z999 82),Z2046,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z300,Z4154,Z300,Z300⟩,Z1235,Z2224,Z3579⟩,⟨Z501,(R (R Z1494 u94 94) u95 95),(R (R Z2459 u16 16) u64 64),Z3826⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1893,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4063 u29 29),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1071 u117 117),Z2076,Z3323⟩,⟨Z329,(R u82 Z1323 82),Z2247,Z3642⟩,⟨Z541,(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R Z2880 u55 55) u64 64),(R Z3955 u14 14)⟩⟩,⟨⟨⟨Z186,Z4110,Z186,Z186⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z3449⟩,⟨Z399,Z1375,(R Z2324 u111 111),Z3718⟩,⟨(R Z590 u16 16),Z1780,(R Z2643 u119 119),Z3885⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2005 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3998⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1199 32),(R u98 Z2163 98),Z3524⟩,⟨(R u65 Z437 65),Z1423,(R Z2376 u126 126),Z3765⟩,⟨Z652,(R u98 Z1828 98),Z2679,Z3912⟩,⟨Z962,Z2026,Z2995,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),Z2053,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z307,Z4163,Z307,Z307⟩,Z1262,Z2229,Z3614⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R (R Z2483 u108 108) u111 111),Z3830⟩,⟨Z814,Z1905,Z2753,Z3938⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),Z2086,Z3328⟩,⟨Z336,(R Z1337 u94 94),Z2285,Z3663⟩,⟨Z548,Z1752,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),Z1955,Z2897,Z3981⟩⟩,⟨⟨⟨Z194,Z4115,Z194,Z194⟩,Z1161,Z2117,Z3464⟩,⟨Z403,(R (R Z1390 u95 95) u123 123),(R u62 Z2332 62),Z3725⟩,⟨Z608,Z1792,Z2647,Z3898⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),(R u125 Z2943 125),Z4003⟩⟩,⟨⟨⟨Z244,Z4135,Z244,Z244⟩,Z1211,Z2185,Z3540⟩,⟨(R u65 Z446 65),Z1430,(R u63 Z2390 63),Z3786⟩,⟨Z664,(R u98 Z1841 98),Z2690,(R Z3918 u14 14)⟩,⟨Z967,Z2030,Z3071,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4054 u29 29),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1021,Z2057,(R u62 (R u30 Z3196 30) 62)⟩,⟨(R u15 Z314 15),Z1273,Z2233,Z3619⟩,⟨(R u15 Z518 15),(R u34 Z1720 34),Z2488,Z3835⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1917 34),Z2795,(R Z3944 u14 14)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4097,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1126 u94 94),Z2093,Z3339⟩,⟨(R Z348 u79 79),Z1349,(R Z2300 u61 61),Z3689⟩,⟨(R Z560 u79 79),Z1765,Z2610,Z3875⟩,⟨(R u82 Z902 82),Z1965,(R (R Z2907 u119 119) u128 128),(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4120,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3489⟩,⟨(R u1 Z411 1),(R u32 Z1399 32),(R u62 Z2343 62),Z3738⟩,⟨(R Z616 u108 108),Z1799,Z2655,(R Z3902 u29 29)⟩,⟨Z940,Z2015,(R u125 Z2957 125),Z4010⟩⟩,⟨⟨⟨Z281,Z4141,Z281,Z281⟩,Z1218,(R Z2196 u59 59),Z3553⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),(R u63 (R u15 Z2398 15) 63),Z3793⟩,⟨Z702,(R u53 Z1860 53),Z2694,Z3923⟩,⟨(R u18 Z972 18),Z2034,(R (R Z3092 u59 59) u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4058 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,Z2064,Z3317⟩,⟨(R u15 Z318 15),Z1285,Z2240,Z3635⟩,⟨(R u15 Z525 15),(R u98 Z1736 98),(R (R Z2539 u97 97) u117 117),Z3848⟩,⟨Z830,(R u98 Z1936 98),Z2859,(R Z3950 u14 14)⟩⟩,⟨⟨⟨Z172,Z4105,Z172,Z172⟩,Z1135,Z2102,Z3437⟩,⟨Z384,(R (R Z1366 u31 31) u59 59),Z2309,Z3697⟩,⟨Z565,Z1770,(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u82 Z909 82),(R Z1983 u55 55),Z2912,Z3994⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4125,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1187 32),(R u98 Z2151 98),Z3496⟩,⟨(R u1 Z423 1),(R u32 Z1411 32),Z2362,Z3760⟩,⟨(R u15 Z633 15),(R u34 Z1810 34),Z2670,Z3908⟩,⟨Z951,Z2019,Z2968,Z4014⟩⟩,⟨⟨⟨Z293,Z4147,Z293,Z293⟩,(R Z1230 u96 96),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3572⟩,⟨Z489,Z1490,Z2435,Z3801⟩,⟨(R Z720 u94 94),(R u53 Z1872 53),Z2699,Z3929⟩,⟨(R u18 Z983 18),Z2042,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z2047,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u15 Z302 15),Z4155,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1251,Z2226,Z3582⟩,⟨Z504,(R u32 (R u30 Z1617 30) 32),(R (R Z2460 u16 16) u64 64),Z3827⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1899 u97 97) u117 117),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1072 u117 117),Z2077,Z3324⟩,⟨Z330,(R u82 Z1328 82),Z2276,Z3644⟩,⟨Z542,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R (R Z2881 u55 55) u64 64),(R Z3957 u14 14)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4111,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3460⟩,⟨Z400,Z1381,Z2329,Z3719⟩,⟨Z594,Z1789,(R Z2644 u123 123),Z3886⟩,⟨Z917,(R Z2006 u111 111),(R (R Z2934 u59 59) u61 61),Z3999⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4131,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1200 32),Z2170,Z3525⟩,⟨(R u65 Z440 65),Z1424,(R Z2380 u126 126),Z3773⟩,⟨Z653,(R u98 Z1829 98),Z2680,Z3914⟩,⟨Z963,Z2027,Z3007,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1010 82),Z2054,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨(R u15 Z308 15),Z4165,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1264,Z2230,Z3616⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3831⟩,⟨Z816,(R u34 Z1906 34),(R u62 (R u53 Z2755 53) 62),(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),Z2088,Z3333⟩,⟨Z342,Z1341,Z2294,Z3680⟩,⟨Z554,Z1754,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u18 Z885 18),Z1958,Z2898,Z3982⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4116,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,(R u34 Z2119 34),Z3465⟩,⟨Z404,(R (R Z1392 u95 95) u123 123),(R u62 Z2335 62),Z3726⟩,⟨(R Z613 u108 108),(R Z1794 u97 97),Z2652,Z3899⟩,⟨Z935,Z2011,(R u125 Z2945 125),Z4005⟩⟩,⟨⟨⟨Z275,Z4137,Z275,Z275⟩,Z1212,(R Z2191 u59 59),Z3543⟩,⟨(R u65 Z447 65),Z1436,(R u63 (R u15 Z2392 15) 63),Z3787⟩,⟨(R Z666 u79 79),(R Z1850 u108 108),Z2691,Z3920⟩,⟨Z969,Z2031,Z3085,Z4027⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4055 u29 29),Z88,Z88⟩,Z1023,Z2059,(R u62 (R u30 Z3197 30) 62)⟩,⟨(R u15 Z315 15),Z1274,Z2235,Z3620⟩,⟨(R u15 Z519 15),(R u34 Z1723 34),(R u53 Z2499 53),Z3837⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1922 34),(R (R Z2800 u117 117) u126 126),(R (R Z3945 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z2094,Z3341⟩,⟨Z353,Z1355,(R Z2302 u61 61),Z3690⟩,⟨(R Z561 u79 79),Z1766,(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨(R u82 Z903 82),Z1971,(R (R Z2909 u119 119) u128 128),(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4121,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3491⟩,⟨(R u1 Z417 1),(R u32 Z1400 32),Z2356,Z3739⟩,⟨(R Z617 u108 108),(R u34 Z1800 34),Z2656,Z3904⟩,⟨Z941,Z2016,(R Z2962 u123 123),Z4011⟩⟩,⟨⟨⟨Z287,Z4142,Z287,Z287⟩,Z1224,Z2211,Z3559⟩,⟨Z455,(R Z1443 u96 96),(R u63 Z2399 63),Z3794⟩,⟨Z704,(R u53 Z1866 53),Z2695,(R Z3924 u29 29)⟩,⟨(R u18 Z974 18),Z2039,(R (R Z3093 u59 59) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4059 u29 29),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,Z2065,Z3318⟩,⟨Z319,Z1286,Z2241,Z3637⟩,⟨(R u15 Z529 15),(R u98 Z1737 98),Z2541,Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z2872,(R Z3951 u14 14)⟩⟩,⟨⟨⟨Z175,Z4106,Z175,Z175⟩,Z1141,Z2103,Z3439⟩,⟨Z387,(R (R Z1367 u31 31) u59 59),(R u125 Z2310 125),Z3703⟩,⟨Z575,Z1777,Z2630,Z3882⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),Z2920,Z3995⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1190 32),(R u98 Z2152 98),Z3498⟩,⟨(R u1 Z424 1),(R u32 Z1412 32),Z2364,Z3762⟩,⟨(R (R Z643 u14 14) u29 29),(R u34 Z1811 34),Z2671,Z3909⟩,⟨Z952,Z2020,(R u62 Z2971 62),Z4017⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4148,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1232 u96 96),(R (R Z2220 u108 108) u123 123),Z3575⟩,⟨Z491,(R u125 Z1491 125),Z2446,Z3803⟩,⟨(R Z721 u94 94),Z1874,(R u53 Z2706 53),Z3930⟩,⟨(R u18 Z985 18),Z2043,(R (R Z3119 u123 123) u128 128),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1007 82),Z2051,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z304,Z4156,Z304,Z304⟩,(R (R Z1256 u26 26) u29 29),Z2227,Z3585⟩,⟨(R Z509 u66 66),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2476,Z3828⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R (R Z1903 u97 97) u117 117),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1074 u117 117),Z2080,Z3325⟩,⟨Z332,(R u82 Z1329 82),Z2278,Z3649⟩,⟨Z546,Z1746,(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),(R (R Z2883 u55 55) u64 64),(R Z3958 u14 14)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4112,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1156,(R Z2115 u97 97),Z3462⟩,⟨Z401,(R Z1388 u95 95),Z2330,Z3722⟩,⟨Z597,Z1790,(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨Z922,(R (R Z2008 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4133,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1202 32),Z2172,Z3536⟩,⟨(R u65 Z441 65),Z1428,(R u63 Z2385 63),Z3774⟩,⟨Z654,(R u98 Z1837 98),Z2681,Z3915⟩,⟨Z964,Z2028,(R Z3012 u126 126),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4051 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1011 82),Z2055,(R u62 Z3194 62)⟩,⟨(R u15 Z309 15),Z1265,Z2231,Z3617⟩,⟨Z516,(R u34 (R u1 Z1669 1) 34),(R (R Z2485 u111 111) u128 128),Z3832⟩,⟨Z818,(R u34 Z1910 34),(R u62 (R u53 Z2761 53) 62),(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4091,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),Z2089,Z3335⟩,⟨Z345,Z1343,(R Z2297 u61 61),Z3684⟩,⟨Z558,Z1763,Z2594,Z3873⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),Z1959,Z2904,Z3983⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4117,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),(R u34 Z2122 34),Z3467⟩,⟨Z405,(R (R Z1393 u95 95) u123 123),(R u62 Z2337 62),Z3733⟩,⟨(R Z614 u108 108),(R Z1795 u97 97),Z2653,Z3900⟩,⟨Z936,Z2013,Z2946,Z4006⟩⟩,⟨⟨⟨Z276,Z4138,Z276,Z276⟩,Z1214,(R Z2193 u59 59),Z3546⟩,⟨(R u65 Z449 65),Z1440,(R u63 Z2394 63),Z3789⟩,⟨(R Z667 u79 79),Z1852,Z2692,Z3921⟩,⟨Z970,Z2032,Z3087,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4056 u29 29),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u53 Z1039 53),Z2060,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z316,Z1277,Z2236,Z3632⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),Z2512,Z3840⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1923 34),(R (R Z2801 u117 117) u126 126),(R Z3947 u14 14)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,Z2096,Z3385⟩,⟨(R Z379 u16 16),(R (R Z1363 u31 31) u59 59),Z2307,Z3691⟩,⟨(R Z563 u79 79),Z1768,(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨(R u82 Z906 82),(R Z1979 u55 55),(R (R Z2910 u119 119) u128 128),Z3991⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4122,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3493⟩,⟨(R u1 Z420 1),(R u32 Z1401 32),Z2357,Z3756⟩,⟨Z618,(R u34 Z1801 34),Z2664,Z3906⟩,⟨Z948,Z2017,Z2965,Z4012⟩⟩,⟨⟨⟨Z288,Z4145,Z288,Z288⟩,Z1227,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3560⟩,⟨Z486,(R Z1445 u96 96),(R u63 (R u15 Z2401 15) 63),Z3799⟩,⟨(R Z718 u94 94),Z1867,Z2696,Z3926⟩,⟨(R u18 Z981 18),Z2040,(R (R Z3094 u59 59) u64 64),(R Z4034 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4061 u29 29),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,Z2067,Z3319⟩,⟨(R u15 Z320 15),(R u82 Z1316 82),Z2242,Z3639⟩,⟨(R u15 Z530 15),(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z2875,(R Z3952 u14 14)⟩⟩,⟨⟨⟨Z184,Z4107,Z184,Z184⟩,(R (R Z1151 u31 31) u55 55),Z2106,Z3445⟩,⟨Z395,Z1369,(R u125 Z2319 125),Z3706⟩,⟨Z585,Z1778,(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u82 Z912 82),Z1985,Z2922,Z3996⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4127,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1191 32),(R u98 Z2160 98),Z3517⟩,⟨(R u1 Z426 1),(R u32 Z1413 32),Z2368,Z3763⟩,⟨Z650,(R u34 Z1813 34),Z2673,Z3910⟩,⟨Z960,Z2021,(R Z2989 u26 26),(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4149,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1233 u96 96),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3577⟩,⟨Z497,(R u125 Z1492 125),(R Z2456 u64 64),Z3806⟩,⟨(R Z722 u94 94),Z1880,(R u53 Z2707 53),Z3931⟩,⟨(R u82 Z997 82),Z2044,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),Z2052,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u15 Z305 15),Z4162,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1260 u26 26) u29 29),Z2228,Z3613⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3829⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1904 u97 97) u117 117),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),Z2083,Z3327⟩,⟨Z333,(R u82 Z1334 82),Z2283,Z3651⟩,⟨Z547,Z1751,(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),(R (R Z2884 u55 55) u64 64),(R Z3959 u14 14)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4114,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1158,(R Z2116 u97 97),Z3463⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),Z2331,Z3724⟩,⟨Z599,Z1791,(R (R Z2646 u119 119) u123 123),(R Z3896 u14 14)⟩,⟨Z924,(R (R Z2009 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z4002⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1205 u22 22),Z2179,Z3539⟩,⟨(R u65 Z443 65),Z1429,(R u63 Z2388 63),Z3784⟩,⟨Z663,(R u98 Z1838 98),Z2682,Z3916⟩,⟨Z966,Z2029,(R Z3016 u126 126),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4053 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),Z2056,(R u62 (R u30 Z3195 30) 62)⟩,⟨Z310,Z1267,Z2232,Z3618⟩,⟨(R u15 Z517 15),(R u34 Z1719 34),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3833⟩,⟨Z821,(R u34 Z1916 34),(R u62 Z2767 62),(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1121 82),Z2091,Z3337⟩,⟨(R Z347 u79 79),Z1344,(R Z2299 u61 61),Z3686⟩,⟨(R Z559 u79 79),Z1764,Z2597,Z3874⟩,⟨(R u82 Z901 82),Z1962,(R (R Z2906 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4118,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3488⟩,⟨Z406,Z1394,(R u62 Z2341 62),Z3735⟩,⟨(R Z615 u108 108),(R Z1796 u97 97),Z2654,Z3901⟩,⟨Z937,Z2014,Z2948,Z4009⟩⟩,⟨⟨⟨Z277,Z4139,Z277,Z277⟩,Z1215,(R Z2195 u59 59),Z3547⟩,⟨(R u65 Z450 65),(R Z1441 u96 96),(R u63 Z2396 63),Z3792⟩,⟨(R Z668 u79 79),Z1854,Z2693,Z3922⟩,⟨(R u18 Z971 18),Z2033,Z3091,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4057 u29 29),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1044 u22 22) u29 29),Z2063,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u15 Z317 15),Z1282,Z2239,Z3633⟩,⟨(R u15 Z524 15),(R u98 Z1735 98),(R (R Z2537 u97 97) u117 117),Z3841⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1932 98),(R (R Z2804 u117 117) u126 126),(R Z3949 u14 14)⟩⟩,⟨⟨⟨Z139,Z4104,Z139,Z139⟩,Z1132,Z2100,Z3397⟩,⟨Z380,(R (R Z1364 u31 31) u59 59),(R u125 Z2308 125),Z3692⟩,⟨(R Z564 u79 79),Z1769,(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),(R Z2911 u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4124,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,(R u98 Z2148 98),Z3495⟩,⟨(R u1 Z421 1),Z1403,Z2359,Z3758⟩,⟨(R u15 Z631 15),(R u34 Z1802 34),Z2665,Z3907⟩,⟨Z950,Z2018,(R u62 Z2966 62),Z4013⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R Z1229 u96 96),(R (R Z2218 u108 108) u111 111),Z3561⟩,⟨Z488,(R Z1446 u96 96),(R u63 (R u15 Z2402 15) 63),Z3800⟩,⟨Z719,(R u53 Z1868 53),Z2697,Z3928⟩,⟨(R u18 Z982 18),Z2041,(R (R Z3096 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4062 u29 29),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1063,Z2070,Z3321⟩,⟨Z323,(R u82 Z1322 82),Z2243,Z3641⟩,⟨(R u15 Z531 15),(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),Z2878,(R Z3953 u14 14)⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),Z3447⟩,⟨Z398,Z1370,(R u125 Z2322 125),Z3716⟩,⟨(R Z588 u16 16),Z1779,(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u82 Z914 82),Z1991,Z2932,Z3997⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4129,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,(R u98 Z2161 98),Z3521⟩,⟨(R u65 Z434 65),(R Z1418 u26 26),Z2370,Z3764⟩,⟨Z651,(R u98 Z1826 98),Z2678,Z3911⟩,⟨Z961,Z2025,Z2994,Z4020⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4150,(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1234 u96 96),(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨Z498,(R u125 Z1493 125),(R (R Z2458 u16 16) u64 64),Z3823⟩,⟨(R u15 Z735 15),Z1882,(R u53 Z2719 53),Z3932⟩,⟨(R u82 Z998 82),Z2045,(R (R Z3121 u108 108) u123 123),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
