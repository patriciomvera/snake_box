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
private def s2523580 : Store4 := (node (node (node (node (node (lf 90119) (lf 25841409253391) (lf 1745107) (lf 3178821)) (node (lf 43431850270727) (lf 101717107957911) (lf 6510338135) (lf 3391869)) (node (lf 3691175955) (lf 127007486173319) (lf 9150634525732254580904) (lf 1523875)) (node (lf 1482915) (lf 113813011087502) (lf 1794235) (lf 119860592590926))) (node (node (lf 4764917767) (lf 3288719377) (lf 118211661586583) (lf 3342675)) (node (lf 113811198713999) (lf 11511308765289750265880) (lf 123709823778976) (lf 9664225296)) (node (lf 1261038683667218440) (lf 14027399305) (lf 1974385) (lf 16241680498)) (node (lf 100617059377319) (lf 62128917192721) (lf 3350935) (lf 123159932829786))) (node (node (lf 2885804043) (lf 1080961229026295952) (lf 16711950489) (lf 3342691)) (node (lf 1812127763) (lf 102816283967642) (lf 1612345848116297798) (lf 12483493912)) (node (lf 120409073868947) (lf 119860459298954) (lf 63228563054643) (lf 12214362166)) (node (lf 7046897705) (lf 123709085524113) (lf 3473695) (lf 16108003440))) (node (node (lf 95117487743115) (lf 12148170901) (lf 53332555817037) (lf 3506545)) (node (lf 151738241949714) (lf 1630279) (lf 66528037642313) (lf 1523868)) (node (lf 123705863938193) (lf 8707854109071898132620) (lf 136905641320629) (lf 1523813)) (node (lf 102815948431499) (lf 118211795902611) (lf 3522863) (lf 102815948431499)))) (node (node (node (lf 1335431) (lf 1360112928808026126) (lf 2007253) (lf 3293509)) (node (lf 3154239499) (lf 101167352135846) (lf 6376087631) (lf 3383707)) (node (lf 5838921751) (lf 1035945575462789254) (lf 6644391979) (lf 14362001443)) (node (lf 1482925) (lf 44535523155985) (lf 958557) (lf 126457662455886))) (node (node (lf 10134610055) (lf 7583703081) (lf 14430150809) (lf 3490135)) (node (lf 927820697673220230) (lf 136901614297257) (lf 126459139874978) (lf 123154966773776)) (node (lf 10805780617) (lf 1663051) (lf 1657386792527724592) (lf 11677491246)) (node (lf 100617059360903) (lf 132505178595533) (lf 3547567) (lf 131956025983066))) (node (node (lf 5033517067) (lf 1378131176212152338) (lf 1117010369560772760) (lf 3178857)) (node (lf 5570256915) (lf 614467) (lf 128108608413863) (lf 119856968712216)) (node (lf 720662262378037388) (lf 6241755211) (lf 1666395090623021106) (lf 123157516910646)) (node (lf 15637749927) (lf 1728595) (lf 3195173) (lf 16644874360))) (node (node (lf 112711552835723) (lf 16443154581) (lf 6510321749) (lf 3506547)) (node (lf 99516339626131) (lf 56630687948871) (lf 108807751488355205353373736) (lf 14631010394)) (node (lf 123156108083344) (lf 52232104534087) (lf 1117027413064843444) (lf 16241868914)) (node (lf 837764100167843978) (lf 133605092909203) (lf 3326259) (lf 837764100167843978)))) (node (node (node (lf 89070240874630) (lf 96218744414351) (lf 47834326425623) (lf 3342663)) (node (lf 5301723143) (lf 100617260679318) (lf 778319) (lf 3506559)) (node (lf 118207768879239) (lf 5436416009) (lf 199018181902378) (lf 15033172003)) (node (lf 1368103) (lf 62128917192783) (lf 3162371) (lf 119861129461846))) (node (node (lf 13355901063) (lf 97318524493969) (lf 16711868617) (lf 3318163)) (node (lf 6493974569610265067656) (lf 833265998702641304) (lf 860261) (lf 131951059927056)) (node (lf 6107127827) (lf 50033081278475) (lf 132506990739664) (lf 123156980039726)) (node (lf 6715398561535624495238) (lf 114912858284177) (lf 3277077) (lf 15369764960))) (node (node (lf 10403045515) (lf 133602945179827) (lf 12765570287955625000986) (lf 3359083)) (node (lf 14161191059) (lf 11953940565911115726914) (lf 127558852591782) (lf 126454038577176)) (node (lf 990878240020267148) (lf 14027432139) (lf 133605898215603) (lf 131953610063926)) (node (lf 12416524425) (lf 63228026216531) (lf 3162407) (lf 133057014022256))) (node (node (lf 112711552966797) (lf 31339772796951) (lf 123709890977949) (lf 3424633)) (node (lf 954862087250813074) (lf 98531217785703672605851654) (lf 136904835915977) (lf 15436316774)) (node (lf 811043) (lf 12322848423588720590862) (lf 206716307144760) (lf 14630469699)) (node (lf 11879686285) (lf 1089990970819895442) (lf 3522871) (lf 11879686285)))) (node (node (node (lf 1543626759) (lf 96768768655502) (lf 12617996332616565440534) (lf 3539279)) (node (lf 96216999387275) (lf 8120639543) (lf 1585320401457348688) (lf 10939924496)) (node (lf 819738705199775878) (lf 15638012103) (lf 7584194637) (lf 15436374118)) (node (lf 56628540203047) (lf 62127843418129) (lf 3260675) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 132503030800529) (lf 15101239449) (lf 3514795)) (node (lf 7674638256168252850312) (lf 1116994424494424216) (lf 1908965) (lf 10200834072)) (node (lf 120407060603027) (lf 120410416455883) (lf 132506722107568) (lf 131953073193006)) (node (lf 3825541159) (lf 132506252353741) (lf 3244315) (lf 136354475212896))) (node (node (lf 13624369291) (lf 133602945163411) (lf 14698504347) (lf 3375473)) (node (lf 12013756563) (lf 1745101) (lf 62129454243913) (lf 1277987)) (node (lf 157236471218190) (lf 14832771277) (lf 66528306159701) (lf 13825949774)) (node (lf 3154468875) (lf 102158438002440724053245970) (lf 3326251) (lf 3154468875))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 123709890863261) (lf 3539321)) (node (lf 1677910023) (lf 113812943986823) (lf 132506789159081) (lf 11677319203)) (node (lf 1859747) (lf 114363102478534) (lf 16712016057) (lf 16107044931)) (node (lf 1433647) (lf 7852433491) (lf 3440961) (lf 1433647))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417126) (lf 14832804051) (lf 3195205)) (node (lf 3154255887) (lf 101717107859607) (lf 6510338127) (lf 3416479)) (node (lf 5838659603) (lf 127008023044231) (lf 9150666052578913616040) (lf 548899)) (node (lf 1417385) (lf 1712209) (lf 16242131130) (lf 123159127523406))) (node (node (lf 4765048839) (lf 7583703087) (lf 118211594469526) (lf 3359063)) (node (lf 113811198697611) (lf 101717107974297) (lf 1859683) (lf 113259361976336)) (node (lf 10805780631) (lf 1908937) (lf 62129454063665) (lf 16643981347)) (node (lf 127005338443943) (lf 101553310987325458780586000) (lf 3449251) (lf 14630559834))) (node (node (lf 5033287691) (lf 1080961228892078224) (lf 16711753881) (lf 3359079)) (node (lf 3422740499) (lf 466993) (lf 1612345848116297766) (lf 10201096216)) (node (lf 120409073868939) (lf 119860593516682) (lf 1666395641519816786) (lf 113261912113206)) (node (lf 11879653543) (lf 132505178546321) (lf 3490079) (lf 16241279077))) (node (node (lf 112709673787531) (lf 16443154611) (lf 6510321755) (lf 3359091)) (node (lf 86321931657363) (lf 47834058006599) (lf 66528037642281) (lf 1278019)) (node (lf 123705863905425) (lf 1695823) (lf 136905641074869) (lf 1876154)) (node (lf 102816082649227) (lf 133604958691475) (lf 3162419) (lf 102816082649227)))) (node (node (node (lf 1204363) (lf 97318524510375) (lf 1745045) (lf 3342661)) (node (lf 5301723147) (lf 101167352135830) (lf 778331) (lf 3408255)) (node (lf 100615582834835) (lf 5436416071) (lf 199018853187658) (lf 14362632278)) (node (lf 1876141) (lf 53331750412361) (lf 893021) (lf 131955220676686))) (node (node (lf 11208351879) (lf 7583703057) (lf 15101255881) (lf 3359067)) (node (lf 1187857) (lf 136901614297241) (lf 133056209641634) (lf 9664503824)) (node (lf 12416458905) (lf 50033081294923) (lf 1657386792259289136) (lf 113261375242286)) (node (lf 127005875364007) (lf 114912858316945) (lf 3383707) (lf 133055537627226))) (node (node (lf 9597722763) (lf 1378164161560985618) (lf 1117015867118911640) (lf 3211625)) (node (lf 5570453523) (lf 680003) (lf 127558852821190) (lf 123155503644696)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 16443662563) (lf 12214640694)) (node (lf 12416589993) (lf 50033618231379) (lf 3260709) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 1098979476296319124) (lf 6510321741) (lf 3252619)) (node (lf 117110136283283) (lf 47834057990151) (lf 136905372803303) (lf 15033663584)) (node (lf 319523) (lf 43435743043599) (lf 2039929) (lf 16644522104)) (node (lf 11879686315) (lf 1089990970954121427) (lf 3359031) (lf 11879686315)))) (node (node (node (lf 1105927) (lf 792729753094504590) (lf 1540282755446358086) (lf 3195211)) (node (lf 43433863536647) (lf 1515577) (lf 1843297) (lf 3539327)) (node (lf 118209782161559) (lf 7047028745) (lf 1941613) (lf 15033720928)) (node (lf 30239724216359) (lf 53331750412305) (lf 3187075) (lf 123159664394326))) (node (node (lf 13356032135) (lf 132503030849705) (lf 14430052505) (lf 3375457)) (node (lf 7674566190327676371080) (lf 1116994424628740264) (lf 893029) (lf 133050571571216)) (node (lf 6107127819) (lf 5302214667) (lf 132506990739632) (lf 11677769774)) (node (lf 8486285992611741450374) (lf 132506252353743) (lf 3375385) (lf 126458870415456))) (node (node (lf 11476787339) (lf 102816485367955) (lf 12765570287955624935450) (lf 3391851)) (node (lf 10403111059) (lf 1679561) (lf 127008761233574) (lf 131951596797976)) (node (lf 1812127759) (lf 14832738507) (lf 1099011914909499570) (lf 133053121708086)) (node (lf 15637881001) (lf 50033618214931) (lf 3162411) (lf 136355548954736))) (node (node (lf 918828891648401546) (lf 31339772698647) (lf 121510733455517) (lf 3449251)) (node (lf 1237015) (lf 98531217821732469624815622) (lf 136904835915945) (lf 16107405424)) (node (lf 1368227) (lf 12322848423038629232654) (lf 206716307046456) (lf 15033172035)) (node (lf 15906250925) (lf 1089990970954113170) (lf 3211577) (lf 15906250925)))) (node (node (node (lf 2617368583) (lf 96218677297294) (lf 14430134471) (lf 3244369)) (node (lf 113809185431691) (lf 66524279136281) (lf 193520556818512) (lf 95667175669776)) (node (lf 963853893275631750) (lf 13490512009) (lf 132507057627309) (lf 16107044899)) (node (lf 56628003266567) (lf 62128917192777) (lf 3285391) (lf 131955757547606))) (node (node (lf 900812294652502150) (lf 797232803100295312) (lf 16711852185) (lf 3539297)) (node (lf 1204243) (lf 12550824107) (lf 1941733) (lf 10939990040)) (node (lf 102814874558603) (lf 113813212455051) (lf 1085497268139327664) (lf 133052584837166)) (node (lf 7046766631) (lf 123709085556881) (lf 3293467) (lf 15435874405))) (node (node (lf 13624500363) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3441009)) (node (lf 14161240211) (lf 1876173) (lf 62129454243881) (lf 1335452)) (node (lf 157236471185422) (lf 15906513101) (lf 7852679253) (lf 14362820694)) (node (lf 1342097980609806346) (lf 102158438020455122562727954) (lf 3359023) (lf 1342097980609806346))) (node (node (lf 1140973579) (lf 1396146674501730326) (lf 1008927827197329564) (lf 3187075)) (node (lf 3691192343) (lf 127008023060679) (lf 9150666052579048063176) (lf 12214255651)) (node (lf 160535408869410) (lf 936862535504150670) (lf 136905574121656) (lf 16241279043)) (node (lf 26941189349415) (lf 7852499029) (lf 3506497) (lf 26941189349415))))) (node (node (node (node (lf 1138823) (lf 1360113478899417102) (lf 14295916693) (lf 3227973)) (node (lf 5301739535) (lf 100617327796375) (lf 794719) (lf 3441021)) (node (lf 3691175943) (lf 963883583378350214) (lf 7315677259) (lf 13825064995)) (node (lf 1482921) (lf 53331750412365) (lf 7852630109) (lf 13825253454))) (node (node (lf 11208302727) (lf 62125695688721) (lf 15101255893) (lf 3408215)) (node (lf 113811198697607) (lf 136901614297269) (lf 7718363235) (lf 117657408552976)) (node (lf 10268893321) (lf 1646729) (lf 1657386792527921232) (lf 16644333688)) (node (lf 100616656707719) (lf 101553901283135817486237712) (lf 3482023) (lf 15369715802))) (node (node (lf 2885902347) (lf 1466419) (lf 1117015867253227720) (lf 3424615)) (node (lf 5570224147) (lf 21475295280) (lf 1612345848116068390) (lf 113259898847256)) (node (lf 981870491076804746) (lf 1679437) (lf 1666395641519816754) (lf 117659958689846)) (node (lf 12416524455) (lf 132506252353681) (lf 3522847) (lf 16242221170))) (node (node (lf 95118293049483) (lf 12416622741) (lf 6241869909) (lf 3391859)) (node (lf 99516071190675) (lf 56630151028807) (lf 108807456308923179341512744) (lf 13825704014)) (node (lf 88521156264080) (lf 44535523139655) (lf 1117027414004498644) (lf 15436562534)) (node (lf 837765199746654370) (lf 133605361377491) (lf 3277107) (lf 837765199746654370)))) (node (node (node (lf 1335435) (lf 97318524510351) (lf 14832803989) (lf 3162439)) (node (lf 43433863536651) (lf 828762948696850582) (lf 6376054863) (lf 3441023)) (node (lf 118207768879251) (lf 7047028807) (lf 199018853187626) (lf 14630469667)) (node (lf 1876149) (lf 62127843434569) (lf 208914994790492) (lf 133054732320846))) (node (node (lf 13355835527) (lf 97318524526737) (lf 16711950551) (lf 3391835)) (node (lf 97317584773263) (lf 136901614280857) (lf 1876069) (lf 15369109520)) (node (lf 6789122479188201341064) (lf 6107537483) (lf 132507057856689) (lf 117659421818926)) (node (lf 127005338427527) (lf 123709085573321) (lf 3244303) (lf 136354072559706))) (node (node (lf 11476770955) (lf 102816619602099) (lf 51133398278171) (lf 3309929)) (node (lf 10134659219) (lf 811075) (lf 127558852821158) (lf 10201374744)) (node (lf 990879889489084564) (lf 7315529805) (lf 134706483585203) (lf 15369420854)) (node (lf 11879653513) (lf 63227757764691) (lf 3309861) (lf 133056342933606))) (node (node (lf 112710479126669) (lf 1499191) (lf 123709890978005) (lf 3375481)) (node (lf 99516339658901) (lf 56630151012359) (lf 132506789404873) (lf 1278053)) (node (lf 352291) (lf 12322848423588720623686) (lf 206716307144808) (lf 13825065027)) (node (lf 11611234445) (lf 981902380739747986) (lf 3424567) (lf 11611234445)))) (node (node (node (lf 1006706695) (lf 96768768688294) (lf 1540282755446358038) (lf 3457359)) (node (lf 5301985295) (lf 3825655849) (lf 1585320401457348688) (lf 10470162448)) (node (lf 118209782145171) (lf 14027399367) (lf 925805) (lf 1876003)) (node (lf 56628003282983) (lf 62127843434513) (lf 3195139) (lf 14362124374))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 16711868569) (lf 3440993)) (node (lf 7674638247921714299016) (lf 1116994424628740248) (lf 958565) (lf 136349106503696)) (node (lf 1270064574753816586) (lf 6107521035) (lf 1085497268139327664) (lf 15369355310)) (node (lf 8486322021408760414342) (lf 123709085573265) (lf 3490073) (lf 131956428636256))) (node (node (lf 13624270987) (lf 102816619585683) (lf 12765570287405265141786) (lf 3457387)) (node (lf 12013723795) (lf 1745097) (lf 1908841) (lf 133051108442136)) (node (lf 157231907782670) (lf 15906480331) (lf 2007157) (lf 136351656640566)) (node (lf 15637749897) (lf 63227757748243) (lf 3244331) (lf 136355683172466))) (node (node (lf 918828892453707914) (lf 30239992635415) (lf 121510733389981) (lf 3473785)) (node (lf 1677910035) (lf 118211393167559) (lf 136905372803273) (lf 16241623154)) (node (lf 1400995) (lf 114912858267791) (lf 16712114409) (lf 1876035)) (node (lf 15906218125) (lf 1744981) (lf 3350935) (lf 15906218125)))) (node (node (node (lf 4764852231) (lf 1450033) (lf 14430134423) (lf 3260753)) (node (lf 96216999387271) (lf 8120639529) (lf 15101305041) (lf 100065222246416)) (node (lf 1253401) (lf 1712329) (lf 131957302001836) (lf 16107462768)) (node (lf 56628540137479) (lf 53331750363153) (lf 3293443) (lf 133055269191766))) (node (node (lf 1138699) (lf 1080961229026328744) (lf 16711950537) (lf 3162467)) (node (lf 1812111379) (lf 12550824091) (lf 2007269) (lf 95667712540696)) (node (lf 120407060603019) (lf 120410416439435) (lf 1990771) (lf 136351119769646)) (node (lf 3288670217) (lf 132505178579089) (lf 3359007) (lf 15436914790))) (node (node (lf 7453250302387237781643) (lf 8929061900174174208146) (lf 1810525) (lf 3457393)) (node (lf 14161436819) (lf 1876181) (lf 66527500755017) (lf 11678220334)) (node (lf 88521223381137) (lf 15906611405) (lf 8121131093) (lf 14631256154)) (node (lf 102816082665643) (lf 120410953392339) (lf 3457327) (lf 102816082665643))) (node (node (lf 43431850270731) (lf 1396146124410372118) (lf 1008927827197264028) (lf 3219847)) (node (lf 5838675991) (lf 127008023109831) (lf 9150666052579048063144) (lf 12215148598)) (node (lf 1384611) (lf 114363102478478) (lf 1990875) (lf 16643981379)) (node (lf 26941189349391) (lf 6241820693) (lf 3522881) (lf 26941189349391))))) (node (node (node (node (lf 1204359) (lf 1360113478899384334) (lf 1810645) (lf 3260741)) (node (lf 43433863553039) (lf 828762948696850582) (lf 6376087639) (lf 3359103)) (node (lf 5838659591) (lf 1035941177416278150) (lf 7315677227) (lf 13825761358)) (node (lf 1876137) (lf 62127843434573) (lf 958573) (lf 15369617486))) (node (node (lf 13355786375) (lf 3288670225) (lf 16711868629) (lf 3424599)) (node (lf 783705509597364358) (lf 101717107875993) (lf 106994141352965631956762658) (lf 119856431841296)) (node (lf 10805780629) (lf 15638012041) (lf 1657386792527921200) (lf 12483674158)) (node (lf 127005875314855) (lf 123709085573325) (lf 3514795) (lf 126458467762266))) (node (node (lf 5033385995) (lf 63225610002451) (lf 1008923978503880856) (lf 3457383)) (node (lf 3422773267) (lf 581699) (lf 1612345298024710182) (lf 117657945423896)) (node (lf 981886983751221386) (lf 5436448843) (lf 1666395641519685682) (lf 119858981978166)) (node (lf 11342766217) (lf 8855446076609772716176) (lf 3178789) (lf 16643981413))) (node (node (lf 112710479093899) (lf 16443187381) (lf 6241869901) (lf 3424627)) (node (lf 117108257235091) (lf 56630687899719) (lf 108807751456828358694338600) (lf 14362574934)) (node (lf 123156108116120) (lf 44535523106831) (lf 1103514964915290292) (lf 16107651184)) (node (lf 783720904639398026) (lf 120410953375891) (lf 3309875) (lf 783720904639398026)))) (node (node (node (lf 1335443) (lf 97318524477583) (lf 1761367) (lf 3211591)) (node (lf 3154239495) (lf 101167352037526) (lf 778327) (lf 3473791)) (node (lf 100615582834823) (lf 7047094345) (lf 199018852991018) (lf 14631067738)) (node (lf 1026919682631073954) (lf 44535523123217) (lf 3129438) (lf 136353267253326))) (node (node (lf 11208417415) (lf 132503030849709) (lf 15101255833) (lf 3490139)) (node (lf 114910844559497) (lf 136901614182553) (lf 827491) (lf 126453501706256)) (node (lf 1269787) (lf 6107553867) (lf 132506789224625) (lf 119858445107246)) (node (lf 127005875298439) (lf 132505178595529) (lf 3178773) (lf 15033213024))) (node (node (lf 13624254603) (lf 100617462112403) (lf 12765570287955625001034) (lf 3342697)) (node (lf 12013707411) (lf 598083) (lf 1044962122311188646) (lf 15369175064)) (node (lf 990879889489084556) (lf 7315628109) (lf 16309182643) (lf 126456051843126)) (node (lf 15637815465) (lf 63228026200147) (lf 3326245) (lf 136354877866086))) (node (node (lf 112711552868493) (lf 31339772796967) (lf 123709890977997) (lf 3408249)) (node (lf 954848893111279762) (lf 98530627489893313900199942) (lf 132506789404841) (lf 1876124)) (node (lf 417827) (lf 12322848423588720623630) (lf 1693419988130267192) (lf 14362001475)) (node (lf 15906218155) (lf 1089988771796639890) (lf 3506487) (lf 15906218155)))) (node (node (node (lf 2617319431) (lf 96768768688270) (lf 1540282755446259734) (lf 3490127)) (node (lf 81605370723237347941498886) (lf 3825655833) (lf 193520556818524) (lf 9663963152)) (node (lf 118209782145159) (lf 1646791) (lf 893005) (lf 15435874339)) (node (lf 56628540153895) (lf 62128917192781) (lf 3227907) (lf 15369683030))) (node (node (lf 84122371432583) (lf 132503030833297) (lf 16711950549) (lf 3490145)) (node (lf 7674638256168252850316) (lf 1116994424628641944) (lf 1876195) (lf 10470227992)) (node (lf 102814874558611) (lf 99739700883462732043010058) (lf 132506990543024) (lf 126455514972206)) (node (lf 1384489) (lf 132505178595473) (lf 3522841) (lf 133055940280416))) (node (node (lf 11476885643) (lf 133603213631667) (lf 14698569931) (lf 3285391)) (node (lf 14161207443) (lf 1876169) (lf 66528037642343) (lf 136349643374616)) (node (lf 157236471218198) (lf 13758980237) (lf 8121131123) (lf 1523779)) (node (lf 1400875) (lf 63228026183699) (lf 3309867) (lf 1400875))) (node (node (lf 918828892453732493) (lf 1396146674501828646) (lf 123709890928797) (lf 3506553)) (node (lf 47830433718291) (lf 127007486189767) (lf 136905372803241) (lf 16644276344)) (node (lf 1466531) (lf 113813078204559) (lf 16712114361) (lf 15435874371)) (node (lf 1062946280693907596) (lf 6241820755) (lf 3375425) (lf 1062946280693907596)))) (node (node (node (lf 2617434119) (lf 3288719401) (lf 14430036119) (lf 3162451)) (node (lf 113809185431687) (lf 8120639513) (lf 15101206689) (lf 12483428368)) (node (lf 1261038683667218452) (lf 15638077641) (lf 130307430383788) (lf 16241279011)) (node (lf 88859811120682653817520134) (lf 62127843385361) (lf 3326211) (lf 136353804124246))) (node (node (lf 1812062219) (lf 1080961229026328720) (lf 15101141145) (lf 3309923)) (node (lf 3422724115) (lf 12550758555) (lf 1892455) (lf 100065759117336)) (node (lf 120409073885339) (lf 113263389532298) (lf 64329148424243) (lf 12483739702)) (node (lf 7046832169) (lf 132506252353737) (lf 3440927) (lf 16107044965))) (node (node (lf 86321394720907) (lf 12416622771) (lf 53332555817045) (lf 3482023)) (node (lf 7748434236364146507923) (lf 125358554317000) (lf 66527500754985) (lf 12215091254)) (node (lf 123705863938201) (lf 15906480269) (lf 136905641320661) (lf 15033909344)) (node (lf 96218878664843) (lf 133605092925651) (lf 3506479) (lf 96218878664843))) (node (node (lf 1140973575) (lf 101717107957927) (lf 6510338139) (lf 3375485)) (node (lf 47832447000599) (lf 118211393151111) (lf 8855486620552901755048) (lf 1523747)) (node (lf 1417379) (lf 114363102445710) (lf 1990843) (lf 117661569302606)) (node (lf 26941189316623) (lf 7852433429) (lf 3547567) (lf 26941189316623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5e11582230d35 0x1f661c8848306d9 0x1f6e16382cd0981 0xdf23eec31d05bd) (w 0x13023efc381062a 0x20c10247e185c2 0x190e34486428fc7 0x17f22dec6890b79)) (q (w 0x1f9616285fd8b52 0x170c16285a70bf5 0x1fa633986708fcf 0x19cc32d47eb8bf2) (w 0x16a433c46718ce2 0xb7a3f6c5c50ae2 0x1a242ed44338866 0x1fbe242849a8bb7))) (q (q (w 0x163a3f8c4d70ad9 0x1fd62d387f38d22 0x1fe60ad87f78b86 0x16ae2d586870b1d) (w 0x1a2431947fb8cda 0x18cc34486868ffb 0x200624d87ff8b1e 0x1304401c6430cd9)) (q (w 0x1aba402c4d70fe2 0x1732403c7cb0742 0xb440bd86090c62 0x202e3fd85709013) (w 0x131c323c5a50c8d 0xa2a407c675101b 0x1fec3f84811838a 0x2056336856e9027)))) (q (q (q (w 0x1f7240bc1c90a05 0x206e1bf881986a2 0x207634386890cb1 0x207e26b858f0a56) (w 0xb7a410c2d30681 0x17121d8c3ab0762 0x66410145c58b52 0x209611182c49047)) (q (w 0x209e2c785a90d25 0x20a626381910521 0xe02415c3a10935 0x122c3d0481b9036) (w 0x20043af482d890a 0x20c6319849a905f 0x20ce3c882fd0f4d 0x9da2f1c67b0bc5))) (q (q (w 0xcec1bc48358532 0x99e1338568906f 0x15a629c835b0a65 0x149a012c0250075) (w 0x145426b85730ce2 0x20ee07d815a9073 0x181241ec4011031 0x6ac266483f8cd6)) (q (w 0x210e38580109083 0x18da096c2a70259 0x197c30a48458c72 0x185e31c8616908f) (w 0x422d1c5a30bd9 0x18aa2f6c139027a 0x2126319862b8d12 0x17b638085ed0eb9))))) (q (q (q (q (w 0x4ec387c70f0021 0x17b62f6813f026e 0x42389c7130021 0xbf41bc47018e02) (w 0x1a36346858e9097 0x10ca413c8270be1 0x16942ee44338852 0x213e1d382de909b)) (q (w 0x2146248848f0efd 0x17dc2f5c6890bd5 0x1fb40aa485384f6 0x21562d385ee8fdb) (w 0x16fc313c6730c4d 0x188e344862290af 0x4242cc5a30b7d 0x197c34746fd8dfa))) (q (q (w 0x81c2eec58f0bba 0x16a62d485e090b7 0x17863a282990f3d 0x1a0242ec1ab0521) (w 0x169c2e1485f8d06 0x1d2414c87b88b4f 0x17cc33e85c88b87 0xaac14545f382f6)) (q (w 0x92c2cd85e490c3 0x1c2c0c7459b8b96 0x1804168470b8f2e 0x5ec2d085ce90c7) (w 0x1d7c240875a8b43 0x5cc0bb82908903 0x18b6341862c8b9f 0x219e22888658c4a)))) (q (q (q (w 0x17020aac5c502a9 0x13ac3cc4869908e 0x123c396486b8f36 0xde402a80a690db) (w 0x123c3cb486f86fe 0xde41a982de90e3 0x1caa439c3a70942 0x122c3c848758922)) (q (w 0x6ac2684877891e 0x21ee0d5821a90f3 0xdfc1be830900b6 0x7bc10a487d8146) (w 0x21fe1d9822f0a6e 0x1312440c48b0f59 0x12443c7488389ae 0x221e3f3815a910b))) (q (q (w 0xa863e385f30541 0x422e7c5cf0021 0x78c10b45f38e0e 0x6ca444c0a30e0f) (w 0xc7c28041b382e6 0x1a42445c5370a66 0x12f42bd46918c72 0x954145488d8972)) (q (w 0xc8c29c488f8216 0xd441e34891863a 0x224e1bf8381063a 0xf1a2d2c5a50cb9) (w 0x194232ec2d505b2 0x225633686518d12 0xad244bc30106fd 0xb1215ac2b7030a)))))) (q (q (q (q (q (w 0x19cc33342b78442 0xe041a883408ccf 0x1a24331489986fe 0x1a2633685728cc7) (w 0x147a44dc38306fd 0x19ec2c8489d8976 0x5ec00185c7113f 0x15c2451c1d91143)) (q (w 0x1a0c33248a58ab2 0x229e331866c8ccb 0xa454c3290a15 0xc222c8c5930b22) (w 0xc41bf4593862a 0x22b62ab85469157 0x164e1c0859306f9 0x1b5a457c1eb03d1))) (q (q (w 0xb7a458c2970532 0xa6c2b848b3875e 0x22de0cc84c6916b 0x1a2245cc2990589) (w 0x197c32a468989ae 0x22ee0e182168cab 0xdfa329c6830ca5 0x144c29848bd875e)) (q (w 0x180433d861e917f 0x230610e82188c3f 0x230e39c82210d61 0x230a462c1f90446) (w 0x109416f48c38fae 0xc1a463c42305ea 0xdfa183c423062e 0x145429448c98056)))) (q (q (q (w 0x191633986449197 0xe02339c8110365 0x1441be481185fa 0x233e23782de919b) (w 0x234601780330845 0xdea469c40705bd 0x90a46ac02b0066 0x73c28048d78312)) (q (w 0xb7a46cc5310a6e 0x108a46dc4250856 0x10f416f48dd85fe 0x2386453857091bf) (w 0xb7a471c1830571 0x11b446748e58806 0x9040c1823e919f 0x90619c837a847f))) (q (q (w 0x213a473c6550a1d 0x2134102484f875a 0x23ae1d9837891d3 0xa42476c1c50365) (w 0x1aec00846738ce6 0xc44f86008d77 0x5f4008460185a2 0xefe1df82de82fb)) (q (w 0x128244fc2570521 0x12dc25448ef863a 0x23c618b83048953 0x11ee23d82d908f9) (w 0x1a7223ec6390cc1 0x166c0bd46618106 0x123c07e81568b37 0x23d62ab880a91e7))))) (q (q (q (q (w 0x1a2a3ffc7ff092d 0x163c22788f78c5a 0xcac198860091f3 0x9e442c815a8657) (w 0x147e1ae851e8663 0xea47dc5150a15 0x14e2013c0270636 0x20fc30d431b89d6)) (q (w 0x18021d1c3a305a2 0xb7a41fc3d30796 0x14e247ec43f0872 0xb142b9821d09aa) (w 0x10dc46f48ff853e 0xefe1dc83be91bf 0x114a480c2fd0845 0x22ec10d490388c6))) (q (q (w 0xdfc015886e9177 0x233602c88cc920b 0x125a345c68b0b1d 0x19a2424c4511092) (w 0x241e31785430c72 0x18da3fac7f50c5d 0xe6c292447d88fa 0x209c13c463789b2)) (q (w 0x215642a8628904f 0x197c347c68f0b1d 0x197e1b986158c2a 0x1fe2484c7f702ad) (w 0x215c0ad490b810a 0xe442924857882a 0x243e02f805c921b 0x24460d384ef0999)))) (q (q (q (w 0x18a2489c38b0935 0x105c348c58f0d22 0x1a04341868a922b 0x1ffa341c58d0d03) (w 0x182c168491788c6 0x1a1c3fe84948c17 0x18a631c86288d0f 0x14923fec1091229)) (q (w 0x17c248ac7f10ce2 0x58c05345f18bfe 0xdf40168378814f 0x9f248dc3b31233) (w 0x2464184491d8be2 0xbc0d9491f86f2 0x55a490c2890516 0x20742c749238212))) (q (q (w 0x249626b84c0903b 0x13cc493c1a70999 0x181630282d09253 0x132c26680330609) (w 0x134a496c4d51257 0x205c269492f8602 0x72427f48178996 0x105c07e86bc9263)) (q (w 0x182416849338882 0x24d6245858e8c13 0x130426381bb09d1 0x24de343858e8377) (w 0x18ba30fc61f05a1 0x42413c462f8c72 0x1cdc40987389273 0x118c34389349277))))))) (q (q (q (q (q (q (w 0x163c47b84508d0f 0x24d620384a091ef 0x14c249ec2e906d9 0x2140ac493f89d6) (w 0x250e14b82c49283 0x2516145802f0511 0x12a2012c1c70049 0x5dc12e41c782f2)) (q (w 0x6c60b981b084bb 0x159a254c4bd0ac9 0x5e42554565897a 0x96e0bb825a8957) (w 0x7a20f2c17503c9 0x5d40f341e982ea 0x6d60b981b483cf 0x13f2133c4bd04cd))) (q (q (w 0x12e427d44bd8972 0x13f625c84fe89f7 0x147227fc4b90a05 0x12e428045038976) (w 0x14760ba88ae8a03 0xbca272c4b109c9 0xb2419b42f3858e 0x139e25884e6866f)) (q (w 0x92a274c4b109d1 0x5bc124424b82de 0xf6e16583da8493 0x76a1ecc2cb07b1) (w 0x5ac0cf41db82da 0xbc616382f0833f 0x129a177c2c705dd 0x121441d44a782e2)))) (q (q (q (w 0x20ee23f89028acf 0x228a150c7230541 0xb2419548a382da 0x22be23f89168657) (w 0x212241fc2cb107d 0xb4c439484988fe 0x1a1e242868690e7 0xa481c48f1265)) (q (w 0x167c001459d8b3a 0x16562ca80028b3f 0xa2cbc5970005 0x171c0bd40038b32) (w 0x171e2e4817a8b33 0x5ea2e4c5cb02f5 0x180c168417b8b9a 0xb4630382d08b97))) (q (q (w 0x16d22c7c6930b1d 0x17fc2db45b58c72 0x173633d863c8b6f 0x17422ffc67b0c19) (w 0x19ec2e945d18cf6 0x180e33e86128ba7 0x171a2cac67d0b29 0x19f42e545c78cfa)) (q (w 0x165e33585968b97 0x1872302c66b0c09 0x195c00146078cae 0x172632b85c88007) (w 0x16ea168c65705a1 0x18c42ce45bb8c62 0x182631886088b3b 0x17a22ecc5f50bb1))))) (q (q (q (q (w 0x17d42cf45e98bea 0x5ce0b980108b3f 0x420c0c1810021 0x5d4008417982f2) (w 0x5de0bb801082eb 0x420bfc17f0021 0x1c8400845f58e32 0x184e38e80108c1b)) (q (w 0x4230ec6db0021 0x1a6400846318e4a 0x26004818e8023 0x63a006c00d031d) (w 0xb34253400f801e 0x12dc255418f895e 0x12ae2478922894f 0x1ff231cc00510f9))) (q (q (w 0xb6c439463d891e 0x1206240882e8caf 0xdca335c2e106f1 0x211c22a841902a6) (w 0x1a34347862d0c4e 0xcbc49e467b8d16 0x1a4e28a85248cfb 0x7cc0c185010a71)) (q (w 0x1b6e46c8699913a 0x15ba38cc57f0e4d 0x19b4293871d8586 0x1c8634785ab0b4a) (w 0x1c96006800902ed 0x1caa3fec35d0a6d 0xee41d3893b0912 0x137426f8808905f)))) (q (q (q (w 0x1c06b867290e7 0x248e2d585f690fb 0x179a499c81d0a51 0xce448f493d8b3a) (w 0xdcc4348158928f 0x2526115852890d3 0xde44a5c0550681 0x7cc44e494d86fe)) (q (w 0x167a4a7c5310a72 0x25460ad81070206 0x14924a9c49f11fd 0x248c162481d903a) (w 0x24b6251892c9247 0xdba4aac0d707d9 0x58425046158c2a 0x256623c83bb12af))) (q (q (w 0x135416287eb0ae5 0x1fae29b8531043a 0x108a499c5151265 0xc0c211495b87d2) (w 0xcae1eb832a92bb 0x16324afc5130a6d 0x1a0634089618a2a 0x113c2a185050b19)) (q (w 0x19bc315866310be 0xdfa282c5570cda 0xd0402a80050612 0x135449587368c57) (w 0x1cde01581728cdf 0x215a4b1c29f11e9 0x24b42b6496581fa 0x57c36e492d8a86)))))) (q (q (q (q (q (w 0x25a607e841492cf 0x25ae2e3864b09c9 0x12943f8889511f5 0x2144b248958aae) (w 0x1fde3fb894092cb 0x1b740b089650d35 0x202234dc9670d7a 0x9142a245198a32)) (q (w 0x1c644b1873a92cb 0xb7c21c86bd0e7a 0x1094436496d8e6a 0x21b639a82df12da) (w 0x24aa4b6c0fd0ff1 0x10dc436496f89d6 0x21f2436c73505be 0x241c227487d81ba))) (q (q (w 0x15b4252866e920f 0x129c1978505120e 0x155c395872d07a2 0xb8421145058e76) (w 0x241e01684228cdf 0x1af24b8c4d50a61 0x25ce217896392c6 0x20bc39683d11259)) (q (w 0x21b434687e90cce 0x23e2417c7190e76 0x117428248f9865e 0x1cec2ab882f0942) (w 0x1cec39e89730e32 0xf62282c72f0e32 0xd9424a43d98c3e 0x18b44228413089e)))) (q (q (q (w 0x1a3434587f30c4e 0x187e0c884cc86cb 0x1392417c391126d 0x155c4b0492d8382) (w 0x1a2c42f846312eb 0x13b426549778e7a 0x22fa17dc2fb12f3 0x155c2b6858d09aa)) (q (w 0x1a2c42f868d0fd2 0x1fcc42284950706 0x22fe4bb87390e7a 0x22fa4bbc4a30a89) (w 0xc5429848bf88c6 0x874162497b8632 0x144c1fc858c92fb 0x3241c5838507b2))) (q (q (w 0x217c4228453092a 0x23e434587f30c5a 0x103c3948733065e 0xfe44b8856c8b1b) (w 0xe0c1c5838507b2 0x211422984950192 0x1a2c3f987e90c5a 0x163419788f90d1a)) (q (w 0x1cf43948733081e 0xf664178739117e 0xbac20b801906e5 0x1444174818e87f3) (w 0x164401f804506e6 0x1824431863f07f2 0x114c24a838b070a 0x18b43298617108a))))) (q (q (q (q (w 0x1a3434587f30c4e 0xd941e983cb065e 0x1ca439983d90e5a 0xd9623188bf0df2) (w 0xf4e1a5834906d9 0xdb402180190b3d 0x3141ed862106e2 0xcfa1ecc413082e)) (q (w 0x24b42b8433f86aa 0x9144bb43db8ada 0x12561c8880087f3 0x25722c6c3570165) (w 0xd242854621822e 0x16843274349869e 0x1cce2c087268df3 0xd961b2882f8e5e))) (q (q (w 0x22fe26983190999 0xb12496c21d0171 0x10fc4b1495d8bee 0x258e1b287310e7a) (w 0x253a4b8c3bf0941 0x259c22449778646 0x21b416c873512e2 0x1cbc1e888f892cf)) (q (w 0x21b44b3845d08de 0x1cec39683650e62 0x259c4b1873a92cf 0xd9434d873092c7) (w 0x258a34dc72d07a2 0x1a6c28249638e32 0x1cc41b185810e5e 0x141639d872706ca)))) (q (q (q (w 0x1a6c477845d12e9 0x1cc428285810e5e 0x1a2c42f872706ca 0x1cf439d89630e72) (w 0x25c2282c7270afe 0x25cc282469b884a 0x1cf439d83650e62 0x13b44a743658e32)) (q (w 0x95c14444ed85a6 0x11d423982de8a0b 0x132c01981b088e7 0x97c12e4475899a) (w 0xb12393c291051e 0x40c20c485f8526 0x13d416f496387aa 0x10c421382de92cf))) (q (q (w 0x260627884ca92ff 0x260e26583171255 0x110e221843b05bd 0x1f7620383590fb9) (w 0x16642e9c5d303b5 0x1a343338542930b 0x262612a8290930f 0x21b24c5c4d50989)) (q (w 0xcaa4c6c2d505b2 0x22bc417432b879e 0x18a44b4498f8e62 0xf4422086bd0fe6) (w 0xd944c7842d0e5a 0x14da1b2c82f0e76 0xc7427649698706 0x264607d8156931f)))))))) (q (q (q (q (q (q (q (w 0x253a1b2c71906c9 0xca4335499389ea 0x265e17e84ca932b 0x247a4ccc7ff0e61) (w 0x13024cdc379062e 0x13ac0d9499d894a 0x8a42d0499f89ee 0x104c01082f09343)) (q (w 0x14c1be42f1882a 0x26962ab856c9347 0x183a073c0e701bd 0x65c26145cb8b96) (w 0x9bc2b744df89be 0x26a6084815a934f 0x6c24d5c32906f9 0xd4c46949ad8056))) (q (q (w 0x26be18c837891a7 0x212c4d8c3550a61 0xde24d9c3a909d6 0xea445949b58836) (w 0xb7c1d789929167 0x212c4a5837e9327 0xb64222494b85fa 0xd5434c49b785a6)) (q (w 0x26c64d8894e8d33 0x239234cc69911b1 0x1fec2b948e586a6 0x26e62f282488ff7) (w 0x1cc44cc8463105d 0x20be27589968e63 0xce426084d5129d 0x26661bf837d05c2)))) (q (q (q (w 0x26ee211837708b5 0x24ba4dec30f0981 0xc0426849bf835e 0x10041f849c1835e) (w 0x36c06989009387 0x132c1918816938b 0x19a63148668938f 0x6c24c0c2f71301)) (q (w 0xd541bc49c98386 0x15cc29182c49397 0x21143f485f70936 0x148e3f9868d0b56) (w 0x104a4e6c3d10829 0x25b439649cf87a2 0xc5c35e837f00f2 0x25b643688fd11b6))) (q (q (w 0x155c17e87eb1275 0x1af439e8449053e 0x21b41aa87190e76 0x213c1be837f062e) (w 0x1cac39a8731131a 0x1a44481493b86ca 0xb8449d842d0e5a 0x1cc44c6884f06fe)) (q (w 0x1a4639a83650e56 0x215e07e83d110ad 0x1cb421689730e79 0x1cea42bc73110ae) (w 0x1a4403c88570e32 0x57c39986bd0e5e 0x1cc44c6884f0942 0x1a4639a83650e56))))) (q (q (q (q (w 0x25b2344c5ab0d11 0x2634427869108f2 0x1cd41b2872b0e62 0x113c432841886cb) (w 0x1af625388168d23 0x1b7238cc0ad1209 0x17a4305436586ca 0x3ec198472b8492)) (q (w 0x1cc627584ca8e5f 0x1592399c3a711bd 0x215e2bd87358812 0x5ea432c29f0ea9) (w 0xeac1a04903853a 0x100440d493b8702 0xdf24b6c8dd05fe 0x87c2cc49738146))) (q (q (w 0x4c4099859c931b 0x11e423b82de93a3 0x275610f817a93a7 0x1d34007800d0df9) (w 0x27662ab854293af 0x2726015820f1391 0x85a4ebc00913ad 0x15f425349db845e)) (q (w 0x277e051838093bb 0x278645d81b50435 0x219e4e783d110cd 0x86a4f1c0330435) (w 0x133228ec2190a3a 0x10044aa49e58346 0x275e3a689d692ab 0x23f24f3c3b50941)))) (q (q (q (w 0x4dc0a649e992b2 0x88c41c49eb81d2 0x15cc40184c493db 0x200e0e481b4898b) (w 0xdea4f7c1a30429 0xdfa4f8c2ff013e 0x1a624f9c2ff013e 0xebc1bc49f592ee)) (q (w 0x27e625384d293ef 0x121441685810ebd 0x130c0fd850c905b 0x169432386550a4e) (w 0x214e42982c493f7 0x5da4fec9c311b9 0x20f41bf49ff81aa 0x28061f38306907b))) (q (q (w 0x86a501c1ab051d 0x214a502c17502e6 0x7240d84853852e 0x2372503c4cb09a6) (w 0xedc3544a098802 0x282e11182210f6a 0x281a506c2fd09a5 0x9741454a0f85fa)) (q (w 0x1c9c0d98185038a 0x284e4e184229423 0x6560cd81951141 0x1a7a50ac4a50a85) (w 0x172c1774a17844a 0xd641e345cb858e 0x151e33285469433 0x1ef250dc5a90405)))))) (q (q (q (q (q (w 0x287625b84b9132e 0xbf4408883d1201 0x100420d881a907b 0x288619d837c943f) (w 0x288e16684af1141 0x2896508802b0e4d 0x289e015802d09a5 0x129a514c5570add)) (q (w 0x75c02e4a2b87d2 0x28be1c18528945b 0x22f2518c3831355 0xc641bf48bd85f2) (w 0x1332519c3af129e 0x234c2504a3589d6 0x28e61a98340946f 0x3251dc3190611))) (q (q (w 0xc5c1844a3d83ee 0x29062528544947f 0x1a8a521c4f50a61 0x822522c0950106) (w 0x2543fc45dd8bba 0x29260848414948f 0x149a525c39106dd 0x16742eb4a4d8446)) (q (w 0x2430645d783b6 0x1c02527c7c5001a 0x29463b1800d0012 0x240ba81730429) (w 0x14439b4a53801a 0x294239bc217042a 0x15fc12d4a51801e 0x3c5294a558582)))) (q (q (q (w 0x14e41ad889c94a7 0x22fc1824a578a66 0x72c0e2821494b3 0x297617084d294b7) (w 0x297e1c983a10f15 0x1402530c1a90435 0xcbc1b64a638646 0x299e197836e94cb)) (q (w 0xa42534c3e9060d 0xaec1484a6b8352 0x29be23186e894db 0x1aca538c5570f19) (w 0x15fc5094a738aae 0xb0406a8a549427 0x29de252874e94eb 0x862537ca6f0dd5))) (q (q (w 0x29ee5138a79835a 0x29f62bf84a70999 0x29fe1dd83c105bd 0x2a06014802f0431) (w 0x2a0e2bd83231261 0xe4424c4a858e6a 0x86402981e8950f 0x72c0e2818314b6)) (q (w 0x296e26b8526838b 0xefc2764a898446 0x13ac29944ed85aa 0x122419786149517) (w 0x2a3603c82168c2b 0x2a3e249882d0ffd 0xb7a548c32f08a5 0x8743f243c38786))))) (q (q (q (q (w 0x207628a881c8fcb 0x74c549c32309fd 0x13cc2664a958af2 0xc1400383ec952f) (w 0xed4050837c860b 0x2a6e14b89229533 0x2036252880d0d1d 0x97254ec31f09fd)) (q (w 0x1536131854d01ba 0xa2254fc2850435 0x14c10a4aa184c6 0xa2406a825c9547) (w 0x2a8c10c425d851e 0x2a9616988fc9547 0x2a9e1d983c51489 0xf444e686690a91))) (q (q (w 0x73c0e482188cd3 0x28ce1698a329553 0x2aae16983410fbd 0x111a556c4f714ad) (w 0x1d0a557c2d705ba 0x1d2558c7510722 0x2543a14ab3809e 0x2ade21588ce956b)) (q (w 0x2ae616982d9088d 0x255255dc40f10ed 0x12ec28f441d883a 0x24c625c89308a3f) (w 0x290a392c00f0e49 0x123c52443af875e 0x273624389cc92ab 0x19f2521c11714d5)))) (q (q (q (w 0x12444a0467d8912 0x258e24789629283 0x1fca4d4c48f1351 0x5c45114485890a) (w 0x195e16c86569447 0x2a0a2ebc16d0bad 0x60c5564a49911a 0x251e169894694d7)) (q (w 0x652348c4870d21 0x12c4439419582d6 0x2546247895090e7 0x273a33dc4910cf5) (w 0x120c52549cf890e 0x284e2c08a129497 0x23e2541c483150d 0x121c43348f98912))) (q (q (w 0x165c2d6809690cf 0x16b63b18a50812f 0x1c9a483c029120d 0x12942614a518352) (w 0xcc2648802950f 0x1a541c986e4955b 0x2a8c0f781e8957b 0xb4c44e4abf842a)) (q (w 0x2b0e26a8a569583 0x2b1625c84bb0a65 0x1402563c37509a5 0x6ac5244ac19582) (w 0x2b2e55583089593 0x13fe26688bf09fd 0x219a273c6f909cd 0xe543c146f994de))))))) (q (q (q (q (q (q (w 0x98c14548678d52 0x135c3ea48bf8af6 0x3c5024acd8f9a 0x340078630959f) (w 0x134a568c7c90012 0x27343c94a5994b2 0x1e72569c7b70f42 0xcbc2884ad58aae)) (q (w 0x2b66069814495af 0xb02193c3270075 0x2b6e00580d303ce 0x236a56ec3d10a85) (w 0x155c3e24adf88f2 0x155c5274ae18f92 0x24006800f0c62 0x3c0bc4ae395c2))) (q (q (w 0x2b9625b8009001a 0x5ca573c24d0e49 0xe543c64ae9801e 0x155c3e84aeb8d66) (w 0x5b4024898495db 0x3be077826a95df 0x2732578c5570ea9 0xc7c4d74af381fa)) (q (w 0x127c4cd49af89fa 0x2bde26b856e95eb 0x85a57cc0f90b3d 0x9341604afb846a) (w 0x2bfe018828e95fb 0x95c282802f0515 0x2c0e573828a9603 0x182a582c02f034a)))) (q (q (q (w 0x77410a4b079342 0x2c2e0d58a7c9613 0x2c360158029051d 0xa2a57ec13b15f9) (w 0x2c3e12a82c101a6 0xa2a560cac114ad 0x6ac1444b11822a 0x2c560a087369627)) (q (w 0x2b921ecc2e907b1 0x1b2258bc2a50552 0x12443624b198916 0x3400786ba9637) (w 0x2c7636780090d9e 0x2c7e007800902e9 0x11d2590c24f0511 0x12943d3447589d6))) (q (q (w 0x1e0c19787a09647 0x42407d86c6964b 0x3c0048712964f 0x3f43ad4b29801a) (w 0x3f43a24b2b8d82 0x1d0a596cb270d7e 0x340084a6794ce 0x2ca63d88b288023)) (q (w 0x3400780090be9 0x3c5274b2f8f7a 0x286e50d858e949f 0x21a2598c3b70a71) (w 0x42413d48698922 0x80c02088a09667 0x10241334b35840e 0x4340888174966f))))) (q (q (q (q (w 0x44620484a8821b 0x28f2569c62915a5 0x8f251ec0530096 0x2ce605b80b3039a) (w 0x238a491c2991245 0x7cc05b48e38312 0x11740a74b3b83ea 0x2cfe2348608967b)) (q (w 0x2d0623584690c15 0xa3a59fc46b167d 0x2d160d78b43821e 0x24ba5a3c53d04b9) (w 0x2aa427f492f835a 0x4dc4214b49899a 0x2d2e04f88969087 0x1c1a4d5c0791355))) (q (q (w 0x195428647078132 0x2d3e2318498969b 0x8625a8c0a3042d 0xdf25a9c0a50352) (w 0x15ea5aac09b067a 0x68c54b4b5789d6 0x2a2c0f78a56952f 0x8cc117870a96b3)) (q (w 0x2d760c8827c96b7 0x8625afc437077d 0xe9c4a34b6180f2 0x84e0c8821296c7) (w 0x16425a7c3a1169d 0xe9c47e4b65820a 0x2da61cb8b0696cf 0x25c2401c02b1005)))) (q (q (q (w 0xe842944b6b886e 0x128421c8a7e96db 0x1f7c50c837c94ff 0x131c18684e89433) (w 0xd7416f4b6f8986 0x25c45b8c5371122 0x4045b24b73926a 0x128423c88de96cb)) (q (w 0x23c044859c96eb 0x2de61e2895696ef 0x14e2203c40716e1 0x146c4b34b718766) (w 0xf0a4b3c5370a72 0x2dee4b383c3877a 0xa245518a8113fd 0x2a125bec1ab1406))) (q (q (w 0x15225bfca4904c6 0x7a410a4b81894a 0x74c4934b839546 0x2e160ae814e924f) (w 0x14425c3c32906f5 0x2e26252868b0ca6 0x16845c5c64f16dd 0x255e2388956971b)) (q (w 0x2dd25b9c16316e5 0x296a5c7c3b502c2 0x9725c8c4d70e3a 0x26ac2874b938342) (w 0x2e561dd88de9357 0x2dd253fc16314fd 0x1bd223bc477077e 0xa6436f4b978aae)))))) (q (q (q (q (q (w 0x2e6e1e888ac9733 0x1eb249ec93d0495 0x2144d44b9d88c6 0x2e8617084d0973f) (w 0x4d24afc95f0fa5 0x8622cbc5970b72 0xb2c20c45b9814a 0x8641b24ba3858e)) (q (w 0x87403c819103fe 0x5bc063893c974b 0x29e60528a78927b 0xb125d3c2e106f5) (w 0x2eae14a8ba9844e 0x165a5d6c0a31175 0x86a5d7c08b0122 0xe443584bb1814a))) (q (q (w 0x9aa52fca5f0d46 0x17dc15b4bb3824e 0xe4c3c04bb58b56 0x126e24b849b08c6) (w 0xedc27b82390a71 0x7741168216976f 0x22c443286be9773 0x2e860c88ba090cb)) (q (w 0x56a5ddc70d0b2d 0x8625dec0fd012a 0x2c7a5dfc2310342 0x340a24b1f801a) (w 0x66442d4145801e 0x8dc11c872490b7 0x18a422684148473 0x11363f987ff1212)))) (q (q (q (w 0x1a72527c7c5149d 0xcfa5e0c6b50532 0x5cc144433f80b6 0x2f1623186a69787) (w 0x9725e3c3930d0d 0x12c42b6425d834e 0xa4c1474bc9896a 0x2f2e10382c50322)) (q (w 0x2f363c881090e8d 0x210a5e7c1310c01 0x16845a048438276 0x24007801097a3) (w 0x1400381468023 0x4f409c85f2828f 0x2f0e0bb8bc297a7 0x2f56302861b0749))) (q (q (w 0x248a48bc9170f59 0xe444994bd78446 0x2f6e0c88a1a97b3 0xcae229832b08a1) (w 0x1e2a228c2990ae5 0x2e6437b44538a2a 0x1d0c14c878e9733 0x275c14c8ad097bb)) (q (w 0x24007861297bf 0x1dc44044be1801a 0x2c25f1c7a30e1a 0x496092844300c6) (w 0x1cd25f2c3cd0c01 0x11525f3c57b117e 0x2c7a5f4c133066a 0x6645434beb83d6))))) (q (q (q (q (w 0x2fbe04a875897db 0x113250bca170ecd 0x24387444d81fa 0x2f825f8c00f001a) (w 0x1e945f84be18f82 0x46356801097e3 0x5240a7840d01e1 0x125c24d8bc4881b)) (q (w 0x2fce0418bc48937 0x2fd60ad80830d3d 0x2fde08a811702f1 0x1f425fcc13d08b5) (w 0x28744e34bfb91ea 0x1fc437849c785fa 0x12fc4e34b97972e 0x9760c2825c938f))) (q (q (w 0x1ef25fdcbfb0fa5 0x2b445738ae30fe2 0x1fc25fec24d17c2 0x1ad440386b114e6) (w 0x340048ae8900f 0x2ffe17e881a95d3 0x2532600c4ef14ad 0xbf4425853706aa)) (q (w 0x30164828a0c9807 0x23c6018841f11e1 0x206a5edcbdb0511 0xcc0d94c0780f2) (w 0x1f445768a409813 0x30361d088ca9817 0x133259ec05f1679 0x1f4a607c1a7039e)))) (q (q (q (w 0x204a5b6c6b516da 0xc8401d4c118aae 0xc9a058c0b1016e 0xb5c276432183aa) (w 0x13b62448a64864f 0x22fa532c48b17d1 0x35456d48bf854a 0x120e241891295b7)) (q (w 0x222a23fc47f169d 0x12c4273488b958a 0x244e0b6898489cf 0x2eea4c2c48d1779) (w 0x62c4b34b4f8ee2 0x2dee0c58b7a92cf 0x2a12523c491148d 0x122432f4a85911a))) (q (q (w 0x2dfe4468b7e8cbf 0x2a923fbc4910fed 0x122454842d785ae 0x121e24386689523) (w 0x2dea203cac5080d 0x48c0924669846e 0xcae244832a824b 0x1fc21ecc48d07b1)) (q (w 0x12263c5878914e2 0x12363e98c0b0f95 0x149a403c3a1100d 0x2bb42b84aa58a2a) (w 0x270c4834b7b8fa6 0x2eee0f78b1e920f 0x11225dec1eb03cd 0x100422d4be9926a))))))))) (q (q (q (q (q (q (q (q (w 0x305621c89709827 0x273460bc2e90f4d 0x145452d4c19882e 0x30765d1876e9837) (w 0x19c652d86710fe1 0x13fa60fc25502ed 0xc4dc4c218356 0x1fec47a8acc8007)) (q (w 0x2b06560888a9373 0x2fea611ca3b0a71 0xe7c30449b99372 0x2b040e48b82873f) (w 0x8c2e54c2594ae 0x184417740238986 0x309e1d08bc48b97 0xe660bd8399073d))) (q (q (w 0x30121cfc1851725 0xd825c9c2fd0766 0x9545884c0580d2 0x30ae0ee8b1e9853) (w 0x2db63e9851516d9 0x1a343f488071001 0x1d946088768900f 0x6845514c2d8ece)) (q (w 0x30c612c8b10985f 0x59a619c29f13d9 0x59e05c80b500be 0x1fc2101c2230405) (w 0x1b4c36886d50aae 0x26e42d5829f0cda 0x30de2be875c986b 0x30e612a81150ce5)))) (q (q (q (w 0x1a2261dc57f1869 0x118c3d386c9053e 0x30d43ff87670afa 0x30442fa4c359876) (w 0x23b44c44c118c1a 0x17c5c248ed911e 0x19b44578b970bda 0x201c3ff845d0b56)) (q (w 0x23b608588ec970b 0x30d44768b851821 0x2e162c087a891db 0x23b64768b97915e) (w 0x2eb45dc8bfd0581 0xe0c04c8489119a 0x200440384950cda 0x26e2244c1e30b56))) (q (q (w 0x1224608888f0526 0x12265cb8c3511da 0x1222403cb0714b5 0x23b661684898afe) (w 0x2c1e14880dd0e4d 0x122447688af186d 0x23b602f80b68913 0x26225cbc54f0521)) (q (w 0x5740a44bad822a 0x26c1948a2c97fb 0x12943c788fb0a1a 0x2db402f851517b2) (w 0x1a2c32c86530dee 0x1f3c2bf87d50b56 0x28b639e87d30446 0xb0414981d717b5))))) (q (q (q (q (w 0x9542d585f7104a 0x1cf41118a2d0c62 0x1cf6244876b0fa6 0x26445d8bb915a1) (w 0x18cc0f1847f0d6a 0x1f4c37b8afd0b56 0x28b639e81e30912 0x28b45b6c5810f59)) (q (w 0x45406f4a2d8912 0x113c1e883c90f3e 0x2b4419487d501d2 0x2ee45df837d0afe) (w 0x1ad41c1878f0142 0x118c23f89371506 0x18c412a87d30dee 0x1fcc31785ab0c66))) (q (q (w 0x1cf42448a2d16da 0xa8626d82a0889f 0x113e244844f0ed5 0x122439ec13b0ded) (w 0x28b6244876b089e 0x28b431881370ded 0x154a227c44f0912 0x113c3b54a2d966e)) (q (w 0xba43c6444f8912 0x1374065872a8913 0x155c2b685450a86 0x199c329834908d2) (w 0x1a3434587ff0cda 0x1dc413685ab094a 0x22bc3d587a70f46 0xea403b43498afe)))) (q (q (q (w 0x1cae02d89a280ef 0xc1a4d1c09915f5 0xf445c043079386 0x105c24487cc95a3) (w 0xa745d44489939a 0x2cde1198c2e95f7 0xb4c16d835511b1 0x8525b6c94d06f2)) (q (w 0x1d725c0c2330342 0xd261a48ba9915e 0xb345e84bd98b02 0x261c14e816f061e) (w 0x155c47a88ad0ada 0x19b45e4868d0cce 0x116c1e487690b56 0x1ffe40087ff08ba))) (q (q (w 0x13542b685570ed1 0x19b41c187ff1362 0xd245ec85ab1002 0x21f450847ff889e) (w 0xd242be87fe90fb 0x62c11d8ac48693 0x22cc1bc47ff830e 0x22bc2f686e89423)) (q (w 0x50c30e4bd98692 0x1b8209fc13f0282 0x4e4370461d827a 0x2f6409f861d0e02) (w 0x1f9431d41398692 0x1640288592827f 0x1f965168b108693 0x2b5a516c33908b5)))))) (q (q (q (q (q (w 0xedc1bf4bd9894a 0x2f961ea8be497b7 0x245a5aac3b716a9 0xa428e49178272) (w 0x142be85810e4e 0x237a608c1a9000e 0x123c3ad4c2d8672 0x10b4617c581091f)) (q (w 0x30de43b8c35905a 0x30ee24584910f01 0x30de416842d186d 0xdea61ec1cb0485) (w 0x19d261fc339144a 0x1fc4252851513f6 0x1f143e08ae109ae 0x236c43687c90f7a))) (q (q (w 0xe9c61f4675905a 0x15f461b80070cea 0x45c17f882d0856 0x29428e4675985e) (w 0x1433a886d8352 0x27ee24887868ceb 0x19c261fc8db1059 0x1e2c53885150446)) (q (w 0x12443c446718922 0x221433888749883 0x19d45288c41186e 0x15f46178117000e) (w 0x19d6248878a8ce3 0x86410d81cb1855 0x19c62c086709857 0xce44f987ff187d)))) (q (q (q (w 0x30bc48d83b31822 0x2fbc10347ff905a 0xa7c16285f70bb6 0x6945318569043a) (w 0x221400387270322 0x10bc58d8c370afa 0x20b44fd8117187e 0x19c43ff8875185e)) (q (w 0x27e22edcc110b02 0x6bc310830307ca 0x21dc2edcc2f0bb6 0x1ffe24587a68ce3) (w 0x19c408b8b9711b9 0x21d40158a1e90eb 0xfc4338811711ba 0x30ec504800711ba))) (q (q (w 0xfc633881170bb6 0xfc4338c48b0f49 0x20e43d443f18bb6 0x20e600389fc8bb7) (w 0xa3243ac007120d 0x28342a884d1152a 0x2aec2bf875a920f 0x298e245870e93fb)) (q (w 0xde255dc48b0f51 0x20b4212841f109e 0x107c41b88da9637 0x4545318671105a) (w 0x236a5cbcc3b07e2 0x30ec3388b97074e 0x2e5e2be89fd105a 0x231a608c0f102a1))))) (q (q (q (q (w 0x30de1d3884f07be 0x154c216842504cd 0x20b412c83e91862 0x19cc19d897284cf) (w 0xf7e1ef854f05be 0x1f5c14f848b0bb5 0x2c641be80a30136 0x10b4217833b1102)) (q (w 0x99c53183df118e 0x2aec3388c37038e 0x2e5c21583f10ffe 0x30ec2be89fd105a) (w 0x1fa42b642678afa 0x1eaa1efc4d70d0a 0x1ffc44a854f8916 0xf7c4ba45db9576))) (q (q (w 0x1f1457087c907bf 0x1e32342c7bd0f82 0xf2450a48c78922 0xf7e2ab83de92e7) (w 0xa4414981910989 0x1442e780d90516 0xde4170841b08b6 0x236c19c837d1636)) (q (w 0x2012262c3f1105a 0x129444a8975932a 0x13144cac7c515c2 0x145448a44c589ae) (w 0x213c48ac4d715c2 0x20b421284c50706 0x1f22262c5810ed6 0x131424e88cf132a)))) (q (q (q (w 0x15c2262c82d0856 0xa441498191101e 0x1442e780d90516 0x2c6c170841b1376) (w 0x236c19c837d06f2 0x233c42783f1105a 0x1f4c57687d1094a 0x10ac21284c50f82)) (q (w 0x16043b244c5905a 0x13166178267098a 0x201444a83690eb1 0x231c4428557094a) (w 0x99c2628c410cea 0x298a1b4cc350b02 0xfc441b8423022a 0x2012262cc3b10ee))) (q (q (w 0x25cc26282e1094a 0x155c2b6866d0cc6 0x20b421288db109e 0x153c3388c3b10ee) (w 0x2aec13387ff09ae 0x10b4440426786d2 0x20b41b4887704ce 0x237c4fa8af484cf)) (q (w 0x20b41d9894710e2 0x25dc467436990ee 0xecc4a388710942 0x99c1b48877105a) (w 0x1a6425c89b086d3 0x253c25c86da898b 0xbd446c835d0ceb 0x83c612469996da))))))) (q (q (q (q (q (q (w 0x173c06c86730522 0x106c28d89bb00a2 0x23ac1be8b1b11b2 0x19d426282db08de) (w 0xecc1f8842d0856 0x16041b48267105a 0x203e0a881648db7 0x298c07888cd0136)) (q (w 0x12841f8825904a2 0x23845204837905a 0x91441b854f0aae 0x2b0241bcb19053e) (w 0x19cc14881a1041e 0xd7c1be8b1b106e 0x236428d835d06aa 0x109421588db1102))) (q (q (w 0x20b41d9842d085e 0x19c43ff836904ce 0x14c2133c6db07e2 0x28021b4c4b90976) (w 0x12443ac46db822a 0x30ec2c08267106f 0x27ec46d426784ce 0x2216617887690e3)) (q (w 0x129c0bc8bf712b5 0x300c0568b92912b 0x205c34d8a0d0356 0x236c4698339112a) (w 0xdfc02a842d0856 0x20b450e884b05fa 0x221413384bf07e2 0x225624886e480ab)))) (q (q (q (w 0x1af2463c29f1049 0x20da35ec3e50836 0x30ec02a88378b02 0x236c428405580aa) (w 0x20b41d983b913f6 0x127c02a48e180aa 0x12445e9495b905a 0x206422d8c3b112a)) (q (w 0x23bc21684250d7a 0x154133882d12b6 0x30ec4fd885111c2 0x154416849d07e2) (w 0x12fc50e88da87e3 0x1541f883a704ce 0x97202ac885105a 0xce446d425d924e))) (q (q (w 0x155c07d87ec84cf 0x1da43b586c11162 0x1e42c080550e7e 0x20dc1be845b025e) (w 0xda413383790836 0x20b4217842d106e 0x1e40978154874f 0x15cc1be845b0cf2)) (q (w 0x1f54133829b01f6 0x1f1436a8acd0ea6 0x10b441b80550fa2 0x20120aac82d085e) (w 0x12942ab837905c2 0x1d943b5876704ce 0x271c0aa85810ec6 0xe9c21684a7106e))))) (q (q (q (q (w 0x115c4da4155905a 0x1604247883702aa 0x99e427882c82ab 0x1ef43e089150f91) (w 0x10b421289c704ce 0x20b41d98383094e 0x160441b8155091e 0xd544e4853682ab)) (q (w 0x212c5068bff1296 0x154245874684cf 0x12c40cc8912874f 0x1304263850b0092) (w 0xb8428984df0a1a 0x1ffc5b688d9094a 0x19b4321865104ce 0x10ac58c829b0ae2))) (q (q (w 0x154416842f084a 0xe9c3388c3b10ee 0x5542a788810aae 0x25d42ed4055894e) (w 0x129455d85571876 0x1544e3854f0ffe 0x5544408c3b10ee 0x269c5204055894e)) (q (w 0x190c33187e90986 0x129429286590cb6 0x271c28a87ff09ae 0x1541c183b31576) (w 0x30ec43b882d094e 0x153c4408557074e 0x87410a405582aa 0xe9e245875c84cf)))) (q (q (q (w 0x21dc416842d00a9 0x5562be805582aa 0xe9a1f8c3550fd5 0x55402a83a78afe) (w 0x20b4237887080ab 0xda455b415580aa 0x122e25389c688af 0x11bc22e868511b5)) (q (w 0x122c416842d00aa 0x554416842d08ae 0x1520aac57d00aa 0x30bc0aa882d093a) (w 0x212c1a9894a82ab 0x20b41d9869908af 0x19c461d887700aa 0xf7c3ff446f82aa))) (q (q (w 0x129c2378abb138e 0x30ec2a7888108ba 0xe9c0aa805510ee 0x55443b842d02aa) (w 0x66441a4055905a 0x13fa0aac7510f96 0x1d20bec17302fa 0x1d605980b903e2)) (q (w 0x22320aac1550e71 0xac60c681870562 0x143a1d3c4eb1305 0x70c53543df8a2a) (w 0x11d427584cd08df 0x122e0f189e088eb 0xb7a247c3410701 0x1542d544918f82)))))) (q (q (q (q (q (w 0x149655f8536893b 0x153e3a680fb0d9d 0x16ae54880550fe9 0x17722edc45d151d) (w 0x1ff22eec0550332 0x14543da464386b2 0x1e041c887a88ca3 0x198e19788fa8cb7)) (q (w 0xb12338c2350431 0x66434e468590ca 0x60c60046998d5e 0x4dc0ba87368d7b) (w 0x6b426947398276 0xcbc1b943038606 0x4dc2f947eb80aa 0x78c0ba47ed8276))) (q (q (w 0x1f2c0cc87508feb 0x1ffe042869e8ffb 0x248a346c0550d19 0x15447b480580aa) (w 0x107620e828a9033 0x5d2416ca710f1d 0x20de1488a43022a 0x56a0abc05502ad)) (q (w 0x154209415b80aa 0x125e02a84968827 0x20aa0acc05502b1 0x15424c482b80aa) (w 0x105e02a84168933 0x105220cc0550831 0x15422a441580aa 0x20c602a883088ab)))) (q (q (q (w 0xdc21b7c05506dd 0x1541b6437180aa 0xdce02a837286db 0x221a3fcc0550ff1) (w 0x154198485180aa 0x21c602a88f48663 0x202a413c055104d 0x154390480b80aa)) (q (w 0x163e02a858e8e43 0x1fca345c0550d15 0x15434747f380aa 0x21de02a89088d1f) (w 0xd921e9c05507a5 0x154178436580aa 0x200602a880085e3 0x203240ec0551039))) (q (q (w 0x1544c3480d80aa 0x221602a8a9a9103 0x204a443c055126d 0x1544c8481380aa) (w 0x238602a8a66912b 0x24ca341c0550d05 0x1545c448ef80aa 0x23de02a8a1a91eb)) (q (w 0x2e9242dc05510b5 0x1545d1490980aa 0x242e02a890a922b 0x2f5a226c0550899) (w 0x154397492380aa 0x249e02a89b88e5f 0x2fea344c0550d11 0x154340493380aa))))) (q (q (q (q (w 0x24de02a8c188d03 0x126a4a5c05517e9 0x1543fd449b80aa 0x256e02a8c1c8ff7) (w 0x2ed209cc0550271 0x154244497380aa 0x113e02a844e8913 0x148a24ac0550929)) (q (w 0x15440f452380aa 0x15602a8916903f 0x298248bc73516ad 0xd5431549758052) (w 0x18ae1d98537123e 0x105a4bbc21706c9 0xda461649878c52 0x264621683b31336))) (q (q (w 0x2bfa20ec41d0aa5 0x269e1bf89958066 0x6d24dac21906c9 0x200c10b49b98056) (w 0x20c3524803842a 0x27ee0c88b6e93eb 0x56a4fec08502b5 0x7740fb4a018106)) (q (w 0x13ac2378a7c942b 0x286e5be836488df 0x7ac4ba84a714b1 0x29860d58a0316fa) (w 0x298e0d7830113f1 0xdfa533c8e31705 0x16043b44a718136 0x93e1278b109537)))) (q (q (q (w 0x196424c834f0a51 0xdc21a7c3970c66 0x146c6024ab7812a 0xe1423084989577) (w 0x28560358a14957f 0xe7a570c22b0d65 0x21143f74af58396 0xa945508b5695ff)) (q (w 0x14005811a9543 0xfdc06486009623 0xff405e86009633 0x7c0dc88a087fb) (w 0x81c10280c1008a 0x17142d4815b02b2 0x2c6e1f38900840b 0x2e2649f81f30635))) (q (q (w 0xb12273c1c109cd 0x55a5c9c5fd040a 0x2f607a811f017a 0x2e5e2fe85a91795) (w 0x1bd25d1c5c50b1d 0x17c45994ba593d2 0xc96192803a976b 0x2cca5e5c8af0f55)) (q (w 0x1f8a5e9c5bf0b46 0x28c0bb4225844a 0x84444c47e39762 0xdf403b805c97af) (w 0x6a412a817280ef 0x134a5fac28f0516 0xcc44c4bfb8356 0x30161e888189803)))))))) (q (q (q (q (q (q (q (w 0x115260cc629139d 0x81c1b24c1d87a2 0x340048ace984b 0x30b619d805c959f) (w 0xabe15782ad163d 0x2572617c21506c9 0x20c0ac495d893a 0x1d9442d873e986b)) (q (w 0x30ee1e88418986f 0x257261fc12f10ed 0x1e43fc4c418526 0xcc002848e9887) (w 0x199c346448f933e 0x214e07d8852988b 0x311e295849d0cb1 0xc5649583150995))) (q (q (w 0x1052624c2230f15 0x18a43f94c4b81fa 0x313e6228548989b 0x21da628c6290831) (w 0x88c4ae4c538212 0x315e197836e98ab 0x2f3a2a3c5470d15 0x119c232845514ca)) (q (w 0x23e417582e30c5a 0xb8e197867b0d16 0x18b625a84af1101 0x29960b681710a21) (w 0x19ec31682c705c5 0x1a2c3298a6507a2 0x211c34742e3865e 0x29961db85368c5b)))) (q (q (q (w 0x3052473c8e70d1d 0x4b216bc2d713a6 0x125a01cc039021e 0x3cc43b412d88c6) (w 0x1e5c4f44bcf825e 0x316610e8804982b 0x1d6c2c088af0f21 0x1b1c60acc150f26)) (q (w 0x6140c4823c98b7 0x317e32a868e98bb 0x852630c90904f5 0x1a3a4dcc2171372) (w 0x16043c84c638c8e 0x2dd60af8b7498cb 0x2574373829718b5 0x37412d4c5b8e8a))) (q (q (w 0x9ec061859a98cf 0x163c11485f104ee 0x4b46324c6992ba 0x17843ad84410f26) (w 0x18cc3a282970d8e 0xb844064c6b893a 0x31be0d68bb098db 0x1a9413d8c151659)) (q (w 0x163c11585f10dce 0x31ae3a28c6b12ba 0x3032638c39b0fdd 0x31c45e84c0d8456) (w 0x1b1c4428229151e 0x1b9c60686a5182a 0x1d143b787090f2a 0x4d2442c6590c66))))) (q (q (q (q (w 0x6c06389d1007e 0x2cb40ad827910ee 0x1b1c14b817b0b76 0x1d143b787090f2a) (w 0x17c43f985a718d6 0x1b9a635c2290b1e 0x31ac4a14c15982a 0x17dc3a28c150d8e)) (q (w 0x1b1c5ba86e69287 0x232c2f082970706 0x250c352822b058a 0x19642fb87970e8a) (w 0x221624e88850f26 0x86429c8375099d 0x2d6c27781a3099f 0x6fc4b549438e16))) (q (q (w 0x295c10e885292d7 0x85a429c1910312 0x250c18d81dd06ea 0x1e7c27584cb16b6) (w 0xab442986c69287 0x13342bd89831286 0xdf2156c79f09d6 0x295c429c9b11392)) (q (w 0x1cd420481891166 0x1d143ad82ad1306 0x1e7c27584cd0f2e 0x1d12156c8850f36) (w 0x210c160440998b2 0x17c413b86e7048a 0x1d6c2f0856f0cf2 0x85c015856b0e8a)))) (q (q (q (w 0xc5233cc2150322 0x135429c84cb06ea 0x22143cd82170cf2 0xb5a33cc74518b2) (w 0x127440a42d782be 0x17862b585e10e6b 0x102440aca5709aa 0xab456a867903ba)) (q (w 0xab6442879b0eb6 0x1e6c3ad81dd1029 0x60c52b4409910a 0x1e6c20489b91006) (w 0xab43a28c59110a 0x193c1378b6e8813 0x199c14a85a10a8a 0x1a3c346895d0c8e))) (q (q (w 0x1e643848795094a 0x26e240ac21d0cf3 0x210e442879b14d6 0x1514484827502b5) (w 0x171432386670986 0x163c347868d09aa 0x77452b8679094a 0x1e743a288151086)) (q (w 0x1e64442879b0eb6 0x1026204879f055a 0x221c3bf83b30f25 0x1684305838305ca) (w 0x144c2c285170a6e 0x1304261850d032e 0x1a3c26a86470caa 0x75c0ee8a57094a)))))) (q (q (q (q (q (w 0x1c243ca875b1086 0x22143cd87450ede 0x155c3cf855b0f32 0x142c577850c8cf3) (w 0x257432a82950b0e 0x19e410e84a50d1e 0x1e5415687990812 0x129c0fc879d0e8a)) (q (w 0xf144008792855b 0x10261c188850f36 0x1dfc2c0832f0f21 0x1024352808706de) (w 0x1d6c3bf87f30c2e 0xdbe1c182ad0e5a 0x31941d984630f25 0x1e4c1c1875b110e))) (q (q (w 0x22143cd836f0766 0x102656a85e086df 0x1e7a043c0871725 0x13542048bed10d6) (w 0x1cb43ce88850e8a 0x1786156868f0c8e 0x87462d80870d49 0x1dfc2c785e10a72)) (q (w 0x1e6c3b787090f2a 0xdbc156872d110a 0x15945ab899a810f 0x1e7c149823b030a) (w 0x1d14402895d18b6 0x14c40f98087055a 0x22143cd8539043a 0x253c4d882d906de)))) (q (q (q (w 0x21e1b788850f36 0x10221b7c9c906fd 0x21c275879f09aa 0x2fb2204c8850f36) (w 0x21c26a879d18c6 0x1cb420487990e8a 0xcbc4734087855a 0x10265d18158855b)) (q (w 0x21e3ad857f010d 0x1d0c1e8832f08a9 0x285c10345658e8e 0x19e6316867c8bc3) (w 0x19f62fb866d11fd 0x1cb61c683870c15 0xba43a2c9870fe5 0x6f400a88a0902b))) (q (q (w 0x56c09082c5017a 0x6f62ab8682817b 0xdf41bf831711a5 0x210e2528880862f) (w 0xa2c15282931265 0x21ae3e08ae717c2 0x9fc5bf8c450919 0x21ac0ee82c1048a)) (q (w 0x21ae0d581a10afe 0x221609b813b0c25 0x21ae0d4886b0de6 0x8744ae48a1851e) (w 0x23fe149821511cf 0x242643581e31142 0x23fe450886b11fd 0x1a343e586671815))))) (q (q (q (q (w 0x1f0461584a7144e 0x954309824d048a 0x227c3e988a11212 0x77447f490990d6) (w 0x228448482a917c2 0xa9c5f048a1849a 0x228414848ff8546 0x17dc05e486b90d6)) (q (w 0x21dc01f85b50b4e 0x1de43fc87f3093a 0x3cc450c7bf0e36 0x23fc369886b0526) (w 0x242607987f891ff 0x14456c494380f2 0x30ac4ba82c1110a 0xa0414187c10b02))) (q (q (w 0x23fc0ee818910d6 0xa1461f82c08507 0x221643580f30436 0x2643c5890b0d61) (w 0x2c3c30988850146 0x21ac4ba828301e6 0x1b4c14f88a0910b 0xa244ff810f1143)) (q (w 0xa0c0f187d301e6 0x228247fc88510d6 0x23fc0d486130216 0x21ac0f187d301e6) (w 0x2aa442b410b910a 0x7741448ae7049a 0x1f044ba802f0052 0x2286085828310d6)))) (q (q (q (w 0x129444083d11709 0x6ac56487cb0aaa 0x21ac45089ff0512 0x15fc3e8810b0506) (w 0x45408b86128217 0xa0c085879a8507 0x78c442410b90d6 0x28418b410b8216)) (q (w 0x15561da84a1076a 0x105a435cc5f0a21 0x1daa442c9cf179a 0x10fc51b48a18532) (w 0x1bb410248ff876a 0x16a4103816b0dc6 0x27a410e858f12ba 0xdf42aa836500f2))) (q (q (w 0x1d4a102c8ff076a 0x24742c745559352 0x247611989ee91ff 0x142a4bac31d078d) (w 0x16324c3c2c9059a 0x8ac517458d86a2 0x285e04a837293d3 0x46a51bc7dd080d)) (q (w 0x2a8a564c42d0882 0x93412b8857039e 0x219a56ac2850502 0x17042d2852b14be) (w 0x42c53e84d502b6 0x3cc5be8917043a 0x169604c80a300f2 0x95c42b832309f9))))))) (q (q (q (q (q (q (w 0x17061408323849a 0x854117888d0e49 0x95c56a85a50b82 0x78c1428281049a) (w 0x170611787248b4b 0x219e1268b81042a 0x1c94191842d14c1 0x2234433824d04ae)) (q (w 0x2b5414281e30502 0x86a2d2c0a30b4a 0x2b443bf4a5f8576 0x29863c0878d0f12) (w 0x1e8256ac4a50f65 0x121e3db8793090e 0x298256cc2231195 0x291c34686671132))) (q (q (w 0x3cc12284a709a6 0xc408b8b0d050a 0xa0460f82570b02 0x2d6c52f836496b7) (w 0x307c1408b0d050a 0x2dd64ac88de96b7 0x2aca5c2c2e91875 0x7b40f34ab386ae)) (q (w 0x78c43341ed816a 0x25fc221811a9747 0x1fe419d8a4497c3 0x19a40fb852f1576) (w 0xb64034851b08f6 0x3cc12a8be11592 0x13dc39281e1000a 0x22345d1836510ae)))) (q (q (q (w 0xa0412b858116b6 0x2912034c24d050a 0x19a43fc8079185a 0x140798be105b2) (w 0xaf40348065111a 0x13dc39281e106ca 0x93412a825710ae 0x2d6c140888d1746)) (q (w 0x2b542434065850a 0x24dc3c040698f6e 0x2d6c0f18a9e83c3 0xd940fbcb5b0b4a) (w 0x291c5478782890f 0x121c079845d0b4b 0x49c20580f08cd3 0x93412a8151029e))) (q (q (w 0x17c52287f8926f 0x121c079813b126e 0x1692334cb5b0cd2 0x3cc334858114de) (w 0x9545644487890e 0x121e2438b5b000a 0x59a2d2c4a71419 0x145648be10756)) (q (w 0x46a0b3c88d0226 0x22340028167024a 0x20c55286b08237 0x196408d88c50ff2) (w 0xc8c0e781d5093a 0x13545ad80f304aa 0xd94126828110ae 0x1940fb848704ae))))) (q (q (q (q (w 0xf4435340659286 0x27d420c80830d66 0x46e3f987f90c52 0x18402e833b17c1) (w 0xaec15e82e10236 0x16942c084d30e4a 0x129c4a1806509e6 0x1414280f304aa)) (q (w 0x215c446848716b6 0xd94126828104ae 0xaac557406183ee 0x1fa43464065911a) (w 0xed43c382de8237 0x17140ab41258782 0x62c5af8b8882cf 0x7de18784e683ab))) (q (q (w 0x232c12bc26706c9 0x15845ab426795b2 0x158420e4281854a 0x105a191c2a504a2) (w 0x235414743ab81fe 0x15c43d83488783 0x107620f8a3e8693 0x121e52981a11705)) (q (w 0xd461c0835106fd 0x139e4988821135d 0x13ce0d98c091191 0x108a030c061051d) (w 0x19a617e83e9022a 0xa22464c89105bd 0x13dc29c406180c2 0x694154806091ab)))) (q (q (q (w 0x24c625d8bba834b 0x1d9a49bca7110dd 0xeec09249438446 0xeee0038c38824b) (w 0x81236dc0070db5 0x2b1451b420582c6 0x23661b488d8935f 0xd224b5c4b112d5)) (q (w 0x1449b434980a2 0x27d61658b18926f 0x2f92442c40f1109 0x241c4804a378596) (w 0x1076018841c920f 0x245a09cc56b0271 0x141a449178312 0x241e17e89068693))) (q (q (w 0x26a2493c56b124d 0xd922cbc597007e 0xbe416f4a53812a 0x2abe1aa8340953f) (w 0x27ca55dc21d16c1 0x7bc4454ac98762 0xdc460b87909633 0x15345244b5b98ae)) (q (w 0x1b2407d87468a9b 0x1ae03581509493 0x2d7e360829f0ed5 0x6c60d881c30d79) (w 0x27964f281cf13dd 0x2d86003800b0151 0x1e843c186510559 0x2286450873e9707)))))) (q (q (q (q (q (w 0x2e8e3a882990fa5 0x159a5ddc0950f15 0x8cc2e04be180f2 0x2f9617484128b83) (w 0x53a3f1c7e30435 0xe442294c0980da 0x1922605c52b0a4e 0x5740134c158bfe)) (q (w 0x236260bc0b7016a 0x215420c4c2b8856 0xda416b485584fa 0x30e601f80bc985b) (w 0x235261dc3910ecd 0xe2c5a048d58466 0x236a61fc4970fde 0x31344e6495992b2))) (q (q (w 0x30c42bb8552988b 0x19a40e387e504b2 0x14621f4c25907d2 0x136c26c87230efa) (w 0x14ac29484b109ae 0x1d0c4a0869c8a33 0x21dc3f981090b4e 0x15de14b86c88a57)) (q (w 0x2e4a3f2c62d16b5 0x1c6c3df8779118a 0x14140e984d096b7 0x19542854505834e) (w 0x31664d486de9863 0x1f2a62dc3951291 0x1e6c3e887a915a2 0x7c4059823e98cb)))) (q (q (q (w 0x8e01184c0847f 0x2002534c00714d1 0x3fc40a4abd957a 0x31c614f86b698d7) (w 0xd1e1a3834d0a15 0x6e60e081b90985 0x2a2e545835b0635 0xff2639c4a50ec9)) (q (w 0x193c2744c758622 0x31de30b837289d3 0x180263cc19111fd 0xf3c56b804505da) (w 0xdcc1a3830b07ae 0x315c47c84a51522 0x1a3c32a8847065e 0x2d0a1a3c7f30c5e))) (q (q (w 0xe4c40046018556 0xed40b089349687 0x1f8626a87e0926b 0x1acc63dc0831725) (w 0x88463d4c7d8ef6 0x74412682b898f7 0xd4148828f006e 0x1a2614f868883a3)) (q (w 0x23ea63fc8010f69 0x7b2640c7b515aa 0xc41e041ed977a 0xa4c4ca4bbd86f6) (w 0x32162ab85449907 0x2532531c57f14c5 0xc7e16982f9063e 0x208448d44fd89fa))))) (q (q (q (q (w 0x142bc84bd0a02 0x12f60e98a630b02 0xb4c17c834113ed 0x146c1a042f9800a) (w 0x27de00289190a6e 0x257442287ef1415 0xd92505c3830fe6 0x239c4fb8a0b16a6)) (q (w 0xbe428082a50012 0x74c14984b90b02 0x160427e84bd14c6 0x18217cca6303a6) (w 0x12f600281a509ce 0xc7e25e831f09f5 0x6a40198351091d 0x125a247c061161a))) (q (q (w 0x9140348a01178a 0x1a6147828901e6 0x1ddc38b87bb18f5 0x2b743ca44bd8d5e) (w 0x12d425787a30f86 0x169c422806889cf 0x2aa431583650fe6 0x2aac28081cf0392)) (q (w 0x298c18f848f0afe 0x2c342c082f9000a 0x2e6c35a406985f2 0x23144ae42f98d4e) (w 0x77461e431f8526 0x2940d48bb10432 0x1f5218fc31f06ca 0x2262247c7cd1836)))) (q (q (q (w 0x160400280a5132a 0x1c2463d44fb863e 0x163c1b286a50ede 0x13ec345866509ce) (w 0xf0227ec57f0b02 0x12f21e0cbbd0052 0x31ec35344bd95a2 0x13f425e870d0ee2)) (q (w 0x1994273858f06ca 0x160453184fb0d16 0x1c7c63e44bd8afe 0x163c4618365097a) (w 0x13ec345866509ce 0x251225ec5810afe 0xc7e18f84bd048a 0x2b4a25ec0830d61))) (q (q (w 0x1eca27dc7f31002 0x1c4463d44fd8fde 0xe0c40086a90ee6 0x1a2c33284e70b1e) (w 0x16042bf831f0766 0x246455785308e13 0x160400283650e12 0xa42034c31f00d2)) (q (w 0x6a444c803114be 0x16040028069014a 0xa440e98ae680d3 0x257218fc4b9051e) (w 0x1ed2384c2931186 0x1b2a3cac7b913da 0x31fc3d987b91866 0xe0c1db83b51002)))))))))) (q (q (q (q (q (q (w 0x1e524a2c36500d2 0x1e563dc86cb053e 0x1de438d83fb10e5 0xa7c2b98c330ae2) (w 0x2a3c1a5849d0cda 0x11343d649ed9002 0x27b62c089ed0f3e 0x148c1cd86091205)) (q (w 0x1ae436186d308be 0xd2c4f686c90dae 0x139c3ca8801151e 0x1e562c0868b0cca) (w 0x1ecc368829f0a45 0x1e563ca87cf0f96 0x1f3c3e588c70da1 0xa7c6198b7a918f))) (q (q (w 0x17f4463849d0cda 0x2bcc36b49038b1e 0x27b63cf87d50f5a 0xb9c1a685590745) (w 0x88c40f8a890fe2 0x1b0c36a86d3139e 0x27b448186c90d8e 0x19643f986290156)) (q (w 0x1994273849d0cda 0x1a43ca84930d16 0x16042c785fd118e 0xd362bf836506c6) (w 0x22f45f481610d6d 0x2f521d1c069013e 0x2a3c173834b08be 0xe8c36589cf1002)))) (q (q (q (w 0x1b0c36a87f30c52 0x1b2436386cd0da2 0x160403480ab06c6 0x127433e43a38a42) (w 0xd2c10f8be28d6f 0x202c3fd83fb061e 0x1e84547880112ba 0x1ade35b83a28f2b)) (q (w 0x246c45e8aaf11b1 0x1a404f8581000a 0x1eb422687b88fe3 0xe8c3f886b70f3e) (w 0x15fc2c08945069a 0x1ee460c8484869b 0xe8e3cf87d50f5a 0x1bac5c9815d1259))) (q (q (w 0xf4460e841902a6 0x4b43b987110f6e 0x18bc422866509ce 0x1fcc2c7868b0c52) (w 0xedc1bf82e10652 0x27c1db8919006e 0x1e5220cc58100d2 0xb841d184191906)) (q (w 0x1a404f83b706fe 0x118c0de44198b02 0x1e443c988d90a26 0xb841d184190f3a) (w 0x27c2c088bd06fe 0xedc1a6857f06ca 0x163403a43a380d2 0xe8c0b1891b185a))))) (q (q (q (q (w 0xdc04f8005076e 0x8f203ac069069a 0x2e4102823f030e 0x2a7a1d1c3b502c6) (w 0xe401a89b70816 0x8fc11e81870386 0xdc1d1810f0172 0x26541a84039813e)) (q (w 0xa4c1e080050682 0x163c2fe821d058a 0x8fe034809f0b02 0x2462205cab31231) (w 0x2d4205806f0682 0x1401c815d047e 0x27c01b80750b02 0x311a01cc34d00d2))) (q (q (w 0x88c412881f0542 0x211413684fd18fe 0xe0c2c785fd0fe6 0xdc03a83a30072) (w 0x1a404f834d023a 0x141427d403986ca 0xe0c1db83b5153a 0x74407989c10b02)) (q (w 0xe4180809f035e 0x27c01c889700d2 0xa7c58e403980d2 0xa4c14489ed049a) (w 0x86410e8bb912ba 0x6a45df87f30c52 0x1604034809f0072 0xa8c14340758afe)))) (q (q (q (w 0x1e9208ecbeb15ce 0x4743cb87c5139e 0xdc44f803505c2 0x1fcc3148075021e) (w 0x2ec45df82191772 0x27c2c080390352 0x10ec40d403980d2 0xaac4ca8069013e)) (q (w 0xe4155888d0072 0xedc11c89f680eb 0x2484582824d16fe 0x1a42c08b0100c2) (w 0x27da08ec039034a 0x59a0e8c3b7046e 0x178c12480c701ee 0x163c1368c65131a))) (q (q (w 0x1e6c345866509ce 0x1b4c4ae82230e36 0x7442bf895d0446 0x47414982a50012) (w 0x1d41b281a50b02 0x129a004c0690072 0x298c00440f78afe 0x1fcc3148af28013)) (q (w 0x1e94367857f149e 0x240c6818b0f2e 0x1d401c81a50b02 0x18410e8c408013) (w 0xe400481a90432 0x1474004c069013e 0xe605280050352 0x163a034c3531231)))))) (q (q (q (q (w 0xd64034407598f6 0xd44032844280d3 0xae30080330056 0xd94032c94312b9) (w 0x1a7c04f89a6823b 0x1d7c400882b0706 0x243f988450ece 0x59c149811c82cf)) (q (w 0x270208ec0090072 0x22405e416789d6 0x1d5c37f8b2b0ff2 0x163c2fe87610d82) (w 0x169c2da802b0526 0x2401c83650fe6 0x8e64ee89be83a3 0x145fb89071071))) (q (q (w 0xe0211fc9bf035e 0xd044a683c7013e 0x14015844705b2 0x8fc4e084f10602) (w 0x3042015c1670472 0x240a3828d04a2 0x1a421b8239047e 0x59c54a865702ca)) (q (w 0xd5c5a58441000e 0xac46f87331232 0x270425c8301035e 0xac39988970052) (w 0x26fc25389c10972 0x1a60038a508057 0x169c3708b751295 0x1443641678fe6)))) (q (q (w 0x1d8c5958166835f 0x10b40d783650882 0x22aa0b3c42d0012 0x13dc279828f0052) (w 0xe401589191362 0x1b82014c16703a2 0xc8c0a380f10296 0xd5c4e181c70afe)) (q (w 0x10c447281690672 0x27cc48c897f086a 0xa408b88dd1412 0x59c015800706d2) (w 0x53 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949268501703615915835398),(4,963884132261617799),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(17,59485062437019639940397353020015870024),(18,109962371203209),(19,109412682498185),(20,9187564030580655317127),(21,1121523314701295751),(28,963884131993116807),(42,9150621008333282263137),(48,1121499123901980838),(50,131953878040623),(52,8929061901823173116039),(53,8117346601489736564881),(58,450396249775161361),(59,40047192331988312521137636160897663115),(67,14362787926),(75,1582191371073917348503010435743750),(83,68008497545424204245057670),(88,435805674616520401644369838214),(94,53174921293819926874419289000127938570),(115,64383048328715367900954771),(119,604178819028922218021706203282),(123,1859771),(133,1080966727188471920),(134,968367938397724810),(136,16645005554),(141,377),(142,8855446079358752972935),(146,1013426478417846350),(150,23623114843),(156,1035928528602734689),(159,23690879032),(162,68916815309192502525001883),(170,767595368392434672892147269682),(171,19193348118),(172,19193348110),(173,19193315342),(179,1121520016166412423),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(189,222108060024866),(190,74962256293718157952106630),(191,95117554827398),(192,99515601338502),(199,194621209362531),(202,31133529501154859706105866),(207,10847144912192706764806),(210,1121499123834757255),(215,932347389729431687),(216,8892371075109162901638),(217,1035923583082487942),(218,1035927981128999046),(220,1612345298024603689),(221,7302553858654636807934968194465862),(222,66528171884636),(226,102266997956777),(227,1884387),(234,1121528813870391469),(237,163830319898634),(240,846820508149536170097108508694),(242,102266259734699),(243,95669055742090),(244,102266125508746),(246,62870562857093628412641416),(251,4427691511731695591458),(257,1360149213027319846),(258,8412728721339046895761),(265,792729753094307879),(274,1360149213027319825),(288,8080610766820489085070),(292,168228903346194),(293,168232929878034),(295,968375087236817043),(299,93469628833838),(301,1089971177462849682),(302,8929264587446643253417),(307,1657418132501700688),(320,9187573055923462529205),(321,8855405529915917942896),(342,59379735453738),(343,9187505471138766872729),(344,136904567079064),(346,136351858475160),(347,175925618925585),(360,14794739153262386675778),(363,1085492869622636697),(369,63228026216527),(375,12027664488512367419398),(376,103375185313601849316196424),(377,12027736550504451858438),(380,916150590515426508145647042576),(381,1085494518957662409),(385,1040455773166362759),(386,65894353330339971014918343),(387,599232500292500697545736077446),(394,8560329705974331482318),(395,1026942225035681934),(397,1121528813870252208),(399,8597025012095827361942),(400,128103306305670),(401,9187573047676252905653),(402,92369178402950),(403,132506655137993),(405,57491443542417847953778846112267059206),(408,252231819058135054),(411,12175256455500821782538),(415,130305953980587),(419,2332732150294574988236856272109582),(420,7896138809287613046923),(423,1855545175393804336),(424,113813212414094),(434,1425454),(438,1504246261309063238),(439,7674777888649905578151),(440,1504246261309030414),(441,1504245711217672206),(460,279804675123404140096159760401),(463,8929061902373466005673),(467,9187564043226314358990),(469,1540278906014588953),(471,1121528814205788361),(472,1026937277300465809),(477,8486470650642897944723),(479,1085492869623087313),(480,7674777890849063100551),(481,1085492868750647441),(489,1504253408134668358),(492,465561775529117575924014466722377843097634),(493,113652309244507547402813512),(495,199019188535338),(500,1094492920844050579),(504,8892267504964062879800),(508,1666456668710273139),(510,16617236399593237087901235419493253126),(515,132505983910064),(516,213006),(518,54407565547911714012545164),(521,188022327492678),(522,188022327492630),(523,188022327394326),(526,15436669079),(537,125358755643545),(545,136904500150425),(551,9150666050926625734753),(552,206716307046455),(553,131955220652110),(554,1558295504352788506),(555,8523391177432659263695),(567,1121528813870080169),(569,1026942225773822109),(570,9187564043226314096814),(571,75264524628598619060306077),(573,123160135155868),(574,3023201),(575,1585329197751689233),(576,123159665131600),(577,193520556695625),(578,3506273),(579,68915634731086982579347628),(580,103372086837123639960854550),(581,69520134529876093897367686),(582,111834788989416825252872242),(583,111230326079604005322760240),(584,1080980472493310064),(586,7584096335),(587,23623114844),(588,193520556802128),(589,1585386929427447905),(590,413),(595,1982691),(596,136355885498580),(597,157236001693722),(606,1080943082922696719),(610,9150670554527931392200),(615,596757225156504630374375481510),(623,13208413748962376736809),(626,13282160193960348811304),(627,1666464917665529957),(628,15053083657681976754216),(630,1504252308690165830),(637,8929233057853083353110),(639,9150666051479267508390),(640,1117020816129196200),(641,16108069036),(652,111230325498569832390066224),(654,837765749099577482),(655,15906611372),(657,66528037576760),(658,8892267494516890919078),(661,927841588460838938),(675,63779392602162),(678,616566683599748890344946032807),(679,125906296438807),(682,10552627581334896435214),(690,856720401243530424248489656346),(691,1288082823433101326),(692,132506722082992),(699,981868287690743863),(711,432),(712,14351864145614343323654),(713,8486466158039661658246),(714,14499438098204019736582),(715,5800992002148020904250982935969798),(716,213311967002658),(717,4206308036808745959442),(718,14942159955973048975366),(719,15089733908562725388294),(720,224856839094306),(721,3449143),(722,1089998117846769830),(723,3514655),(724,3547439),(725,50583642431514),(726,102266662387880),(730,3514649),(731,3547417),(732,932341891634348167),(733,3318043),(734,3383583),(736,8892357563211104788655),(737,1117015865104793657),(738,3547423),(739,216060746072098),(740,220458792583202),(741,15052930516600733884422),(742,3187043),(743,824241204979908742),(744,3186983),(745,213858098962442),(747,2435177406953227894790),(748,3350827),(749,1810529),(750,463901001343385614),(752,91282754655808581957632014),(753,3186995),(756,3350835),(757,3383607),(758,86322065752154),(760,3547447),(761,927821796849270862),(762,1035908187906162790),(766,3547457),(767,3187015),(769,3219787),(770,14647165200672710262850),(771,3285329),(772,14942313105852063088706),(773,15052993570294320398402),(774,1089951383434608754),(777,1080944184179867760),(778,50033148420110),(779,3514703),(782,120409006760075),(783,127558852821031),(784,1040449725516931207),(785,3383639),(787,3449175),(788,3514711),(789,596756620472197869228625821872),(790,335),(791,3514715),(792,1116972981198831736),(795,13577312604388663763017),(796,64685206127272410331078795),(798,5839044663),(801,132505983885488),(802,3449191),(803,3481959),(808,131956428611680),(809,3416427),(810,3481963),(811,1013423729370775712),(813,8855419053355559501905),(814,1080987070167130256),(815,409871001766641678),(816,819734300642893839),(817,1630365194092503119),(818,3416435),(819,3449203),(820,8966158069548157690003),(821,114363102478407),(823,118211594076231),(824,1085463728604979342),(825,8486326530506415587462),(826,9150670554527931400392),(828,463920795237351503),(829,3357699279667998572614),(830,1855615551587426329),(832,7785554012),(833,7785513052),(834,1441288232415461424),(835,6510305360),(836,66528037625881),(837,416),(838,420),(839,424),(840,27808651550416138681237526),(841,202317723664464),(844,8486322008206566809616),(845,8892357587952868188320),(861,684627416971264024),(862,132506654736553),(877,8486488680436113793171),(892,554663029812921475432974958618),(894,819735405792378934),(896,102264380407942),(899,842269899086766219),(900,131953811898512),(901,963869287847886934),(903,981864992377716826),(905,1008886590141939808),(908,515045625559591137409573855375),(910,1693419988130267185),(912,544999334170427496),(914,1026919683100868776),(915,8929061901822569136274),(917,114363102224523),(918,123314603015258981840576578),(919,252231819058159630),(920,1121528813870399686),(922,66528238960696),(923,792729753094414482),(924,6899875013319594303622),(926,1116995522328092792),(930,5839044630),(1003,95667176218673),(1004,12322934001327489499206),(1005,196819561537603),(1006,15302631633),(1007,113813011112078),(1008,1612416773058781282),(1009,7637758287067730985106),(1010,8486484176278274039822),(1011,19260702768),(1012,3449209),(1013,1504252308622983182),(1014,7600900817820719300686),(1015,23623114832),(1017,428),(1018,842269349062525062),(1019,5301813265),(1020,180238),(1021,8121024568),(1022,8855473083357954695207),(1023,102264245706767),(1024,794704),(1025,8597218666330316988586),(1026,8120623152),(1027,500915750973237376465319074502365285990434),(1028,30226244885683271100596258),(1030,63228831383590),(1031,66496860624034254516519052),(1032,1040449725315760270),(1033,66528239034471),(1034,56630687948822),(1035,74962256293719262832951494),(1036,50583642456090),(1037,1026937277166174350),(1038,7584153680),(1039,544997684231667760),(1040,119860392173706),(1041,11142297321521979711530),(1042,175929444204591),(1043,30790016974870),(1044,108205613165563492789141574),(1046,1117025762320228430),(1047,9187564043226314367183),(1048,27649646672),(1049,8043712770668483002454),(1050,1396182408629731366),(1051,64986515114354248252702858),(1052,8929206034605582499975),(1053,1558298803491651610),(1054,8523422700980246069390),(1055,2028466291749516060052333485178886),(1056,1044962122311065775),(1057,63779392774226),(1058,3514721),(1059,3481935),(1060,436899747497394202),(1061,1040449725382910154),(1062,3481903),(1063,1026944424327389391),(1064,30789546983438),(1065,72846340857894143169798311),(1066,26297162157928486757777430),(1067,1121529363692978356),(1068,2547999),(1069,463901001410535438),(1070,1040432131183337622),(1071,21476352048),(1072,1121496924475826326),(1073,14315123807345938333762),(1074,136351656902713),(1075,596756014607177867081553363110),(1076,355825057190330382),(1077,6577274922),(1079,7674777888649368436870),(1080,8121114680),(1081,36573880323514957749043234),(1082,1089990971020664967),(1083,213014),(1084,1044962120432017583),(1085,1040432130981970062),(1086,599232500034115663481835536518),(1087,8892344067255361183910),(1088,63779392733266),(1089,13208413754460270542886),(1090,12618554831199376433222),(1091,6510313552),(1092,932347939015483531),(1093,9150670557827942449320),(1094,16711983288),(1095,842274297670213779),(1096,16174882992),(1097,8855446075509857976462),(1098,157233853972505),(1100,981898531508961418),(1101,113812742193233),(1102,15906472108),(1104,136351925583929),(1105,30225580672276283699380230),(1106,1693419988063002680),(1107,3088755),(1108,199025228611682),(1110,1666398390298755122),(1111,794715),(1112,136349642858551),(1113,1085492868750647503),(1114,1693419988129865753),(1115,13208332681418425950255),(1116,175929981067312),(1117,96218677321870),(1119,1121523862846480534),(1120,96218408665137),(1121,131953073455153),(1122,131951059410991),(1124,1085492868750606512),(1125,202317723467824),(1126,114363102093451),(1127,1026944424931451080),(1128,118211594215559),(1129,125359158288584),(1130,1121528812326477993),(1131,1080963428250878096),(1132,9150670557827942711496),(1133,125359426822348),(1134,968389382498336903),(1135,136904500322508),(1136,100952906816085069752877070),(1137,136351858401432),(1139,1450040),(1140,1914056233065988110),(1141,1085491219147604166),(1142,62870636594536924620898443),(1143,7583957040),(1144,13826056343),(1145,157236001456153),(1146,63228831416362),(1147,26391433527334),(1148,50583642456143),(1149,199019188731978),(1150,125359426732185),(1151,30239925518358),(1152,1040449725517127830),(1154,7674777888649368625296),(1156,1237006),(1157,5301780497),(1158,13577312604388730871887),(1159,61057026490673648194666635),(1160,1085494518957400233),(1161,450385254390497290),(1162,188022327369750),(1163,9187568552323835166893),(1164,114363102478471),(1166,1085494515534741673),(1167,8486466158589753508040),(1168,8486331036855090659496),(1169,66528037232687),(1170,13208413754460270772294),(1171,1090003066655023160),(1172,1121523315976364201),(1173,8560329705974331457736),(1175,1040455772629491847),(1176,130304208887976),(1177,1117025764601888824),(1178,1013427028039540881),(1179,936862535235518603),(1180,1396163716999209010),(1181,65894168840374084862853258),(1182,4206154914420542750726),(1183,1121528814205984976),(1184,157235464585233),(1185,131953877983279),(1187,8486488679886492393677),(1188,1657386792527724561),(1190,981899081869263046),(1191,132506722107596),(1192,123623216985055448723996682),(1193,113650834045473532595347481),(1194,188022327492663),(1195,1013430326641533073),(1196,1026944424528289937),(1197,188030850195478),(1198,458800),(1199,9150521906047507890285),(1200,208914994831452),(1201,1540294300318351379),(1202,1666430276203339874),(1203,9187564032779745624237),(1204,132506990280785),(1205,4132543606551738720290),(1206,8412683685340961161351),(1207,75264524642109967228846280),(1208,8892357587952868163744),(1209,3758481425),(1210,1080987069898653840),(1211,96768432914478),(1212,1085494518957547718),(1213,132506990485703),(1214,21476286520),(1215,136904500240588),(1216,1121523315976560841),(1217,1044962122311319758),(1218,1288077327485755417),(1219,24294293571),(1220,842273746773524627),(1221,1612416766616059942),(1222,1747451634289860642),(1223,16175128777),(1224,9187564042676491477199),(1225,9187564041576107335884),(1226,109413756493959),(1227,1044962122311327951),(1228,886437913989574825051809439842),(1229,1035945575999725770),(1230,1612351895497400390),(1231,9187564044322335940742),(1232,1842034376712790050),(1233,1085463728873414795),(1234,206716307136616),(1236,157236001693710),(1237,13356379571894910009359),(1238,819750800968704143),(1239,16175046832),(1240,132506722107595),(1241,9187564043225576104141),(1242,96768164479022),(1243,136354475983053),(1244,8486322025807343861928),(1245,544759813907237043329574289551),(1246,13208332681419164295238),(1247,1040455772629557383),(1249,133055538421906),(1250,1040449725315375251),(1251,9150666051479267893455),(1252,100067437764751),(1253,1067467474789310662),(1254,1540294300586926102),(1255,1540294300586926150),(1256,14942272563556993163270),(1257,1026944424931295389),(1258,1819509228327788578),(1259,819754099772031030),(1260,1666398390298886226),(1261,1085463729074946190),(1263,932356186829086859),(1264,8486322025257252274310),(1265,896312544523829383),(1266,1040455770481967273),(1267,1013430876330262673),(1268,1657439569421631505),(1269,8117409665079062012051),(1271,1040428282691272873),(1272,7933036814230610911367),(1273,968388282986668167),(1274,2028471242300489109506482273075206),(1276,133056410730662),(1277,891425033308082321392344514600),(1278,157235464552465),(1279,98416425255046),(1281,1040432681274695830),(1282,788210208669253766),(1283,8523413684433464967302),(1284,968391031765778567),(1286,1040455773166624934),(1287,69823804979453883109982342),(1288,8892357580805170086086),(1289,968382784086392978),(1290,71333523232276441975726225),(1291,1504245711217672239),(1292,72543814313632103021019278),(1293,1040432681274703918),(1294,125908511481958),(1295,1026938926702125198),(1296,936862535705018507),(1297,445878354550276102),(1298,599232499111764944048062873743),(1299,127008760782983),(1300,1693419988063158328),(1301,124808999886995),(1302,8117553796213210980506),(1303,1657439569421631536),(1304,113808983597131),(1305,132505044328590),(1306,1121528813870399654),(1307,2332724718724998253256490438705158),(1308,121510666264714),(1309,1049465171377447046),(1310,71335035883305434088595595),(1311,126458200121478),(1312,1666395641519857714),(1313,968374537145409671),(1314,113259361722383),(1315,5301985302),(1316,981884784526180375),(1317,12322934001327489499150),(1318,1657386792527921199),(1321,11677589519),(1322,6899902037667010003090),(1323,132506721845420),(1324,8523413693231168536710),(1325,13577348635934797389872),(1326,127008760971335),(1328,916148777569752264777151397938),(1330,1085497266461343889),(1331,74960263838165128617181336),(1332,8966153565948462940307),(1333,136905372336297),(1334,842273747109200022),(1335,123159933321309),(1336,936862535235281035),(1337,1089950282781990928),(1338,6899902037667010003095),(1339,1035927977571672118),(1340,1040445325188653191),(1341,1040455770549117063),(1342,127558852501670),(1343,1026944424863801489),(1344,96768768532615),(1345,1585329197751697487),(1346,75264561576132708304060583),(1347,1612351895497400358),(1348,13577348635934797389871),(1349,1121528813870227632),(1350,96768768688143),(1351,794716),(1352,1558296054712623130),(1353,136355549880488),(1354,16108036281),(1355,1121523315976298665),(1356,1013423729169260689),(1357,16242139250),(1358,1117024664621293736),(1360,9187564043223428407462),(1361,96768768655499),(1362,202317723664432),(1363,1085491219280551951),(1365,981898531710288010),(1366,128106460790951),(1368,8855364996965891448886),(1370,927841582420713487),(1371,1504246261309030447),(1372,123159665287320),(1373,96218407903247),(1374,113260167823457),(1375,1585320401255915597),(1376,9150670554525783654568),(1377,132502963716201),(1378,16175112368),(1379,8523413690482456576143),(1380,8412683688093565460615),(1381,569518312424582741825109966982),(1382,9150675058121249792105),(1383,8412526041763293757582),(1384,13651108585133172252722),(1386,1035951067315855456),(1387,1630356947285434410),(1388,202317723467823),(1389,842268799373861011),(1391,1026944424931418269),(1392,1089950282312196145),(1393,9150675030637351862389),(1394,124806650757288),(1395,8412557571359201657000),(1396,1026919682631073959),(1397,8929151952371149840465),(1398,1090003059340124272),(1399,450401197510451240),(1400,1116992770998689846),(1402,8929061901823307538601),(1403,13872496542763753201720),(1404,123615100178949695544115210),(1405,175929980952593),(1406,6899906541816393212043),(1407,28790497360),(1409,68915671629080378624770198),(1410,68915671629080378624761991),(1411,8929174493463661822102),(1412,842269899086995622),(1413,1044962119693820079),(1415,842274297670353043),(1416,117657945956491),(1417,1040432681274720431),(1418,8080516174183870578843),(1419,1121521114201645228),(1420,74962293182675219765354664),(1421,8523382168583599734931),(1423,1026919682631098536),(1424,828762948898177171),(1425,1035947768780972122),(1426,1008926177123631179),(1427,117657945169943),(1428,1008905284121591904),(1429,117660227665943),(1430,117659959230487),(1431,1035926881885814886),(1432,1085495067438088337),(1433,1396163716999208998),(1434,50180385245263533398840790894287929350),(1435,1085468127255666827),(1436,594274089419844137426158207116),(1437,8744693534779314937998),(1438,5903665253400680947805),(1439,14942313113000029519938),(1440,15052993577442286829634),(1441,6510206993),(1442,1040432681274515591),(1443,6863017558368784269427),(1444,74962256293718159898493070),(1445,1040445877024596103),(1446,233653469462570),(1447,8043185754948442865670),(1448,932341891634380939),(1450,1085487920612253835),(1451,1121530463808970936),(1452,9187564043776405405867),(1453,15975961310915394396174),(1454,1396207697397170198),(1455,136351925338169),(1456,113259563843727),(1457,8486515704233438339277),(1458,14351864157160289263626),(1459,1026944424126046361),(1460,2292159902540046377451316576657442),(1461,9187564041576979857568),(1462,74962293182698311858643142),(1463,891425031574052344718489354278),(1464,1085495068646301872),(1465,72846193360503296511647889),(1466,1121521666641600657),(1467,14942159963120948363279),(1468,1085491220019650705),(1470,1040432681274704047),(1471,75264561576132708304052391),(1472,1085468127255675049),(1473,8855446081557708406826),(1474,103367400792108542871592982),(1475,936862535235256395),(1476,1121528813870252205),(1477,1010267275345448851108805279782),(1478,7261399777570449931941734301089826),(1479,9187505493131348123793),(1480,113652604392412726822797415),(1481,130869909619362316912181262),(1482,1121521666642026641),(1483,15975704609030874193934),(1484,136351656935481),(1486,1117012562409168989),(1487,1288077327485820945),(1488,127558851551271),(1489,1117024661197946937),(1490,8929251076095790424178),(1491,936862535503691847),(1492,14631256161),(1493,175925551767569),(1494,968376736504135827),(1495,27203745824149071456256015),(1496,932341341542989959),(1497,9002839869819446370457),(1498,1950106471165780006),(1499,1121528812259319953),(1500,842269349196734606),(1501,1080977167783157775),(1504,1116992772810154000),(1505,828762946549137542),(1506,981863890114289680),(1507,53332421500945),(1508,25233924197),(1509,133055537627233),(1510,981902378725490711),(1511,1269911),(1512,30226724577590381214236706),(1513,1292580925569687590),(1515,65894095012852750739628170),(1516,13355960679953819361322),(1517,1085481322938507406),(1518,1117005969499996217),(1519,9150404814659709632569),(1520,1288108115019358233),(1522,1540287703248683087),(1523,9187568547372878717078),(1525,1026919682966642856),(1526,13208386727914703872047),(1527,113262180294671),(1528,981883686357368922),(1529,8043428987816261312527),(1530,6899911046515867697290),(1531,1022435325195247754),(1532,8117553796212875042955),(1533,1040455772025577647),(1534,5792971277609987088524),(1535,8523422700980582080654),(1536,8043712753078981705863),(1537,72846304009446391815987376),(1538,517964540790104090),(1539,1026937277166174223),(1540,8117490718327281238161),(1541,111230030769504917283151920),(1542,202317723607057),(1543,1040455771018895529),(1544,544757696995541912651406917772),(1545,990912328840593562),(1546,2957639),(1547,515043206896254627164032450700),(1548,1932107468168159302),(1550,12765664862997775466522),(1551,842273747645841542),(1552,74962256293718160435437736),(1553,72846267097939996992471174),(1554,1360182748199043086),(1555,8043428996612623147089),(1556,968376736571383955),(1557,74962293209726507833549008),(1559,96768433111086),(1560,233653469462602),(1562,157233317101585),(1563,8486340043495864393742),(1564,435608955238972840955242815490147785818127),(1565,1080966171660525647),(1567,15054128486197920129090),(1568,1515568),(1569,1171478),(1570,63228026216470),(1572,1080977165501472815),(1573,188022327492633),(1574,343),(1575,63228495937586),(1576,1932092074401251350),(1577,5838921754),(1578,7583760431),(1579,1504252308690165774),(1580,1288129559455784974),(1581,1657386792527716369),(1582,131953543487662),(1583,363),(1584,11437233557518913028111),(1585,359),(1587,1089987120515678387),(1588,34458555273568342591717410),(1589,463918595677020185),(1590,109409125326886),(1591,1040445325121503367),(1592,85772108505145),(1593,126456320385123),(1594,136128400686889749762659555718424179056646),(1595,1932087675817869326),(1596,91812912316438),(1597,15975330764082246860817),(1598,1072129219346401761692385402914),(1600,109416642148230388211515466),(1602,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b143f78293027d 0x59c4bf87b1111a 0x4fe01483a90706 0x240a3c8010ebd) (w 0x59c0148383027e 0x6445f982068053 0x163c547828f0b52 0x45c46e88c307ca)) (q (w 0xa40fc8167023a 0x12441d086ac827f 0x4fc41c833905be 0x45c50483830782) (w 0xa40b3811d0862 0xa40fc87091002 0xe0c1208490827f 0x10c44ae88010446))) (q (q (w 0x45c17f8a091072 0x47409f809f0052 0x4720e8c02902ce 0x2bfa11cc02902ce) (w 0x20944f885fb0706 0x1416d87c10682 0x237450483e51592 0xa4c0e88239022e)) (q (w 0xa2a09fc13f0052 0x45c46e828f0a9a 0xae08e80290056 0x244ca81171425) (w 0x59c09f802b000e 0x2bc1bf402b8052 0x45c17f8893006a 0x2940d482190072)))) (q (q (q (w 0x1d7a01ac02902ce 0x27c419c89c30afe 0x282446e80070762 0xac3d8897f022e) (w 0xe60b3803506ca 0x1dcc01c80750d51 0x59c01587110f5e 0x59c08e803506ca)) (q (w 0x22cc5b640298052 0x14051848a8057 0x7741178214806b 0x1cac02e40398352) (w 0x26c466833b00c6 0xdc10280b880bb 0x257201bc3b5013e 0x61446b40638456))) (q (q (w 0x2e60898a02815f 0x47651381ad1691 0x4fe26681d309fd 0x2f420b3cb970b1d) (w 0x1bb42b681c109c2 0x19b42ab86e30db2 0x21c437b41d1893a 0x74637586f703a2)) (q (w 0x74e37b85570d01 0x2c2c37841d183a2 0x1b7c3908b9109aa 0x1b7440286e10b16) (w 0x58c34a8c7b0456 0x163c37186d90dda 0x8e624e866d0cb2 0x29fc25089e90d29))))) (q (q (q (q (w 0x196422e858b0dde 0x7440e98239093a 0x21c20e8c6f70aae 0x74637b81d118e2) (w 0x25fa0e9cb670941 0x28d211ccac51516 0xdba11fcae915ca 0xbf44cb8a0d0a5e)) (q (w 0x26b4017896c8483 0xb7a150ca0d141e 0xd3617e8a1d06a2 0x1c0188a6d0e4d) (w 0xd5e25389f914b2 0xd660b6817115ad 0xda650682fd17ad 0x200a1b7c5ab0f05))) (q (q (w 0x28c31843a39632 0x64414c8c688783 0x1cec42084cd0ea6 0x207411184d5159a) (w 0x129c3e1871f11de 0x8ac47743c78faa 0x119454843e58706 0x63c31f860913a2)) (q (w 0x1dec38f82eb05d2 0x20fc33d42eb8f86 0x10664ac879c8817 0x22c04883670816) (w 0xe1c19787c30e3e 0xd8c57587c5071a 0x1062205c7d10dea 0x1bd4205837305d6)))) (q (q (q (w 0x1fcc31786170f8a 0x1a3c32a8663065e 0xd8c575838d070e 0xf2c47c42eb8fa2) (w 0x1484175438788ca 0xf2e0b08ae085d7 0x26aa205c0fd1029 0x106634787f90caa)) (q (w 0x1282223ca9b1795 0x256437a4407880e 0x1f144c2844d8f3a 0x1f0c63d86b30b8a) (w 0x1edc2c7871f0ef6 0x122e39d86d5088e 0xa7c3ea8b750de9 0x1f0c63d86b30f8a))) (q (q (w 0x1b542c7871f0ef6 0x124622387b70e76 0x13863fc81fd0831 0x144c27080fd0899) (w 0x25743e8821d14ca 0x1e341da849118aa 0x163c63d86b30916 0x1c7c36a84470f6e)) (q (w 0x1cec3e287c30ef6 0xadc5d286b2889b 0x17dc226873b0f8a 0xf145b942b7893a) (w 0x88c11087d10d66 0x113439d87c5043a 0x814476860c8917 0x1e3405d83b5006e)))))) (q (q (q (q (q (w 0x2e4c03c809516ee 0x5ec37a815f18fa 0x1c7c3ea829d0916 0x1cec3e287c30ef6) (w 0x110415b858f089a 0x8144d74037889a 0x31422a42b794fe 0x22bc3db444d90ee)) (q (w 0xde01b8a9b0f56 0x1fcc31781310899 0xfc00a893c889b 0x1554255812104f2) (w 0x1dec2e285b70be2 0xb0222ac7530212 0x1e410d802f13fe 0xdc43b87f9025e))) (q (q (w 0x8cc267448b81e6 0x295a248c4ef0346 0x16045e544cf8416 0xa1413e875289c3) (w 0xb040c880f3048a 0x17c43fc80790436 0xdc0f180f30b1e 0x122e24584f3979e)) (q (w 0x107420f84eb0891 0xb641a989710246 0xecc1be83411362 0x27a435941239556) (w 0x143c1948a9906fa 0x226409187d10a2a 0x75c27980370f8a 0x127432c85810916)))) (q (q (q (w 0x13843db868f0caa 0x18fc172818e8247 0x2042c8859d10c6 0x13b435983f500fa) (w 0xe0c1e283bf18ae 0x1f143e1877b0e3e 0x8d44fe86b280fb 0x145c3e8807d0a6e)) (q (w 0x2b5c15685130a2a 0x3cc01b81230f1a 0x75c279860d0176 0x169c2c087ab0916) (w 0x1a3c32a87f30c2e 0x3cc62184e10f6e 0x20622086d480fb 0x1843a98123852e))) (q (q (w 0x43c36a42e58526 0xd4e14c829f0ea6 0x25741a982e50fa9 0x1edc01b8a81043a) (w 0xbe03e802f09c2 0x56a03ecb7d0ea5 0x97c42e42e581e6 0xe0402d889886a7)) (q (w 0x122e2758b5880b7 0xe740bd8b3f151d 0x13ce0d5898889c3 0x12742fb8afb09c1) (w 0x6a40d5813889c3 0x864556837e89ef 0x132a282c53909fb 0x153618d84eb06ea))))) (q (q (q (q (w 0xa7c3a980b90da9 0x2e614980370532 0x1edc05c842d0fa9 0x8743ce895d088e) (w 0x73c0e184d08173 0x134631684ec8387 0x1f22c6c42d1525 0x13543fd82930536)) (q (w 0x10b436a85690faa 0x2e43e2842f11b6 0xdc3ce84470f6e 0xf1c175878c80fb) (w 0x1f43e884a7138e 0x111c3db879d085a 0x1f63b485810f56 0x13ac18d8b710629))) (q (q (w 0x1acc113859a8173 0x1e4050833110a2 0x1d4c27e81090532 0xecc30680bb09e6) (w 0x1c7c5b88a791112 0x1f543b4802f0f86 0x1f420784a70172 0x89e22387b7006e)) (q (w 0x42414c8c611009 0x171403e87530aaa 0x85214dc58f0be2 0x89c14d81ab06ae) (w 0x111c3db80b90faa 0x129c03e840f006e 0x2104584831e8173 0x48c63442278356)))) (q (q (q (w 0x1e43ea82190322 0x89c3a985550536 0x2e43e8858f0b8a 0x1f0c38f8769005e) (w 0x1f401b84470f6e 0xbc501407d894e 0xdc4ae82930ed2 0x1f5205cc07d043a)) (q (w 0x257414d82970102 0x1f410e80b90ea6 0x1bd203ec4470f6e 0x111c3db87c513a6) (w 0x1f54091895c8103 0x2e622387b7100a 0x1aca091cc6b0f19 0x1a4c1158acd172a))) (q (q (w 0x111c3db87c511de 0x1222113c38300fa 0x1e741ec86d501fe 0x1a6c3c683f50872) (w 0x89c3e883b3077e 0x1f143bd871f0fba 0x1f43e684470f6e 0x185c24e86590706)) (q (w 0x2e207fc7f30c52 0x1f4414dc6b30456 0x1edc0b086f485d7 0x242c3c64315888e) (w 0x1bd21e3c6d501f6 0xbac1d983c705ae 0x1f1407f83150d66 0x1e7207fc4470f6e))))))) (q (q (q (q (q (q (w 0x242c0b28109085e 0xbae35984470f6e 0xbac07d815f0da9 0x1acc22387b71216) (w 0x1edc04084a085d7 0x247c3c64315888e 0x1f1453f842f05d6 0x75c2878329062a)) (q (w 0x14e4136807d1006 0x14dc289868f0caa 0xdc04080b9043a 0xbae07f84470f6e) (w 0x10b43ce891f0245 0xbac36a867d0faa 0x144c0eb850f0652 0x87429c85371006))) (q (q (w 0x127434786550172 0x3fc136807d0f9a 0x48e22387b7006e 0x22540ad82971871) (w 0x1acc0b186d501f6 0x17dc2d985c50456 0x128424e858f0172 0x1f0c3bd871f0102)) (q (w 0x1f4407f84470f6e 0x11543ce40b98246 0x1b5414b86f512b2 0x111c3db87c5087e) (w 0xa6c2c780b904da 0x8741d18ac081ff 0x13d427c87d5100a 0x3fc3e883bf129e)))) (q (q (q (w 0x111c3db80370f8a 0xb54169826d00fa 0x19f436a40b98172 0x111c3db87c511fa) (w 0x1f5434486d481ff 0x1edc3e288df11fa 0x48e03e87cd088e 0xa7c3598a7f0da9)) (q (w 0x1f5424789270456 0x196422387b70f8a 0xa6e03e87d1093a 0x1da426a802f17cd) (w 0x196414982c30a4e 0x145405c8753093a 0xb141e586f485d7 0x12742fb829b05d6))) (q (q (w 0xa6e22387b70fa2 0x259c01785791605 0x257410e87690a72 0x235405c87530f8a) (w 0x111c3db8437006e 0x19c1268c1085d7 0x1bd4145800b0276 0xa4c3b4802f17ea)) (q (w 0x237c21b844105d6 0x2e43a980370f8a 0x111c3db84a10536 0x1b540af86f4805f) (w 0x1edc250829b0cfa 0x127401787d5088e 0xde1698080805f 0xbc3ea849d01fe))))) (q (q (q (q (w 0x2e421e80808173 0x20622387b7005e 0x2043e880370245 0x1964113402f805e) (w 0xde01787d1093a 0x23f43ce840b0da9 0xecc1dc869b0f1a 0xbc24f87dd006e)) (q (w 0x1f3422387b70f8a 0x9442e0402f80fa 0x55a01bcb1316fa 0x15fc360407d8b2e) (w 0x191c33589248103 0x1b3c362884f0d1e 0x2e621686d7084a 0xfdc33688730ad9))) (q (q (w 0x155c0de8881093a 0x1b0c35c88d90a26 0x1b4425286d7068a 0x8740fd8c2e81ff) (w 0x75c0c8830b0a32 0x8c43584c3124a 0x156419486590c8e 0x204c05c849d0d1e)) (q (w 0x129407f86d309ae 0x1b343688081005e 0x10b436b842b081e 0x1b1442788db068a) (w 0xd9205cc4250d9e 0x83c08a821d02ce 0x283435d8c031392 0x14f42538875138e)))) (q (q (q (w 0x2ffc03c833b085a 0x213c05c884b0672 0x1b3c46d86c5084a 0x2e4040802e8173) (w 0x155c08d856c8103 0xd9442088648173 0x135426582e1142e 0x1a3c33688470ada)) (q (w 0x155c438832f093a 0x160401784a70d92 0x20421686d70afe 0x48e2be802e81ff) (w 0x201a07fc0ff0d81 0x204c1c686590aba 0x1ae428a881d093a 0x236c1a286cd0d86))) (q (q (w 0x1b5c26b80810d9e 0x1b4c07f86d1085a 0x12941978c3082cf 0xbc364868f0a26) (w 0x1b442bf858111b2 0xefc07f80810856 0x1b04367842502ce 0x15fc0174081885a)) (q (w 0x59e252866281ff 0x89e22f846110c5 0x2dba128c0fb0101 0xdfc522429b8c92) (w 0xb845c342eb80f2 0xe3626a8a86862b 0xaa1d1c3b306f9 0xae28082d50632)))))) (q (q (q (q (q (w 0x2c9a18cc3d110a9 0x2734043425184a2 0x1644ef43b9885a 0xf1e4e282fd0c62) (w 0xe0400284591131 0x18c21e5c2ff014a 0xf665d6821b03c6 0x5d440680db0cdd)) (q (w 0x310461440db83c6 0x31b44ef43f5843a 0x85c1fa863100b2 0xbc1ec819101b6) (w 0x1661e387cf0afe 0x86c06dc0790811 0x2aac02c8308878f 0x56403c89e11132))) (q (q (w 0x1c09787f30b4e 0x12fc0a080d30016 0x1e7c629875480b3 0x1643e789c510ba) (w 0x16609780d301b2 0x34e637873d0c61 0x277a06cc12f18a5 0x6e448985110652)) (q (w 0xf440684a505c2 0x191c32a8b0f0c62 0x1f3c4ae868f0526 0x21ec10e81910352) (w 0x7e43e382170436 0xb0210bc57f005e 0x294318805904aa 0x1e7a10bc2170146)))) (q (q (q (w 0x64448082e10632 0x310c10d89e11132 0x1d5400580dd01aa 0x9142bf802f042e) (w 0x3562c087ad0582 0x1d5406a8c790fc5 0x3561608245042e 0xc660528c011761)) (q (w 0x3562c080d5000a 0x1d521ecc5f10b1d 0xf2c3cf821701b2 0x83c06989e101aa) (w 0x35402c8737042e 0x2ec41e0821a81a7 0x34e06a805901a6 0x145425289130a19))) (q (q (w 0x1a3c3d681330caa 0x7e43e38581078e 0x1f3c2bf802f036e 0x29f410a82330fa6) (w 0xde206ac215039e 0x195447d832907ca 0x1294406868f05c2 0x7243e78a570fa6)) (q (w 0x3540c881a3041e 0x28435a857f005e 0x99a06ac1831176 0x1ad42ad8bab0732) (w 0x170405085450fa6 0x27840da824504a6 0x2c3c16087551372 0x1f2439187c70efa))))) (q (q (q (q (w 0x129425f800701aa 0x17f402c857f005e 0x196434686670b1e 0x42406940d9893a) (w 0x374480879f01a7 0x2c3c160875513fe 0x2c00380d90f9e 0x94c15940d980b2)) (q (w 0x35406c82c104aa 0xc64318405980b2 0xca447d87d281b3 0x19544ef837f0766) (w 0x15434782e10f72 0x1f3c01a84a5101a 0x2a7206ec0a3000a 0x6d6265837f0a5e))) (q (q (w 0x1e7c0d580d30ea9 0x129c5a881b505fa 0x86c0c880dd01aa 0xbc02c80d90146) (w 0x1eb202cc5810afe 0x161444040d38c2a 0x1a3c32a850b11f2 0x26f426840d5865e)) (q (w 0x175c2ea82ed0c0a 0x1914197886b03b6 0xe0c61540d98d1a 0x10441d80d30f72) (w 0xf3c3cf80d9008a 0x145c06a83d707a2 0x59c28587d30a26 0x1a3c435862f0caa)))) (q (q (q (w 0x12943d6832f0fe6 0x1f3c2bf802f0b02 0x1e3c0fc87c70efa 0xe544af40d580b2) (w 0x1eb406982ad0706 0x27404c863081b3 0x1f2416b825081bb 0x1f3c1fd8842836b)) (q (w 0x129c1e78bfb11f2 0x6d43aa857f005e 0x1bdc099859110c6 0xdcc4a082e10042) (w 0x211c2d387d30f72 0xe541c783930712 0x1a3c3f9890b089a 0x1c8c3e3877d01a6))) (q (q (w 0x1e3c03c87ad065e 0x29a401741b58b02 0x1e7c17984bf068e 0x1f1c3be88f90822) (w 0xdcc01080f30e46 0x1e3c197868f108e 0xd2c2328862836f 0x16442cf8611036e)) (q (w 0x56418580210266 0x1fe442385a706e6 0x1df4069868f0fe6 0x1eb419787230f8e) (w 0x1ad406e80bb0f1e 0x34e03c8581036a 0xa1c15382a3163d 0x3f43aa86d704aa)))))))) (q (q (q (q (q (q (q (w 0x37607987c90212 0xf2406f80e30ded 0xb8426382750a92 0x3cc05180a50c62) (w 0x10ca0dac0fb0dae 0xde428a87d30752 0x1b5c15f87c9036a 0x19145d6875501f6)) (q (w 0x1434194868d0cce 0x1294435868f0caa 0x1e7c50687cf005e 0x28c052863101ba) (w 0x15fc253821103ba 0xaec069805903ae 0x1e43fc80d300b2 0x4ac088826a81bb))) (q (q (w 0x6d604a84088223 0xf440dbc5571101 0x26604c890e839f 0x85619e847317f1) (w 0xba10bc561005d 0x14f425442678aa6 0xa1e29e84a684eb 0xba153c551005d)) (q (w 0x14f412d42b38a96 0xbce1f1802e84b7 0xfba18cc53d07d5 0x14f41f943478a7a) (w 0xe3e29e85828713 0xba1ccc55f005d 0x14f4393425984b2 0xf1e29e8a248783)))) (q (q (q (w 0x29ca1e5c53d1509 0x14f457643e38a7a 0xfae29e8ae287cb 0x24ca1f7c53d16fd) (w 0x14f424643f38a7a 0xe7e29e839e87eb 0x21d21fbc53d10f9 0x14f458343fb8a7a)) (q (w 0x102e29e88388813 0x972183c53d060d 0x14f4416425d8a7a 0x10e629e8916886f) (w 0xba223c53d15e9 0x14f442b42818502 0x116629e8a6088ab 0x1692232c53d1385))) (q (q (w 0xc8c01744898a7a 0x1236334802e8647 0x139a1f4c3e9005d 0x14f4034448f8a7a) (w 0x129e29e8c6680d3 0x13ea1abc53d06ad 0xdc01744a98a7a 0xde29e8110805f)) (q (w 0x15ba088c7d71849 0xe0c24c44d19586 0x13ce432895c89cf 0x2d321abc1ab06ad) (w 0x1e2427cc68f094a 0xab4591850c89f7 0x144c27ec68f0caa 0x31cc286450183ae))))) (q (q (q (q (w 0x14042c0868f0caa 0x75c27d81d70a26 0xb641a345018a26 0x7bc28f889d08b6) (w 0xf02288c0570016 0xa1c0d58bfb083e 0x14660f781e50016 0xd5e0d5883706ad)) (q (w 0x122a29ec0e902a1 0x1332245ca350416 0x228439a44cf899e 0x133c26a876b0aae) (w 0x140c28885190916 0x1404143833f071e 0x1d720f2c1ef03ca 0x291219fc759055a))) (q (q (w 0x6f437b4511982e 0xad4077451994de 0x3be13a8519085e 0x1fec3c780d90d69) (w 0x3b460b851110ca 0xd942c080ef02a2 0x1354277852d1262 0x6c450384cd14b2)) (q (w 0xa1c0eb851308ea 0x15c00580050a02 0x78c15d8053009a 0x22741ad82d90a3e) (w 0x3660f781e50a06 0x14b453e819111ed 0x5941b280b5043a 0x78c029804d03ae)))) (q (q (q (w 0xd6c19284bb12e2 0xa1c06c89110a3e 0xb6400285030a02 0x3be0f781e5113a) (w 0x3bc2208127006d 0x147c15d84bb12e2 0x2444498889d05b2 0x140c280828701b2)) (q (w 0x1462077c1ef03ca 0x22fa093c5810a26 0x6c6275873111e2 0x24c40d880ef024d) (w 0x7bc28180d91222 0x3be143850103ca 0x2d410484c905d5 0x163c10e85a914ae))) (q (q (w 0xa241b2819111ee 0x54407682650076 0x364488893101de 0x227428182d306b6) (w 0x79415d81e30a3e 0x1402b804d00a6 0x140414381ef03ae 0x5944b88b24809b)) (q (w 0x34a029c0b50936 0xec43280530ae6 0xafc29e8a7b0b02 0x146401b897080a7) (w 0x1954287805301ca 0x1a3434788450fd2 0x75c28984bb0fe6 0xb641ad82d30b02)))))) (q (q (q (q (q (w 0x135415d83570916 0x14b453d81750a7a 0x79c26784ef1262 0xd7c2818501050e) (w 0x7a415f851f113a 0xcfa01bc1ef009a 0x3fc09181d70a26 0x71c1914037806e)) (q (w 0x2674378404d8502 0x14f4029c68f0c8e 0xd7c28f88d51262 0x246415f817505c2) (w 0xdf41068a5709aa 0x1cac0f480ff03ce 0xb641aa8a110752 0xdc0f7889d0976))) (q (q (w 0x36643287fa81a7 0x374029815101c6 0x147c184883701a6 0x2844170835f05a6) (w 0x5d410884bb05b2 0xaec07f82bf1232 0x83452b84d503d2 0x1cac0f3835506fa)) (q (w 0x7bc01b889d0752 0x3cc42e8c5880a7 0x1b9a069c15b0dce 0x34c2df8627139e) (w 0x21745e640d381fe 0x189c20b40ef81e6 0x20cc077815b0b7e 0x1af4498853d01a6)))) (q (q (q (w 0xa1c02984bf06d2 0xafc2c080ff0576 0xb8403c820d02ea 0xdf448c81e903ce) (w 0xd541af872b1422 0x147c44e82d90752 0x140c01b81ef0976 0x135c543405383de)) (q (w 0x14a40fb852681a7 0x49e03c889a81df 0x5963b28bed0e7d 0x1d620bac39b16d1) (w 0x6c63b3875f092a 0x22b412485c90bc9 0x199c37d874b0822 0x19b42b681c10d1a))) (q (q (w 0x40c4388557093a 0x22142c0873e83cb 0xf3440441e7810e 0x79c18681e5082a) (w 0x10bc47e8087068a 0x1d343a086fb0e96 0x15b40e087f30c52 0x21c42ab849d0cda)) (q (w 0x7962b5887110ca 0x27f40978a2d0e85 0xf245ba869d11e6 0x18a44e684150e8e) (w 0x11e435f87f30b4e 0x237c2208087165a 0x1d340f28755085a 0x22bc3a441e58dbe))))) (q (q (q (q (w 0x10c60e41e783ca 0x89c2c8813302b2 0x41c4008a8f0616 0x18bc2d38c450206) (w 0x79c3a341e98fe6 0x23f20f3c73f0b02 0x3fc39f41ef80da 0x25ec4bc41e583ca)) (q (w 0xa061e8854683ef 0x23da175c1df16a1 0x87c5c643238332 0x60c0ee89b8864b) (w 0xd1632683da867f 0xc62178c3d105e1 0x2a2c16f43578806 0x3cc5cb435b888a))) (q (q (w 0xf365ce87b886d3 0x9d21edcc510fe5 0xcbc3d6440385b2 0x111662287a48823) (w 0x4223cc51509f1 0x874110853b078a 0x12e40c58187031a 0x126e11187c10976)) (q (w 0x3fa277c0ff0ec5 0x1c2c07e8763088a 0x61c220842d0d9e 0x73a222c18d0316) (w 0x1f243d280ff094a 0x62c3858b2f088a 0x14063b18187031a 0x10bc2b9829f0d9d)))) (q (q (q (w 0x140422287c909ae 0x62c597868d0fd2 0x2b1226bc18d030e 0x10bc3674503843a) (w 0x1f0428182c5053e 0x14042c785fd09ae 0x8ea222c4450f92 0x61c2988ac5078a)) (q (w 0x12ee25d84b90316 0x1c5425680750d59 0x2e8455b44ad8eea 0x12b40928095040e) (w 0xd9424d82dd0706 0x49625b84b91082 0x12dc04a861f040d 0x58c01342dd8972))) (q (q (w 0x61c11e8b39016a 0x13c1a040278316 0x20c1be8011004e 0x132c0c8820700f2) (w 0x49416e8787099a 0x12ec347884d108e 0x111442083650936 0x61c25c82db096e)) (q (w 0x153a008c18b031a 0x10b45ef827b085e 0x1d340c5818d030e 0xa4c4468bde804f) (w 0x13e0c58187031a 0x2012092c4410561 0x4943e4874d0a06 0x2ccc0138796847b))))))) (q (q (q (q (q (q (w 0x443a6804f07b2 0x2bdc26687bc804f 0x12e425b84ef07d6 0x62c0c68187009e) (w 0x1a343f480270322 0x8f43e081250f92 0x463b185810022 0x148a013c1911665)) (q (w 0x45c034404f8532 0x49608b840a80d3 0x1e920c3c3a11291 0x443d884630b02) (w 0x2a3c3d8418b8ec6 0xe22008c18b0022 0x301a0c5c0ff0b02 0x4407987f90802))) (q (q (w 0xb841e483da831b 0x35c079818b0eb6 0x126206bc18d0842 0x22620c5c6a9178a) (w 0xd1c091418d80f2 0x11fa158c3ed047b 0xb6e1d088cb08fa 0x4420f84291035)) (q (w 0x99e0e3826685bb 0x8963fe81fb0449 0xe26445851b1581 0x10ca16fc01105bd) (w 0x4442743d98022 0xfb600888da87d7 0xefa205c011102d 0x4440d43bf8022)))) (q (q (q (w 0x10ce00888de8843 0x32007c011001d 0x444c9400d8022 0x11f6008897e888b) (w 0x25c223fc0110d35 0x443ee449b8022 0x11ce0088472895b 0x25b2221c0110885)) (q (w 0x4441e44b78022 0x12ee00887248973 0x22ca26bc011143d 0x4446944ef8022) (w 0x140e0088ae68a03 0x28f2288c0111609 0x440a245198022 0x147e0088b1e828b))) (q (q (w 0x233a294c0111421 0x4456f452d8022 0x152e00889d28a77 0xf0a157c011055d) (w 0x4456743c38022 0xb5e00882d68a9f 0x2faa102c0110409 0x441d845518022)) (q (w 0x154e0088b8e8763 0x121a2aac01116e9 0x4457444878022 0x157600888668ab3) (w 0x25622afc0110b81 0x4418b45618022 0xa8600882a0862f 0xada11fc011047d))))) (q (q (q (q (w 0x440e942b78022 0x15a60088b6a83a7 0xaa2bec0111191 0x44017402b8022) (w 0x11de0088476805f 0x7ba10ac0110429 0x441ad41ef8022 0xd6e1168a148023)) (q (w 0x4822bfc5c31271 0x160e1a5811f18ea 0x624152851100c1 0x161620d8a3e8a23) (w 0x23ea2cbc27312b9 0xb3416485a598be 0xb2c16689d88b57 0x14dc1aa83d88b83))) (q (q (w 0x2a341b945c99096 0x1fcc435861703ae 0x175616682c9058e 0x144c402893f0ef9) (w 0x194c1b689870706 0xb1c3f9868b0c2e 0x17562ea821d0592 0xb1c3f98617142d)) (q (w 0x18061b285fb8592 0x11f22eac76d0baa 0x16242a1460d9366 0x245434886250cca) (w 0xb3416482c70212 0x16043b880ff0596 0x170445385728c2b 0x20bc26a877d0532)))) (q (q (q (w 0x175430a876f132e 0x17063ab80ff050e 0x6da2eac5fb0ed9 0xf6a0dbc2cb059a) (w 0x256a2fdc2cb058e 0x19142638273086a 0xa5c3be86c30d1a 0x1ddc16682c70532)) (q (w 0x17f431382c50b82 0x1354299821d0b1e 0xb1c34686450982 0x1a3c32a850b0a26) (w 0xb242e08777059a 0xb2c16384128983 0x13042d587788827 0x14ce07f87568983))) (q (q (w 0x14cc16582cd189d 0x20a230ac2450b83 0x170434682450c8a 0xa4c03087568c3f) (w 0x1914263819112ba 0xb3426087410d1a 0x1ca2312c777058e 0x189410e81ff0432)) (q (w 0x45c0c881390efa 0x191403c876f098e 0xb1c34687f907b6 0x13043a082cb059a) (w 0x187c07987770ee6 0x1d0416682c70eee 0x12b442542cb8982 0x20bc0db877c8c3f)))))) (q (q (q (q (q (w 0xa1c16585ab0ef2 0x18a420945ab8a66 0x18963b784138fe6 0x56a2d5c5d50b56) (w 0x17f42e282c51576 0x18fe03c88508bab 0x1e43bc86710d41 0xdb41b987d90726)) (q (w 0x1dcc31682c9058e 0x1ca426087410356 0x21721b6c2cb0b56 0xb2c2d587290c2a) (w 0x1dba1c9c4c10e82 0xe4c07985fb0912 0x1ca40d5836d0eda 0x13043a085330b56))) (q (q (w 0x109421042cb8596 0x25ac3fd436d85fa 0x1b0c14f895d18aa 0x1dbc216842f0efa) (w 0xb2c16787030826 0x6dc29942cf897e 0xb3e1678728836f 0xecc2988513130d)) (q (w 0x10b43be43938596 0x13541c98779124a 0x1a3432986450fb6 0xb2c16682c70d16) (w 0x1db2167c2cf0eee 0xb3e31282cf0c02 0x1de20dbc1b70ef9 0xb241438a350b4a)))) (q (q (q (w 0xb3c0d58533059a 0xb260db84c10e82 0xa44079842d12b5 0x91432284c70322) (w 0x1fcc2e0868d0c52 0xb3416382c90eee 0x13043a081b70596 0x14440d2851e836f)) (q (w 0xb1e20d8304834b 0xb26045813302b1 0x3d60db80f515f1 0x562165c3c30a6d) (w 0x87c2d042cd8fce 0x17cc5028a52859f 0xf84073430580f2 0xe4e1db89f281cf))) (q (q (w 0x21a209c9f50829 0x108617082fd0c7a 0x3152244c1151635 0x2e4a260c78b17ba) (w 0x81c0b585970e96 0x21342c78a47012a 0x88c288c1b70d1e 0x2342c845318982)) (q (w 0x2d92046c1b70126 0x24e0db81b5008a 0x30c4c6808d0412 0x2e8c13d8277100a) (w 0x1c6c3a887fd0fa6 0x168c26085310f7e 0x236347884d0d1a 0x2ddc104804502b1))))) (q (q (q (q (w 0x30c4c689d516ca 0x21342d3815504f6 0x1a3c3f988050b46 0x1efc0fc87fd0d1a) (w 0x2e8c3e987510e36 0x28ac3094155836e 0x271c25c809b013e 0x26a407980871202)) (q (w 0x1fcc2d387510ff2 0x9ec5b28598813f 0x87c04f81ff0112 0x1a3440285a3118a) (w 0x1f4c3a8871b0f7e 0x27e0db81551746 0x14c63cd81091889 0x2d1a26ec4dd0ad9))) (q (q (w 0x21640ab45339642 0xfb44ba45a584f2 0x16ae1c083790136 0x2ff22e0c435138d) (w 0xd9c400406d80da 0xfca1b3c7f90e8a 0x16043b345fb9746 0x18562d381588c03)) (q (w 0x1d9a21fc43f0a95 0x7bc05b462581fe 0x74a102c3b5040a 0x1ea20e9c15f087e) (w 0x189430080f3188a 0x37c1ab814a887f 0x312c36980e303de 0x1d431486b102c2)))) (q (q (q (w 0x103c1e8843f0fe6 0xd943d487bf0e36 0x1d9c09b82550216 0x52e0db86250c02) (w 0x4dc071815f0299 0x27ac21682b881c7 0x5844b986b0829b 0x14ec14980e3029a)) (q (w 0x2eb43398c29034e 0xd940a5879b0506 0x1c3b382550216 0x10bc29840e38016) (w 0x38c3a886010f52 0x944622414b8c4a 0x18940a580e30ea2 0x17ea0a5c6010f52))) (q (q (w 0x38e31280e3085a 0x1bcc071814b0f35 0x16f4319812c81c7 0x1ec1d2414b8956) (w 0x18145b2861b0592 0x5360db845f044e 0x16720afc1b71145 0x6dc2cf41ef836e)) (q (w 0xd5e0db89508507 0x1822168c1b705a1 0x6dc431443f836e 0x14c60db860a88bf) (w 0x16522c8c1b70b21 0x6dc4e84595836e 0x167e0db85d68b3b 0x2cfa0cac1b70329))))))))) (q (q (q (q (q (q (q (q (w 0x6dc59a45d7836e 0x18260db8b408c0b 0x2d92305c1b716ed 0x6dc49e461b836e) (w 0x18b60db8bae8c4b 0xff2331c1b71725 0x6dc05e43fd836e 0x19a60db872c817b)) (q (w 0x5d204bc1b7012d 0x6dc61f4175836e 0x1d60db80748cd7 0xa337c1b718f5) (w 0x6dc2704003836e 0x1f60db807c89c3 0x89a33dc1b717a1 0x6dc0f44227836e))) (q (q (w 0x6de0db858283d3 0x160e40288c106c9 0x240223bc4770ad1 0x1d41b2456988ca) (w 0xdf2344c6ff0ec2 0x28c4208aa30a5e 0x1a2434f46938356 0x48c143869316aa)) (q (w 0xf1a344c581067a 0xf1e2d3815b01e6 0x2c03c80a30fe6 0x51a344c6890246) (w 0xe8c1be81478706 0x1a262c08689067a 0x22fa223c4470485 0x142c9441f883e)))) (q (q (q (w 0x6ac2c24693867a 0x1f7c10a80d70812 0xcf400280a313be 0x16aa204c6e10246) (w 0xcf410a82d305ea 0xb4c06b83f685a7 0xf1a06bc123000a 0x35c34987f300f2)) (q (w 0x132a06bc1230016 0xbdc4c08379153a 0x1e404d85e085eb 0x8542008346878f) (w 0x2c143825d05ea 0x102406b8123067a 0x53a17ac6890dc2 0xfac14385c102d2))) (q (q (w 0xb4c04d804b0802 0xbd4408861f1096 0x1b8409e840901ae 0x16043448123067a) (w 0x1402b89e081af 0x35c051833d1022 0x1f7c23986e080af 0x35c01a80a3067a)) (q (w 0x53c2c2845a829f 0x15c40889df000a 0xf6a02bc0a3067a 0x50c30e414f8212) (w 0x2864158845a85a7 0xac61be800b0cba 0xb4c02b833d0146 0x2a8c5568a5685eb))))) (q (q (q (q (w 0x1dc2008214868f 0x277c1a3852f099e 0x13bc091828701ae 0x1f7c02b859306fa) (w 0xcf41698b55000a 0x8bc17540778146 0x12b4609407780ee 0x10261be83b107ef)) (q (w 0x12b6051833d05a6 0x116c1e4814f0e7d 0x1dc25682f50a5a 0x15c04382d30b02) (w 0x28c4ef87df05c2 0x304a02bc0d7067a 0xdf203bc33d08da 0x1de19e807707d6))) (q (q (w 0x1dc207833d0561 0x286426b845a829f 0x35c19e814f010e 0xfdc277407780ee) (w 0x1de19e807706fa 0x1de03b833d0811 0x53e005823d0429 0x8f6346864502c9)) (q (w 0x26c1e382250d31 0x14e426a823c844b 0x30dc10e822509de 0xa1c507858f0b52) (w 0x35c00283dd0b02 0x1dc03c805706ca 0x26bc112423d8246 0x163c2d48c37043a)))) (q (q (q (w 0x8f42c0845b0c3e 0x15c1b280d7067a 0x308a11ec07700f2 0xfdc29442b186ea) (w 0x87411282b106f2 0x35c2c785a9186e 0x160402b836500f2 0xcf40028077047a)) (q (w 0x1fcc2d38c58844b 0x53c20281508563 0x1dc0258473042a 0x21c03c82b1047a) (w 0x89450382f7047a 0xa1c06b800500ae 0x1fe2025c0770246 0x53e03c80778212))) (q (q (w 0x30d434c880d0d5d 0xb8409187f30b4e 0x35c19e8b550702 0xd940258051025e) (w 0x42439f421580ae 0x12c09e86de844b 0x172c406423d81ae 0x5940cc828309b2)) (q (w 0x4043b387650dfe 0x56400c8225047a 0x1a3443b85a70c8a 0xf41b181230fe6) (w 0x85402b8365025e 0x15e06b804b0286 0x1b7a0a1c24704f9 0x4f4097816598a6)))))) (q (q (q (q (q (w 0xcf402b8811010e 0x12e06b804b00a2 0x2294123859108bd 0x167c56b405184f2) (w 0x71c153862080af 0x4f60d58aa081af 0x163a0e3cc63150d 0xd2c4fa42158cc6)) (q (w 0x14fc13c42258616 0x128211ec2990ae2 0xa742cc42a7862e 0x27433842b192ba) (w 0xba44b1862c813b 0x45c25b42f5970a 0x5423083fc862f 0x47c24b87ef0622))) (q (q (w 0x17bc2da88450242 0x1cbc13c85a5007e 0x4cc0db431181f6 0x159c24b87ef002a) (w 0x169c422812102ae 0x212200ac0fb0b6a 0x92c09984610a7e 0x16c42f1859105a2)) (q (w 0x2fc1ff80e10b5e 0x48408f8313002e 0xc3c0288624802f 0x1fbc099801b08c2) (w 0x18ec0ab8567092e 0x5c2d985b70b7a 0x17bc45a857304f6 0x3ec18880150cee)))) (q (q (q (w 0x5e2c88598802b 0x2032028c5150559 0x31dc3f940bf8322 0x10e452b40e185d2) (w 0xd4c501411f89d6 0x1fe404880028243 0x6de3f985a70592 0x92e0ac80910655)) (q (w 0xdca156c87906c9 0xdc2188c09105da 0xd92189c7eb0cb6 0xcae10e82350a22) (w 0x21dc0ac814d0495 0x169c1c2838b0722 0x1b2a0a6c7f30c5e 0x1654307424b8102))) (q (q (w 0x7460e886f2867b 0xd8216ec2dd0971 0x108a1a9c37706ea 0x14741b2437188ca) (w 0x86c0e5855086e7 0x73401d41cb8432 0x99a01dc0b3016e 0x2841b240b38732)) (q (w 0x7364d18364816f 0x2c210cc23506c9 0x852058c18518ba 0xc0449d42678446) (w 0x1392002c0051696 0x21da180c43f0c9a 0x7440643778262 0x11c435401b8036))))) (q (q (q (q (w 0x42413e4379808a 0xf262ce89d4878f 0xd921eec22f06c9 0xe41b241dd83ba) (w 0xfae4e687ac8073 0x1e3a08ec11d06c9 0x10521fbc7ad05c6 0x1fa42d18627047a)) (q (w 0x12140f48c18847b 0xff61bc815883d3 0x7401f834b0825 0x1fe454786290616) (w 0x1e843f9874510ee 0x311438687a30952 0x1e14382822487ff 0x741b38a8f1002))) (q (q (w 0x105443b87f9007e 0x1e0c20b87f30c52 0x8963f988150c52 0x8943c483670f65) (w 0xbc42ff8226844b 0x200431489cf0616 0xc6a178c7f3151e 0x782185c383043a)) (q (w 0x276c1b241e1988a 0x101646a836486cf 0x22c0ac804701c1 0xf4c1c58be5146e) (w 0x41c2e28627108e 0x1a343478a8f1002 0xba617488150b1e 0x8f6313823d07d5)))) (q (q (q (w 0x1d0a12ec25d1841 0x1d2c08486fb05d2 0x8bc19f438b8212 0x1e2424a87ca845f) (w 0x8961c58224867f 0x19221c5c39b1001 0x231433143d38b22 0x1d1a1f5c58f06ca)) (q (w 0x5ac104440985c6 0xb6c34e441382da 0x1056255856485b7 0x26a221cc1cb1405) (w 0x250c103445b97a6 0x11b65e487c688c3 0x10e60d581210871 0x21dc0ac80f300f2))) (q (q (w 0x1d7a254c7f30b4e 0x1fcc42284ad825a 0x21c2267c75d096f 0x1b8226cc76b16be) (w 0x133c26cc4d905ae 0x6ac533802e89cb 0x209c04886248a7f 0x1cfc12887f910ee)) (q (w 0x2d7c4ae821d0a7e 0x169c16486e105ae 0x1584595453f8fe6 0x1d4370869f05ae) (w 0x1d8429f8365148e 0x1394345865306b2 0x300a272c75d099e 0xdb450682fd0e32))))))) (q (q (q (q (q (q (w 0x115c24d453f8766 0x10961d984250a7e 0x115e3b588a110e1 0x209c03d807f0c49) (w 0x1d6203fc7f910ee 0x16c43d44e589ca 0x14fe0d787010146 0xedc1c98a710e01)) (q (w 0x70c471823a8aa3 0x24145fb80d7051a 0x10bc601893710de 0x4b43af83b3084a) (w 0x154434f866f0c76 0xbf4246853f06ca 0xe3c27286ff0ec2 0x2a8c12c817681af))) (q (q (w 0xb14079821d10ba 0x70e0d585fd0baa 0x18e410e863f0a39 0x2cac1d9823b8a4a) (w 0xc9c43f85ad0546 0x7140e1863b095a 0x6ac0d7802f0526 0xa3633e86c0838b)) (q (w 0x1a7c25683b7056e 0xd9424e80750c66 0x1bfc3b580d7038a 0x35e1c784e50ec2) (w 0x14d2090c0f30241 0x1354277852906aa 0x15cc21483d9043a 0x17f43f486c1058a)))) (q (q (q (w 0x4b431d8635002a 0x23aa00ac6ff0ec2 0x1d7c1d983ed07e2 0x1dac39f88a1002a) (w 0x5606b84e505fa 0x24e422881bf0b35 0x17f42f887e9058a 0x52c31d86350262)) (q (w 0x1d843ad875f095a 0x25320a5c76b0dfe 0x7161d988eb07e2 0x1b0433e86230755) (w 0x71417086e105ae 0x1cfc450814b0766 0x1d6c272838f0ed6 0x563ae801501ae))) (q (q (w 0x35e0da84a906c9 0x16620a5c3910d0d 0x128c12e41c58c36 0x291c0db83650a8a) (w 0x4c606b813104da 0xd9412e83f910b9 0x4c4079815304ce 0x1a2c33280d70aae)) (q (w 0x1bfc3ac876b0ece 0x1d7422b80150ec2 0x6de1d088308263 0xb743608b5f0179) (w 0x1fe462280790eb6 0x169c2da86ff0ec2 0x2f62c785fd0fe6 0x99c1b280a10871))))) (q (q (q (q (w 0x4cc05e80f302a6 0x6dc34f86ff0ec2 0xbc43ad40bd893a 0x56407980790972) (w 0x1fcc2d380bd10ee 0x1d7c3b08363097e 0x2bc5a340bd8ece 0xd9414981ab16fa)) (q (w 0x1d8434f807500c6 0x9720dbc7670dfe 0x81437042a3850e 0x1e45af82dd82c6) (w 0xa8c1b2826718aa 0x1d9c37f8761036e 0x4c400a875d017a 0xa8e0b089e6817b))) (q (q (w 0x1d7a1aac0150ecd 0xe463b588a10a46 0xa8a1d0c355017a 0x42434886e108ba) (w 0xca4170875b07a2 0x28454c837f06da 0xd94031869f076a 0x1dac39f88a11246)) (q (w 0x4c405e83a106aa 0x10e41b240bd8eba 0x17344d082b08263 0xcbc47d818f0c82) (w 0x1d6425f83590ec2 0xd54345876b0ca6 0x1062151c75d017a 0x145446580f30706)))) (q (q (q (w 0xa741618a031226 0x12a40e181330526 0x19643b081f9035e 0x1a7a1aac58f093a) (w 0x20c5af807905ba 0xd9462a82230cc6 0x1bfc3b5858f06aa 0xa8c25b87670ec2)) (q (w 0x149a16ec015017a 0x1d721aac4b10966 0xe443b342dd85ba 0x1d6c2cd89388743) (w 0x284194836d089a 0x17c4114869f1532 0x163c402806306ca 0x22843b389230722))) (q (q (w 0x1d8437f876b0e7e 0xb7415180bd002a 0x11ac24c40158eba 0x168433540bd870a) (w 0x67c02282088547 0xb7604a8266808b 0xd921c2c4970ebd 0x2a3c3af439197f6)) (q (w 0xeac2eb83448757 0x155c3af8761097e 0x120c3b5849d0cda 0x1d643af8485108a) (w 0x24321a2c1b10a42 0xc021d5c4b10966 0x11a42b6829d061e 0x20041a5855710e2)))))) (q (q (q (q (q (w 0x12fc3b0875f151e 0xc0624e866d0a42 0x12c506848902e5 0xc043b5430f937e) (w 0xe141cd867a8603 0x1d8437f875f0902 0x1dac14e849d0c66 0x271c00a860118aa)) (q (w 0xc0412e8365068a 0xc0618083a1050e 0xd160d585331785 0xc0600a83010245) (w 0x1c6a1a5c10502b5 0x1b821c2c16b0406 0xe8600a830108e2 0x10bc040895308fd))) (q (q (w 0x20624e866d0bee 0x20449584d50171 0xa1c3b583270742 0x2fbc13340818602) (w 0xd943b086ff0ece 0x48c143808104ba 0x48411d4081802a 0xd14149812b0572)) (q (w 0x24444df804b0356 0x14b42508287061e 0xc041d98015064e 0x13544d241218102) (w 0xe8a11dc66d129e 0xb6419c8449014e 0x8ec3b540a78096 0x128409080a7093a)))) (q (q (q (w 0xc9c187852d0766 0xc040408287137e 0xed44ab40a7802a 0x5418086e1036e) (w 0x5409180a70102 0x31c04b408188ae 0x20409140a7807e 0xdbc3d04015802a)) (q (w 0x48627e84fa8103 0x25a109c21306c9 0xe0401e8329089a 0x1e41b181f91132) (w 0x9762e180628477 0x1d9c3b285571025 0x13841d243018ed6 0x19ac0de88870a2e))) (q (q (w 0x179c2f486070bae 0x9b422b43458bca 0x151406583450492 0x2114336866709ba) (w 0x220424e868d0a42 0x31cc18085570fe6 0x1d8437f876b0eca 0xc0426c875f002a)) (q (w 0x86c1b24301802a 0xd16277837e8437 0x20821d0c1170271 0x25c2c98309007a) (w 0xd8c0fc81af0476 0x6bc1b2409780f2 0xe961808122835f 0x11fc16b849f0519))))) (q (q (q (q (w 0xb5c1d9828c87e3 0x4cc0ce8624851b 0x22842558b331272 0x543b2875d0e7e) (w 0x12741f843018602 0x8ac2b0869e87e3 0xfc43b3851514b6 0x1b84457875f0a76)) (q (w 0x19643ae87650ed6 0x13141d143f1893a 0xfc600a83f08747 0xfe633482d70ecd) (w 0xcbc07081531029 0x143c1948a9881c3 0x8a411589130d3e 0x14545448a5b06ca))) (q (q (w 0x3843ac828d0ece 0x1d8432c86e10266 0x38624e876b0eba 0xe1c370828307f1) (w 0x1bfc3b086790592 0xe8a099c8f30d82 0x25a146c3b31466 0x2a2452d83650456)) (q (w 0x1d6414687670a2a 0x40c08380790266 0x12b4070887702b2 0x1bfc3b587650eba) (w 0x127432c86330eb6 0x1a2c32987f30b4e 0x1d6a00ac01507e2 0x169c2d183f10602)))) (q (q (q (w 0x5600a87f30d1a 0x182c2c889d50561 0xe9400a40978112 0x16a42098662802b) (w 0x4ce61d875881c3 0x8a614a82290589 0x93a115c0910695 0x4cc400424f854a)) (q (w 0x22bc32d88008267 0xc0602985368563 0x186411c821d01c1 0x15645c48383156e) (w 0xd944948a35083e 0xa1c26582e11082 0xd945f783a709d6 0x1d643b082871082))) (q (q (w 0x4cc091801509d6 0xa1c1d3434b899e 0x295c26a81c6870f 0x268c55181df0322) (w 0x1a603482350e02 0x1b040c880f51715 0x31cc1bc84350782 0x291c33180f3043e)) (q (w 0x1a41b28bef036a 0x15ac36d8b430d3e 0x163c37f87610a42 0x1a63b2868d0c8a) (w 0x1d9403482e90eb5 0x133c00a87610dfe 0xaa41cf40698696 0x1a6034813281eb)))))))) (q (q (q (q (q (q (w 0x3cc32789fb051d 0x1fcc2d387f906ae 0x1d62099c68d0c8a 0x1d7c267812300d2) (w 0x1a7c195823880d3 0x541c387591686 0x89611287648657 0x71c19981971225)) (q (w 0x144c26a84f90a16 0x7e411a82cb0a72 0xa6a0cbc3c30ec2 0x1444523821f0126) (w 0xd945f781990bba 0x2d0c34f8c73032e 0x1bfc3b287590e7e 0x1a3432285210ad6))) (q (q (w 0x8943ad4093884e 0xcac34586530126 0x6c4049c069002a 0x6c609184ce832f) (w 0x8963f7812d0cb5 0x10843fc81271001 0x12fc213834c824f 0x13bc2e4844a846b)) (q (w 0xa6e44889010802 0xedc53289cb1299 0xe044f189e08597 0xcce45787a68657) (w 0x2861db80a10a09 0x414080833d05dd 0x91c0af433d8212 0x168c3fc827d011e)))) (q (q (q (w 0x48c5d4434b8d1a 0x23c312827c869b 0x292a01fc03f0332 0x22e0458159008e) (w 0x17c40ab803f02b5 0x155c520403f8b8a 0x7420abc7890f1e 0x5e40be435783a6)) (q (w 0x5f60d0836482f3 0xd920d0c1a906c9 0x6b41b240a5814a 0x6b611983648353) (w 0xd920f1c1e306c9 0x8441b241ab8356 0x83e10783648423 0xd92051c0a306c9))) (q (q (w 0x68c1b2420d841a 0x8c611883648347 0xd92116c22d06c9 0x77c1b2420b8416) (w 0x8ce444836483bf 0xd920d9c1f90365 0x22ec1b243878c72 0xe8e4f08364873f)) (q (w 0xd921d2c1f90ce5 0x7e450343c3940a 0xfe60fc8a0e87e3 0xd92200c9ef06c9) (w 0x290c1b244198e6e 0x10960fc899e8843 0x2b6a213ca8106c9 0x21ec1b2442983f2))))) (q (q (q (q (w 0x112e42083648873 0xd92228c1f91241 0x2ee41b24457962a 0x11ae610836488bb) (w 0xd921ddc1f90775 0x2cdc1b244719702 0x11d60fc847488ff 0xd92240c73906c9)) (q (w 0xc0c1b24485952e 0x122641b83648607 0xd92246c80306c9 0x21741b244998a9e) (w 0x42e0858364893f 0xd92250c9b906c9 0x31bc1b244a3923a 0xd261a483648953))) (q (q (w 0xd92243c48706c9 0x15741b244ad9626 0x13163838364896f 0xd9226cc7e306c9) (w 0x27941b244e58abe 0xa860fc82a08a0b 0xd92248c49106c9 0xd41b2450b94f6)) (q (w 0x7b60fc81ec806b 0xd9228ec5b906c9 0x2641b240d581aa 0x37606e83648133) (w 0xd9202cc05906c9 0x7e4088402f805e 0x13de27b83648223 0xd92291c7f506c9)))) (q (q (q (w 0x8bc1b24525925e 0xbae1758364845f 0xd92245c48b06c9 0x17541b2435b86b6) (w 0x111e22383648a4f 0xd921a3c34706c9 0x7e41f5413d827a 0x72e0e5836487d7)) (q (w 0x2c204ec09d06c9 0x2841b240b183f2 0x3d607a83648143 0xd920e1c1c306c9) (w 0xcac1b241f98476 0x24e40ce80a68477 0x1d9c03184ab1352 0x163c2f885c50eca))) (q (q (w 0x1d843b38c6902d6 0x12bc2a240a78dfe 0x864050416b896a 0x24e049875e8143) (w 0xf6a195c1970ebd 0x2bbc47d436585c2 0x31cc3b3822908f2 0x12742fb87610eca)) (q (w 0x1f2a25ac68b0ca6 0x2f643824529894a 0x52296c16d0e1a 0xdec3ac4533885a) (w 0xca41b5838300f2 0x23ec56c846105c2 0x31cc3b38199116e 0x16a424e86590eca)))))) (q (q (q (q (q (w 0x194c34686450b1e 0x1b021b5c4b50d16 0xcac2e0823517c2 0x163c2e2836b050e) (w 0x42409342358ebe 0xcac4c08235010e 0x54143826d0ebe 0x1104360412786d6)) (q (w 0x154c34f4235852e 0x8d4031832b8dc2 0x1b821b5c767002a 0x118634f837b8aaa) (w 0x49c1b5875918b6 0x19643b38515002a 0x5b41c24127893a 0xe1628a80ee86d7))) (q (q (w 0x1d7c547838b0cf5 0x18a25ac7610dfe 0x1d9c2b0869f046a 0xd8c11a80a68a6b) (w 0x543708535010e 0x12742fb8229096a 0x29e13681270ece 0x42405388150eb1)) (q (w 0x12d43b28535010e 0x9b424e85f70452 0x29e3b380150dc2 0x143425580471225) (w 0x14cc0c7808711f6 0x169c28a80a7097e 0x12d434586530fe6 0x49c2d0864104da)))) (q (q (q (w 0x17dc11486ff0ec2 0x11f2023c767093a 0x1812053c2fd06a2 0xa542d4808f0202) (w 0x163c1338199007e 0x1d8437f876518aa 0x1964077403f8446 0x248c1118c55093a)) (q (w 0x145401f84bf031f 0x1d9c37f8127008e 0x11e17b82de807f 0x2572093c5f712f9) (w 0xff2185c8010616 0x1ee2c785c500f6 0x7bc30d8247104d 0x16643278b6f033a))) (q (q (w 0x1a3432285a102f6 0xf5400d807c833b 0x21c56881091352 0x17141368549086a) (w 0x1f634686670b1e 0x56c5b7801b07a5 0x1f4123827104de 0x1ec0ce82970d82)) (q (w 0x24c050869f1756 0x12742fb852104da 0x1a34322858f0b8a 0x1bfc01f80150ad6) (w 0x24e3b28c730ec2 0x144c2c584e70a6d 0x29ac25081d709f2 0x1274319895d043a))))) (q (q (q (q (w 0x1914192895c86a3 0xa545c643258d1a 0x1d940cc83d3864a 0x148437f876118e6) (w 0x24c3468645007e 0x672049c0150ad6 0x58434f8bab00f6 0xfc29086e108ee)) (q (w 0x1d8437f849d0bee 0x1d9411a80150ad6 0x24e049801518e6 0xf744b3434d869a) (w 0xd361a6875e87fb 0x584128807f0d3d 0xfc370847705ae 0x5411a80150126))) (q (q (w 0x262c4d8407f869a 0x13bc1a2837d05c2 0x13bc4a384448127 0xf1410c8406868b) (w 0x1fc185803e869b 0xe7433d430b802a 0x8644008a8f0d3e 0xc2c1498295023e)) (q (w 0xfc37f87610ebe 0xdf21cec07f002a 0x6b42d643398672 0x85c21a801107ba) (w 0x2d5c360898f0732 0x1d7c1858293052e 0xe7401f807f002a 0xa4c1598b568023)))) (q (q (q (w 0x11d4143875f0616 0x9b403f803f0022 0x8d44ae4011802a 0x13ac0ea8a57043a) (w 0x4401f807f002a 0x13ac429831a8023 0xa1c21683a6807f 0x756008873e80ff)) (q (w 0x25dc1be821d145d 0x75c194869f016e 0x145423c88fb181a 0x1d9c3b2875f18e6) (w 0x1a2c329849d0cb2 0xf9c2ed89ba842f 0xace1758486846b 0x6c2175cc0d0d4d))) (q (w 0x440f34217842e 0x111c21d83b08617 0x26d40ef872b1622 0x2834098843906e6) (w 0x98c1ab050e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1992478062234533183494),(2,8523377660581765038215),(4,963884132261617799),(6,98967590600843),(7,98967590600851),(8,1523767),(10,2031802),(11,3689528977419910856710),(13,63228830932999),(17,59485062437019639940397353020015870024),(18,109962371203209),(19,1396207699544703031),(20,136903090692231),(21,74962293196215708481609896),(23,8892371076209278074926),(26,8486434621845811585070),(27,15906488491),(28,8892172917275247042606),(29,515043508537341656271311437958),(31,75264524642100071154237607),(34,50184320121860138040179832348880232454),(35,1040448076048335047),(37,14698537099),(38,9187564036076602826866),(39,66528037576759),(40,62128514523178),(41,1941675),(42,9150621008333282263137),(43,896298210482859108517422383110),(44,9150517408498549981230),(45,981898531509198990),(46,936862535705043083),(48,1121499123901980838),(49,7583760401),(50,131953878040623),(52,123159128260791),(53,8117346601489736564881),(54,7563872220035077537937),(58,54978735783953),(59,5838921742),(61,6576807947),(62,616540385219934698060273565730),(63,9187564043226247184499),(64,8265123242996786757658),(67,14362787926),(69,12323713132860325617675),(70,9150666050928169631791),(73,108207753141029769126404134),(75,36573695603845149837352966),(76,61057026490673648194641966),(78,1085458779393286190),(79,9150666038282174726191),(80,1085481321864765486),(81,113809051181102),(82,113809051148334),(83,1121523315238363278),(87,131953543487632),(88,4868226487533263457290449174183983),(89,9187514493733734596722),(91,113809185431598),(92,8121114728),(94,193520556695629),(95,91816939282502),(105,13208413755560453529638),(106,9150620991289979502638),(107,127005874577434),(108,1116992773347549288),(109,1171482),(110,1116995521522630702),(112,1950113617454424078),(113,131956496031856),(115,64987621918987124745617555),(119,911160140858078926698029908002),(122,9187316318854703898670),(123,1859771),(127,1532018),(133,1080966727187955758),(134,968367938397724810),(136,11142482000992471924750),(141,377),(142,9150666051479267237934),(143,9187564043223495475315),(144,8486484171882576576554),(145,1794162),(146,8043748803868984664179),(147,27650302008),(150,23623114843),(152,5050914272351226790656313278750766),(153,250478230578380771200092570461841291067402),(156,1035928528602734689),(158,9187564043223428407342),(159,9150666051479267647654),(161,11437499269896189689875),(162,8043591158639566749851),(163,15034097850),(165,62128917274703),(166,2332724721747607972720090565328922),(167,9597280311),(170,9150666050926558445615),(171,111834788935354930308956210),(172,19193348110),(173,19193315342),(175,3689560507566581235718),(178,100066027823130),(179,13355960685452182904911),(181,203417369485362),(185,91819019944070),(186,34155844189823364875296802),(187,98416089710726),(188,9150666051473898553478),(189,222108060024866),(190,100616656707630),(191,95117554827398),(192,99515601338502),(195,1657386792527863825),(197,12987516754064487088144),(198,981898531508928527),(199,4169450605496899067938),(202,3800479664988045328394),(203,1008919578711842913),(206,163354646046374792111933984048456461991946),(207,10847144912192706764806),(208,100616522227758),(209,127004935774254),(210,9187320822454533054599),(212,127004801294382),(213,127005875298350),(214,132503030800430),(215,932347389729103918),(216,15033909362),(217,1035920284480225327),(218,5301985306),(219,8855477589161370845299),(220,1612345298024603689),(221,7302553858654636807934968194465862),(222,66528171884636),(225,130874743193278068713521198),(226,3689596534713930145802),(227,63228898762790),(229,833264898251276334),(230,1085460978416574510),(231,544998783407841367),(232,136355549249651),(233,123708950945945),(234,1523894),(237,163830319898634),(238,102815948431406),(240,103371644061222677013782550),(241,102815813951534),(242,15100985398),(243,12214755382),(244,4243201550248355487778),(246,62870452059533946307805231),(247,1823976541990764550),(251,1085497268072366281),(252,4422077860617513885384143934709766),(257,1360149213027319846),(258,68009715026031669142495374),(261,97318256042030),(262,97318255845422),(263,97317987409966),(264,94019452526638),(265,792727002435403815),(266,450386354170511374),(267,8855473106454075359278),(268,132503030603822),(269,93469629595694),(274,1585399024861167713),(275,14315123814493904920648),(276,175929444196393),(277,157235464822791),(278,97318390079534),(279,8892366574258851520558),(280,97318121644078),(281,932347939015188526),(282,542282724607446530055564550241),(284,1121528813870309552),(285,69520872489714884996612142),(286,127248593081348227099713558),(287,9187564043223227007144),(288,72846304045475188767637681),(292,168228903346194),(293,118207701319704),(295,1121514516997644435),(296,123705259122711),(299,93469628833838),(300,100617327632498),(301,819754100241612915),(302,9150593966939610808337),(307,508961736628649998),(314,136355885252723),(320,522480784801194034),(321,1841990940500246534),(323,1859699),(326,9150670554529072275598),(333,614091105789585084339478462614),(336,69823804979453883109933103),(337,12986958241185877262370),(339,1013424279260496014),(342,1044962120432017454),(343,1121498023584948377),(344,131956026753121),(345,62568774178110179411845166),(346,136351858475160),(347,1085491219147202705),(355,8043735295270669844679),(356,157236270325771),(357,8892312542059513118865),(358,30789547016206),(359,1842027226464641058),(360,1805998431794724936),(361,14698111115),(363,132506251927705),(365,55011437963718946114158640),(366,508961738776240162),(367,14228750536),(369,63228026216527),(370,19194372110),(372,34760417793613067830550562),(373,13577785502141418053722),(375,12027664488512367419398),(376,34760380900124920679948366),(377,117112149532786),(378,6936868841790956866801777521115151),(380,916150590515426508145647042576),(381,1085494518957662409),(384,132505111232683),(385,1040455773166034990),(386,927821796849270799),(387,569518312461471699435135221875),(389,12483739763),(391,8523413695980551921847),(392,1504258905692782599),(393,827016489835519112375316299790),(394,936862531476611143),(395,968387731620216967),(396,981902380739747955),(399,8597025012095827361942),(400,128103306305670),(401,463901001410535466),(402,2434166482140530021330243679469602),(403,132506655137993),(405,1121520016166436880),(408,252231819058135054),(409,126458467762273),(411,12175256455500821782538),(412,986402681496641678),(414,23576710133417695477161994),(415,1080990368231374945),(418,75264524637602519310827727),(419,72845123255674644926128174),(420,7896138809286270738478),(421,284756434210481369888887980054),(422,1085491215993020462),(423,1855545175393804336),(424,5050916747928151249509963276943406),(425,71334740857013389673750668),(426,202317723639856),(427,9150666048179457433715),(428,199017712181283),(429,8707705471039519727662),(434,109407246106646),(435,1085462629361762350),(436,15975704552955713871886),(437,166042362306595),(438,1040455223410811022),(439,8265069139327850340378),(440,8043748798918967836787),(443,6107086867),(444,6576889867),(445,136904298676369),(450,111225603132086411176837154),(451,64685206127272410330783790),(452,9150670554527729844392),(453,7584096329),(454,1612416767421636646),(455,14631256179),(456,1040455772025577518),(457,1085485721588998279),(463,93469830922286),(464,8486470648441726771297),(465,8486322022506594091054),(466,8486326530504804843567),(467,9187564043226314358990),(469,1657386792058101839),(471,1121528814205788361),(472,116562259992721),(476,103372345069009481228836886),(477,8486470650642897723439),(479,132506252378321),(480,6863013045421294633075),(481,657603620183785518),(483,1396163716932059174),(484,30226503018489367052378118),(485,75264487744095128156168307),(486,1117015867520909405),(489,59485386977857125842466695641469075490),(492,14430077081),(493,47834259308566),(494,132503030833198),(495,199019188535338),(497,648584874647511056),(498,1080930438875078768),(500,968387731620257906),(501,8855085728705661911054),(502,15101255884),(503,75264487744095128089059443),(504,8523413684433464639535),(505,1117024656701653048),(506,111834788980404120722473010),(507,9150566958536456036439),(508,69823804979453883109654575),(509,981902925864427635),(510,9187564032779745599534),(511,8265123247396108296214),(512,1040428282355720238),(513,136355885195379),(514,1121528812326428718),(515,1085491219214500000),(516,8043600134497303650358),(517,9150666051479267770566),(518,54407565547911714012545164),(520,1117012562409021515),(521,166029410197518),(522,856740953425293853940064641050),(523,188022327394326),(524,792727003308638254),(526,15436669079),(527,9187523502031762809013),(528,968374537145081902),(530,9187564044321865908271),(531,96767157788718),(532,842267698452914223),(537,16711950540),(539,1117005965138223182),(540,1040432130646196270),(543,1824012830304206920),(545,16711778457),(549,1044962122311065646),(550,6107512851),(551,9150666050926625734753),(552,8486331036855090610223),(553,131955220652110),(554,1121523862913581171),(555,8080516174183534911534),(556,916145150349553544317935140914),(557,391843957598109710),(558,842268247806033966),(559,1747451636638908488),(560,136904298676240),(562,119860928594035),(565,74962256293718160435380270),(566,25234964581),(567,1121528813870080169),(568,1085468126920122414),(569,121510733349021),(570,9187564043226314096687),(572,63229502742570),(573,123160135155868),(574,16711868620),(575,1085468126852767790),(576,6899875003423855263790),(577,193520556695625),(578,1121523315976249390),(580,64986515114352048893673518),(581,9187564043226314006574),(582,8597218666330316947502),(583,1666451723256750181),(584,8892371099300633321518),(586,7584096335),(587,23623114844),(588,810742502202130478),(589,1085491220020101280),(590,413),(591,1040432131183132718),(593,1085494515199189038),(595,950359589014364275),(596,1040445324785672238),(597,157236001693722),(598,1040432681274720302),(603,72844680538322124657705006),(604,1040449725315334286),(605,98968060395688),(606,1080943082922696719),(608,9150666037732418633775),(610,842269897073451054),(615,15034171578),(616,113647919167146770964578360),(619,118211661652110),(620,7637758284318683316270),(622,1693419988130259017),(623,13208413748962376736809),(624,4464562479132198584337),(626,1085466478256726062),(628,15053083657681976754216),(630,1504252308690165830),(631,132505379938511),(633,136351656902704),(635,824250549150687278),(636,63229167198250),(637,8486430078658799058986),(638,8486484121854327513130),(639,9150666051479267508390),(640,14832722120),(641,842273747646120104),(642,1040455770146414638),(645,1040455770548789294),(648,100060860121135),(652,8707673947492133757067),(654,932341891030114350),(655,98967590625448),(657,842267148361449518),(658,1040455772629164078),(659,1950149901875003414),(660,1080990362124550243),(661,927841588460838938),(662,13356424607341898162211),(664,1837523629186318408),(665,15101255866),(670,8117382630286755520652),(675,63779392602162),(677,123709890822301),(678,75264524642109966758838415),(682,136904298438801),(688,123709487816849),(691,1288082823433101326),(692,69823509831548701609443443),(699,981868287690743863),(702,132505379897520),(703,767597786022712930382746411058),(705,747675611589697582),(710,1080992018774810792),(711,432),(712,1751918947952836614),(713,8486466158039661658246),(715,30239791308823),(718,1824007879146037254),(719,207189223567081478),(720,224856839094306),(721,3449143),(723,3514655),(724,3547439),(733,3318043),(736,8855477611153751400601),(737,1117015865104793657),(738,3547423),(739,216060746072098),(743,824241204979908742),(744,3186983),(745,213858098962442),(748,3350827),(750,463901001343385614),(753,3186995),(757,3383607),(758,86322065752154),(760,3547447),(761,927821796849270862),(762,1035908187906162790),(765,1117024661197971568),(766,3547457),(768,16107921520),(769,3219787),(770,6125535302819505553570406605144070),(772,1837523630058872904),(773,1823983689890152463),(774,1121528813870309583),(777,1080944184179867760),(778,28789915662),(779,3514703),(781,1751930493898776586),(785,3383639),(788,3514711),(789,596756620472197869228625821872),(791,3514715),(792,1116972981198831736),(795,13577312604388663763017),(798,5839044663),(801,132505983885488),(802,3449191),(803,3481959),(808,131956428611680),(809,3416427),(810,3481963),(811,1013423729370775712),(813,8855419053355559501905),(815,409871001766641678),(816,819734300642893839),(817,15975330754186642210830),(819,3449203),(821,1837662168725332047),(823,1950113617387208721),(826,9150670554527931400392),(829,3689785715037888118818),(832,7785554012),(833,7785513052),(834,1441288232415461424),(835,6510305360),(837,416),(838,420),(839,424),(862,132506654736553),(892,554663029812921475432974958618),(894,819735405792378934),(896,102264380407942),(903,981864992377716826),(905,1008886590141939808),(910,1693419988130267185),(920,1121528813870399686),(1008,1612416773058781282),(1010,8486484176278274039822),(1012,3449209),(1013,1504252308622983182),(1014,7600900817820719300686),(1015,23623114832),(1017,428),(1019,5301813265),(1020,180238),(1022,8855473083357954695207),(1023,102264245706767),(1024,794704),(1026,8120623152),(1030,63228831383590),(1031,66496860624034254516519052),(1036,50583642456090),(1039,544997684231667760),(1041,11142297321521979711530),(1042,175929444204591),(1043,30790016974870),(1050,1396182408629731366),(1058,3514721),(1062,3481903),(1064,30789546983438),(1069,463901001410535438),(1071,21476352048),(1072,1121496924475826326),(1074,136351656902713),(1076,355825057190330382),(1077,6577274922),(1080,8121114680),(1083,213014),(1088,63779392733266),(1089,13208413754460270542886),(1090,12618554831199376433222),(1091,6510313552),(1095,842274297670213779),(1100,981898531508961418),(1108,199025228611682),(1110,1666398390298755122),(1111,794715),(1112,136349642858551),(1115,13208332681418425950255),(1116,175929981067312),(1128,118211594215559),(1132,9150670557827942711496),(1136,100952906816085069752877070),(1139,1450040),(1140,1914056233065988110),(1143,7583957040),(1144,13826056343),(1146,63228831416362),(1148,50583642456143),(1149,199019188731978),(1151,30239925518358),(1152,1040449725517127830),(1156,1237006),(1160,1085494518957400233),(1161,450385254390497290),(1167,8486466158589753508040),(1169,66528037232687),(1170,13208413754460270772294),(1173,8560329705974331457736),(1176,130304208887976),(1178,1013427028039540881),(1194,188022327492663),(1198,458800),(1200,208914994831452),(1201,1540294300318351379),(1202,1666430276203339874),(1204,132506990280785),(1205,4132543606551738720290),(1207,75264524642109967228846280),(1211,96768432914478),(1216,1121523315976560841),(1217,1044962122311319758),(1220,842273746773524627),(1222,1747451634289860642),(1224,9187564042676491477199),(1227,1044962122311327951),(1228,886437913989574825051809439842),(1229,1035945575999725770),(1236,157236001693710),(1239,16175046832),(1240,132506722107595),(1242,96768164479022),(1243,136354475983053),(1247,1040455772629557383),(1250,1040449725315375251),(1251,9150666051479267893455),(1258,1819509228327788578),(1259,819754099772031030),(1277,891425033308082321392344514600),(1279,98416425255046),(1286,1040455773166624934),(1289,968382784086392978),(1291,1504245711217672239),(1292,72543814313632103021019278),(1293,1040432681274703918),(1296,936862535705018507),(1297,445878354550276102),(1299,127008760782983),(1300,1693419988063158328),(1304,113808983597131),(1305,132505044328590),(1306,1121528813870399654),(1307,2332724718724998253256490438705158),(1308,121510666264714),(1309,1049465171377447046),(1311,126458200121478),(1314,113259361722383),(1315,5301985302),(1316,981884784526180375),(1318,1657386792527921199),(1322,6899902037667010003090),(1323,132506721845420),(1324,8523413693231168536710),(1326,127008760971335),(1330,1085497266461343889),(1333,136905372336297),(1335,123159933321309),(1338,6899902037667010003095),(1339,1035927977571672118),(1342,127558852501670),(1345,1585329197751697487),(1347,1612351895497400358),(1348,13577348635934797389871),(1351,794716),(1354,16108036281),(1362,202317723664432),(1363,1085491219280551951),(1368,8855364996965891448886),(1370,927841582420713487),(1372,123159665287320),(1374,113260167823457),(1375,1585320401255915597),(1376,9150670554525783654568),(1377,132502963716201),(1379,8523413690482456576143),(1381,569518312424582741825109966982),(1384,13651108585133172252722),(1386,1035951067315855456),(1388,202317723467823),(1400,1116992770998689846),(1405,175929980952593),(1406,6899906541816393212043),(1415,842274297670353043),(1419,1121521114201645228),(1426,1008926177123631179),(1428,1008905284121591904),(1429,117660227665943),(1430,117659959230487),(1431,1035926881885814886),(1432,1085495067438088337),(1433,1396163716999208998),(1437,8744693534779314937998),(1438,5903665253400680947805),(1441,6510206993),(1442,1040432681274515591),(1447,8043185754948442865670),(1451,1121530463808970936),(1453,15975961310915394396174),(1454,1396207697397170198),(1456,113259563843727),(1457,8486515704233438339277),(1462,74962293182698311858643142),(1463,891425031574052344718489354278),(1468,1085491220019650705),(1473,8855446081557708406826),(1475,936862535235256395),(1476,1121528813870252205),(1477,1010267275345448851108805279782),(1483,15975704609030874193934),(1484,136351656935481),(1486,1117012562409168989),(1487,1288077327485820945),(1491,936862535503691847),(1493,175925551767569),(1497,9002839869819446370457),(1498,1950106471165780006),(1499,1121528812259319953),(1501,1080977167783157775),(1504,1116992772810154000),(1505,828762946549137542),(1507,53332421500945),(1510,981902378725490711),(1516,13355960679953819361322),(1517,1085481322938507406),(1518,1117005969499996217),(1526,13208386727914703872047),(1528,981883686357368922),(1536,8043712753078981705863),(1537,72846304009446391815987376),(1538,517964540790104090),(1540,8117490718327281238161),(1541,111230030769504917283151920),(1542,202317723607057),(1543,1040455771018895529),(1546,2957639),(1551,842273747645841542),(1555,8043428996612623147089),(1556,968376736571383955),(1559,96768433111086),(1562,157233317101585),(1572,1080977165501472815),(1574,343),(1577,5838921754),(1578,7583760431),(1593,126456320385123),(1596,91812912316438),(1600,109416642148230388211515466),(1602,1666398390298886194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c09880b7036d 0x6c400a82170263 0x10b45b18432836f 0x77e0db8015071e) (w 0x226210bc533036d 0xcec219430b9596 0x6bc10b85930616 0x77c00a81b70246)) (q (w 0xfa4380421783aa 0x2caa18dc0a3035e 0xc6c3fc86e103a6 0x7540ef821700f2) (w 0x4c400a41b7836e 0xb0c0774131836e 0x127428a81c30cb2 0x12fc37f87670b1e))) (q (q (w 0x6dc00a856b0262 0xdfa098c1d5035e 0x28cc23e8309028e 0x7540d78131002a) (w 0x51c1d48338828f 0xf020a3c131071e 0x12c0d781731212 0x6be03c81d5071e)) (q (w 0x11f40dbcb2b0ff1 0x93c00741c38886 0xb641d4834507fa 0x51c03c81af0386) (w 0x4c400a838f01ea 0x541c7899103aa 0xf7415940f58262 0x36098847f001a)))) (q (q (q (w 0x3a059c2f30165 0x2cc27783fd080a 0x1c04091804d04b2 0xa4091804d001a) (w 0x75409880f5002a 0x541438a34801b 0x75400681ab0262 0x72c1ba8b88809b)) (q (w 0x4f451a8b17055a 0x134017801509d6 0x4c40ea800d0356 0xbe1d982a6801b) (w 0xdfa026c3830629 0xcaa059c40b075a 0x1bfc3b0858f0cde 0x57a07ac00d002a))) (q (q (w 0x6e423c80bb011e 0x1d94639870104ce 0x315434686450ec2 0x163c2d4836b001a) (w 0x540148601001a 0x10fa091c04b03aa 0x18dc1cb817b0ab6 0x2b640dc84630d06)) (q (w 0x31cc032875d0a2a 0xdac3b087670eca 0x1d7c32c85a90c8a 0x3424e858f0d1a) (w 0x3152032c1b10246 0x1d9c091c223070a 0x127432c84bf0ad6 0x342c785a906d6))))) (q (q (q (q (w 0x11a032c065002a 0x11e1d8837f00ba 0x247a02ec0f500c9 0x8d427a85131152) (w 0x8740978b3114ca 0x1fe4070815901e6 0x1a7c1db899900f2 0x1d7c639870100ea)) (q (w 0xa437f87610eca 0x163c025805d03aa 0x1fcc2d3868b0ca6 0x3400a868d0c8a) (w 0x1e4070404b899e 0x2cc44d8821d06fa 0x163c03a869f076e 0x13ac00686ff0ec2))) (q (q (w 0x6c402e804b002a 0x1764d8837c8097 0x1bfc3b0807508c1 0x3600680150096) (w 0x144c19483af123d 0x1d22025c4f911ea 0x460068011032e 0x6c4008800d00d1)) (q (w 0x19634387468023 0x1aba034c5330021 0xa7c36940f58ac2 0x43c0d0828e8263) (w 0x4e427b809c821f 0x542208010813b 0x360068758827b 0x541bd87ff036d)))) (q (q (q (w 0x1a4008800d027a 0x4609c8712801b 0x563f9862903c1 0x1f3a034c5810019) (w 0x13e209ec7d308f2 0x320a3c7b30ca2 0x94c0064197849a 0x6c615e800c835f)) (q (w 0x320a0c1410019 0xafc006413b8276 0x4de09b800c836f 0x320e1c2c10019) (w 0x77400640ff81fe 0x7560f1800c8397 0x320eec2bb0019 0x223c00641df84aa))) (q (q (w 0x78e119800c83c3 0x3210bc9890019 0x29d400642339426 0x93652a800c846b) (w 0x32129ca7d0019 0x10a400642558a06 0xa3e587800c84b3 0x3207bc0f70019)) (q (w 0x115c00642ad95fa 0xaee22e800c8567 0x3215ec3bb0019 0x1fb400642bf9852) (w 0xb0e240800c8583 0x32179c46f0019 0x184006410b8216 0xc2625b800c80c3)))))) (q (q (q (q (q (w 0x3218ac4c50019 0xd4006431b863e 0x26004800c806b 0x3201cc0390019) (w 0x37400640d581aa 0x16602c800c81bb 0x3218fc5230019 0xd6c006422f845e)) (q (w 0xce660f800c8657 0x1262006c1a50019 0x29dc2a441a5873e 0xcee08080c3018a) (w 0x26a413e80790425 0x84e2f885c50212 0xc5e00480a5062d 0xd16154817d00c1))) (q (q (w 0xd6e53b8af10a85 0xb321b9c4a50f9d 0x275c03c83758532 0x6960d6821d034a) (w 0x1472008c0110c61 0x2342052c0a51802 0x1c1fd89b508ca 0x34c41a874e86f7)) (q (w 0xe5e23c874e871f 0x1e121ccc51509f9 0x2ac4032439d8756 0xf7c208878e80cb) (w 0xeae0eb8b82873f 0x1d3c3a38bd90e85 0x1ea45ec878a875b 0x4145a743af8f96)))) (q (q (q (w 0x1e40ac87f90182 0x75c02483290476 0x1e9c252847911f6 0x163c2e287470f52) (w 0x126457868f0caa 0x186c19e86490375 0x3fc03480488377 0x8ee22680568093)) (q (w 0x11a431b85d308bd 0x2a0c04584790a2a 0x1e8c3d487a7017a 0x18cc2c785c50f02) (w 0x1fcc30b849d0cb2 0xec622984fa817b 0x156c48984db0045 0x1a402482b08047))) (q (q (w 0x320419a89128093 0x1e8407f87af028e 0x1ed4114868f0caa 0x1d24034858f0bfa) (w 0x182444340498092 0x2bec27085a109ba 0x1e8c3d386a70aae 0x163c2fe87ad0e1a)) (q (w 0x28a2158c49d0cda 0x8741ddca5709aa 0x12743368299100a 0x28c443543c1845e) (w 0x1641b981d70d0e 0x28415883c101ba 0x8bc2468a568563 0x1a4158804887bf))))) (q (q (q (q (w 0xf9e45787468563 0xac607f80690562 0x1fe40c6c2e10319 0x1f41378271101a) (w 0x1e9c25283510aee 0x1a445780350e1a 0x1a41f380490562 0xeec07f42b181fe)) (q (w 0x1ee42e18805043a 0x12743368749045e 0x193400e859c845f 0x2dbc26388770ff2) (w 0x1b2c03e826f04e2 0x2b5403d819d052e 0x2eac117856b01fe 0x163c34785fd0c8e))) (q (q (w 0x1ebc38887a10d52 0x1a415887490f66 0x7602480a10a42 0x129433584df0b41) (w 0x1eb438687a30f4e 0x127431987470f02 0x15a03ec68f0c8e 0x23e411582c907ae)) (q (w 0xf045ce878f06e6 0x1a3c32a858f0b8a 0x17640ed40a180fa 0x1d0c1d682c90cd6) (w 0x171403e80a10e96 0x195424e86330b1e 0x7403480490d1e 0x2f6407f407d81fe)))) (q (q (q (w 0x195411582c90b3e 0x163c347844d0b8a 0x1ecc3d08783164a 0x74034807d0e92) (w 0x2f3417a89a880fb 0x1d1c3c0870d0f4e 0x171404384150c52 0x2863f9862f0b1e)) (q (w 0x2841a884350aed 0x22bc07f87470f4e 0x6761e788f88143 0xb241158b250475) (w 0x1d243d0878315aa 0x1a3c2e286550142 0x1a403e80ff0b1e 0x2fa00ec01d0092))) (q (q (w 0xc5c02a404985c2 0x119c28b81bc80fb 0xf5c12485e505a2 0x22042a284dd079e) (w 0x1274336826d0aae 0x1ebc3d9868d0cce 0x1f43dc8ad50f42 0x1e0203ec01d00d2)) (q (w 0xdc2050c10b092a 0x7a43bf40bf8742 0x22c226859e83b7 0x2fc0ed832f17b2) (w 0x1294296892505c2 0x1fcc30b858f0b8a 0xe7434786550c8e 0x1c24e86590216))))))) (q (q (q (q (q (q (w 0x2fe19f844f0026 0xdcc197808b0475 0x163c2e280bf0f1e 0x1a3c32a87f30c2e) (w 0x28422780130216 0x1e045a186a68117 0x2fe38281da8143 0x164429882270339)) (q (w 0xb24241844d0506 0x2fc1978359157e 0x163c2e2848f0142 0x1a3c32a849d0c66) (w 0x952050c68d0cce 0xe4210837b035a 0x27400980a10073 0x4dc0c040138272))) (q (q (w 0x75c06a409d8276 0x1f3c3d6878f17b2 0x22c009868f0caa 0x4e03e801d00d2) (w 0x15c04882ed0cbd 0x2c943c1844d0592 0x4c3d987a115aa 0x163c34785c50caa)) (q (w 0x4e07f806900fa 0x75c1c080490435 0x23ec23c80b70652 0x1263d384a505d6) (w 0xb8400d86d903f1 0x3cc156880d0ff2 0xa2c5e1831f0322 0x954152824f00c2)))) (q (q (q (w 0x2ac05b82bb0932 0x8a03ec029068a 0x258419a832d0736 0x118c47d868708f2) (w 0x1954323849d0cfe 0x1aaa011c4a50d1e 0x1f401184b3030e 0x127432c8363081e)) (q (w 0x7541a481c28117 0x2dc15d830b04aa 0x70a048c029068a 0x20640eb80a1825e) (w 0xf442318479048a 0x22c247802315a2 0x124346866706c6 0x127432c868f0caa))) (q (q (w 0x3bc4ae40238216 0x14544b0855b02ea 0x1c5c3dd84630d0e 0x19fc32a80490046) (w 0x15ac24e868f0cb2 0x2dc15d40238216 0xb641d483fc8093 0x11f41d48a208117)) (q (w 0xa9403040ab8146 0xd140e582110a3e 0x1743f0837e816f 0xa4055870e817f) (w 0x11f40458bf082eb 0x5d61a28175049e 0x5d205fc4a5017d 0x1fba0bac023115e))))) (q (q (q (q (w 0x218436441878706 0x1fe419c80f301fa 0x61c05f80790146 0x127431980290f22) (w 0x5620c3c68f0c8e 0x1e42c785c50142 0x75c05183390143 0x1a1c1c1804b017e)) (q (w 0x191c0118029030e 0x4c19981750d1e 0x244a011c069003a 0x1a3c32380630372) (w 0x1f603e80908097 0x1ebc085804b028d 0x12e3d98ad500f6 0x1ee01480ab0e25))) (q (q (w 0x93c23e808b1651 0x2ca203dc34500f6 0xc7c0f182ad07ba 0x2dc050408b8e26) (w 0x1bac045800b0616 0x1ec3c98ad1048a 0x199c03e86a90096 0x8c3d987a10d1a)) (q (w 0x4c03483450052 0x3418f4023803a 0x22bc05e400d8396 0xd82025c02300d2) (w 0xef428d806f0c86 0x1c3c127847d001e 0x1a9c10c83150686 0xe41a287811686)))) (q (q (q (w 0xc4402b406f915e 0x1e4202bc32f094a 0x1e0438687a705d2 0x22bc3468667091e) (w 0x4c034804b00de 0x15a009c023003a 0x185c32a801d8592 0x1fcc226868f0b4e)) (q (w 0x1ecc3d08b250f06 0x3fc03480230026 0x1d3c44187548027 0x12e23c87a68047) (w 0xf4403c89a906b5 0x1fcc2d380870616 0x3d202bc68d0cce 0x34c14c86f100c6))) (q (q (w 0x8e34786470046 0xb8401181910b05 0xe5c09e801300b6 0xd5c128402383ae) (w 0xe5c011807902b6 0x4c07187f30b4e 0x38c025805703ae 0x4c0ea81d7063e)) (q (w 0x20140f2402380d2 0x8c052821d027a 0x7540eb801300d2 0xa3410683008047) (w 0x8e00980230766 0x75c07185150241 0xc7c03480130046 0x2b040e489b480af)))))) (q (q (q (q (q (w 0x39c13a406f94ae 0x39414981af04d6 0x1a14162851f021a 0x7540e5821d035a) (w 0x36203dc49d0bee 0x3745b0834d02c6 0x4c52b806f09aa 0x2f045cf83ac80fb)) (q (w 0x1ec162808717ba 0x15c03e821d0432 0x17dc0e581d7063e 0x19543f985a7093a) (w 0x15e03480230d1e 0xeba025c04b0f51 0x19540eb81210a2a 0xb5c5cc407d8d1e))) (q (q (w 0x12742fb8685058a 0xe0c08488e08117 0x8cc29b8087179a 0x1e4016815b006e) (w 0x22c10e806f084e 0x185c02b800700fa 0x72c01187f30b4e 0x2e62011c01300d2)) (q (w 0x87434282c503a6 0xfd41c78191185e 0x35400981c3048a 0x163c2f8849d0bee) (w 0x1a34333868f0c8e 0x59c3a3402d8046 0x30bc10e88050e9e 0xfd40ab838f0322)))) (q (q (q (w 0x199c01681c3048a 0x1a342f886470caa 0x354034858f0d1e 0x20140f3402d8046) (w 0x35401683df043a 0x94441340238046 0x26a40f2402d90ca 0xde3f985a7010e)) (q (w 0x1d42011c02301fd 0x6dc0114057872e 0x2264019821a80fb 0x4bc06d80350746) (w 0xce034807d0046 0x21dc043842f04a1 0x4bc009841503ca 0x1fcc31785a70046))) (q (q (w 0x21a011c0690066 0x12ac0f2403398a6 0x1f604387f30b4e 0xec2011c02301fd) (w 0x4a045c04b05c6 0x2860118091885a 0x21c01b818d0c79 0x4c03481e7006a)) (q (w 0x54c00a40358142 0x10b4043803700fa 0xd4009802300d2 0x3a406f401581fe) (w 0x5f410882b909ae 0x74c24482bf022a 0xc5c18f81d50026 0x3cc10b4023802a))))) (q (q (q (q (w 0xc2c03c821102b6 0x7540ee831f0046 0xc5c3f985a700d2 0x2b443684023802a) (w 0xa7c12586c70d92 0xce40f1821d058a 0x8c02c81c3048a 0xc5c009849303a6)) (q (w 0x199c2c785fd00d2 0x74400a80ff0d1a 0x10b4185402381fe 0xc5c00981d5016e) (w 0x1a40e18035802a 0x9fc1f7407d8046 0xd403e81df09b2 0x1a400a80ff0046))) (q (q (w 0x1224108828c8047 0xc5c0ea83390026 0x83429c4035802a 0x75401a830b1476) (w 0xecc5b68015062e 0x107414840358026 0xf7412a828d041e 0xd4238802b0a72)) (q (w 0xecc00a806916da 0x15e4030402b8026 0x266c31589b1041e 0xecc18b830b087a) (w 0xd600a80131322 0xd40518a33070d 0x8c1d9802b0122 0x1a92011c0150026)))) (q (q (q (w 0xe543f2402b85f2 0xe6407f4035810a 0xa4c079852680fb 0xec2042c2890522) (w 0x1a40eb80ff00fa 0x1f600a80230216 0x92c0878113060d 0xc1a048c293053e)) (q (w 0x87461781a1050a 0x70c0ef809112ba 0x952048c0ff01aa 0xce2050c231045a) (w 0x28418a8c2f0342 0x91422c80350056 0x1a3433380910386 0x124c034807d01fe))) (q (q (w 0x5408580230026 0x12c00e8798806b 0x169c30b86550116 0xec43f9868f00d2) (w 0x147c05d80ff049e 0xd140eb81cb001a 0xfbc030401d802a 0x9fc12b895c8097)) (q (w 0x3fc0e1804b0526 0x8c00a8035003a 0x5f41058ac0803b 0x2142c740358396) (w 0x14dc28981208097 0x1e422c87e50706 0x139419c806f0072 0xd40258245032e)))))))) (q (q (q (q (q (q (q (w 0x75c0e581d500d2 0x7407f868d0cce 0x15f201ac023002a 0x1f941c1867505aa) (w 0x25dc183807908b2 0x13940d082850712 0x9140cb81df0612 0xd423880690386)) (q (w 0x3fc011868d0cce 0xefa011c015003a 0x33429b826b0ac6 0xa94030828b0416) (w 0x3428f805303ba 0x541a280130396 0x7401181c3001b 0x146428d8432806b))) (q (q (w 0x9540d0897702fe 0x65c0ef830909ca 0x8c1a2800d006a 0x3600a8013003a) (w 0x169c0ac801910ed 0x87442f40138fe6 0x760db800c8033 0x1e4145801912ed)) (q (w 0x4bc43b815901e6 0x1fcc2d3801d001a 0x5600a858f0bfa 0x660a082d30be9) (w 0x3600681b10029 0x1fcc3148885010d 0x16c10884d2802b 0xa1c4e3801505c2)))) (q (q (q (w 0x7607f800d00d2 0xa1c006811d063d 0x8ac141866a8047 0x1efc3d4878b0592) (w 0x21142d3804f0e36 0x1eb201ac0690fe6 0xd43e9878f0296 0x7403483ab00ca)) (q (w 0x1a9a01ac0230176 0x74201cc6a300a2 0xa6403180390ac2 0x21c0138a588073) (w 0x7941cf82990072 0x3401a80e300d2 0x163c2f8828703ae 0x1c00e868f0caa))) (q (q (w 0x70c00ec0ff0046 0x9e2bf87488047 0x2a3c4578c270f51 0xb8400a40359002) (w 0x11c16a840b0073 0x96c0f180a3015e 0xa1c00689c702f2 0x1aa412e87b48097)) (q (w 0x21c08488fe809f 0x13c0f28287138e 0x6bc0078049006a 0x141427f81910096) (w 0x91400684a900d2 0xd6143801d0046 0x2f7421784950b85 0x79c2fd827710ca))))) (q (q (q (q (w 0x6442c785f1048a 0x12e143800d09fe 0x792013c225004d 0x12c0438027078e) (w 0x91400684ff0322 0x211403482870046 0xd42c785f10fe6 0x86c1188b60804f)) (q (w 0x6140d1840104b6 0x8c0068035004e 0x16a00ec0ff003a 0x8e17e8a0d0422) (w 0x9e4da84c900b5 0x14dc0138211158d 0x2eca013c1cb14ae 0x26dc15384490256))) (q (q (w 0xdf41a082d904ea 0x83410582530a5e 0x14c0fb8023004e 0x124428f81d500d2) (w 0x3400e82870396 0x147c292831f035e 0x72c00e800d0922 0x6b435e4035850e)) (q (w 0x13e20487428097 0x14f4135840300e5 0x158416b854b056a 0x19b4268405181d2) (w 0xc7c0e5849d00f6 0x155c143800d0606 0x1a1a02dc01d0532 0x1d24031c07b12d2)))) (q (q (q (w 0x34181831f0e8e 0x18c3d6406f850e 0x144037805b0f72 0x72c025851f03aa) (w 0x7402981f700d2 0xa1c0068303063e 0x1b7c02d86f68097 0x46c514404b8096)) (q (w 0xfdc043804f0532 0x12c043892b09aa 0x34034805303ee 0x77401a8287003a) (w 0xa6a025c1c3006b 0x300c0f183b313fe 0x14600683030482 0xd9c05489af00d5))) (q (q (w 0x12ec272800b019e 0x16e00684a304b6 0x1e411980f30661 0xa644738977068e) (w 0x1d245e3869c80c7 0x73403187430e8e 0xb5c01681e480c7 0x1ad45e387b8805b)) (q (w 0xb403187ad0f1e 0x6240d78181039a 0x144181824500b6 0x12c006803500d2) (w 0x30ba016c01d050e 0x17c410e82770322 0x1bdc14c858f100a 0x12c122802d0dbe)))))) (q (q (q (q (q (w 0xa6422d402d806a 0x16e0f4874880a3 0x14437d874b0e8e 0x219422d4051810e) (w 0x64402882d703ca 0x13941b38c2f00f2 0x21c00684a30976 0x17dc45c405180b2)) (q (w 0x18e084827d0bd6 0x1d2c37d805b010d 0x18c3a381e500b7 0x13640f18191043a) (w 0x91402881af0302 0x16400684a9010e 0x17ac093897680a3 0xa64198827900f2))) (q (q (w 0x1ae36f80638212 0x21c122805900a2 0xfdc031804e80a3 0x1a4016808700a2) (w 0xd400e804b048a 0xb60db801d81fe 0x16fa01ac165010d 0x12e2558109047a)) (q (w 0x21c025805b0e8d 0x271c01986fc8097 0x4dc09d82870952 0x7400681d1025e) (w 0x4ec0bc4033805a 0xc0c0e8800d026e 0x4bc0068415010e 0x169c0348287003a)))) (q (q (q (w 0xce01987f30c5e 0x692028c0a90785 0xb4c159818102fe 0x34254812f0282) (w 0x18e22d86de80b7 0x18c025829903c9 0x2714031c08700b2 0x1064161819100f2)) (q (w 0x12a40978c2f12ee 0xcc02c805b001a 0x172037c01d005a 0x1ce10d837f0992) (w 0x18c166826f03cd 0x1e4043805900d6 0x27402583b300e6 0x8741ee81a50482))) (q (q (w 0x12a402c805b00de 0xb4019801d025e 0x21a025c287001a 0x86402883030a56) (w 0x4bc0a082d30566 0x340168033003a 0x21c202cc04b050e 0x37409b86df0532)) (q (w 0xb400e89770832 0x1b7c40286f680b7 0x3741ba804e80c7 0xc0c10d808700f2) (w 0x4dc09d80510352 0x16c10e821900c6 0xcc143804b00b2 0xb400e812f001a))))) (q (q (q (q (w 0x303c50d401d81fe 0x3dc0d5846b027e 0x1e7a016c00d003a 0x188c3f484171452) (w 0x87416285f70bf2 0xa4c0348053004e 0x12b424480f314b2 0x135418d82e10062)) (q (w 0x2444266839104aa 0x6ac0e581d5050e 0x9e006801d005a 0x12b4079829310a1) (w 0xc2403c821d093e 0x6ac0138439185e 0x3fc006801d005a 0x9e6268884803b))) (q (q (w 0x8c0ea80391131 0xb6143800d00d2 0x9ac06f85630631 0xabc0728031835e) (w 0x1e43fc80f3165a 0x147c0348023005a 0x72c0068287090a 0x3441354023803a)) (q (w 0xb60d784230aea 0x18a455c83b90dd1 0x3943f982df165a 0xb401880eb01d2) (w 0x121428f84cb09e2 0x7403481cb050e 0x106c06f402d801a 0x13242bd82691306)))) (q (q (q (w 0x121428f81af005a 0x72c006801d050e 0xa1c2ba84ca805b 0x9ac478801d001a) (w 0x147c0d7802d019a 0x72c0068287090a 0x13a016c023003a 0x132a018c58f176a)) (q (w 0xf841638033952a 0xca01cc43101be 0xc4043803911e2 0x644016829304ca) (w 0x121428f8069035e 0x740e5800d050e 0x1fac362402d8046 0x185c03285671492))) (q (q (w 0x1fcc1d587f90b4e 0xb8403c84350b1a 0x133426989b514b2 0xc7c0348023005a) (w 0x3400e8287090a 0xb8403480148047 0x29c143820b09a6 0x34011820d003a)) (q (w 0x54c14a8278802b 0x167447c854102f6 0x8ac189814d08c6 0x1ea4197886b09da) (w 0x302c38d87bf0f16 0x185c2f8865900ca 0x163c24e83ab0b4e 0x10b410e81d70fe6))))))) (q (q (q (q (q (q (w 0xb8400a8a5900d2 0x82c26684d309aa 0x3400e82870046 0xf4455287a8802b) (w 0x1964027810907b6 0x87426a82e1093a 0x13342698069010e 0x6a429283030a16)) (q (w 0x6dc00a8287001a 0x15a42e08118802b 0xb600a824c8047 0x2cb4018c3ff010d) (w 0x11c16c84430866 0x6040f180a30486 0x1414011802d0312 0x54006801d01ee))) (q (q (w 0x129c480402d80d2 0x1a72019c1c3046a 0x19643a88749181a 0xe62c7849d0426) (w 0x2f343a882db0e91 0x286403c87f90212 0x8740f881511472 0x70c12280490072)) (q (w 0x31e4617404b810e 0x152c596815103e2 0x33c02581d303ca 0x260400781c3048a) (w 0x7401982870a0a 0x2c0348015001a 0x2a3c3754033805a 0x74216804b94de)))) (q (q (q (w 0x70c122803880a3 0x226417080268073 0xb7c21d8b2c804f 0x83c26983530ff2) (w 0x7c40f9802700f2 0x1244c0800b0072 0x14140078051010e 0x7423d8015050e)) (q (w 0x1e401b4039801a 0x1440438039004e 0xb400580690066 0x9c0d781c2804f) (w 0x5a2013c015005a 0x5240a8835d0656 0x10d423e842d00e2 0xf1c027402d803a))) (q (q (w 0x6442c785f10067 0x33c016808714b2 0x93400781c3048a 0x5400682870a0a) (w 0x1baa007c02700d2 0x21140078a6f092e 0x7421680690fe6 0xb600a81c2801f)) (q (w 0x64401682450065 0x3c2f8808714b2 0x1a400682870b1e 0x264121400f804e) (w 0x5442648501185e 0x11f408c80670466 0x13c40e18177086a 0xb6006801d0af6))))) (q (q (q (q (w 0x21c52c81910065 0x97c2c785f1005a 0x9140d7826104c6 0x614034800d0386) (w 0x5400780f70312 0x2cb45ae400f804e 0x12c216844114b2 0x163c2f881c3048a)) (q (w 0x9c00780f70dbe 0x54006801d00d2 0xf0c0a78086801f 0x4dc09d80230dfa) (w 0x3c0348287001a 0xd44e28022804f 0x341438069004e 0x21a2011c00f025e))) (q (q (w 0x5cc182832f14ba 0x4dc09d85ed0582 0x3ba013c12f001a 0x1b943fb85150d2e) (w 0xaec10e86f312ba 0x169c0ac807912ee 0x51424e86590fe6 0x12fc1438505004e)) (q (w 0x8c097800d0ad6 0x7400a800f00d2 0x221c457865a804f 0x4bc2168a6f0102) (w 0x1fcc2d384ab010e 0x9c04e812f0dbe 0x74007802300d2 0x86c07b8a26801f)))) (q (q (q (w 0x3400a800f0352 0x8e44b7400f81fe 0xf741b3831d0a9a 0x122c179823f1712) (w 0x5600680ff050e 0x8e131825f16ad 0xecc04386f90dd1 0xdba013c60d007e)) (q (w 0x1fc3748a6f157a 0x70c097809d004e 0x62452b82190046 0x122c17081a9002a) (w 0xa1c034873104a6 0x7400780ff09d6 0x15e4225400f801a 0x6ac03080ff050e))) (q (q (w 0x36007800d003a 0x15c0468923013d 0x75c006800f827a 0x57c0e08a4c802b) (w 0x23c05d800f0a2a 0xdac1aa8663049a 0x19644268c550446 0x3424e868f0b1e)) (q (w 0x560068155002a 0x18140eb80bb0499 0x23c1c281991046 0xdac11483550cc6) (w 0x17dc2c7822318aa 0x1a3c426849d0cb2 0x1e40268ab4803b 0x2b6447d8201101a)))))) (q (q (q (q (q (w 0x1d3c53b805704ce 0x194c00e86fb0e96 0x15ac24e86590d16 0x8e29483d2803b) (w 0x1f2c3fe868f0c8e 0x7438d87bf0ea2 0x5600a856b001a 0x7610081fb01c1)) (q (w 0x9e3688435010d 0x20144c6861b04f5 0x168c5ee87850e0a 0xb604480950d1a) (w 0xce14c866d0ae1 0x7bc26f84b102f5 0x4140ec84a517da 0x1fe420985dd0676))) (q (q (w 0x199c3478647109a 0xa0c5c540358d1a 0xcec08281bf03b2 0x199c3fc885b0bba) (w 0x191c0cc84c30d1a 0x12c42b740378d1e 0x19b419d8299012e 0x155c3468667093a)) (q (w 0x9dc0b78035011e 0x1a342d1829904f6 0x2f6c3c740398332 0x1ad41708079012a) (w 0xdcc03a88b7006e 0x148401c87c70e46 0xca01cc68f0c8e 0xe43e780338aae)))) (q (q (q (w 0x5a01fc00d093a 0x1774435801b0086 0x6e0658002802f 0x6c0cd80211019) (w 0x169c3fc815906f2 0x1a3433385450fe6 0x23c04480028037 0x2bc42a280cb0036)) (q (w 0x1bec3a7835b14ee 0x343468667007e 0x11f40434043802a 0x66413e81090093) (w 0x12e006868d0b46 0xc3417781c11665 0x66445b84c316de 0x2a9c1db818a809b))) (q (q (w 0x3ec013404f8706 0x1fcc2d387f91352 0x1e245db86ae804f 0xda028c0950106) (w 0x1a3c4268413094a 0x136252804c806f 0x182c141864d0c22 0xb64025816f048e)) (q (w 0x191c2b585210126 0x66434685a30d1e 0x22404a808f00f2 0x57c00b404b801a) (w 0x9ec13e80c70372 0x203418681bb10ee 0x1e1438284a517da 0x23c04a80890096))))) (q (q (q (q (w 0x15ac2908199006e 0x1a342d1868f0c8e 0x12e0138017801a 0x2d400381290641) (w 0x24c40fa8b3b049a 0xedc11b805d0a6e 0x1443c486af165e 0x12c03c80950106)) (q (w 0x54021800d002e 0x6fc14184e8802b 0x71c1038021061a 0xedc05f4043901a) (w 0x1e455a86610097 0x5600a81e680a3 0xd2a029c30d0679 0x5b426d82dd067a))) (q (q (w 0x2fb418684b103b2 0x664406868f0c8e 0xd404f802c80b3 0x66400780590fa6) (w 0x213402c8202801f 0x8a01ac1990d1e 0x15ac01a871b0f7e 0x1a3c3238199001e)) (q (w 0x209414c8384801f 0x3c38b87cb0446 0x3e24e86590bee 0xb841c18b8710d5) (w 0x34c492881f0402 0x8e03c868f0c8e 0xe0c1948ba71019 0x15c56c88fb003a)))) (q (q (q (w 0x29dc1338079156a 0x1bec3a5874f0ea2 0x163c32c8655001e 0x3e006849d0d1e) (w 0x50a00ec8e90d1d 0x64c0e240598202 0x7410387f903b2 0x12200ec68f109a)) (q (w 0x3b4305806d12c6 0xa5437886d102f6 0xdfc170895d052e 0x20c3c486af076e) (w 0x3400e8079012a 0x1eec38b87f30c52 0x7fc02c860a803b 0xfc00e89d5004e))) (q (q (w 0x1a342d1800f002a 0x763dd8717001a 0xa0c308864f0099 0x148402c808f012a) (w 0x1040b6856b0332 0x1a3c323832310b6 0x3400e868d0b46 0x130a013c00f007e)) (q (w 0x22410f8a231586 0x62402c8037011e 0x168c34786470a42 0x9c10e81990d1a) (w 0x3c00a803f0ad6 0x14200ac00d003a 0x10a00ec68f0c8e 0x14842b58027832a))))))))) (q (q (q (q (q (q (q (w 0x6a01bc74b0df6 0xde401b835b15e2 0x743fc81590676 0x1a3c42687f30b4e) (w 0x1d3c37d868d0cce 0x34007801514ee 0x1aac04b86b4801f 0x181200ac0830d2e)) (q (w 0x88c00ec22904e6 0x1c5c3dd87cb104a 0x22dc02984c2806f 0x1a3c323871b0a52) (w 0xccc3d9403f8332 0x1b441c982b70032 0x17dc3c480370d5e 0x6d4347884d093a))) (q (q (w 0x169c0068c350026 0x4bc43b80fb0fe6 0x6400b80388033 0x1fcc2d384ab010e) (w 0x199c09788770676 0x5e007800d0d1a 0x6400b8035007d 0x12ac19d8089010e)) (q (w 0x4bc0da887702b2 0x199c3f985a7001e 0x181200bc00d0d1a 0x209411182010372) (w 0x12742fb875100ae 0x1a34322858f0b52 0x1d3c3a586fb14ee 0x1d3c34686450096)))) (q (q (q (w 0xcec34e874300f2 0x30d40da801302b2 0x1714333801710ee 0x3c097858f0d1a) (w 0x74412400f801a 0x12e43c2878b1892 0x12ac0798101010e 0x254047807910ee)) (q (w 0xdac2e2849d0bee 0x271a009c58f0b52 0x7fc4024017814e 0x6604a878f005a) (w 0xfe200ec1ff04f5 0x5e0068017144e 0x21a016c597040d 0xf544aa403580ee))) (q (q (w 0xdac1aa817b0c16 0xa5431485a90cb2 0x31543f9858f093a 0x17c400e40378446) (w 0x76458858f09e6 0x144411180330fa5 0x1b4a01cc4c1093a 0x3ec0168223086a)) (q (w 0x1fcc2d389a9010e 0x342c785a90ff2 0x1c14229818e807f 0x12fc01f80951776) (w 0x3201fc00d001e 0x302201cc03f0072 0xfe37b815d08e6 0xf62020c15f0411))))) (q (q (q (q (w 0x27542ce87ad007e 0x104c3e386d70d6a 0x564097810501f6 0xb411087f30b4e) (w 0x342c785a90ff2 0x1ee2016c49d0066 0xb2019c3cd151e 0x21c17d800d08ea)) (q (w 0xa1c3f985a71352 0x3c01c84750032 0xd200cc00d050e 0x32016c287002e) (w 0xf441b24035806e 0x180400287a907e2 0x21c0a98035097a 0x1e414380170026))) (q (q (w 0x3c00c800d005a 0x265c0e482a0800b 0x4240184013941a 0xddc00a4017810e) (w 0xbc00e81630d4e 0x23c0418069002e 0x1423a87f900f2 0xa1c00980870212)) (q (w 0x16006800f0032 0xe14271867b092d 0x2b644128a4d0736 0x17f43f988450446) (w 0x145424e86590b1e 0x1600281e6801f 0x4e15481a700c1 0x2542c78369148d)))) (q (q (q (w 0x1ea200cc223002f 0xb7400ec1070792 0xdac00b8a4701ae 0x19aa016c58f0b52) (w 0xd5416e402f859e 0xc624e86590446 0x15540c88a450221 0xe1201ac00d00c2)) (q (w 0x312424e8c550cb2 0x1425f80190e0a 0x14c201bc56b001a 0x19ec2d086810ab6) (w 0xd3c322839b0372 0x1a3462a88ef094a 0x1e143828783093a 0xdc11180190f12))) (q (q (w 0x19ea01bc00d000a 0x31541c58681053a 0x1c143c1878f086e 0x1401b80190f0a) (w 0x21140174037801a 0x1e2c3da87f3042a 0xdc3df871b1776 0xb945cb402f801a)) (q (w 0xd437240378b8a 0x88c2d48293002e 0x34002858f18aa 0xb0459e4035805e) (w 0x155c37285f30d02 0x1b140f08163168a 0x31543518293053e 0x1e14382878f00ea)))))) (q (q (q (q (q (w 0xbc00680050032 0x114c5444019806a 0xdac01887890f1e 0x163c24e85a90cb2) (w 0x6600680350032 0xfac018c5550de5 0xd638d87bf001a 0x1f4c217813107e5)) (q (w 0x1e6c034802c8073 0x1efc00680350072 0x6c440402d8f16 0xc43e983e50037) (w 0xb429487cb07d6 0x643df871b1776 0x34002826d005e 0x4bc30a85de8033))) (q (q (w 0x7ac52281c3040e 0x9fc11c821d046e 0x64420f823f08aa 0x28d40098731074e) (w 0x64002828709d6 0x21141514013801a 0x87c3dd87b30fe6 0x163c2d48413002e)) (q (w 0xde40ca402d812a 0x104c06084a5064a 0xa017c58f0b52 0x5ac366837901f2) (w 0x3043468667095e 0x1840c88042806b 0xbc252829306f2 0x3042b5826d006a)))) (q (q (q (w 0x16a420981b5148e 0x1152017c0950b1e 0x1840cb8191071a 0xb401782ab10c2) (w 0x1a34523864501e6 0x67c020402d8a42 0xbe10f898d0ba2 0x2dbc1868c1505dd)) (q (w 0x23c0ff880d150e 0xde40134035894a 0x1fe40ac80c1004f 0x169c252821f006a) (w 0x19142c785a90fe6 0x192c4fd40358d1a 0xa4c0dc85c700c2 0x1a34322856b12ba))) (q (q (w 0x1b1415581328073 0x1fe40ac80fd06f2 0x1fcc2d387050ad6 0xcdc301864a807f) (w 0x13e44358b6f0a2e 0xfc04481fd03fe 0xe410f8035115e 0x1e0c34684a50c8a)) (q (w 0xb43c487850e0a 0x1bc2016c56b0a42 0x13e201fc6af0aaa 0x1514020c1fb0b0e) (w 0x10c0c88291048a 0x104c01f84a506f2 0x199c07980c10442 0x291c0da80170b52))))) (q (q (q (q (w 0x2542b5858f0d1a 0x1b9201fc00d0a42 0x1c1403a86a30aaa 0x4c016803f0f0a) (w 0x4e00c8005001a 0x26340f785d10089 0xb6209821f13aa 0x1c72019c0690065)) (q (w 0x1fcc422848312d6 0xfe2ab849d0cda 0x285c10485090a89 0x178c010801f0492) (w 0x1ebc010c98d005e 0x9b40198557007e 0x1fcc30b84bf0a42 0x6d4060868d0cce))) (q (q (w 0x163c2d48413148e 0x4c0068017012a 0x4d2019c0050032 0x158437b403f88c6) (w 0x4c1fb86b50f3e 0x1fcc30b80208087 0x16a4209868d0cce 0x1c72010c0950b1e)) (q (w 0x10c2ab80210962 0x5c33680c10442 0x9b424e8a47036a 0xcc034800d097e) (w 0x31c4564017800a 0x1fe404780970192 0xce346866710ee 0xfc10485070379)))) (q (q (q (w 0x924000801f0a8a 0x199c0a980c1005e 0x178c4ea85bb0d1a 0x3142a34001931a) (w 0x182c0ac401f8186 0xcc00f89d50002 0xfe04780968003 0x7c0008043842a)) (q (w 0x163c2d485c50066 0x1e1425f826d001a 0x4c3c785570e0a 0x1b92022c005002e) (w 0x1261e2840702c2 0x7c024821d0085 0x1e0c03a80330d46 0x1c143c78557008a))) (q (q (w 0x6400680170f0a 0xdcc01340178026 0x25420987c70f9e 0x6d4060858f0b52) (w 0x843314027948e 0x16a404a84130f76 0x291c0da80c10b1e 0x104c252801a8043)) (q (w 0x6e2ab858f0b52 0x25401385570042 0xcc00f803e8043 0x1c143c784370036) (w 0x5c01087890f0a 0x14136800d0026 0x2dba009c0190a42 0x15ac2e3864b0082))))))) (q (q (q (q (q (q (w 0xe410f868d0c8a 0x1ed417887a8802f 0x12cc52687be8033 0x18043d440218962) (w 0x2d6c01887b5115e 0x163c2d4836b04ce 0x3424e86590042 0xfe0818376804f)) (q (w 0x127432c856b0245 0xc400c4041801a 0x1a402086b10f36 0x1d40138079014e) (w 0xd8c006836b0042 0x127432c858f0b52 0x9fc0e14027897e 0x4bc10e81d7023e))) (q (q (w 0x16a40ac80370412 0xc61438a350322 0x1e4041804f00b9 0x9c27580690062) (w 0x21142d3858f001a 0x9e00280130fe6 0x14a41d2801712c9 0x1fe413380f30f96)) (q (w 0x16a41b5868d0cce 0x127432c80210b1e 0x6cc0c283ca8063 0x3462a829300c2) (w 0xb9c28b8a368083 0xd4440880d09f2 0xe400b81ff03fa 0x23c02087cb0a52)))) (q (q (q (w 0xdac01080310112 0xa42b58363001a 0x127432c858f0b52 0x3e401a86d0802f) (w 0xaac4ea81ef020e 0x6cc0b5803d00c2 0xe9453582450672 0xdc07980c1043a)) (q (w 0x343fc81590826 0x16a43f985a70ad6 0x148434686670b1e 0x14dc289850e8063) (w 0xa4c4ae821d03fa 0xdf4212832900c2 0x1e4041804f00ba 0x9c00b80690062))) (q (q (w 0x1fcc34588450ca6 0x4c0148363001a 0x743cd4017800a 0x1a42478267042a) (w 0x1fcc2d387f902b2 0x16a41b5868d0cce 0x25a00ec00d0b1e 0x1e7c2ab8033003e)) (q (w 0x3cc1ff4027811e 0x1e82014c3390516 0x1624602400f801e 0x102c17083db02a6) (w 0xac140804705aa 0x1e44e3868d0cce 0xfc001403187a2 0xa4c014800f0062))))) (q (q (q (q (w 0xd8c136801918aa 0x20c013808f0112 0x1a343338069091e 0xdac25f89bf003a) (w 0xa1c4e3858f0b52 0x940f6400f801a 0xce40f0828f0512 0x74200cc00d02f2)) (q (w 0xed400c8047126a 0x315414980030056 0xbdc047808904da 0x3c05982e112c6) (w 0x9c3f9862900f2 0x199c034848f0106 0xdac4df801d0d1a 0xa1c4e3858f0b52))) (q (q (w 0x25c3e94019801a 0x2cc17089630032 0x1a42478027001e 0xdac00e8079011e) (w 0x1a3431485a90cce 0xa1c4e387f30b1e 0x5c0028013001a 0x99c1118022801f)) (q (w 0x1ecc3da87b915aa 0x6624e86590042 0x58402f82050075 0x7c1bb401d876a) (w 0x5435a86a707c6 0xa4c5e181d1003a 0x99c62a8079011e 0x19640108075057a)))) (q (q (q (w 0x113c00c842b093a 0x16a4034800d06d6 0x7437940238b1e 0x8c35886130136) (w 0x8403a80190856 0xdac24e8659057a 0x163c2d4844f001a 0x11440c18258803b)) (q (w 0x3419c8bc3074a 0x814058840c8043 0x2c006816100be 0xfc353400b8276) (w 0x8200ac08f002a 0xa4c0e880150016 0x99c62a8079004e 0xdac227801900ea))) (q (q (w 0x1a34333801d091e 0x342c785a900d2 0x1ea429481ce8017 0x7400587d30f36) (w 0x4c00b800f00d2 0xbfc119400b800a 0x2c0048117000e 0x1eb2003c0050026)) (q (w 0x852005c7b9025a 0x41c04b8159005a 0x1fcc2d380330206 0x195a007c58f0b52) (w 0xfb435a82cb015a 0x1c8c005807506da 0x265c26a846d0172 0xa1c00682fd061e)))))) (q (q (q (q (w 0x127433687f3108a 0x1eb417887b88017 0xc9c2a58b78802b 0x1d435a86f7002a) (w 0x12fc00687230f3e 0x563468667091e 0x1e4c01380010429 0x16a43f985a7001e)) (q (w 0x3212000c5570b1e 0x200cc16f02e2 0x1a343338019091e 0xbc07c86c68003) (w 0x1a9400f8215056e 0x155c0078033004e 0x5400c80750002 0x199c0058069091e))) (q (q (w 0x342c7868d0b52 0x1425f836304da 0x60098007002e 0x1512005c0550f71) (w 0xcc047801f0006 0x1ecc3d7801b0aae 0x2c09c871115aa 0x199c1368011007a)) (q (w 0x203a001c2bd0d1a 0x173c0cb809b01e2 0x1074217812f074a 0xd741af81590936) (w 0x2db446c807905b2 0xecc146842b0cea 0xaf403481250006 0x1fcc2d38007001a)))) (q (w 0x1400980170002 0x1e840e787928007 0x24005813915aa 0xecc51f8b6c8017) (w 0xc00480690016 0x4c00280070002 0xff002e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1141,(R u108 (R u98 Z2145 98) 108),Z3632⟩,⟨Z307,Z1370,(R u63 Z2388 63),Z3874⟩,⟨(R u15 Z524 15),Z1791,Z2697,(R Z3986 u29 29)⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127),Z4104⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1190 32),Z2211,Z3706⟩,⟨Z336,(R Z1418 u26 26),(R (R Z2485 u111 111) u128 128),Z3904⟩,⟨(R (R Z590 u16 16) u44 44),(R u98 Z1838 98),Z2859,Z4012⟩,⟨Z948,Z2031,Z3328,Z4124⟩⟩,⟨⟨(R u1 Z206 1),(R Z1233 u96 96),(R u108 Z2268 108),Z3774⟩,⟨(R u1 Z417 1),(R (R Z1494 u94 94) u95 95),(R (R Z2615 u55 55) u59 59),(R Z3924 u29 29)⟩,⟨Z663,(R (R Z1903 u97 97) u117 117),Z2932,Z4036⟩,⟨(R u18 Z985 18),Z2055,Z3464,Z4146⟩⟩,⟨⟨Z276,(R u82 Z1322 82),Z2331,Z3831⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),Z1746,Z2664,(R (R Z3945 u14 14) u29 29)⟩,⟨Z818,Z1955,Z2995,(R Z4057 u29 29)⟩,⟨Z1057,Z2094,Z3543,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1155 u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3639⟩,⟨(R u15 Z314 15),(R (R Z1389 u95 95) u123 123),(R u63 Z2396 63),Z3881⟩,⟨(R u15 Z531 15),(R Z1796 u97 97),(R u53 Z2719 53),Z3995⟩,⟨(R u82 Z910 82),Z2015,(R u62 (R u30 Z3196 30) 62),Z4108⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1200 32),(R u108 Z2253 108),Z3722⟩,⟨(R Z348 u79 79),Z1429,(R (R Z2537 u97 97) u117 117),Z3909⟩,⟨(R u108 Z609 108),Z1852,(R (R Z2883 u55 55) u64 64),Z4020⟩,⟨Z960,Z2040,Z3339,Z4129⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1256 u26 26) u29 29),(R u108 Z2273 108),Z3793⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1666 1) 34),Z2630,Z3930⟩,⟨(R Z718 u94 94),(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z4041⟩,⟨(R u82 Z1000 82),Z2064,Z3489,Z4150⟩⟩,⟨⟨Z283,(R u82 Z1334 82),(R u62 Z2341 62),Z3840⟩,⟨Z491,Z1763,Z2673,(R Z3951 u14 14)⟩,⟨(R (R Z828 u79 79) u96 96),Z1969,(R Z3017 u126 126),(R Z4062 u29 29)⟩,⟨(R Z1074 u117 117),Z2106,Z3561,(R Z1074 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1167,Z2185,Z3651⟩,⟨(R u15 Z318 15),(R (R Z1393 u95 95) u123 123),(R u63 (R u15 Z2402 15) 63),Z3885⟩,⟨Z547,(R u34 Z1812 34),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3999⟩,⟨Z917,Z2019,Z3317,Z4114⟩⟩,⟨⟨(R u65 Z129 65),Z1214,(R u108 Z2257 108),Z3756⟩,⟨Z400,(R Z1441 u96 96),(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨(R u15 Z631 15),Z1867,(R (R Z2906 u119 119) u128 128),Z4025⟩,⟨Z964,Z2044,Z3417,Z4134⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R Z2299 u61 61),Z3801⟩,⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨(R Z722 u94 94),(R u98 Z1932 98),Z2958,Z4046⟩,⟨(R u82 Z1010 82),Z2076,Z3498,Z4162⟩⟩,⟨⟨Z293,Z1344,Z2359,Z3860⟩,⟨(R Z509 u66 66),Z1769,Z2681,(R Z3955 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1983 u55 55),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4083⟩,⟨(R u82 Z1114 82),(R Z2115 u97 97),Z3579,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1180 u95 95) u119 119),(R Z2196 u59 59),Z3688⟩,⟨Z329,(R u32 Z1401 32),(R (R Z2459 u16 16) u64 64),Z3899⟩,⟨(R Z559 u79 79),(R u98 Z1828 98),(R u62 Z2767 62),Z4006⟩,⟨Z935,Z2027,Z3323,Z4118⟩⟩,⟨⟨Z175,Z1227,(R u108 Z2262 108),Z3763⟩,⟨Z404,(R Z1446 u96 96),(R u98 (R u82 Z2583 82) 98),Z3920⟩,⟨Z651,Z1880,(R (R Z2910 u119 119) u128 128),Z4030⟩,⟨(R u18 Z972 18),Z2051,Z3445,Z4139⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R u125 Z2322 125),Z3826⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z2653,(R Z3941 u14 14)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1942 98),Z2968,(R Z4053 u29 29)⟩,⟨(R u53 Z1039 53),Z2088,Z3525,(R u53 Z1039 53)⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),Z2370,Z3864⟩,⟨(R u15 Z517 15),Z1779,Z2692,Z3981⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),(R u108 Z3117 108),Z4095⟩,⟨Z1129,(R u34 Z2125 34),Z3616,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3633⟩,⟨(R u15 Z308 15),Z1375,(R u63 Z2390 63),Z3875⟩,⟨(R u15 Z525 15),Z1792,Z2699,Z3989⟩,⟨(R u82 Z906 82),Z2011,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4105⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1191 32),(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨Z342,Z1423,Z2488,Z3906⟩,⟨(R u108 Z598 108),(R u108 (R u98 Z1839 98) 108),Z2878,Z4013⟩,⟨Z950,Z2033,Z3333,Z4125⟩⟩,⟨⟨(R u1 Z207 1),(R Z1234 u96 96),(R u108 Z2269 108),Z3784⟩,⟨(R u1 Z420 1),(R u32 (R u30 Z1617 30) 32),(R (R Z2616 u55 55) u59 59),Z3926⟩,⟨Z664,(R (R Z1904 u97 97) u117 117),(R (R Z2933 u59 59) u61 61),Z4038⟩,⟨(R u82 Z997 82),Z2056,Z3465,Z4147⟩⟩,⟨⟨Z277,(R u82 Z1323 82),(R u62 Z2332 62),Z3833⟩,⟨Z486,Z1751,Z2665,(R Z3947 u14 14)⟩,⟨Z821,Z1958,Z3007,(R Z4058 u29 29)⟩,⟨Z1063,Z2100,Z3553,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1156,(R u108 (R u98 Z2158 98) 108),Z3641⟩,⟨(R u15 Z315 15),(R (R Z1390 u95 95) u123 123),(R u63 (R u15 Z2398 15) 63),Z3882⟩,⟨Z541,(R u34 Z1800 34),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3996⟩,⟨(R u82 Z912 82),Z2016,(R u62 (R u30 Z3197 30) 62),Z4110⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1202 32),(R u108 Z2254 108),Z3733⟩,⟨Z353,Z1430,(R (R Z2539 u97 97) u117 117),Z3910⟩,⟨(R u108 Z610 108),Z1854,(R (R Z2884 u55 55) u64 64),Z4022⟩,⟨Z961,Z2041,Z3341,Z4130⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1260 u26 26) u29 29),(R u108 Z2275 108),Z3794⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨Z719,(R u34 Z1916 34),(R u125 Z2943 125),Z4042⟩,⟨(R u82 Z1007 82),Z2065,Z3493,Z4154⟩⟩,⟨⟨Z287,(R Z1337 u94 94),(R u62 Z2343 62),Z3854⟩,⟨Z495,Z1764,Z2678,(R Z3952 u14 14)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1971,Z3071,(R Z4063 u29 29)⟩,⟨(R u82 Z1103 82),(R Z2111 u97 97),Z3572,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1176 u95 95),(R (R Z2191 u44 44) u59 59),Z3663⟩,⟨Z319,Z1394,Z2435,Z3886⟩,⟨Z548,(R u34 Z1815 34),Z2753,Z4000⟩,⟨Z922,Z2020,Z3318,Z4115⟩⟩,⟨⟨(R u65 Z130 65),Z1215,(R u108 Z2258 108),Z3758⟩,⟨Z401,(R Z1442 u96 96),(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨(R u15 Z633 15),(R u53 Z1868 53),(R (R Z2907 u119 119) u128 128),Z4026⟩,⟨Z966,Z2045,Z3432,Z4135⟩⟩,⟨⟨(R u65 Z232 65),Z1267,(R Z2300 u61 61),Z3803⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨(R u15 Z735 15),(R u98 Z1936 98),(R Z2962 u123 123),Z4047⟩,⟨(R u82 Z1011 82),Z2077,Z3517,Z4163⟩⟩,⟨⟨(R Z296 u66 66),Z1349,Z2362,Z3861⟩,⟨Z512,Z1770,Z2682,(R Z3957 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4085⟩,⟨(R u82 Z1115 82),(R Z2116 u97 97),Z3582,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1181 u95 95) u119 119),(R u108 Z2198 108),Z3691⟩,⟨Z330,Z1404,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3900⟩,⟨(R Z560 u79 79),(R u98 Z1829 98),Z2795,Z4009⟩,⟨Z936,Z2028,Z3324,Z4120⟩⟩,⟨⟨(R Z191 u66 66),(R Z1229 u96 96),(R u108 Z2265 108),Z3764⟩,⟨Z406,(R u125 Z1491 125),(R u98 (R u82 Z2586 82) 98),Z3921⟩,⟨Z652,Z1882,(R Z2911 u128 128),Z4031⟩,⟨(R u18 Z974 18),Z2052,Z3447,Z4141⟩⟩,⟨⟨(R u65 Z239 65),Z1285,(R Z2324 u111 111),Z3828⟩,⟨(R u65 Z450 65),(R u98 Z1740 98),Z2654,(R Z3942 u14 14)⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u98 Z1943 98),(R u62 Z2971 62),(R Z4054 u29 29)⟩,⟨(R (R Z1044 u22 22) u29 29),Z2089,Z3536,(R (R Z1044 u22 22) u29 29)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1366 u31 31) u59 59),(R Z2378 u126 126),Z3866⟩,⟨(R u15 Z518 15),Z1780,Z2694,Z3983⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26),(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128),Z4097⟩,⟨Z1130,(R u34 Z2134 34),Z3618,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3635⟩,⟨(R u15 Z309 15),Z1381,(R u63 (R u15 Z2392 15) 63),Z3876⟩,⟨(R u15 Z529 15),(R Z1794 u97 97),(R u53 Z2706 53),Z3993⟩,⟨(R u82 Z907 82),Z2013,(R u62 Z3194 62),Z4106⟩⟩,⟨⟨(R u65 Z117 65),Z1192,(R u108 Z2250 108),Z3718⟩,⟨Z345,Z1424,(R u53 Z2499 53),Z3907⟩,⟨(R u108 Z600 108),(R u108 (R u98 Z1840 98) 108),(R (R Z2880 u55 55) u64 64),Z4014⟩,⟨Z951,Z2034,Z3335,Z4126⟩⟩,⟨⟨(R u1 Z211 1),Z1235,(R u108 Z2270 108),Z3787⟩,⟨(R u1 Z421 1),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3928⟩,⟨(R Z666 u79 79),Z1905,(R (R Z2934 u59 59) u61 61),Z4039⟩,⟨(R u82 Z998 82),Z2057,Z3467,Z4148⟩⟩,⟨⟨Z281,(R u82 Z1328 82),(R u62 Z2335 62),Z3835⟩,⟨Z488,Z1752,Z2670,(R Z3949 u14 14)⟩,⟨(R (R Z824 u79 79) u96 96),Z1959,(R Z3012 u126 126),(R Z4059 u29 29)⟩,⟨(R Z1071 u117 117),Z2102,Z3559,(R Z1071 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1158,(R u98 Z2161 98),Z3642⟩,⟨Z316,(R Z1391 u123 123),(R u63 Z2399 63),Z3883⟩,⟨Z542,(R u34 Z1802 34),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3997⟩,⟨(R u82 Z914 82),Z2017,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4111⟩⟩,⟨⟨(R u65 Z127 65),Z1211,(R u108 Z2255 108),Z3735⟩,⟨Z387,Z1436,Z2541,Z3911⟩,⟨Z612,(R u53 Z1860 53),Z2898,Z4023⟩,⟨Z962,Z2042,Z3385,Z4131⟩⟩,⟨⟨(R u65 Z226 65),Z1262,Z2283,Z3799⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3932⟩,⟨(R Z720 u94 94),(R u34 Z1917 34),Z2948,Z4043⟩,⟨(R u82 Z1008 82),Z2067,Z3495,Z4155⟩⟩,⟨⟨Z288,Z1341,Z2356,Z3858⟩,⟨Z497,Z1765,Z2679,(R Z3953 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1979 u55 55),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4079⟩,⟨(R u82 Z1108 82),(R Z2112 u97 97),Z3575,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1177 u95 95) u119 119),(R (R Z2193 u44 44) u59 59),Z3684⟩,⟨(R u15 Z320 15),(R u32 Z1399 32),(R (R Z2456 u44 44) u64 64),(R Z3896 u14 14)⟩,⟨Z554,(R u98 Z1826 98),(R u62 (R u53 Z2755 53) 62),Z4002⟩,⟨Z924,Z2021,Z3319,Z4116⟩⟩,⟨⟨Z139,Z1218,(R u108 Z2259 108),Z3760⟩,⟨Z402,(R Z1443 u96 96),(R u34 (R u18 Z2561 18) 34),Z3916⟩,⟨(R (R Z643 u14 14) u29 29),(R u53 Z1872 53),(R Z2908 u119 119),Z4027⟩,⟨Z967,Z2046,Z3437,Z4137⟩⟩,⟨⟨(R u65 Z233 65),Z1273,(R Z2302 u61 61),Z3806⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),Z2647,Z3937⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u98 Z1937 98),Z2965,Z4048⟩,⟨(R u82 Z1012 82),Z2080,Z3521,Z4165⟩⟩,⟨⟨(R Z298 u66 66),Z1355,Z2364,Z3862⟩,⟨(R u15 Z513 15),Z1777,Z2690,(R Z3958 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,(R u108 Z3111 108),Z4088⟩,⟨(R u82 Z1121 82),Z2117,Z3613,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1182,(R u108 Z2200 108),Z3692⟩,⟨Z332,(R u32 Z1412 32),(R u108 Z2472 108),Z3901⟩,⟨Z565,(R u108 (R u98 Z1836 98) 108),(R (R Z2801 u117 117) u126 126),Z4010⟩,⟨Z937,Z2029,Z3325,Z4121⟩⟩,⟨⟨Z194,(R Z1230 u96 96),(R u108 Z2266 108),Z3765⟩,⟨(R u1 Z411 1),(R u125 Z1492 125),(R u98 (R u82 Z2587 82) 98),Z3922⟩,⟨Z653,Z1893,Z2912,Z4032⟩,⟨(R u18 Z982 18),Z2053,Z3460,Z4142⟩⟩,⟨⟨Z244,Z1286,Z2329,Z3829⟩,⟨(R u65 Z452 65),(R u98 Z1742 98),Z2655,(R Z3943 u14 14)⟩,⟨Z814,(R u98 Z1948 98),(R u62 Z2977 62),(R Z4055 u29 29)⟩,⟨Z1051,Z2091,Z3540,Z1051⟩⟩,⟨⟨Z304,(R (R Z1367 u31 31) u59 59),(R Z2379 u126 126),Z3868⟩,⟨(R u15 Z519 15),Z1789,Z2695,Z3984⟩,⟨(R u82 Z901 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3162 125) 127),Z4099⟩,⟨Z1132,(R u34 Z2135 34),Z3619,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3637⟩,⟨Z310,(R Z1388 u95 95),(R u63 Z2394 63),Z3880⟩,⟨(R u15 Z530 15),(R Z1795 u97 97),(R u53 Z2707 53),Z3994⟩,⟨(R u82 Z909 82),Z2014,(R u62 (R u30 Z3195 30) 62),Z4107⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1199 32),(R u108 Z2252 108),Z3719⟩,⟨(R Z347 u79 79),Z1428,Z2512,Z3908⟩,⟨(R u108 Z604 108),(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64),(R Z4018 u29 29)⟩,⟨Z952,Z2039,Z3337,Z4127⟩⟩,⟨⟨(R u1 Z212 1),Z1251,(R u108 Z2271 108),Z3789⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3929⟩,⟨(R Z670 u79 79),(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z4040⟩,⟨(R u82 Z999 82),Z2063,Z3488,Z4149⟩⟩,⟨⟨Z282,(R u82 Z1329 82),(R u62 Z2337 62),Z3837⟩,⟨Z489,Z1754,Z2671,(R Z3950 u14 14)⟩,⟨(R (R Z826 u79 79) u96 96),Z1965,(R Z3016 u126 126),(R Z4061 u29 29)⟩,⟨(R Z1072 u117 117),Z2103,Z3560,(R Z1072 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1161,Z2170,Z3644⟩,⟨(R u15 Z317 15),(R (R Z1392 u95 95) u123 123),(R u63 (R u15 Z2401 15) 63),Z3884⟩,⟨Z546,(R u34 Z1811 34),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3998⟩,⟨(R u82 (R Z916 u66 66) 82),Z2018,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4112⟩⟩,⟨⟨(R u65 Z128 65),Z1212,(R u108 Z2256 108),Z3739⟩,⟨Z398,Z1440,(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨Z618,(R u53 Z1866 53),Z2904,Z4024⟩,⟨Z963,Z2043,Z3412,Z4133⟩⟩,⟨⟨(R u65 Z227 65),Z1264,(R Z2297 u61 61),Z3800⟩,⟨(R u65 Z440 65),(R u34 Z1714 34),(R Z2643 u119 119),Z3933⟩,⟨(R Z721 u94 94),(R u34 Z1922 34),(R u125 Z2957 125),Z4044⟩,⟨(R u82 Z1009 82),Z2070,Z3496,Z4156⟩⟩,⟨⟨Z289,Z1343,Z2357,Z3859⟩,⟨(R Z507 u66 66),Z1768,Z2680,(R Z3954 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1982 u55 55),(R (R Z3093 u59 59) u64 64),Z4081⟩,⟨(R u82 Z1109 82),(R Z2114 u97 97),Z3578,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1179 u95 95) u119 119),(R (R Z2195 u44 44) u59 59),Z3686⟩,⟨Z323,(R u32 Z1400 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3898⟩,⟨Z558,(R u108 (R u98 Z1827 98) 108),(R u62 (R u53 Z2761 53) 62),Z4005⟩,⟨Z926,Z2025,Z3321,Z4117⟩⟩,⟨⟨Z172,Z1224,(R u108 Z2261 108),Z3762⟩,⟨Z403,(R Z1445 u96 96),(R u98 (R u82 Z2577 82) 98),(R Z3918 u14 14)⟩,⟨Z650,Z1874,(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨Z970,Z2047,Z3439,Z4138⟩⟩,⟨⟨(R u65 Z237 65),Z1274,(R u125 Z2319 125),Z3823⟩,⟨(R u65 Z447 65),(R u98 Z1737 98),Z2652,Z3938⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u98 Z1938 98),(R u62 Z2966 62),(R Z4051 u29 29)⟩,⟨Z1023,Z2083,Z3524,Z1023⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1363 u31 31) u59 59),Z2368,Z3863⟩,⟨Z516,Z1778,Z2691,(R Z3959 u14 14)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,(R u108 Z3113 108),Z4091⟩,⟨(R Z1126 u94 94),(R u34 Z2122 34),Z3614,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1187 32),(R u108 Z2205 108),Z3697⟩,⟨Z333,(R u32 Z1413 32),(R u108 Z2479 108),(R Z3902 u29 29)⟩,⟨(R (R Z588 u16 16) u44 44),(R u98 Z1837 98),(R (R Z2804 u117 117) u126 126),Z4011⟩,⟨Z941,Z2030,Z3327,Z4122⟩⟩,⟨⟨(R u1 Z205 1),(R Z1232 u96 96),(R u108 Z2267 108),Z3773⟩,⟨(R u1 Z414 1),(R u125 Z1493 125),Z2594,Z3923⟩,⟨Z654,(R (R Z1901 u97 97) u117 117),Z2922,(R Z4034 u29 29)⟩,⟨(R u18 Z983 18),Z2054,Z3463,Z4145⟩⟩,⟨⟨Z275,(R u82 Z1316 82),Z2330,Z3830⟩,⟨Z455,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,(R Z3944 u14 14)⟩,⟨Z816,(R u98 Z1950 98),Z2994,(R Z4056 u29 29)⟩,⟨Z1052,Z2093,Z3542,Z1052⟩⟩,⟨⟨(R u15 Z305 15),Z1369,(R u63 Z2385 63),Z3873⟩,⟨Z522,Z1790,Z2696,(R Z3985 u29 29)⟩,⟨(R u82 Z902 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127),Z4103⟩,⟨Z1135,(R u34 Z2137 34),Z3620,Z1135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
