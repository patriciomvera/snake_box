import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2561603 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15435874334) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1360113478899417126) (lf 12396576851988690042896) (lf 66528306077753)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 31339772796967) (lf 118211594469526) (lf 3178789)) (node (lf 121506572230797) (lf 4094074909) (lf 6376087583) (lf 3342675)) (node (lf 12282355879) (lf 14564335817) (lf 59930565173291) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 16241279011) (lf 92919001391241) (lf 92919001391241)) (lf 11215841098488869093392) (lf 63228026183699) (lf 7852630077)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 119311441666201) (lf 3522863)) (node (lf 1318945) (lf 175925618933792) (lf 106994141352965631956762658) (lf 3440993)) (node (lf 15637749927) (lf 129206509478091) (lf 7315742765) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 12214362166) (lf 25840603766799) (lf 25840603766799)) (lf 32439284424723) (lf 7852466261) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 16644874360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297257) (lf 121510733373595) (lf 3506491)) (node (lf 270353) (lf 125358554317000) (lf 57731273482279) (lf 3391851)) (node (lf 90068884532266470469812234) (lf 14027432139) (lf 1085497268139327664) (lf 15369175064))) (node (node (node (lf 114910844559501) (lf 15369453626) (lf 114910844559501) (lf 114910844559501)) (lf 7852171315) (lf 48934106587207) (lf 3424537)) (node (lf 85231410240267290920763402) (lf 103916399648939) (lf 6241820701) (lf 3162439)) (node (lf 1876149) (lf 14430101703) (lf 66527500754985) (lf 3424633)) (node (lf 7315234829) (lf 12322848423588720623686) (lf 2007157) (lf 15369207836)))) (node (node (node (node (lf 1630345) (lf 16643981342) (lf 1630345) (lf 1630345)) (lf 96218744414351) (lf 114912858284177) (lf 1693419988130267192)) (node (node (lf 10182981059645553156114) (lf 128656685744206) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146674501828646) (lf 8120901719) (lf 3309861)) (node (lf 8117288054694580748428) (lf 499741) (lf 6241853521) (lf 3490135)) (node (lf 1384489) (lf 8560262142083443769480) (lf 1630362445917274154) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 11677491246) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 120410953392339) (lf 208914994790460)) (node (node (lf 12282175639) (lf 16107913306) (lf 12282175639) (lf 12282175639)) (lf 8120639543) (lf 1117012018962530504) (lf 3277107)) (node (lf 18144022437905) (lf 811075) (lf 133056343867619) (lf 3162467)) (node (lf 12416524425) (lf 128656686547147) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 43432789794827) (lf 12214640694) (lf 43432789794827) (lf 43432789794827)) (lf 92487031301390908245950482) (lf 7852433429) (lf 3482023)) (node (node (lf 7969822190145161560200) (lf 136354877866086) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424628740264) (lf 120960977617050) (lf 3408193)) (node (lf 10805772432) (lf 56630687899719) (lf 1612345848116297766) (lf 3342701)) (node (lf 129205167055019) (lf 14832771277) (lf 63228563054643) (lf 133051108442136))) (node (node (node (lf 7674566190327676371080) (lf 133053390143546) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074901) (lf 12617996333166656897094) (lf 3277083)) (node (lf 12483526811) (lf 103366643826842) (lf 121510733455517) (lf 3162443)) (node (lf 56628003282983) (lf 5436416071) (lf 132506789404873) (lf 3187075)) (node (lf 15906218155) (lf 113813078204559) (lf 7852679253) (lf 133051376877596)))) (node (node (node (node (lf 1368215) (lf 548899) (lf 1368215) (lf 1368215)) (lf 96768768655502) (lf 1080978823225868432) (lf 16712114361)) (node (node (lf 116560313417877) (lf 119861129461846) (lf 116560313417877) (lf 116560313417877)) (lf 101717107957911) (lf 5973385241) (lf 3260711)) (node (lf 8117414157133615890572) (lf 103915929829532) (lf 1585318752055656528) (lf 3391835)) (node (lf 7046766631) (lf 58829979639883) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 11677769774) (lf 5033517067) (lf 5033517067)) (lf 1080961229026328744) (lf 119861130461395) (lf 2040049)) (node (node (lf 117659959230615) (lf 15436914790) (lf 117659959230615) (lf 117659959230615)) (lf 8120639541) (lf 1794139) (lf 3408183)) (node (lf 2214846481) (lf 827477) (lf 893029) (lf 3424615)) (node (lf 32438747504683) (lf 6241755211) (lf 1067481769849749676) (lf 95667712540696))) (node (node (node (lf 11745239183) (lf 16107618358) (lf 11745239183) (lf 11745239183)) (lf 133603213615283) (lf 14295916693) (lf 3178765)) (node (node (lf 32437673631771) (lf 16242311282) (lf 32437673631771) (lf 32437673631771)) (lf 33539064487963) (lf 1810525) (lf 3522881)) (node (lf 811043) (lf 12027736550504451858498) (lf 128108608413863) (lf 3391859)) (node (lf 1417261) (lf 14832738445) (lf 1666395090623021106) (lf 95667980976156))) (node (node (node (lf 7674638256168252833928) (lf 14630469699) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170901) (lf 119311441748167) (lf 3490077)) (node (lf 33537319477275) (lf 1548349) (lf 121510666272924) (lf 3457359)) (node (lf 10847144907794660253730) (lf 7047094345) (lf 132506789159081) (lf 3416479)) (node (lf 12684992653) (lf 114363102445710) (lf 112434528969722038816768052) (lf 12214255646)))) (node (node (node (node (lf 10268844169) (lf 1876003) (lf 10268844169) (lf 10268844169)) (lf 3288719401) (lf 63228026200147) (lf 16711884985)) (node (node (lf 47830836387863) (lf 128657222615126) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 10551960966121102983190) (lf 3825606689) (lf 1585317652275527712) (lf 3539291)) (node (lf 3825541129) (lf 99739700883462732043010058) (lf 129758144315562) (lf 117657408552976))) (node (node (node (lf 112161729937549) (lf 16107552814) (lf 112161729937549) (lf 112161729937549)) (lf 1466419) (lf 5973385299) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 1966309) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 94300641405253634983526424) (lf 12765570287955625000986) (lf 3211577)) (node (lf 2214830097) (lf 1876169) (lf 1941733) (lf 3211625)) (node (lf 58827831894059) (lf 7315529805) (lf 16175177905) (lf 113259898847256))) (node (node (node (lf 113261375783055) (lf 113262180548666) (lf 113261375783055) (lf 113261375783055)) (lf 133053390684339) (lf 16443482325) (lf 3277077)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 6241869909) (lf 3227973)) (node (lf 1482921) (lf 127008023060679) (lf 127558852591782) (lf 3309941)) (node (lf 4094042157) (lf 44535523139655) (lf 134156727894226) (lf 113260167282716))) (node (node (node (lf 1812127763) (lf 1966147) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 118761685926086) (lf 3440927)) (node (lf 85837127663781805736230924) (lf 499771) (lf 778319) (lf 3260753)) (node (lf 127005338443943) (lf 99135754527527676485877768) (lf 9150634525732254580904) (lf 3359103)) (node (lf 1433647) (lf 5436465225) (lf 1103514964915290292) (lf 14362001438))))) (node (node (node (node (node (lf 1171593) (lf 15704342558) (lf 1171593) (lf 1171593)) (lf 1360113478899417102) (lf 132505178595533) (lf 66528305946681)) (node (node (lf 5570453523) (lf 13825253454) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 1777753) (lf 3195173)) (node (lf 121506840682645) (lf 499765) (lf 6376054863) (lf 3359063)) (node (lf 127005875364007) (lf 15638077641) (lf 58830516477995) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 16643981347) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526737) (lf 102157552558725185994768402) (lf 7852499005)) (node (node (lf 47832447049751) (lf 15369715802) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136309) (lf 136903762043033) (lf 3211569)) (node (lf 18144022470681) (lf 581699) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 12416589993) (lf 129207314784459) (lf 7315497005) (lf 128652524994576))) (node (node (node (lf 43432789811215) (lf 113261912113206) (lf 43432789811215) (lf 43432789811215)) (lf 63225878470707) (lf 5973385237) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 128658296356966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297241) (lf 120410684874907) (lf 3522875)) (node (lf 88521223381137) (lf 1630279) (lf 57731273252903) (lf 3457387)) (node (lf 102816082665643) (lf 14832738507) (lf 1990771) (lf 126454038577176))) (node (node (node (lf 114910844559497) (lf 126456320278586) (lf 114910844559497) (lf 114910844559497)) (lf 4094107701) (lf 48934106587159) (lf 3490073)) (node (lf 85232590831888008332066826) (lf 103916399583387) (lf 761933) (lf 3211591)) (node (lf 125356406571176) (lf 15503843527) (lf 13282128667113555558440) (lf 3449251)) (node (lf 11879686315) (lf 12322848423588720623630) (lf 8121131123) (lf 126454307012636)))) (node (node (node (node (lf 1237135) (lf 11677319203) (lf 1237135) (lf 1237135)) (lf 792729753094504590) (lf 132505178595473) (lf 1693419988130136120)) (node (node (lf 99516339658901) (lf 16107814990) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 5973401625) (lf 3326245)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 6241853473) (lf 3539287)) (node (lf 3288670247) (lf 1663051) (lf 13355929156955920744490) (lf 9663922192))) (node (node (node (lf 5033287691) (lf 113261375242286) (lf 5033287691) (lf 5033287691)) (lf 132503030849681) (lf 133605092925651) (lf 208914994659388)) (node (node (lf 14429659287) (lf 133055537627226) (lf 14429659287) (lf 14429659287)) (lf 66524279136297) (lf 1117012018962530456) (lf 3309875)) (node (lf 2214846489) (lf 598083) (lf 133056612303075) (lf 3228003)) (node (lf 15637881001) (lf 128657491853515) (lf 130307900154029) (lf 85772107743256))) (node (node (node (lf 43433863536651) (lf 15369420854) (lf 43433863536651) (lf 43433863536651)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3514795)) (node (node (lf 1269787) (lf 16108044394) (lf 1269787) (lf 1269787)) (lf 1116994424494424216) (lf 120960977551514) (lf 3440961)) (node (lf 319523) (lf 56630687948871) (lf 1612345848116068390) (lf 3285391)) (node (lf 102266259734699) (lf 15906513101) (lf 1666395641519816786) (lf 136349643374616))) (node (node (node (lf 7674638247921714299016) (lf 136351925076026) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852236853) (lf 12617996333166656897046) (lf 3326235)) (node (lf 14631010459) (lf 103366643761306) (lf 121510733389981) (lf 3244363)) (node (lf 56628540153895) (lf 5973286983) (lf 132506789404841) (lf 3219847)) (node (lf 12685025453) (lf 114363102478534) (lf 7852679221) (lf 136349911810076)))) (node (node (node (node (lf 1630359) (lf 13825064995) (lf 1630359) (lf 1630359)) (lf 96218677297294) (lf 1728595) (lf 136905641238745)) (node (node (lf 1237015) (lf 14362124374) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 8120901705) (lf 3309863)) (node (lf 18144022454287) (lf 4094107697) (lf 1585318752055656480) (lf 3440987)) (node (lf 3825606697) (lf 50033081278475) (lf 129207851638955) (lf 102264245534736))) (node (node (node (lf 9887797121270329483274) (lf 15369355310) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1080961229026328720) (lf 133055269994707) (lf 2031856)) (node (node (lf 1253401) (lf 15704342629) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 51133398278171) (lf 3424567)) (node (lf 270367) (lf 11953940565911115726914) (lf 958565) (lf 3457383)) (node (lf 58827026571307) (lf 7315497035) (lf 1080994217999302828) (lf 100065759117336))) (node (node (node (lf 13892722831) (lf 133053121708086) (lf 13892722831) (lf 13892722831)) (lf 133603213631667) (lf 14832836821) (lf 3244303)) (node (node (lf 50029859676187) (lf 16644964472) (lf 50029859676187) (lf 50029859676187)) (lf 33539064422427) (lf 6241869909) (lf 3547567)) (node (lf 434217) (lf 118211393167559) (lf 127008828350631) (lf 3424627)) (node (lf 3288703019) (lf 15906480269) (lf 134706483716307) (lf 100066027552796))) (node (node (node (lf 1543675923) (lf 1876035) (lf 1543675923) (lf 1543675923)) (lf 16443154611) (lf 119311441748119) (lf 3522845)) (node (lf 51131384569877) (lf 4094124085) (lf 121510263619740) (lf 3490127)) (node (lf 10847144912192706764834) (lf 5436416009) (lf 9150666052579048063176) (lf 3441021)) (node (lf 15906349229) (lf 113813011087502) (lf 136905641320661) (lf 12482723870)))) (node (node (node (node (lf 11342585993) (lf 15435874339) (lf 11342585993) (lf 11342585993)) (lf 3288719377) (lf 63228026216531) (lf 136904835801273)) (node (node (lf 47832447000599) (lf 16107880534) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 136903762043093) (lf 3326251)) (node (lf 10551960966121102983182) (lf 175925887434800) (lf 1859683) (lf 3318163)) (node (lf 7046897705) (lf 99740291179273090748661770) (lf 129207784521898) (lf 119856431841296))) (node (node (node (lf 112161730035853) (lf 133052584837166) (lf 112161730035853) (lf 112161730035853)) (lf 32439284441139) (lf 6241820755) (lf 3227907)) (node (node (lf 101715631349911) (lf 16241279077) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 12765570287955624935450) (lf 3359035)) (node (lf 270365) (lf 1745101) (lf 2007269) (lf 3309929)) (node (lf 58827026554891) (lf 5436448781) (lf 16175145169) (lf 117657945423896))) (node (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 14832803989) (lf 3211543)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 6241869901) (lf 3260741)) (node (lf 1876137) (lf 14430052551) (lf 127008761233574) (lf 3252619)) (node (lf 3288702989) (lf 44535523139599) (lf 134156727894194) (lf 117658213859356))) (node (node (node (lf 3422740499) (lf 16241279043) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 118761685926038) (lf 3473695)) (node (lf 88521223397525) (lf 4094124085) (lf 778271) (lf 3162451)) (node (lf 12282306727) (lf 14027399367) (lf 9150666052578913616040) (lf 3383707)) (node (lf 26941189349415) (lf 5436465169) (lf 1117027413064843444) (lf 14630469662))))) (node (node (node (node (node (lf 1237129) (lf 1966110) (lf 1237129) (lf 1237129)) (lf 1360113478899384334) (lf 114912858316945) (lf 66527500640313)) (node (node (lf 46732801187861) (lf 15369617486) (lf 46732801187861) (lf 46732801187861)) (lf 31339772698647) (lf 5973401685) (lf 3227941)) (node (lf 121508719763613) (lf 4094009373) (lf 6376054815) (lf 3408215)) (node (lf 15503581351) (lf 15638143177) (lf 1630362445917470794) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 100067235512366) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849709) (lf 102158438002440724053245970) (lf 7315628093)) (node (node (lf 10256632915856673923090) (lf 126458467762266) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3825655849) (lf 136903762026649) (lf 3244337)) (node (lf 2214846493) (lf 614467) (lf 133606435250403) (lf 3514795)) (node (lf 11879653513) (lf 129207314800843) (lf 13429720636300764741676) (lf 16107307024))) (node (node (node (lf 43433863553039) (lf 117659958689846) (lf 43433863553039) (lf 43433863553039)) (lf 63225610002451) (lf 7852499029) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 16108011622) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 120960977617098) (lf 3350935)) (node (lf 10805805208) (lf 47834058006599) (lf 56631493189671) (lf 3244397)) (node (lf 129204361732267) (lf 15906480331) (lf 64329148555315) (lf 128653061865496))) (node (node (node (lf 114910844690577) (lf 128655343566906) (lf 114910844690577) (lf 114910844690577)) (lf 3825639445) (lf 48934106488855) (lf 3522841)) (node (lf 85232590957988797898440714) (lf 102816351084699) (lf 6241755165) (lf 3342663)) (node (lf 1368103) (lf 15503909063) (lf 13282196222757233557544) (lf 3506553)) (node (lf 12684992683) (lf 12322848423588720590862) (lf 66528306159701) (lf 128653330300956)))) (node (node (node (node (lf 1368207) (lf 12214255651) (lf 1368207) (lf 1368207)) (lf 96768768688294) (lf 132505178579089) (lf 1693419987324829752)) (node (node (lf 117108525703317) (lf 133054732320846) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 66526426882073) (lf 3162407)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 6241787937) (lf 3211609)) (node (lf 3825541159) (lf 50033081294923) (lf 1630361895557480490) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 117659421818926) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 133605361361107) (lf 208914457788476)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 1117012018962432152) (lf 3326259)) (node (lf 2214846489) (lf 630857) (lf 827491) (lf 3309923)) (node (lf 8560118009301034123400) (lf 1679437) (lf 1080994218402152652) (lf 10200793112))) (node (node (node (lf 43433863667727) (lf 126456051843126) (lf 43433863667727) (lf 43433863667727)) (lf 102816619602099) (lf 14832804051) (lf 3547567)) (node (node (lf 17044376608787) (lf 133056611369066) (lf 17044376608787) (lf 17044376608787)) (lf 1531963) (lf 990912328639266970) (lf 3473729)) (node (lf 352291) (lf 12027664488512367419458) (lf 1612345298024710182) (lf 3482023)) (node (lf 128654538801323) (lf 14027432077) (lf 1666395641519816754) (lf 10469228572))) (node (node (node (lf 7674638256168252850316) (lf 13825065027) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 12617996333166656798742) (lf 3375389)) (node (lf 14631256219) (lf 846779546229620890) (lf 121510666338508) (lf 3342667)) (node (lf 56628540203047) (lf 7047028807) (lf 136904835915977) (lf 3375485)) (node (lf 11879686285) (lf 936862535504150670) (lf 8121131093) (lf 286750)))) (node (node (node (node (lf 1630375) (lf 14362001443) (lf 1630375) (lf 1630375)) (lf 1450033) (lf 50033618231379) (lf 16712016089)) (node (node (lf 17044108140563) (lf 15369683030) (lf 17044108140563) (lf 17044108140563)) (lf 101167352135846) (lf 5973286937) (lf 3162411)) (node (lf 18144022421519) (lf 4094107681) (lf 1585318752055590944) (lf 3473755)) (node (lf 3288670217) (lf 58829174300683) (lf 129758144512202) (lf 9664225296))) (node (node (node (lf 95118293082253) (lf 126455514972206) (lf 95118293082253) (lf 95118293082253)) (lf 1080961229026295952) (lf 133055538430163) (lf 3162371)) (node (node (lf 31338296188951) (lf 15705350250) (lf 31338296188951) (lf 31338296188951)) (lf 8120639529) (lf 51133398212635) (lf 3506487)) (node (lf 2214830105) (lf 1679561) (lf 1876195) (lf 3506535)) (node (lf 58827831877675) (lf 5167996941) (lf 132507057856689) (lf 102264782405656))) (node (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 102266796671155) (lf 16443449557) (lf 3490065)) (node (node (lf 32437673615379) (lf 136355683172466) (lf 32437673615379) (lf 32437673615379)) (lf 32439015923739) (lf 6241869901) (lf 3178821)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 127558852821190) (lf 3506547)) (node (lf 4094009387) (lf 8707854109071898132620) (lf 134706483585203) (lf 102265050841116))) (node (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 12685090997) (lf 119311441649815) (lf 3359007)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 778331) (lf 3539279)) (node (lf 100617059377319) (lf 7047159881) (lf 9150666052579048063144) (lf 3506557)) (node (lf 15906218125) (lf 1712209) (lf 136905641320629) (lf 548894)))) (node (node (node (node (lf 11342651529) (lf 15704342563) (lf 11342651529) (lf 11342651529)) (lf 3288702993) (lf 50033618214931) (lf 1121530463204868280)) (node (node (lf 30238650327059) (lf 133055269191766) (lf 30238650327059) (lf 30238650327059)) (lf 100617260679318) (lf 119311441764505) (lf 3359023)) (node (lf 10551960966121102950414) (lf 175925887434784) (lf 63229100089443) (lf 3375457)) (node (lf 11879653543) (lf 99740291233316286277107722) (lf 1941613) (lf 9664503824))) (node (node (node (lf 1171471) (lf 136351119769646) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 7852433491) (lf 3260675)) (node (node (lf 119307280490633) (lf 16242221170) (lf 119307280490633) (lf 119307280490633)) (lf 136901614297269) (lf 12765570287405265141786) (lf 3391803)) (node (lf 2214797329) (lf 1876173) (lf 1892455) (lf 3342697)) (node (lf 90067113590792198824411146) (lf 7315628109) (lf 16175145137) (lf 119856968712216))) (node (node (node (lf 44532435656719) (lf 119859250413626) (lf 44532435656719) (lf 44532435656719)) (lf 3825639475) (lf 16443416725) (lf 3277079)) (node (lf 50031738740763) (lf 11584825526706189451290) (lf 6241869853) (lf 3293509)) (node (lf 1482925) (lf 15503794375) (lf 1908841) (lf 3375481)) (node (lf 7315267629) (lf 44535523106831) (lf 134156727763122) (lf 119857237147676))) (node (node (node (lf 5570224147) (lf 16643981379) (lf 5570224147) (lf 5570224147)) (lf 9002857885867424759956) (lf 972895731106496662) (lf 3490079)) (node (lf 103914654638235) (lf 4094124077) (lf 6376087639) (lf 3277139)) (node (lf 127005875314855) (lf 14564270279) (lf 1925227) (lf 3408255)) (node (lf 26941189349391) (lf 5436448785) (lf 2039929) (lf 827422))))) (node (node (node (node (node (lf 1368201) (lf 16241279006) (lf 1368201) (lf 1368201)) (lf 1360112928808026126) (lf 132505178595529) (lf 1693419988130267224)) (node (node (lf 10182981059645284720658) (lf 126457662455886) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 30239992635415) (lf 5973401673) (lf 3260709)) (node (lf 6936696433977169445004) (lf 499757) (lf 6375989279) (lf 3424599)) (node (lf 15503646887) (lf 14564270217) (lf 1630362445917470762) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 102266258800686) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 102158438020455122562727954) (lf 208914994790492)) (node (node (lf 10256777044238889312274) (lf 128657491050586) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 3825655833) (lf 136903761928345) (lf 3162419)) (node (lf 2214846493) (lf 680003) (lf 128658297356515) (lf 3539297)) (node (lf 15637815465) (lf 119860593524939) (lf 132507057873101) (lf 133050571571216))) (node (node (node (lf 25840603750411) (lf 119858981978166) (lf 25840603750411) (lf 25840603750411)) (lf 92484965266054652776169490) (lf 6241820693) (lf 3449251)) (node (node (lf 7969822190145161576584) (lf 133056342933606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 990912328639266970) (lf 3375425)) (node (lf 10805805200) (lf 56630151028807) (lf 1612345848116297798) (lf 3309933)) (node (lf 129205167038635) (lf 13758980237) (lf 64329148424243) (lf 16107372568))) (node (node (node (lf 6493974569610265067656) (lf 16107651130) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852204085) (lf 47834326425623) (lf 3244315)) (node (lf 120409073885339) (lf 103366643826858) (lf 761885) (lf 3424585)) (node (lf 30239724216359) (lf 1646665) (lf 136905372803303) (lf 3539321)) (node (lf 11611234445) (lf 12322848423038629232654) (lf 66528306159669) (lf 16107405340)))) (node (node (node (node (lf 1630351) (lf 12482723875) (lf 1630351) (lf 1630351)) (lf 96768768688270) (lf 132505178546321) (lf 16712114393)) (node (node (lf 116560313385109) (lf 136353267253326) (lf 116560313385109) (lf 116560313385109)) (lf 1396146124410372118) (lf 8120901717) (lf 3211559)) (node (lf 8117414155484147122316) (lf 103916332548268) (lf 5973352481) (lf 3359067)) (node (lf 2751782921) (lf 58829979623499) (lf 130307900334283) (lf 95667175669776))) (node (node (node (lf 5033385995) (lf 119858445107246) (lf 5033385995) (lf 5033385995)) (lf 132503030800529) (lf 133605361377491) (lf 3129438)) (node (node (lf 14429905047) (lf 15435874405) (lf 14429905047) (lf 14429905047)) (lf 3825639449) (lf 1117012018828214424) (lf 3359031)) (node (lf 2214846481) (lf 696397) (lf 860261) (lf 3342691)) (node (lf 1400875) (lf 5436448843) (lf 1080994218402152620) (lf 10200834072))) (node (node (node (lf 9961593105863934074890) (lf 128655075131446) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 133602945179827) (lf 16443416787) (lf 3383707)) (node (node (lf 17044376608779) (lf 136355146301546) (lf 17044376608779) (lf 17044376608779)) (lf 33539064487979) (lf 120410617757850) (lf 3506497)) (node (lf 417827) (lf 12027736546106405347394) (lf 128108608643271) (lf 3359091)) (node (lf 128655344107691) (lf 15906611405) (lf 1666395641519685682) (lf 10469269532))) (node (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058227) (lf 12617996332616565440534) (lf 3391773)) (node (lf 1286173) (lf 102816283967642) (lf 121510666338460) (lf 3359055)) (node (lf 10846928735012546469922) (lf 5973352521) (lf 136904835915945) (lf 3391869)) (node (lf 15906250925) (lf 114363102478478) (lf 8121131061) (lf 11677319198)))) (node (node (node (node (lf 891803995751956616) (lf 14630469667) (lf 891803995751956616) (lf 891803995751956616)) (lf 3288719405) (lf 63227757764691) (lf 16712016057)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135830) (lf 8120901657) (lf 3244331)) (node (lf 17044242358287) (lf 4094042145) (lf 1585318751787155488) (lf 3490139)) (node (lf 7046832169) (lf 58829979607051) (lf 129758144512170) (lf 113259361976336))) (node (node (node (lf 112710479126669) (lf 128654538260526) (lf 112710479126669) (lf 112710479126669)) (lf 1080961228892078224) (lf 1744981) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 1966181) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8120639513) (lf 12765570287955625001034) (lf 3522871)) (node (lf 2214830105) (lf 1745097) (lf 1908965) (lf 3178857)) (node (lf 32438747488267) (lf 6241787981) (lf 16175177937) (lf 10201096216))) (node (node (node (lf 13892968591) (lf 12482797626) (lf 13892968591) (lf 13892968591)) (lf 133053122248883) (lf 14564368533) (lf 3178773)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 761947) (lf 3195205)) (node (lf 1417385) (lf 13893181639) (lf 127558852821158) (lf 3539315)) (node (lf 7315234859) (lf 1695823) (lf 133605898215603) (lf 10469531676))) (node (node (node (lf 3422724115) (lf 15704342595) (lf 3422724115) (lf 3422724115)) (lf 12416622741) (lf 118211661586583) (lf 3408159)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 778327) (lf 3244369)) (node (lf 11745435815) (lf 7047028745) (lf 8855486620552901755048) (lf 3539325)) (node (lf 8707709976289488486540) (lf 5436465229) (lf 134706483601589) (lf 13825064990)))) (node (node (node (node (lf 13490135177) (lf 1966115) (lf 13490135177) (lf 13490135177)) (lf 3288670225) (lf 63227757748243) (lf 7852630109)) (node (node (lf 47830836371475) (lf 136353804124246) (lf 47830836371475) (lf 47830836371475)) (lf 1515577) (lf 136903762043081) (lf 3457327)) (node (lf 10551960965571011592206) (lf 175925887369248) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 12416524455) (lf 120410416455883) (lf 7315742797) (lf 15369109520))) (node (node (node (lf 17043571204107) (lf 102266795671606) (lf 17043571204107) (lf 17043571204107)) (lf 63225878454323) (lf 5704933397) (lf 3285391)) (node (node (lf 6789122479188201341064) (lf 16643981413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107875993) (lf 121510733439179) (lf 3440955)) (node (lf 270361) (lf 1876181) (lf 57731273482311) (lf 3359083)) (node (lf 90068884478223274941366282) (lf 7315496973) (lf 16174948529) (lf 10201374744))) (node (node (node (lf 82209907429036952849055752) (lf 12483076154) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094074931) (lf 1761367) (lf 3375385)) (node (lf 50031738707987) (lf 1414162721943142426) (lf 761941) (lf 3342661)) (node (lf 1876141) (lf 127008023109831) (lf 66527500755017) (lf 3408249)) (node (lf 7315365933) (lf 43435743043599) (lf 133605831098546) (lf 10469810204))) (node (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 118761685827734) (lf 3522847)) (node (lf 103914386186381) (lf 4094124061) (lf 6376087631) (lf 3293523)) (node (lf 15503532199) (lf 15638012103) (lf 59930565173323) (lf 3441023)) (node (lf 26941189316623) (lf 5436416017) (lf 66528306077785) (lf 1875998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd0246bc42f08f1 0x1dec33a48d98702 0x46446dc6c70ceb 0x237e3bd86c691bb) (w 0x1f1a470c8db063d 0x462471c8d3092e 0x10141f748e581ba 0x1b4632686d091cf)) (q (w 0x192c36748e98642 0xba2475c67d0642 0x1d8c3b048ed8196 0x1552478c6cb11df) (w 0x12841a048f38a4a 0x23de3bd869c91eb 0x23e63b087630e41 0x23f630588fb8a2e))) (q (q (w 0x23fe09984fb0a2d 0x18ba480c6750e39 0x241632589038f06 0x242608e89078cfa) (w 0x242e32787790c5d 0x1dec3ae490d8eba 0x244615b860a921f 0x23fa489c77b0e39)) (q (w 0x1dec3bc49159202 0x246631789178e3a 0x1dec35d491b8a2e 0x1a2248ec71d0d77) (w 0x247e0aa86dd0e36 0x243430549218666 0x182c47883209247 0x1cce3248732924b)))) (q (q (q (w 0x245408c49278a9a 0x1a7646f869c922b 0x1312487c90f0d5d 0x6842bd4929874a) (w 0x24b621784c49257 0x2362497c00b07e1 0x24ce1f889318782 0x24d620284090681)) (q (w 0x195233fc64d0cfd 0x72410946558e4a 0x24e60b68200926f 0x1e1249dc25305cd) (w 0xfca49ec62f0c9a 0xd0c1f8493f8686 0x1fbc0e487f29283 0x251604982969287))) (q (q (w 0x251e2a681650539 0x11fa4a4c77f0c5d 0x37408d494b8156 0xfca4a7c133129b) (w 0x6ac14a49339266 0x1fea4a8c17d0ab2 0x80a4a9c4f509f6 0x255e3f989558372)) (q (w 0x122448d49598fde 0x15624adc85b10d6 0x1da4353495d830a 0x55412486810d4f) (w 0x2586154828892bf 0x10ac23d84550bb1 0xdfc2a8857892c7 0x259e17c831a92cb))))) (q (q (q (q (w 0x11fa4b4c2790bf5 0x23b24b5c37b0702 0x25c08e48ed85e2 0x1aec363496d825a) (w 0xbe418e82d712df 0x112c49849718266 0x25d60c1855692e7 0x25de3b787710e3d)) (q (w 0x2fa4bcc64f0ed9 0x1c94391497b857e 0x1bc24bfc6cf12fb 0x1c9437949818e9a) (w 0x191e32386b28de7 0x1b22359c9010a29 0xc7c4c1c76f0ee2 0x261e3bd870e930b))) (q (q (w 0x192c36049898e3a 0x26363b886bc9317 0x262c38b498f8cee 0x26461af83ea9317) (w 0x23d249ec93d0d6d 0x192434f48f5893a 0x1b3636682050c93 0x264e3fb850510fd)) (q (w 0x264c28385030ff1 0x26563bd86ae9327 0x1b1a4cbc8f10c15 0x8e416c4999932a) (w 0x14b429885849337 0x267e3b18706933b 0x268e23689a18cf2 0x19e24d2c77b0e05)))) (q (q (q (w 0x1d343c049a78c8e 0x81434fc62f0d3e 0x1a8632686a09353 0x26ae42282a9113d) (w 0x21524d6c1830539 0x1c724d7c8450912 0x1dc43b749b1934a 0x192e325867c9367)) (q (w 0x55435c876b0d05 0x1ae616182968cfb 0x1a1c125863f0d51 0x1a1e44a81628c7f) (w 0x1a2a4dac6d50665 0x247a322c1550c8a 0x176a132c33304ca 0x247e29a868b8a76))) (q (q (w 0x216a4dbc97f063d 0x72410649b989ee 0x26f60e485989377 0x165a4dfc98d0d61) (w 0x1b3418f49c18a4a 0x1bbe3bd86ee8d9b 0x1dc438849c38e3a 0x177a4e3c705138b)) (q (w 0x260433d49c98a4a 0x5e42b585589397 0x268e4d1811c939b 0x84a4e7c1830ab1) (w 0x106c45249d18306 0xc7c46f877893a7 0x275e18489d58c5e 0x4724ecc3090fa1)))))) (q (q (q (q (q (w 0x19f415c48eb91d6 0x13ec3fc42b9917e 0x1474401467d89ee 0x277627d880713b7) (w 0x1ffa4efc2710121 0x13ac08449e189f6 0x14d429d85d893c7 0x1e0e392878293cb)) (q (w 0xfcc1c083c10821 0x122441e49e787e2 0x15a41c449e9905a 0x14e41e585b293d7) (w 0xcdc19d841093db 0x1cfe3bd873e93df 0xb6a4f8c36307e1 0xc824f9c2ff0372))) (q (q (w 0x104c26749f58436 0x1d4e3b1875293ef 0xfcc4fcc3c10755 0x1dec3a749fb87e2) (w 0xea24ffc6c713fb 0x280626484cf0786 0x280e31589830639 0x1ac63a887710d61)) (q (w 0x14623a7c9790e9d 0x6ac1c4451991f2 0x28161fa83f092f3 0xba22d8c5390b61) (w 0xb62503c26d04ea 0x18d2504c31d12de 0x43408a0b8ed2 0x6cc0dd8a0d82aa)))) (q (q (q (w 0x28462ae8608941f 0x182a509c5e50c15 0x178c4044a15892e 0x286617882e8942f) (w 0x81a3a8c7710ea1 0xaa44674a1b8372 0x80c34e831e943b 0x18dc31a80008d3b)) (q (w 0x193c357828a8c6b 0xfc231bc75d0472 0x178c2e7464f8026 0xa34487860c943f) (w 0x73e0f181ce9443 0x288e15382a90f95 0x20f2512c96f05b5 0x2092513c86b0372))) (q (q (w 0x101c1a04a298552 0x28b612182de9457 0x18aa326c64d0d85 0xe942ca46c38bc6) (w 0x28561568a14945f 0x153228cc4970a32 0x14d42944a3182da 0x28ce1d283f28a53)) (q (w 0x1fda51ac2a90641 0xe9451bc4f909f6 0x6bc1094a3992a6 0x28f627d87ac9477) (w 0x1fba51fc4fb0fe1 0x13ec4014a4189f6 0x1d0e3a687429487 0x29160f281eb041d))))) (q (q (q (q (w 0xb62523c19d041d 0x1dc43a04a498486 0x292e22784328e83 0xb5a526c40707e1) (w 0x1da437d4a4f8c9a 0x1ba2528c6d50df7 0xe9426746e98ed2 0x295610d87a494a7)) (q (w 0xd4c23f4a579072 0x296e21784ce94b3 0xfca52ec7630e61 0x542404a5f86be) (w 0x114c1a04a618022 0x3400a83ec94c7 0x299e1a983ea94cb 0x11ea534c01508fd))) (q (q (w 0xf0c2644a6b86fa 0x29be0ae823694db 0x12024b9c97308fd 0x55c1654a7186c2) (w 0x29d63b8870494e7 0x8ce11a81570465 0x162211ac9bf0515 0x192410149bf8e86)) (q (w 0x28b4121823494ef 0x450586d4846b 0x9045064a0b8666 0x146c2ed4a2d8476) (w 0x29ee129829c94f3 0x20b253ec25305dd 0x20ba53fc82b0a06 0x149a540c82d09fa)))) (q (q (q (w 0x941a045278a6a 0x13e4415402582b6 0x26de4db85129507 0x13be277833b09e1) (w 0x252a278c42f08f5 0x11642ec4a8591ea 0x2a2621684c9150f 0x1202545c3a507d5)) (q (w 0x1043c84a6b94d6 0x18fe31f8154951b 0x11241df81e11241 0x18ac31682b1056a) (w 0x1db418e80f501ee 0x133a0f0c6c70cda 0x26408c43bf94da 0x1dc433b466d8a0a))) (q (q (w 0xb644c7811a94db 0x248a547c2f9025e 0x24642894a918bc6 0x2a564e2877c9527) (w 0x135c54bc62f096e 0xe4c5054a9989ea 0x34c0f04a9b871a 0x15620f0c1250612)) (q (w 0x176254ec38306f6 0x263c16d4a9f8a4a 0x2a8e1d484c49543 0x2a9614589a70239) (w 0xc72553c3090639 0xb542e84997932e 0x17843034aa98b1a 0x2aae2aa85d90aba))))))) (q (q (q (q (q (q (w 0x282a388ca6d0e21 0x18ba20ac41d082a 0x2ab63a68a6d8f02 0x2abe1c880d30975) (w 0x182a482c9050e2d 0x145a558c513062a 0x10c1fd811b1202 0x2ad606881189567)) (q (w 0x12ea55bc35f0901 0x291c1094ab989ae 0x2aee3be862e948f 0x2ac62f18ab10c55) (w 0x2af625c89890a25 0x176a486c90d0c19 0x4cc3f74abf84a6 0x58c2d4857a9583))) (q (q (w 0xa2a561c5f70be6 0x270c1f0493d927a 0x2ab43784ac58a2e 0x2b1e4838118955b) (w 0x2422564c9a70515 0x4b43f74acb8086 0x2b3e2b58556959b 0x144a568c3f90a2d)) (q (w 0x135c5494ad3892e 0x2b5e3b88aba95ab 0x1e0c3844ad98ede 0x2b6e23687838c5e) (w 0x144a483c90711c9 0x139c5494add8e3e 0x2b8656c862695bf 0xa6a571c5e109ae)))) (q (q (q (w 0x2a4a572c17b057e 0x1dc43be4ae78266 0x1b7c199477d8ede 0x48406187b08dbf) (w 0x144c236829f016a 0x1d7c38f87050c16 0x135c313876f0ee2 0x2d62f0845508ba)) (q (w 0x58a382c4d70a25 0x24c14d85a902f6 0x182c236829f1072 0x1dec3b1875d0e0e) (w 0x17dc31787790efe 0x11b238fc8330bc2 0x189c049876f14ea 0x2d62f084d7016a))) (q (q (w 0x2b3a3afc019017d 0x1dbe0b185b302fe 0x155453ac0150aad 0x1dbc0ab8ac3159f) (w 0xcec29285d90bee 0x13d40998ad49587 0x1abe48986ae95d3 0x25c096828b0a26)) (q (w 0x18c420849138fde 0x14444bb862695d7 0x209a576c5e109ae 0x18c441c4aef85f2) (w 0x1c26392870895e3 0x1fbc56dc0a315b5 0xd2c27f882515e7 0x18bc3be862c95eb))))) (q (q (q (q (w 0x2bd4129882705f2 0xd2c05a85dd09ae 0x1e123bec59d09fe 0x2bd631782df0c9a) (w 0x2bde39386d1154d 0x2a4a35bc6d30d6d 0x1ec426b8acd959a 0x2bc23d849d15f3)) (q (w 0x11e4009847a95f7 0x2094156891295fb 0x20f424e87b115f6 0x177411c84d70936) (w 0x120c27a8afd08aa 0xfd41f5491395fa 0x2d4576882b0686 0x17cc41e859d0efa))) (q (q (w 0x4fc54940b5906a 0x2b3656687b08efb 0x16a43194aed894a 0x2bee0548ae502c6) (w 0x2bb64198aed095a 0x15dc3d882c30c39 0x18c42d981570efa 0x2bec5664aff9066)) (q (w 0xcec4198aed15fe 0x93c4178a8109ae 0x20b454080b50bba 0xfaa05ac82f1226) (w 0x1442566c3ef001e 0x2bb656683f51232 0x2bb4415834b15e5 0x2a0405a882509ae)))) (q (q (q (w 0x20d44178913105a 0x2bb657889e8816b 0x2d641780b51226 0xd84489c00b07e5) (w 0x2a045714af394e2 0x163c2ec845515fa 0x2d62ce882f016a 0x1c8c39287750c59)) (q (w 0x16744ec813b0a26 0x20b457684f70fa2 0x1344274845315fa 0x265a27bc0b5098a) (w 0x39c3f789d90266 0x27a438f8a2904aa 0x17cc416834b107a 0x29fc2f085f7106a))) (q (q (w 0x2a24415845515fa 0x163c1d285d90bbe 0x20cc56180b509ee 0xd042d38838816b) (w 0x2d641980b509ef 0x1c7e14a8011052d 0x1f423bacac10a29 0xbc406580f10216)) (q (w 0x18b425c80f18242 0x1c743b687130e0a 0x1c0c383877b0ec6 0x2b34415834b08d2) (w 0x20b431889e90b6e 0x135c2158451089a 0x20cc41c85a70682 0x20d405a84130b3a)))))) (q (q (q (q (q (w 0x104c54c470589ea 0x1c16382838b016a 0x13da540c0a30231 0x20cc382882f085a) (w 0x1da436a44f7816a 0xa6a36ac3330e52 0x267c23547058346 0x2b9c3f74ac38e42)) (q (w 0x2bee009829c95c7 0x155a57fc1cb0b35 0x1b641994b0182fa 0x2c0e1b1855a8db3) (w 0x24ae2aa892b0ab5 0xb6c35ecad70d79 0x2c1613d82e895af 0x156c583c00d07e1))) (q (q (w 0x2c2e2928b0986c6 0x58c12883a715fd 0x2bfe2928acf0ad6 0x2b9a585c5b71615) (w 0x2c363f784d713d2 0x113c2ed8b0b15fd 0x16a42d38341085a 0x149405a88331072)) (q (w 0x24243f740b589ee 0x2bfe1a1847c89ef 0x15da585c01900d1 0x1b741994b0f8342) (w 0x2c461d184c48dbb 0x17ea589c5010c5d 0x2c562ec85df04e6 0x159258bc8f90c0d)))) (q (q (q (w 0x2c662a3854d0322 0x2b8a58dc4031599 0x2c7e57e8b1d8906 0x2c7c4f484f515c5) (w 0x2c8657884f509ae 0xf8c591c9c30a29 0x246428a4b258086 0x1d3433d811a9233)) (q (w 0x134458f467b8de2 0x2c8441783a3098a 0x2bcc54188330682 0x20bc41983410746) (w 0x29441994a839642 0x10fc58fc42714a3 0x11a4236855f00e6 0x19cc381854701ea))) (q (q (w 0x1c94369877b0e6a 0xd2c39187270e3a 0x29fc4f4882b0a26 0x4ec541882d159a) (w 0x13ac1e487d10612 0xefc26280cb09a2 0xeb42e188311052 0x20f41d185950a36)) (q (w 0x20e4590882f0c62 0x20d405a88330682 0x10fe392871680e7 0x19ce1728af5104d) (w 0x166426781af0196 0x237c38747038472 0x1c5e051828a8e1f 0x144235ec6bd05b1))))) (q (q (q (q (w 0x6bc1fa82d7123a 0x144a391c599159a 0x2bc4586473595ee 0x24761d3859491bf) (w 0x144c55c80f10c55 0x135c39087130ee6 0x120c47a8af881e3 0x1cc19d883315fa)) (q (w 0x23c418e471391be 0x157c1fb8b1e8ee7 0x11a42a383e100fa 0x1c1c39886f108da) (w 0x1dfc3c087630e9a 0xe2c378c62f0696 0x170c41888290e06 0x209a381c82f086e))) (q (q (w 0x133c4ec82e50e46 0xe9426884e90b32 0x27a4381882b1252 0x17642ee851b0472) (w 0x2bc441e8073016a 0x20b4389882f106a 0x20c441486f08e07 0x20f403984370b86)) (q (w 0x1c4c41a838b15e2 0x8e40d786728de3 0x1bc428d85df0b2e 0x24a4065882b13d2) (w 0x1c0c22c84c50992 0x20bc5788073016a 0xc72339c82d0e26 0x1f4436380e715de)))) (q (q (q (w 0x2a4c3bc84e70ef6 0x1ec415b813f0c5e 0x120c22988f50992 0x1bc619d883315fa) (w 0x20f2381c45315f9 0x20bc3398af10de2 0x1ce52080730e26 0x145223ec09308f9)) (q (w 0x19ce26b8b13122e 0x1bc63178a950971 0x181a383c34b07c1 0x2b3c4f487138aba) (w 0xbe416e4723907a 0x1c8c3b087630d7e 0x32c172882715fa 0x8e42f081af1512))) (q (q (w 0x17642f984550bbe 0x2aaa16ec33b074e 0x3c43b1876106c6 0x20f42ec85e113d2) (w 0xd7c23c40f189ea 0xe9441780f10d7f 0x117422c85f305ba 0xe2c2ec89c108aa)) (q (w 0x1cc05a85250b2a 0x20e43188b1481e3 0x1cc292883301e2 0x3c6021811a80e7) (w 0x259216ec53b0bf1 0x14ec4b445f98a6e 0x17ee29d85fa8e47 0x15ca2bac5370ae9)))))))) (q (q (q (q (q (q (q (w 0x14dc2bb45738a6e 0x15ee29b857a8aef 0x16b22d9c5390b65 0x14e42d745ad8a72) (w 0x15e629b85788b5f 0x158a0dfc14d037d 0xc8c1a845638a5e 0xe76192839c86a3)) (q (w 0xe621cdc3250735 0x5340e04399864a 0x159629785648383 0x92a2f8c5330be1) (w 0x53c124424b829e 0x91e0a782468493 0x16920b7c14b02dd 0xc9c21345a58a62))) (q (q (w 0x108e1938422884f 0x6f2212c3270849 0x52c0b941bd829a 0x5c60a5817082e7) (w 0xd321a7c323069d 0x544290434d8646 0x147e0a8851e8a43 0x25b2291c1510a45)) (q (w 0x1404472473189f6 0x1d860548ae48e9b 0x253a3bcc4f51571 0x53c4af477b89f6) (w 0xae641182b88eff 0x2a6a3c0c14d141d 0x13e456248df864a 0x23c62838ab291cb)))) (q (q (q (w 0x105248bc4f515a9 0x13ec48a4415864e 0x253e27a8abc922b 0x2339c4fb0ce5) (w 0x190c00046418c82 0x18e631c80008c87 0x231dc63b0001 0x1a040aa40018c7a)) (q (w 0x1a0634181548c7b 0x552341c68502a9 0x1b5c19941558d12 0xcce36d83328d0b) (w 0x18ba1bcc6e706f1 0x1dc4337462f8f0a 0x19863b186608cdf 0x198a1bcc76306f1))) (q (q (w 0x1c9433846638e4a 0x199636986648ce3 0x1b82344c7690e51 0x1da434646d38ed2) (w 0x1a563b486948d1b 0x1a0231cc76b0c71 0x1dac34246818ed6 0x1b5e3ad872a8d0b)) (q (w 0x1a0a31dc75b0c75 0x1d6c36c46838eb6 0x1a463a586908db3 0x236dc74b0df1) (w 0x1d2c19940018e96 0x1b8638d86fe8667 0x1b72320c71b0c81 0x1b1433546dd8e36))))) (q (q (q (q (w 0x1a6e362869a8cd7 0x190a356c6c50d59 0xca429046438d8a 0x147e194851e8a43) (w 0x1482291c3290a45 0x14b428f45218a5a 0x148e29685228a3f 0x17e2295c5350a55)) (q (w 0x141454045f98342 0x1b9e09888f08d8b 0x1dba37cc50515b5 0x26e44ad46ff8a72) (w 0x11bc08b83e68e37 0x27144cf8981097a 0x1c9655d894914da 0x10c2394c18704a9))) (q (q (w 0xe44383472b86ca 0x1d2e006829c8e0f 0x1d6e2af85611241 0xbbc17481e50399) (w 0x1da648586c68ec7 0xb623b5c6410d55 0x2b323b7c2f701a2 0x1adc1454771873e)) (q (w 0x23c62268a868f0b 0x256e2ed844f0bbd 0x1fba33dc67b07cd 0xeac1f5495f8236) (w 0x25a604f864292cb 0xc1c322496d823a 0x276621586be9373 0xc82507c4dd155d)))) (q (q (q (w 0x6ac2bd4a7f8ed2 0x2a0e55683e29503 0x1772543c6430e01 0x8e453c4a958826) (w 0xbe4073882694f3 0x2a6e553831d0fa2 0x2ab606584130991 0x18aa557c3650901)) (q (w 0x108446f4ab39366 0x2af656c862a9573 0x1fba562c6d10639 0x1da418e4ad5958e) (w 0x2b964c083e695b7 0x18aa57bc5c70c55 0x178c26e8309130a 0x2be60498ac6930b))) (q (q (w 0x166c586c1e90b65 0x11fa58fc5951627 0x8e44a24b218126 0x169436e8746928b) (w 0x158a594c1df164f 0x132a595c6810e72 0x24c56a4b2d874a 0x2a6c14f8a29052e)) (q (w 0x2b56065890b0d8e 0xd3a597c4c31599 0x132a598c6430dca 0xe9458f4b338196) (w 0x2cde06586c4966b 0x275259cc41308f5 0x8e41744b3b85f2 0x3c2404b3d8196)))))) (q (q (q (q (q (w 0x2a5e1c88a96967f 0x10925a0c83302c5 0x66c2b14b4394a2 0x2d1e4918607168b) (w 0x1fba5a4c51b0ba1 0x12ec1f185150226 0x240c4e286f312fa 0x12da5a5c3911576)) (q (w 0x149420985950716 0x4fc18e4b4d80e6 0x2d462f18ae0969f 0x11e25a9c8ff0fdd) (w 0x77c2d24b55886a 0x16925abc6270c56 0xfdc5944b598e8a 0x178c28a86270c56))) (q (q (w 0x26cc41488311582 0x20f424784931576 0xd642b4855496b7 0x1fbc06d864296bb) (w 0xfdc36f880b1052 0x2a5c25d84211696 0x124c2478b5b0722 0x25f421f88291062)) (q (w 0x26cc558883d1206 0x252455d897d11de 0x2ac626b883d1206 0x1fbc06b86fd0849) (w 0x27141fb84bb0666 0xe4454b8abb1696 0x2d725a5c8291062 0x2042124b5b8a4a)))) (q (q (q (w 0x2d86183815496bf 0x12da5b1cb5b0169 0xf825afc77916be 0xf642a3435186a2) (w 0x1bf43968b5f0a46 0x17fc1fb83330dba 0x26cc4be86270a2a 0x2aec4818a5d138a)) (q (w 0x16745b188351292 0x20dc41d88291062 0x124c244848f1696 0x170410a832096c7) (w 0xf642a3855d0c0a 0x145441a83f50c0b 0x29744e2897d169a 0x2aec4818a990da2))) (q (q (w 0x1cc209862f1292 0x2d961b2894a969b 0x1b7439685231699 0x1cc2158341075a) (w 0x20ec41488311066 0x12242478b4b106e 0x2d7a5a6cb630926 0xfdc19986fd0c0a)) (q (w 0x27144be851507ea 0x2aec48186d114ba 0x20d428d862f1292 0x2d3419a8b5b123a) (w 0x20c45a5883716c6 0x20ec25883d71052 0x2b0424784890926 0x2ac441e89e91072))))) (q (q (q (q (w 0x149458a460595c6 0x2d2e29285949563 0x18125a6cac10a2d 0x2b423f460589ae) (w 0x63c142816e96bf 0x157c1bc854b0c1a 0x20c4348833307f2 0x5be4778a5d1052)) (q (w 0x157c13186dd16c1 0x2a4430386290336 0x5bc37e84270bc6 0x20a4418859d09c6) (w 0x2aec4d988ef1016 0x11a4236807d0876 0x63e1a58949133e 0xde61db83b107c1))) (q (q (w 0xf941f0802b0c85 0xac45b0831e8d23 0xfd428685c1042a 0x157c36e86df0d22) (w 0x2a44303819b0aba 0x5bc37e84270bc6 0x10ec03e818f06f2 0x23bc379846908da)) (q (w 0x252448186d1133e 0x20a4418834b0c5e 0x20b4302883d1016 0x1f4213416f93d2) (w 0x1fba0c7c46908da 0x4543f74b63813e 0x109c3488700822b 0x1a46234846d00fa)))) (q (q (q (w 0x16141ef811f0fdd 0x2aac0408525106e 0x19fc2098467084e 0x1d044a488ef0c5e) (w 0x2aae1a1883b1576 0x2d605a856911e5 0xf6405a8585106d 0x1bec290818f0686)) (q (w 0xfe436e89b50e5a 0x167441a88291062 0x1b7205acb531076 0xc1c28b815507f2) (w 0x18a415a82b1062a 0x137c05a85e31522 0x20a4418859d09c6 0x20b4302883d1016))) (q (q (w 0x25244cf816f13d2 0x25f455d89b30e82 0xd1434840b59206 0x119c27b4b5387f2) (w 0x25244778b4689ef 0x7441278b40968f 0x17040aa82970ad6 0x8540c9829f1452)) (q (w 0x17bc311831f063a 0x13dc2358093168e 0x20c41fa850d07ba 0x267c31786d11016) (w 0x190a27bc8351292 0x2d2c41b839516c6 0x11ac08a83e30716 0x145c5a3861f1556))))))) (q (q (q (q (q (q (w 0x1bec290818f09ee 0x1b7c4da87390e5a 0x20d441886850dba 0x1bcc5a9883b12fa) (w 0x202c4a4899f1206 0x2d1a27bc4e31052 0xf92514c6850e72 0xd1428b846d022a)) (q (w 0x138c2f18a2907f2 0x20f4414883109ee 0x5bc4f4882d0c0a 0x25f43798949133e) (w 0x2d626f80b51206 0x4563038b450c15 0x4520b7c283048d 0x20e227bc6850e72))) (q (q (w 0x20c21140b5816a 0x1ca39cc5cd0b96 0x1652039c42f16b6 0x2d32555c5a70746) (w 0x20c42f18a2907f2 0x14f4481897d1052 0x2d0605584809453 0xcec57e84af06ca)) (q (w 0x10bc0398aa3066a 0x20f41eb8a291076 0x181441780b509a2 0xc7a039c4df09c6) (w 0x554183862903ba 0x202c418850d0562 0xf84015839c9453 0x14fc28e8b4587ca)))) (q (q (q (w 0x1bac37d8a290e72 0x157c36c86dd136a 0x2a442f186070ac2 0x18bc36888291062) (w 0x26cc4a488ef0ea6 0x138c48186f31576 0xf1c0344a2989be 0x1ec40a188f5168f)) (q (w 0x190c24080950012 0x46401e80490126 0xfe428686df0236 0x20a4418883307ea) (w 0x1f4426f84e31016 0x2d043d84b4d89ce 0x145c1f0812d0686 0x2bf4373878f169a))) (q (q (w 0x13241c580cb0fde 0x2d06268842f098a 0x20f40398a291069 0x25f45a0883b08be) (w 0x18bc33f89030de6 0x20e4302882f016a 0x28a60578aae80e7 0x125c3d88b651069)) (q (w 0xd0c4a54aaf8906 0x1424557851d168a 0x20a441886d90dd6 0x125c3d88493091e) (w 0xbe4314494b8906 0x1ce4271894a955f 0x252448187530de6 0x138c2f189b50df6))))) (q (q (q (q (w 0x124c22f88291062 0x1cc30280b5091e 0x10bc57e494b907a 0x2d044a5883a9683) (w 0x20bc05a80730906 0x2d657180738c0a 0x144a4a5c6450e79 0x144a571c62b12ee)) (q (w 0x2bf25a6c31d12fe 0x1d3c39c4b538906 0x1d1c37d851f16ae 0x1d3e36e89b50e5a) (w 0xeb41a083591509 0x15f45a984290e9e 0x124c41488311066 0x1ec4417848f0912))) (q (q (w 0x1d3e29e85e3092e 0x8e456a82e915dd 0x178c5a984130b9e 0x143c17889490ea6) (w 0x1bec39c857f06a2 0x167c34289b50dc6 0x26cc37986270c56 0x252455d89030ea6)) (q (w 0x20c429e874f106e 0x1224249882f1052 0xd4641d85e3091e 0x1d1e36e874716ad) (w 0x15f43a383f70ee9 0x123c24988291062 0x294439c47478bc6 0x20dc28e859f0e9f)))) (q (q (q (w 0x26cc4be86270e8e 0x252455d89030ea6 0x20ec2f18351106a 0x122424988291062) (w 0x120c0398b41091e 0x2d4302882f13d2 0x840d64073907a 0x156c1bf8556816b)) (q (w 0x1816561851286a3 0x17ea3a3c7230e3d 0xf0c48e427b84f6 0x11fa3bac5251696) (w 0x9bc12b491d86ca 0x462561c2ef05d6 0x1b1c1904ad58d66 0x1774065899a95df))) (q (q (w 0xd2c2344b538992 0x2d6e301862a96af 0x2ce20f0c4dd03c1 0xea42654b638126) (w 0x2da6129829496cf 0xd025b5c4e30dbd 0x2c325b6c4eb09d2 0x2c362ca859b079e)) (q (w 0x2dbe3418697037d 0x16125b8c35b08fd 0x9b412c4b738c3e 0x11ba5bac29d0536) (w 0x16525bbc41f013e 0x126c1a04b798b4e 0x16ac0e54b7b893e 0x24725bec5950b36)))))) (q (q (q (q (q (w 0x12941a04b7f815e 0xf2446c44a7894e 0x10cc26248d988a6 0x2e0e17c831c9703) (w 0x2e1623f85510535 0x1ce25c3c2f9063d 0x2c641a583d916e6 0x2e2612b82e696e7)) (q (w 0x2e2e4a487530b95 0x2ae2010c021018d 0xbe44db4ab98832 0x1e0c20d8b56971b) (w 0x94c0e382e68f07 0x2b161788ac496af 0x13125c7c0970231 0xd025c8c3cf078a))) (q (q (w 0x13445994b938792 0x2e5612982e89667 0x2e5e2fa82510bb9 0x148a039caf100e5) (w 0xd40334b998daa 0x2e76129871e9737 0x2e7e29186890c79 0x24a25d0c35f0aa9)) (q (w 0xf44af4ba38896 0x133c065895e974b 0xd0c01e84690826 0x72a4afc3eb07de) (w 0x62c4904ba783d2 0x88434086a29753 0xd84497847e8d03 0x116422789288d47)))) (q (q (q (w 0x2eae1fa891888b3 0x2eb608d80cf12d9 0x17325d7cb6d0995 0x11a25d8c5eb047a) (w 0x114c5d14bb3869e 0x11fc05587b09747 0x2de23d8c483092e 0xe945664b798742)) (q (w 0x24a459784ca976b 0x2e9449f4bb7874a 0x132c20980cb08d2 0x2c1a49fc3a51252) (w 0x23e42894bb986be 0x15840b585489777 0x2efe051811c977b 0xfba5e0c25d0efd))) (q (q (w 0x29ec4134bc38716 0x1b743ac85f0978b 0x1d661e18a628be3 0x2f1e13584410be1) (w 0x10ac2f9c5f30bb1 0x18b45e386269793 0x239e1d088e6978f 0x28aa5e5c3a107d5)) (q (w 0x101c5334a2b8806 0x2bc6578883c94cf 0x2642474c8e90e4d 0xcec2544bcd8756) (w 0xe142544bcf866a 0x2f4e1a9896497a3 0x14545eac3f50d45 0x1cc415890b0e3a))))) (q (q (q (q (w 0x27a45494bd79582 0x2c745608bd70bfa 0x1aa41234af195e2 0x2f5e0d7858c963b) (w 0x2e825ecc2390ba1 0xfd447d4bdb8ace 0xd7c3d848fb8c0e 0x2f761b183f28f63)) (q (w 0x1c7433f89a5127d 0x2edc1fa85170e4e 0x1cc4158af109a2 0x27a631889e8927f) (w 0xd04214882d127e 0x2edc4948403080e 0x135c41784d11066 0x2ede039882b15e2))) (q (q (w 0x20f45dc85e311f5 0x2e845ed855b0aba 0xdc452848fb86be 0x20f42f186070e72) (w 0x1d743a885170c62 0x14744858abb0e3a 0x20a441888fb106a 0x2bc426b84e309be)) (q (w 0x1cc415882d106e 0x2f6c3d8883c91f7 0x178c249874e8f63 0x2aec3a88631107a) (w 0x23ec3d888350a3a 0x137c4148831105a 0x20ac57884d709c6 0x13da3a7c83700e6)))) (q (q (q (w 0x145c27bc60706e2 0x15523d8c71d0eba 0x23ee303855d06c6 0x25f428b83f51611) (w 0x1cc41588fb0eca 0x14ac318883d0bc6 0x23ee41d8839176e 0x151c31a83711369)) (q (w 0x2b1c08d84670052 0x20c20984c90196 0x161430f85cd0b96 0xfd44af838b0b1a) (w 0x1d043a88a5d0a2e 0x252438e864b0e12 0x147448589031576 0x20a441888fb106a))) (q (q (w 0x138c26f84d11016 0x20ac57884d7105e 0x14ac3a7883700e6 0x27a441d8839176e) (w 0x2edc295874f08be 0x1d3e3f7883b1072 0x32c3f78af914e1 0x20ac268842f0992)) (q (w 0x135c417874f00e6 0xd8c2ac483795e2 0x15624f4c18711f7 0xd8c2038569160e) (w 0x13241cf842d0682 0x2d4a528c8330996 0x20f43d885e10c46 0x19d42ac898d0ace))))))))) (q (q (q (q (q (q (q (q (w 0x2cbc5d2800d0cee 0x14f4414883107e2 0xd8c07388270196 0x137c271883914a2) (w 0x20bc27387d10e9e 0x20ac57884d109ae 0x97412447b180e6 0xbe454d86a905b2)) (q (w 0x193408d803f0002 0x28c04f86d10cfe 0x145c48a878f0e4e 0x1fbc3d883f50816) (w 0x294406580e7104e 0x170c40588291072 0x20ac3a78837105a 0x20bc27387d100e6))) (q (q (w 0x1e3e57884d109ae 0x25b441280d91789 0x2e9400687ef0146 0xd241f886df007a) (w 0x11ac23480930686 0x1ec640588291062 0x411c802915e9 0x63c1a086fd12b6)) (q (w 0x46c1a1835700fa 0x209c3f783f10232 0x132406580e7174a 0x257c1cf87b10826) (w 0x192c384851707ea 0x149c48589030e3a 0x20cc3c78835127e 0x138c26f880b1052)))) (q (q (q (w 0x1d3c41b882d0b86 0x139c3e880731056 0x2bc426884d7105e 0x10d2039c83715da) (w 0xe14495474f8896 0x2c5c28b478f8aaa 0x202e38487548f63 0x11aa413c3f51229)) (q (w 0x106c234482b8836 0x1ce56080729063 0x11ba419c5e3132d 0xb6a41ac4b7138e) (w 0x8e414a48379316 0x24fe04b8aa4907b 0x15ea4afc6b70519 0xe24c5c385034e))) (q (q (w 0x149449549c7878e 0x8440c285269257 0xd8423f4a518392 0x2a9626b8b8c9537) (w 0x76c1dd844304c9 0x3d607b80f50326 0x245c07bc1330fe1 0xeee273873484cb)) (q (w 0x110e18484e7136d 0xbba39ac2b710a9 0x125c48b4ac18392 0x2bc6292859a95db) (w 0xeaa57cc76912cd 0x24ca202c3f3080a 0x29c41b0847f0896 0x2c5e24b8a929613))))) (q (q (q (q (w 0x2d32597c07f0efd 0x190a5a6c497056e 0xc725c6c0d501b2 0x18aa5d2c2b10606) (w 0x2ede181831d04ce 0x2ee610b82190c79 0x289617c8a25170d 0x2f1606b80db0c81)) (q (w 0x2f6e17982af0639 0x2f7e10b821902a9 0x2f86175826f05dd 0x17625f1c5e30b95) (w 0x8425f2c4550896 0xbe43614be780a2 0x2fae0e482ea97d3 0x83a5f6c52517c9))) (q (q (w 0x541094bef844a 0x8440e7821297e3 0x268e04c89a2839f 0x20ca5f9c1790aad) (w 0x262425b4bf585f2 0xf141d34bf78a26 0x2fee2cd8bf98b2e 0x12ae25583370959)) (q (w 0x2c4a256c84b02c5 0xd02589cb4b0a4a 0x14945f68acf070a 0x9442fa85da97fb) (w 0x30060bc820c97ff 0x42408581f10071 0x6e41098a409807 0x24c0058235035e)))) (q (q (q (w 0x130c0658a6114e2 0x28f45bd8809055a 0x254c51b839f11ea 0x290c27d89e10cfa) (w 0x281428c42359472 0x4dc4048a1709ce 0x1f341b08a710016 0x130c11a87f301ce)) (q (w 0xe7c47a8a3d16f6 0x278433e8953146e 0x24c3c2413789f6 0x178450a8a710ece) (w 0x201c2ef85d90472 0x28e429e8527026e 0x2dec40482ad0986 0x28dc1cf88f5147a))) (q (q (w 0x13ec4f0867d12a6 0x183431b85dc826f 0x24cc295855d08aa 0x2984005855b0ab2) (w 0x200455b835f0126 0x202451e82ad026e 0xe7c2618b7b11ea 0x28dc33e89e11472)) (q (w 0x4de24184fb12a6 0x25ac1a084031009 0x13ec5388429159a 0x278433e8a3712a6) (w 0x1156178831e846b 0xfb217fc2ff0f99 0x170228cc36100a6 0xfc231bc2150aba)))))) (q (q (q (q (q (w 0x13223c2c36100a6 0x19f2520c34108a6 0x4dc51f8a43815e 0x4de33e84790902) (w 0x28dc33e892f0901 0x28dc579867c980b 0x301c09b84c8980f 0x11e44a98c0511b2)) (q (w 0x19f41b089e10cfa 0x101c1f54c05946e 0x28dc1b0867c980f 0x27f43ae89109813) (w 0x1a8c2e58a3d0906 0x18c44048a17150a 0x19f44f083eb073e 0x30245158a3712a6))) (q (q (w 0x10a42098a3713c2 0x301421789dd100e 0x8d2488c67d12a6 0x244440242358016) (w 0x27b453383409223 0x7a46048a8b0796 0x10a429485950b36 0x28dc33e89e1085e)) (q (w 0x28e45798a3912a6 0x14f451b867d1222 0x277634186ea9223 0x2dec1a08b5d0f1d) (w 0x278451c839f0a56 0x28dc488880106be 0x254c33e8429085e 0x3016008847e94cf)))) (q (q (q (w 0x28fc3b382ad12bd 0x28f40498a430c0e 0x23d455b8809142e 0x30142418a6716f6) (w 0x15542ad855d02ca 0xd7c4f088070a56 0x28e433e89111002 0x28e651b8953073e)) (q (w 0x1324229800b1265 0x10bc46b8ab7026e 0xd7c4a989e11472 0x19f451b89111002) (w 0xd7c11a83f2826f 0x4dc4888801146e 0x59451041378cfa 0x8d62aa855b0aba))) (q (q (w 0x115209bc4fb026d 0x7ec2c34455842a 0x7ac13783108cfb 0x254e3a7847e9223) (w 0x133c265844d1725 0x952510c37b13c3 0x28de2ef85d904e6 0xfc24fcc9f907e1)) (q (w 0x1684314497392e6 0x28f621785de9473 0x10bc2ec82730bbd 0x290e0ea8a0c947f) (w 0x10bc51f82550bbd 0xefc1be8a4094cf 0x29025c9c48108f6 0x60c14d4a41877e))))) (q (q (q (q (w 0x29c4225847e9813 0x2e9c2ca4c0b86c2 0xd7c2ad4ba78b36 0xfcc51083ee981b) (w 0x303e1ac83409443 0x1742608c3a50b35 0x5a45064c138826 0x305e34a863c982b)) (q (w 0x80260cc7510b9d 0x90c1444c1b8d42 0x14dc5d088b0983b 0x25cc55b4c1f8a6a) (w 0x24ca4b9c35f14be 0x2832238c44b08e2 0x1562610c3290a5a 0x7ec16b4c2386be))) (q (q (w 0x309e0f985b2984b 0x156a614c00d16e9 0x2902615c00d001e 0x2906240847b06b2) (w 0x25ae19a896b17a5 0x156a5e9c21b170d 0xfd45e14c2d8026 0x30be00a829a9787)) (q (w 0x80416b81651079 0x10ca41ec6a10c9a 0xd5c5264c31889a 0x8ec17d82d6949b) (w 0x30ce172829c85f7 0x166a61ac51d0b99 0x1e2a61bc597078a 0x1e5a022c045009a)))) (q (q (q (w 0x11602287f70082 0x81a61cc34b07c9 0x134484469f8d3e 0x30f6051846a9877) (w 0x165a61fc4e70a25 0xd2c1f34c418b52 0x1f32621c88b118a 0x309c1754c45954e)) (q (w 0x1872613cc370b2e 0x18ba623c3810706 0x312617c8a4f949e 0x312e0de86410d31) (w 0x58a626c8bd02c5 0x25f43aa4c4f90c2 0x83c006820c98a3 0x58a62ac1c318a7))) (q (q (w 0x2a414e4c578ffe 0x256c3914c598302 0x2eec30547238bb6 0xbbc0f282e89777) (w 0x31761b1801698b7 0x155a62fc5250ab5 0x9d41734c618a4a 0x68c0cf820c98c7)) (q (w 0x84c0e281ce98cb 0x70c52282ea98cf 0x318e1368c6298d3 0x2e62635c3fb1115) (w 0x125c3d54b998abe 0x125c3de4c6d8fd6 0x1cbc2904c6f915a 0xe441f04c718c8a))))))) (q (q (q (q (q (q (w 0xd0c572871498e7 0x60414e4715896e 0x31d626b894e95cb 0x31de503825705d1) (w 0x31e626b84e70fb9 0x1e9a63dc5e31119 0xd2c4214c7d8bc6 0x320628e884c98ff)) (q (w 0x2a525fdc1c917f5 0x6141084a958bc2 0x2f9a642cc2b1907 0x70c62b8c8782ee) (w 0x3224028820e9913 0x5dc028820a9913 0x441084c8b844e 0x7146204c8d8016))) (q (q (w 0x323e09b890a838b 0x3246116822f18ad 0x5ba649c0230181 0x2a0a0b7c25d00f6) (w 0x83a541c4ff0722 0xebc5d44c95807a 0x325e09b877c9753 0xd0264cc3910975)) (q (w 0x39c2644c9b881e 0x2a9609b8aa4993b 0x186c0d583850af5 0x5cc0a982488c37) (w 0x1fc32086930d56 0x1aec10082d705b6 0x6e418d86c711ee 0x80c01382da82a7)))) (q (q (q (w 0x54c36388f70d76 0x161a0a9c1b90636 0x135c3fd4c9f8372 0xe141be88f29943) (w 0x32962b785569947 0x2c52653c1ab0535 0x1cae1d3833b0e56 0x32a629283630ffe)) (q (w 0x32c16b810f05fd 0x79455d8af5131a 0x9546538c5703ce 0x10b42ec85f708ba) (w 0x32a41d1834111e2 0x540098acf1326 0x1ffc3f9836506ba 0x8e40d783630a4a))) (q (q (w 0xe8c544834085ff 0xd7439585250ffe 0x14943ff82ff05ca 0xe8c21842ff86c6) (w 0x256c1b2835d0682 0x14943ff82ff0bbe 0x55c620857a85ff 0x17642fb86ff159e)) (q (w 0xd741a08597085a 0x14943ff82ff186e 0x149417f8c37074e 0x10c458a42ff86c6) (w 0x8440e5472b8a4a 0x2c4c37f85b504a2 0x30ac2cd8b4b03d2 0x1cac292895b0676))))) (q (q (q (q (w 0x1ffc1b28acf0aa2 0x1bfa395c2ff0a4a 0xcec21685d90bee 0xd0455588048dff) (w 0x2d2c0f487ff0dfe 0x1cac29282ff0b36 0x18c440242ff86ba 0xa6a17fc2ff0dff)) (q (w 0x15a41a0472b8c2e 0xcd458949938b4e 0x72a589c9930af6 0x32a65ff8ca7830a) (w 0x329e2ed8251194d 0x32a465385f71625 0x1ffc0f4859118ae 0x23cc292855b0342))) (q (q (w 0x1a9c31e4b1385fe 0x1a9c5dc82009957 0xa34144807b0496 0x18243b386a10d6e) (w 0xb343fe87ed0552 0x15742e187ef0396 0x96c0d7816511e6 0xa5c3f888090bc2)) (q (w 0x329c13982790022 0xbfc2ad815d1952 0x14942ad81850a4a 0x113c21847ef85fe) (w 0x184c1a083a3180a 0x176c4ad85fb0ada 0x2c4c5a587ff0e52 0x6843f78c57038e)))) (q (q (q (w 0xbfc47985250ab6 0x184e394855a8adb 0x71c309856d0bbd 0x156c0d087ef18ae) (w 0x15b617f88f30a4a 0x1224156809b0469 0x4400380c50f5a 0x10ac3fc87f10ab6)) (q (w 0x93c13682710bb2 0x315c5f6895b0bee 0x159c62089931012 0x156c0d087ff100a) (w 0x15b42cb82ff11e6 0xe941f742ad8a4a 0x4fc1538a7e85ff 0x14744938a6c8acf))) (q (q (w 0x184e20d88348adb 0x1ca642a848d0f65 0x1f2a3f7c3830af5 0x1eea41ac4890916) (w 0x125c3d64927892e 0x20d4493889e9327 0x2c4e12c8294924f 0x31a5f6c4890ff1)) (q (w 0x201a653c01d0156 0x202c2e84ca9855a 0x842405c41b1056 0x2e3a656c1a70342) (w 0x132463c41238246 0x1a6c3764b8f89a2 0x4cc0a0878a995f 0x248c18a8ab29963)))))) (q (q (q (q (q (w 0x2ace26b89171576 0x12ba659c04d1085 0x2c3a65ac4570116 0x141461e4b0f8a6e) (w 0x20ae27e882a987b 0x1c1a572c0af15c9 0x141c078470789fe 0x283e27f8a0e81e3)) (q (w 0x2dda4a6c5011299 0x14145df4b778a0a 0x32de27d8902977f 0x2c52610c1511841) (w 0xc9c5a14b1593ca 0x17c629985f09687 0x312a3c1c4ff0f05 0x4ec2214c4b829a))) (q (q (w 0x30560a58c148887 0x268a3adc52f0eb5 0x14144b649a38a0a 0x1c96283872492db) (w 0x2a5a418c4fd1061 0x4fc5a64a9789fe 0x184e27e8612969b 0x13e31d8653009d)) (q (w 0x176a329c4c10755 0x2cfa65cc95b0bf6 0x6045ba4cbb8016 0x32fe26884c8997b) (w 0x29d6479852514e9 0x1f62660c51d0a91 0x15ea661c78907f6 0x165a662c55706a2)))) (q (q (q (w 0x15c3274cc78396 0x165c61b85b29993 0x333646081629997 0x1632667c5e31139) (w 0x7246294cd18722 0x33561e9803a99a7 0x17e610885f907e1 0x1c8a66bc0ad052d)) (q (w 0x106c2e54cd984a6 0x23042f188bc99b7 0x58a66fc16319bb 0x9340b14ce18a6a) (w 0x339622782dc99c7 0x22b2673c5e311a1 0x9f226ec7eb09ba 0x2152674c451089e))) (q (q (w 0x3ac1754ceb8bc6 0x33be04c882a99db 0x2f72394c7291089 0x6142944bdd80ae) (w 0x33ce21785d899e3 0x33d606780cd0c85 0xbaa67bc0e70995 0x83a67ccce3061a)) (q (w 0x33e41774cfb8456 0x33f6028821299f3 0xa6a019c03301f1 0x338c14b4cff8026) (w 0x2daa680c01102f6 0xdf45314b6b8c8a 0x1562681c47b0902 0x2c14d4d0586ca))))) (q (q (q (q (w 0xd5c1f64d07801a 0x332c0f785969a13 0x34361c584ce9a17 0x32fa687c1830529) (w 0x5f46714d118826 0x1b0a689c2970536 0x2a543154d1595b2 0x10fc3b68a958972)) (q (w 0x1b0a68bc9031216 0x173a4bbc51312ee 0x2bc14d4d199a22 0x34761a587f69a37) (w 0x200a348c34b0d21 0xa2a156c807055a 0x31946704d1f8486 0xb046704c6598c6))) (q (q (w 0x2c1455f4d21857a 0x348e3e08162960b 0x1f72692c88502c5 0x1eea693c0dd01a2) (w 0x213a694c0a3012e 0x1ed2695c83f0372 0x211258bc137162e 0x34a669487b30132)) (q (w 0x34b60b680970f85 0x18ba697c8b102c5 0x5b44644c1b9836 0x10bc5c94d3190aa) (w 0xdfc1c288d69727 0xdec1c088d69a67 0x34cc3ac8b4086f7 0x34ce21784c914b6)))) (q (q (q (w 0xa3233dc5070cf5 0xa45214d358146 0x29e269bc2050402 0x18244b085490bc2) (w 0x29e6477864714ba 0x184666c8611157d 0x34e617581af0401 0xc7269dc40b0b81)) (q (w 0x342a69ec2a70256 0xa6a69fc5970b72 0xf4c2d94d419a02 0x41c01b84ec87a7) (w 0x1044754d438216 0x5b44614d458436 0x351e1028955109e 0x177253fc2a914fd))) (q (q (w 0x5745394d4984a6 0x7d40f7806c94e7 0x352e0bb821083df 0x35363cc80410ff1) (w 0xac65c825b1841 0x1ec11c8219042e 0xa344b08201040e 0x146c42289ab02da)) (q (w 0x1c8c38f4d4f8bfa 0x94c624885a9aa3 0x1adc6a78d510472 0x17f409b862f0d42) (w 0x147444e85830a36 0x15fc2ca88989a9f 0x15fe1c5851b0b3a 0xf826a8c6b712c1)))))))) (q (q (q (q (q (q (q (w 0x170443f83f51646 0x2b842ce857f1a76 0x15fe09b87f90266 0x142c3ad87691749) (w 0x17fc2bf848f09c6 0x4dc44f881510de 0x2b6a29fc53f0aba 0x2d422bfc6210c06)) (q (w 0x1a2436e85230772 0x2e9428a863d02aa 0x240c4be862f0da2 0x1fe2591c493091e) (w 0x2dac5914b518266 0x123c2498b51174a 0x227c40a889310de 0x2dae09b862f0da2))) (q (q (w 0x354e09b8b511525 0x1a2430385e30a45 0x248a6aac63d0eb6 0x137c6aa82b10bde) (w 0x23bc5b58d5309c6 0x21bc10c82171292 0x4dc44f88151126 0x17e42c88d3a96d7)) (q (w 0x102c02a820f07de 0x333c55f885a8b23 0xc7430482f90bc2 0x18bc4a486d111de) (w 0x1fe409985f9826e 0x17842ed8cce9aa7 0x23bc4b086090472 0x4dc31789490d6e)))) (q (q (q (w 0x355c6a988449aaf 0x227c2b0818b056a 0x178c2f78b9e9aa7 0xbe4669885a973f) (w 0x18b40ee8b9e9ab3 0x7743144d5b8c56 0x2e9418e81550c06 0x356c271850b0dba)) (q (w 0x18bc55d86d11366 0x21bc6a98493091e 0x4dc44f88151126 0x8545b5882d1ab2) (w 0x1b726aec51b1132 0xadc5a74d5f89be 0x18345488b989ac3 0x148c1fc86d49733))) (q (q (w 0x18a42c885e310fe 0x246c10e81dd0f32 0x2e6415883191aaa 0x23bc6ad84e309be) (w 0x354c55d89491366 0x227c40a889310de 0x2dac4168d59026e 0x357428d8899042a)) (q (w 0x168c31645919136 0x148c39686dd09c6 0x124c24785e3173e 0x168c285862a8b47) (w 0x50459d45a3863e 0x8ac0e4879910b6 0x2d4418f46d59a7e 0x356431786d116d7))))) (q (q (q (q (w 0x226428d86d5026e 0x1b562c8889b026e 0x6bc178893b199d 0x216c100831b0c12) (w 0x192436888ef108a 0x18bc4a48d5715f2 0x158415a813714da 0x164444f851b02d2)) (q (w 0x18220b4c6d5105a 0x50418a87990a7e 0x55436e84e31646 0x168c1818307173e) (w 0x252436889b311de 0x224c437862f1576 0x5a42c88137102a 0x227c44d8493091e))) (q (q (w 0x26e618189b88a7f 0x182427183151645 0x2e7c0aa85410dba 0x6bc18183070402) (w 0x124c29f8d3f0b46 0x2054449886f091e 0x164444c889f0a36 0x1b44536864902d2)) (q (w 0x23bc55d89b30c5e 0x1b5441681371292 0x15040738d388a7f 0x2e7c55986071122) (w 0xbc417c830710b6 0x14fc22187db16d6 0x252432486d111de 0x20b40b48a6d0c5e)))) (q (q (q (w 0x227c40a88930daa 0x18220b4c591026e 0x17b45a1453f8c42 0x72469f8c528b23) (w 0x178455f8cce8b47 0x2ace0d785888dab 0xc8257cc2891089 0xbe45b54b2396a2)) (q (w 0x2e665ce885a96d7 0x2c8c14f89ab16d6 0x34e65a8831c973f 0x2ea46ab4d3f85f2) (w 0x188c42285891232 0x17e424784930afe 0x224c437860d0c12 0x23bc5368743102a))) (q (q (w 0xc740ec8ba51292 0x15fe09b862f0da2 0x16743128bab0b81 0x138c3ad45f9826e) (w 0x246c48c848f1753 0xfec566887e9757 0x16241c58bab07ea 0x1a0c35282210bf2)) (q (w 0x6bc2bf855d0ac2 0x2e9418e81d918a6 0x224c43781f916a2 0x8545368743102a) (w 0x226c09b862f0da2 0x21140b68d568aff 0x252447786090daa 0x8e457c4bab826e)))))) (q (q (q (q (q (w 0x16240d782e71276 0xbc418b85f91a9e 0x2eac2ae85411a72 0x34fc42d857f105a) (w 0x1adc5368743113e 0x18bc3688b9f042a 0x147444e889b026e 0xb6a2bfc51b02d2)) (q (w 0x16040ee8c49165e 0x6e41ff822095f3 0x1a0c0aa86a50dba 0x145c11c8c4903a6) (w 0x17b430184e30bb6 0x2be4314862d0bc2 0x25f4317864d0a36 0xaa455d89b31206))) (q (q (w 0xc641588313056a 0x15fc14f89ab1732 0x4dc31786d1173e 0x227c40a889310de) (w 0x5a60b4851d113a 0x1b7a110c0290381 0x226a2bfc4e309be 0x5a60b486a58c62)) (q (w 0x88610082210409 0x224257cccd91739 0x124c5684b2f89ae 0x2e662718d5e95a3) (w 0x2dac3b4c1370ed1 0x59c4b04b9f90b6 0x34e6054829a9757 0x21143dd8d3f830e)))) (q (q (q (w 0xc1c32282a50566 0x2c8c14f831f0606 0x1da45a888151126 0x5a428f872f112e) (w 0x182424985629a9f 0x60c6168c089aa7 0xc7414f89ab1aab 0x225c28d882d16a2)) (q (w 0x5a43b486a505f2 0x2ee45a88ba49aaf 0x224c352889f1aae 0x5a428f8689102a) (w 0x26aa6abc7691a9e 0x3564106831d0306 0x2e945dc882d0392 0x226c318889f16a2))) (q (q (w 0x224c3b48d5710b6 0x1a2444c8897102a 0x353c10a81690a3e 0x156c00782109a9f) (w 0x5a444b851b0306 0x178c2f78c709aaf 0x356e0c28b0298e3 0x2d446ab89ab0639)) (q (w 0x14843448bb9105a 0x205444985e30bde 0x355e10a889f02d2 0xc7414f8d0f1355) (w 0xdc43034d5d96a2 0x1fe424988ff1abf 0x21bc11f8bdf1732 0x19126b1c8151126))))) (q (q (q (q (w 0x148465c872f04b6 0x20b410c8d63113a 0x1c743ae82391aba 0x16040ee890b1892) (w 0x205444986290c56 0x353c0b488970a36 0x227c5b58d57026e 0x216c17c889b0c62)) (q (w 0x2b6609b8ad90ed2 0x145a5b5cc8d1811 0x18ac5cc84931abe 0x242c38e875d0eda) (w 0x26ac5b5882d17be 0xc7410a8d57053e 0x4dc5a8831f174a 0x224c43786a5113e))) (q (q (w 0x1da40b48897102a 0x25d42de8b6a9aaf 0x35760b488970a36 0x2cba6b1c1730401) (w 0x16041758ae101ce 0x18bc3508d63035e 0x18f43468d5d105a 0x26ac15482b50daa)) (q (w 0x226c09b8b23053e 0x227c28d88151126 0xc1c18487db0d4a 0x2b646ab82f10606) (w 0x16060b48d4f0ed2 0x321236ac56b17e5 0x2b660b488970a36 0x248c597c73d1aa5)))) (q (q (q (w 0x242c63886450eba 0x4dc56c882d0432 0x227c2c082150626 0x355c18183070d4a) (w 0x5a60b488151126 0x16062ab8cad1989 0x2d0a352c07b0495 0x39c5964ad98102)) (q (w 0x18f43468d62965b 0x353e20985ca97e7 0x139c4488b2d0fb5 0x91a596c4d109ae) (w 0xdac5a24d539956 0x138c596857f10fe 0x21bc28b851509ae 0x2d1637688991126))) (q (q (w 0x161a6abc05313e1 0x190c2bf4d5d8e86 0x359e1fa8acc9acb 0xad418380831aa5) (w 0x2c8c18f8ba50b9a 0x2aec53f86c70ea2 0x20544498b8b1216 0x73a6a9c13702d2)) (q (w 0xa7c5ce4d6980ae 0x29fc36388451646 0x18c444f81371216 0x2c8e44d8b9f16a2) (w 0x2e7c5a882cd1aa5 0x227c5918ccf113a 0x2b32591c89b0c62 0xe94494842d1456))))))) (q (q (q (q (q (q (w 0x225426884d71122 0x354e0c08210973f 0x341c6a94d6b80ae 0xc7414f89ab1aa7) (w 0x18c409b890b0d8e 0x216c17c8b23042a 0x2a4a6b6c89b16a2 0x35be485876d16b6)) (q (w 0x16942a3832d0699 0x34ec36987490aba 0x17bc2ce8bb90c8a 0x225c5cf862b0c5a) (w 0x227c0b488151126 0x85c10c82150c62 0x226444d821b0f32 0xbe42058d5707ae))) (q (q (w 0x1db4416821b0f32 0x35b453687331216 0x226c42d81371646 0x19142bf8d6e865b) (w 0x1c745d2831d15a2 0xbc1cc47499216 0xcb40dc858d05b6 0x21fc37484d709c6)) (q (w 0xc743a48bb91ade 0x19343a18b51174a 0x21bc3b4862f14da 0x4dc0b488151126) (w 0x216c17c8631113e 0x35b441682170432 0x2ee2196c89b1646 0x173439c823f0df6)))) (q (q (q (w 0x34543a884d709be 0xcb444e8ccf1576 0x216c17c8d6d105a 0x4dc0b488151126) (w 0x2c8c44d8631113e 0xa7c5ce89aa865b 0x4dc48586c7063a 0x226c1968b510c62)) (q (w 0x240a1806e8dd3 0x14c54983f1124e 0x2d443188137165a 0x1e6419683090fb6) (w 0x8546ac882d0436 0x1d2644d8b230dd2 0x2e6436e848f1525 0x1d2443f8ad107ee))) (q (q (w 0x1c744c08b4507ea 0x4dc437890b14da 0xcb45a88631113e 0x20b410c864517be) (w 0x2c8c10a88991ab2 0xc0c40a83071126 0x17e23a4c89b0dd2 0x242c3ae86211422)) (q (w 0x7ec14445f9826e 0xb9c41688450472 0x161c0d78c531276 0x29b435b87430bf2) (w 0xbc418987490c5e 0x227c09b81690dd2 0x2d4459182150c62 0x1f6a374c89b065a))))) (q (q (q (q (w 0x139c2098891193a 0x2e2c68a84d109ae 0x333c196813702d2 0x1ba444e8631113e) (w 0x65c0aa41699136 0x1d745708b990c12 0x248c48585f90926 0x5a418183070626)) (q (w 0x8545a886e9199e 0x2054449886f1646 0x226c318889f026e 0xcb606c863482d3) (w 0x2d62374c1791949 0x4cc56d46838d06 0x1344501474989f6 0x169c1d18598902b))) (q (q (w 0x177c4ad8430905b 0x256e1fd8918908b 0x26ae4d989c51529 0x82a508c03d0421) (w 0xa7c3a44a9582ca 0x2cb612186bc9647 0x1592591c2f91645 0x2d162a4854d06da)) (q (w 0x2d461038117051d 0x18f4196c0d50659 0x2d4417e816716b3 0x1a8457a82d705f6) (w 0x2d46317864d0d6e 0x14425cfc09d0c69 0x6e45274ca58926 0x333e344851e949f)))) (q (q (q (w 0x55428f85e70b99 0x11c3204d598e5a 0x35be0d882009adb 0x26aa6b8cd290ff1) (w 0xa5a4d5c4d701ba 0x266c4d547238e46 0x1c3424c499b81ba 0x103464d44998d0a)) (q (w 0xb5c03f8bc08d0b 0x14742e8470d85b6 0x2c060d58b009357 0x163264dc70d0639) (w 0x35ce28e8abb0e82 0x19146bac73d1689 0x9bc13a82949aef 0x35e6026894c84df))) (q (q (w 0x1fa26bdcd6d17bd 0xaa43e94d7d8bc6 0x360620d8a1e9aff 0x22b26c1c76b0495) (w 0x188c3054d8589ae 0x36263ae831d1b0f 0x86c51a4d8b8d8e 0x36362448916946b)) (q (w 0x363e31d866701c9 0x2f7c36e83b90c59 0x15c1084d918542 0x1c026cac2151b27) (w 0x20421380e50cd6 0xc8c193846e81cb 0x7fc10880728cd7 0x365e10a803d02ca)))))) (q (q (q (q (q (w 0x360e0a7807f1b05 0xc82641c0571905 0x366e1528d99843e 0x2b260518ac90d89) (w 0x16626cec4d70c55 0xc243ec45ab8b56 0x36861a58a309b3f 0x363a6d1c2a10c79)) (q (w 0x156c3f14da58092 0x33f60e48cfc9b4f 0x81a6d4cbb717bd 0x71c2d54dab805a) (w 0x36b602b82128b57 0x1e926d7c4890f51 0x15bc2ac4db198d6 0x242c36389f49b67))) (q (q (w 0x2af626b8abc9b6b 0x36de0e18223041d 0x1eca659ccb30fe1 0x363a39aca230e6a) (w 0x26c3d64db9902e 0x310204dc45f1a52 0x13408e4dbb838e 0x89c0ba82109b7b)) (q (w 0x10fc23184b89b7f 0x26a60b689a89b83 0x58a0bfc17f06a1 0x2b1a6e1c22d045e) (w 0x370654989031b82 0x2b1c38484b308d5 0x22f2259c9031526 0xaa43c84dc593ca)))) (q (q (q (w 0xc7410d8dc78f52 0xaa456d4dc9863e 0x37360548d409b97 0x1f9a6e7c4d70f35) (w 0xfec3394dd18612 0x139427086de9ba7 0x21c454b887689c3 0x372c40444e5864e)) (q (w 0xad44dc4dcb8fe2 0x370606e8dc09bab 0x1b7a620c1af1881 0x8e435e4dd792da) (w 0x2c4e0be8b129bb3 0x2b5c32581fd1299 0x37417c89031676 0x14cc29786069bb7))) (q (q (w 0x59414f829a9bbb 0xb4e16982029bbf 0x377e1028ddf0641 0x378644880a3108d) (w 0x2ca26f1c0d71415 0x189e313862b0772 0x24644e283af0975 0x3172594c4d51576)) (q (w 0x640548053030e 0x37966e8831c98bb 0x58a6f3c9b90afd 0xbc40fb4de984e6) (w 0x37b606e883e9bd7 0x10026f7c08b017d 0x233a6f8c6d90dee 0xafc0104a27944e))))) (q (q (q (q (w 0x29e32d80a68043 0x196e0a6814b040d 0x335e15d824f19ad 0x5ca6f9c08b0185) (w 0x7da6facbb90d1a 0x37de01a81c70b52 0x20431d866701c1 0x199e1fc8ca481c3)) (q (w 0x2ae625d8ab90971 0x329615484890c19 0x15326fcc41b1531 0xc2c62b4dfb8696) (w 0x35fc3f54dfd861a 0x210c154888e9aff 0x12b41548ccc9bff 0x205c4388920895b))) (q (q (w 0xf40364e019142 0xc3c0f881089c07 0x90c6128c1c9c0b 0x381e20b8a0a984b) (w 0xe5e06d83970979 0x3302704c1e302c5 0x3444f94e0b82da 0x27ce43587eb1012)) (q (w 0x383643381b91195 0x1fca266c38b0999 0x2ad2707c859009a 0x1bec2124e11824e) (w 0x4cc09f87ac884b 0x122c04c84b29c27 0x385645c81628967 0x223a70bc34b1189)))) (q (q (q (w 0x58a70cc7b9092e 0x125c3c34e1b9146 0x145470c83fb0f52 0x139c3f54e1d8a26) (w 0x388627387d89c3f 0x3422711c4e70fcd 0x238c2894d098756 0x4c409e87ac91c7)) (q (w 0x1e2c09687869c4b 0x1c4464c47879c4a 0x116c0474e258236 0x2e9a713c107021a) (w 0x2c53d4e29874a 0x38b65f28b149c57 0x373a717c5530901 0x1e3c23f4e318082))) (q (q (w 0x38d60298b089c67 0x233a71bc33b095d 0xfec3d349f393e6 0x307c7194e39911a) (w 0x1fbc1f84e3386be 0x38f60088cc49c77 0x38fe103802d0235 0x38fa719c53d1c65)) (q (w 0x240c317864b0d42 0x5645894e3f808e 0x390629b85549627 0x12ba721c35f08fd) (w 0x391623d848106fa 0x3362723c35f1265 0x217266ccb570a4e 0x30d2724c7d501a6)))))))))) (w 0x30d646888cb19ce 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(16,65288746528717261354746001),(18,954875282531164297),(25,386605299826214757733571640212996262854666),(34,113259361722383),(39,193138595101796551330933891082),(57,11677712430),(77,819738700904062999),(83,14462634693044667080722),(90,70124486732194071539032209),(112,205517995937372218446829543434),(114,282277532887434866873424109578),(120,10551893412126692425745),(122,212523165492200682788326650029407069528578917757329434),(123,12214255649),(138,113652309244507546731610184),(145,86441664338046867269173273),(155,95),(169,155186539809360768382819225098628385595426),(170,14905419600110310195234),(180,1753174),(183,1378133375638200343),(184,1324114368627277863),(185,1324114369164148775),(191,127008761258153),(199,6937420966373282454330931436748870),(222,10994520702001000833034),(223,10994736874783114616842),(224,10994736881380184383498),(226,1085496717980590253),(231,1053944579131490446),(240,8356652368420498398775396960296989),(247,8744693534779314937998),(272,747805852612901954708832616486),(281,131953275027600),(282,571996609764109550677930729494),(291,11289668611578937106450),(292,11289920813158069854226),(293,11289920815357093109778),(306,100061665755190),(311,103916131229862),(317,136355885252797),(342,127001244287006),(348,614054529363309102598229131288),(361,91276150149420264703877134),(366,134706416484532),(381,1414162722278776874),(383,1058466322915647630),(406,14351864159359312584731),(409,14794739153262386675778),(422,1468220762757857351),(423,1468229558850879559),(424,127008761258150),(444,12322848430735546228806),(445,1094495120404390089),(459,104576031423285595711201291),(460,12175256455500821782538),(461,12175328513094859710474),(462,12175328519691929477130),(477,423386747242807325),(479,120410617782426),(489,131957301543053),(514,70730204169238078947467406),(522,247615514129579597174357114890),(529,12470404365078758055954),(530,14352080346988189212690),(531,12470512453668838203410),(543,3514715),(545,51682952478749),(554,175934545469472),(556,1103511116020621519),(568,8412692696942356586638),(574,972895731106496535),(588,2434136767347830231678982132613144),(595,1121521666105114777),(597,136354006220952),(598,9150404814659709632569),(601,3468397761254389964825),(614,990912328638873675),(622,1117012564825276509),(624,15052993575241854238749),(626,1053962165746786371),(631,14832844956),(632,1094495120471548054),(635,62476170260686008290953803965177364546),(652,968388282987135121),(655,194620672491619),(656,194621209362531),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(671,13872496538914858180664),(689,1621353597059530792),(690,1621361843598065704),(691,51680737886233),(694,4243233078744483151910),(697,1117024664621465800),(698,1117024664621465768),(699,1080992019110232232),(700,1117020816129196200),(701,1117024664621220008),(703,1837523629790265410),(704,74962256293718159898493070),(712,2454461274469120495468819977404434),(721,129207784399023),(722,1639370194860736556),(725,1058458625931436205),(726,131957302051020),(727,131957302050988),(728,130307833036972),(729,131957301805228),(760,297140974714950986839901093940),(761,1121529913046376658),(764,72844274430690835927859232),(765,136355885252788),(770,28413151358217949630693398),(776,1094498966815842487),(777,34760011924705551143452694),(781,131957033476281),(787,7707602883516972952303497768403010),(791,3539038),(794,1751936541212688394),(795,1085497266527871025),(796,1769950939722170378),(797,1787965338231652362),(798,14315123789751604543522),(799,2312442300355490579888528234397714),(800,1823994135250616330),(801,1842008533760098314),(802,15089887040847405711394),(803,3449143),(804,3481903),(805,3514655),(806,3547451),(807,114363102060686),(809,1053963822531436699),(810,3514641),(813,166029410197518),(816,3449113),(817,3514649),(818,3547417),(819,12987052815129657335881),(821,1540282755446235158),(822,10551929440923711389721),(823,3416349),(824,3514653),(825,50033148035103),(826,3383583),(829,23879015370781403396653070),(830,109411771653782901061181479),(831,3547423),(832,247603725700719154157431570448),(833,269902968788123804504984715298),(834,1085492868750647441),(835,963869287847886934),(836,3187043),(837,133606032556210),(838,3186983),(840,31243321877582079523831428445331070963849705832482),(842,3186987),(845,3350827),(846,2213825487468602064910),(847,423364206314962958),(848,3547439),(849,118761685909711),(850,11289920815357093109783),(851,3186995),(854,3350835),(855,2892087),(856,3039543),(857,1292584776276508704),(859,3547447),(860,1121496924475826326),(861,3383611),(862,423371354281492506),(863,1040450275608510671),(865,1711434386572542012),(866,10551929453568162258970),(870,2213825487468333629454),(872,3547457),(873,3187015),(874,1085494518957334697),(875,3252579),(876,14647165200672710262850),(877,3285329),(878,14942313105852063088706),(879,15052993570294320398402),(880,3318099),(883,396360199998488593),(884,1121523315976298665),(887,3383631),(888,423388948615282714),(889,3514703),(892,396364600662482975),(893,3187027),(895,2039838),(897,121510465020114),(898,824256049930616982),(899,100949254004974105169363023),(900,3514711),(902,52174511276858908223245567086349860904),(903,2842945),(904,2842911),(905,1693481561117065304),(906,492728548786953075409384194062),(907,11437373169657520209951),(909,9150548933140145455136),(911,12349530290),(913,9150679559526484951190),(914,27506272499040244306853919),(916,9150548930945954291766),(917,1121524412602171542),(920,1288059732078305294),(921,3481959),(922,136351656902713),(924,916177787583101432530488442964),(927,3383659),(928,3416427),(929,3481963),(931,1117027411990864050),(932,4026990623),(933,100617260548239),(934,10551947470165694996502),(935,133055538471123),(936,3416435),(937,3449203),(940,1026942225639629000),(941,2454431560583041301546289728946210),(943,6789122479188201341073),(944,12282306713),(945,1053945129088696474),(948,321),(949,1382641371768307722),(951,1414162721943052317),(952,120410483581133),(953,207261968826400),(954,73450951463264434129682638),(956,190221619118106),(957,1288079525166702606),(958,51683221241881),(959,282280554095039643588122443794),(960,264949393987766175309473579026),(961,4243215057748501389391),(962,118211460325521),(963,10201727009),(967,74962256293719262833090758),(984,36574286156393677350109216),(1015,1117024664621293736),(1029,284755831186615783449415794710),(1034,995359293350281248),(1043,7711135357172067811350),(1045,12618090910408166268950),(1046,1085496717511073962),(1048,12618090910408166268998),(1049,4464630028177397710880),(1050,136349643120727),(1051,1562782060006162458),(1054,1072111691360620170398830813226),(1058,1094498968896454834),(1131,1094495120471548102),(1132,125359158403281),(1133,2629919),(1134,11843233051280771596310),(1135,247615514018881117783834509330),(1136,157783945510944),(1137,106394622792095407073361952),(1138,3246987288378746650656),(1139,1058459725644046478),(1140,194067560792096),(1141,28411823012470417455759374),(1142,102816283074587),(1143,3449209),(1144,133605831188693),(1145,1094503917638443206),(1146,1026940026482163865),(1147,3383599),(1148,3088737),(1149,127558852665510),(1150,36574286111354382004453408),(1151,193519952723999),(1152,2892063),(1153,3506270),(1154,2842718),(1155,3468397745861227175958),(1156,423355959239426062),(1157,3383390),(1158,544992735825428536),(1159,3088695),(1160,103915862761628),(1161,113813011087511),(1162,3246987262537337356310),(1163,6107627552),(1164,51683221176352),(1165,51682952740896),(1166,127008090284182),(1167,16309330098),(1168,2028448957264014187371642338213922),(1169,544999332895195192),(1170,4464634531776756580384),(1171,136353804386393),(1172,1058466873409683663),(1173,614091710584585833374241325254),(1174,1094495670428688586),(1175,114363102445719),(1176,1026940026280878283),(1177,8412692695292820635790),(1178,1026937277300465809),(1179,1058448728514674830),(1180,11142297321521979711530),(1181,1094478076094898346),(1182,423369154989801494),(1183,232749654376493142173167067150),(1184,114363101986887),(1185,1058439924568932382),(1186,101167351095319),(1187,108205613165563492789141574),(1188,3440734),(1189,13318999609771288756258),(1190,10551947470165694996494),(1191,3394610785512663023642),(1192,1040440377856114857),(1193,8929206034605851328662),(1194,11142315338119512449038),(1195,91280762051611474205589518),(1196,91280762353385084899541006),(1197,423388947809566737),(1198,127558852591791),(1199,1950089428668301334),(1200,1396182408629731366),(1201,1094498968695120022),(1202,8634058125577939419334),(1203,175925820325936),(1204,123615875086320927760375818),(1205,8634058129426230091926),(1206,8296213655892576140887563882840074),(1207,2629947),(1208,265743167696224287),(1209,8523422700980246069390),(1210,1044962122311065775),(1211,36574249217868434145509408),(1212,65289669010057027776749704),(1213,55314591967526261657600136),(1214,3514721),(1215,2892097),(1216,3481935),(1217,3121473),(1218,4464630029825859649565),(1219,3383643),(1220,2892123),(1221,1117024664621359281),(1222,3416379),(1223,2580767),(1224,1040449725382910154),(1225,83571004612638),(1226,3383607),(1227,4464634531777025081376),(1228,2629943),(1229,1032536902406387905875705028639),(1230,199018786103370),(1231,3449175),(1232,2810143),(1233,26599578080260235488075790),(1234,3383639),(1235,2547999),(1236,3800452647788931833870),(1237,13651108587333000773682),(1238,1040432131183337622),(1239,1117010367546597430),(1240,2892119),(1241,3416445),(1242,14315123807345938333762),(1243,3468402265405652336672),(1244,1842027227269890082),(1245,1058448728581857446),(1246,1062978718233223343),(1247,1914089222441615402),(1248,1094504467595583658),(1249,2892111),(1250,3416411),(1251,111611974123661),(1252,1094503917571162290),(1253,2744607),(1254,1085494517078286505),(1255,1044962120432017583),(1256,1040432130981970062),(1257,8486484121853924925523),(1258,51681073430560),(1259,51680267993117),(1260,8966158070098450620623),(1261,1053905541636317214),(1262,12212194965348715659298),(1263,116560246309013),(1264,8412701700842472407194),(1265,66196252509633430609363084),(1266,16309330130),(1267,8855414550312466382990),(1268,127558852665527),(1269,72846304000435343800713352),(1270,131957301846188),(1271,131955691233424),(1272,127007553347726),(1273,94909827478753528008081455),(1274,1441182670238515217),(1275,120410080493651),(1276,8634058125027915120782),(1277,1053962173465280654),(1278,3383667),(1279,3039553),(1280,1053962723422486682),(1281,522468138336845856),(1282,113812742193233),(1283,102816753819802),(1284,2213875032012842336282),(1285,247613398103517356855681761290),(1286,247607957051759260403119570954),(1287,12765628834200219279389),(1288,96768768655375),(1289,13872496542212319518776),(1290,1693419988129865753),(1291,136347294523422),(1292,102816283836477),(1293,11142315338119445266446),(1294,1117021357562339383),(1295,1666398390298755122),(1296,8412701699742960402574),(1297,136349642858551),(1298,265738769112760346),(1299,9150639005139001606187),(1300,127008023134391),(1301,1085492868750647503),(1302,2028404386284037923462673126932490),(1303,1062978719844098255),(1304,13208332681418425950255),(1305,1058466322848465038),(1306,11806461172968749006865),(1307,1094498968359354550),(1308,1711431637256339501),(1309,96218408665131),(1310,1094498968963571890),(1311,1094498968963571893),(1312,69823878784448976383066262),(1313,2028404386888390116774549011972106),(1314,103915594293390),(1315,96218677321870),(1316,11585073225236054728730),(1317,134706416500947),(1318,132505044328590),(1319,3948026603128125538351),(1320,8375664079363223412878),(1321,1058466323049865370),(1322,131951059410991),(1323,131953073455153),(1324,972895730905194646),(1325,1094495120404332698),(1326,3449191),(1327,1040449725315760270),(1328,14430126247),(1329,1026942225639637192),(1330,114363102478503),(1331,8966135553749580988598),(1332,118761685573782),(1333,118211594494102),(1334,3473502),(1335,1080963428250878096),(1336,118211594543254),(1337,136351858401432),(1338,133606435258599),(1339,1914056233065988110),(1340,1042418959786412277014991396902),(1341,1094477526070509718),(1342,1094477526070542490),(1343,544987235649716256),(1344,1117024664621220025),(1345,481935193277063182),(1346,1026938926232289433),(1347,1526756559844163594),(1348,1094498968963555482),(1349,1058466322915647686),(1350,6715263390866586460175),(1351,28411933701941508876410894),(1352,544998783139381304),(1353,51683221241888),(1354,792729753094307879),(1355,481935743771099215),(1356,6107578442),(1357,118761685901462),(1358,127007620407462),(1359,1099011915513651410),(1360,1292566082363932698),(1361,8634067138824709456076),(1362,409875948562153504),(1363,175925618802717),(1364,7505387856700126030729720984199195),(1365,1085496717980950733),(1366,120960976576539),(1367,208914994790459),(1368,74962366992199753001500882),(1369,1630397080600928330),(1370,86441664356061815668711446),(1371,1040449725517127830),(1372,57491443542418452453636188620642861082),(1373,3407966),(1374,63777983389756),(1375,1099011914909311159),(1376,1058448728716075162),(1377,1089973926376063130),(1378,238056951447584),(1379,423355959239458838),(1380,26296202859679909463449626),(1381,3468343687822224572433),(1382,13960339658),(1383,15571149026),(1384,12987052815128784871456),(1385,12987052815129656950809),(1386,28413151322158912619364374),(1387,423371354281426970),(1388,282280555275775397087943393307),(1389,51681073496096),(1390,1873549128207368224),(1391,51682952347677),(1392,63778922938460),(1393,4280068014049029750816),(1394,118209782366383),(1395,51683221241887),(1396,6107627551),(1397,1121511219872202896),(1398,66526560649241),(1399,226503153811488),(1400,1094503917571096746),(1401,118211594543306),(1402,423370803921633306),(1403,14020043460559512240179),(1404,1117026313418793143),(1405,109413689344166),(1406,14497276114),(1407,972895731106103367),(1408,1040455771153162409),(1409,127008761307302),(1410,73450582312183786861117594),(1411,114363102445735),(1412,1026938926433222798),(1413,7674566194725924225164),(1414,1080993118353596618),(1415,1080992019110232231),(1416,1058466873409683661),(1417,8929264565456276480169),(1418,1117026313418997970),(1419,6862873409089941487648),(1420,891425031574011810672575840326),(1421,132505044361418),(1422,14757656497436332810258),(1423,1080993118353457354),(1424,118761685827607),(1425,12415623199),(1426,232760535631337505000222089233),(1427,269902968788159846498022473772),(1428,423388397919535130),(1429,259998239548003133278107533346),(1430,4243174508307478405146),(1431,1010272715548548618935660380200),(1432,252563344724350999822212415498),(1433,120410079993883),(1434,8855495625552529318092),(1435,10552235715936553009183),(1436,118761685434451),(1437,51681006321696),(1438,103366642786331),(1439,118211594076303),(1440,133605361385687),(1441,282280555275775397087943393298),(1442,108816532174561988472799270),(1443,62871706699349633019265160),(1444,1666456664415027250),(1445,1094504467595583690),(1446,544987238132842521),(1447,175925887434777),(1448,16617256657240110539194005292897812511),(1449,777500098112323837167787278395),(1450,8929206035155875692742),(1451,8966176069101918019757),(1452,2028404386283927211470834052096027),(1453,14020070482157679116345),(1454,1085494518957662409),(1455,972895730301067417),(1456,14905419605058649391138),(1457,118761684885527),(1458,127008090284185),(1459,8634067138824441004186),(1460,1094477526137757862),(1461,1040432681274704047),(1462,1026942225773822109),(1463,2150183021712667094620374800023562),(1464,118761685852310),(1465,152227352245898735853383168924944594676844371489284072748893200456),(1466,1089973376687325334),(1467,12618090908207934595091),(1468,1085496717980852429),(1469,1121521666105204940),(1470,8670987640872774353070),(1471,127008090284215),(1472,8929215044004330766538),(1473,175925820325920),(1474,70428452361209932601024662),(1475,175925820260384),(1476,8929070911221921120426),(1477,522480785271013458),(1478,15089733922307694649371),(1479,115459191160925),(1480,130306826453197),(1481,8966144560948835467414),(1482,1094478076094898330),(1483,1121529911972421813),(1484,1824012830908153922),(1485,53199119357155448965939336),(1486,133603213639863),(1487,117570471175457090184601610),(1488,1044962122311327951),(1489,1058466323519676623),(1490,175929981050912),(1491,1058470170803519662),(1492,2454431560583373378968413519839266),(1493,11437526291494759424041),(1494,67962582286409492337299852447543697422),(1495,8412701696994047139994),(1496,1666395090622799925),(1497,6937391252185562137352696987500616),(1498,129207314809039),(1499,1711543786435682336),(1500,14315123789751940145186),(1501,36574286111356581564579872),(1502,13208413748962376736809),(1503,10551929453568162258958),(1504,282280554205729115229634494482),(1505,113808983597131),(1506,14942272563556993196059),(1507,63140763971218915807341201539184787522),(1508,1121529913046393045),(1509,1058460275534569670),(1510,70730683825120790760251596),(1511,136354006221005),(1512,1117020815256895700),(1513,1441184319505956881),(1514,118761685901393),(1515,1630397080533745738),(1516,1666430276136091730),(1517,1441184319908610073),(1518,127007486197935),(1519,14905419600110645796898),(1520,102816485294234),(1521,1666398390298886226),(1522,133605831155925),(1523,96768768655505),(1524,1711434386572542011),(1525,1058449279075868826),(1526,117655865073694),(1527,1085463729074946190),(1528,109413152407694),(1529,411078048925814595148352666896638757109794),(1530,4464630028177330602016),(1531,28413151371729298268962848),(1532,8670987648019868508330),(1533,8670987648019868377263),(1534,8966176092744169758924),(1535,1121529913046163637),(1536,1040428282691272873),(1537,66498447071048940483936400),(1538,118761685827751),(1539,1085481323207401670),(1540,1040432681274695830),(1541,118211795869846),(1542,1040455773166624934),(1543,8523422700980582056135),(1544,1058470171944542378),(1545,1666447868322136114),(1546,2089335797133173826439968242941962),(1547,11031603344631304355874),(1548,1878064824006098994),(1549,423364756406353958),(1550,11437499272096421175334),(1551,125908511481958),(1552,3652689537967054798858),(1553,1044962121573064870),(1554,6369444173129812637842476311650351),(1555,8855495625550381531290),(1556,1089973376687194255),(1557,15503999119),(1558,127008760971415),(1559,109413756493974),(1560,133055739773139),(1561,6899906536318566621334),(1562,111834567619477435633688626),(1563,129207784546474),(1564,100949106390486919353589774),(1565,3468343696068628963350),(1566,12617969311018801094687),(1567,1585318751786762269),(1568,1085496717980573739),(1569,827016490278240968495615000590),(1570,1441237646423883806),(1571,1121530461661241528),(1572,51681006338090),(1573,19949416053143706691321866),(1574,1089970077414260850),(1575,837768498281513018),(1576,3039585),(1577,11812593834),(1578,102816149790893),(1579,98967590600734),(1580,100617260753049),(1581,102816283992218),(1582,1040445325658235025),(1583,1094503917571063974),(1584,1094503917638443174),(1585,102816753819818),(1586,8375664084311025746090),(1587,837765749569536142),(1588,842269349196808334),(1589,131955220422673),(1590,1116978479696125980),(1591,1117012564556595289),(1592,299616854350871959857212489762),(1593,100949253964441708053258310),(1594,409875950105526298),(1595,8929070911222122463386),(1596,14631010397),(1597,1089984367642452046),(1598,1089950282781990928),(1599,7600878270131204579382),(1600,8486321992267675230262),(1601,127007485984943),(1602,127008761053359),(1603,96768768680081),(1604,6899893028269067477022),(1605,96218677321873),(1606,11812593815),(1607,413),(1608,1085466478122246174),(1609,65289410570967669760229521),(1610,96768768688143),(1611,6174736409),(1612,104576031423286146071388186),(1613,435613604170078092141342729563453086040096),(1614,990912328639144093),(1615,13355929156955920621615),(1616,14630494238),(1617,1094503917571219657),(1618,1693419987324821559),(1619,7969961814928823419033),(1620,129208119345182),(1621,11326751249810657181730),(1622,128104850071694),(1623,2711851),(1624,1179681),(1625,927841582420713487),(1626,9150562451642387767445),(1627,3506207),(1628,1117026313418735794),(1629,14430126223),(1630,1089973376687399062),(1631,120410617364573),(1632,13208386729564038815782),(1633,927827294809628700),(1634,9150666051479267508390),(1635,8707921672960638042284),(1636,114363102257303),(1637,1080993118353195178),(1638,1116991675178483832),(1639,213862125977699),(1640,13355924648408021327914),(1641,129205167063215),(1642,130303671894157),(1643,1094492919233421465),(1644,614091710215439258525422248109),(1645,13651113095330339184727),(1646,136355684065397),(1647,9150675030637351862389),(1648,124806650757288),(1649,8412557571359201657000),(1650,134706416476340),(1651,133057014079605),(1652,7859263338288086687922),(1653,1116992770998689846),(1654,981888085410529436),(1655,103367400738063698075312153),(1656,133056142106791),(1657,1099011914909573335),(1658,15089733908563597959195),(1659,990912328102273181),(1660,68915671624569631903293594),(1661,1085463728873414798),(1662,1058448728514674833),(1663,109413756493990),(1664,8412557571909225906343),(1665,8412710711340798935190),(1666,127558852731046),(1667,12349530255),(1668,70730204164734479723208846),(1669,1080993118353236138),(1670,120410617364555),(1671,1040432681274720431),(1672,120406858768467),(1673,69823878640316744065187990),(1674,544998783139414076),(1675,73448811005867911578877978),(1676,111833718681875605451677746),(1677,118209849516198),(1678,927798153926205470),(1679,11437499272096421175318),(1680,1121521114201645228),(1681,810742502202212376),(1682,927840490828922958),(1683,981870484633411611),(1684,963870386016215063),(1685,8633913996085943459883),(1686,69518842685763405895426071),(1687,1035926881885814886),(1688,9150620988537844391975),(1689,8966167083895043580058),(1690,11437373169657520111647),(1691,411077715929231053555777641852316439298066),(1692,101167352037529),(1693,8892393620597305114769),(1694,1441184869798633497),(1695,127005942538393),(1696,8412557571909225906326),(1697,539805937133561809179447034001),(1698,28411823007966817828388881),(1699,747786514375139103323181146126),(1700,1099011913835569335),(1701,96768768680078),(1702,963849490866233359),(1703,1666447868389384290),(1704,1950125162796302374),(1705,101167352119471),(1706,1040455771086053551),(1707,127007553347729),(1708,549957784193497929607120731413282958934050),(1709,127008761307311),(1710,1914089222441812010),(1711,13872496542762075299913),(1712,175929981108249),(1713,747804643539490373091471999016),(1714,30226576909058898680496138),(1715,13893189713),(1716,1053956124741853350),(1717,113811735838895),(1718,122406174417886809864421391),(1719,11142099159290017587238),(1720,963870386016665623),(1721,4243233078744483184682),(1722,123323642009937538569273382),(1723,59485386955573298366970991795922845730),(1724,86441553765684210439553055),(1725,2028404384168196360188290884845583),(1726,1089956879851757596),(1727,1116992773615460380),(1728,13651135613328006242354),(1729,34456821090472030252523530),(1730,136354072559709),(1731,13872496530117691416632),(1732,124531165881500667216330784),(1733,15200662103424779092000),(1734,66526561099808),(1735,222849156487367541195838472202),(1736,34711779049106740402409148945044988408885317853218),(1737,113811266068646),(1738,113811198885937),(1739,51680335159311),(1740,1441182669835862033),(1741,1441182120080048145),(1742,208914994651196),(1743,113260167282749),(1744,108202661326189092844003375),(1745,117269494108169190139822114),(1746,14955417426364607916704153666395979791),(1747,8338820125312871612444),(1748,8195034411022887072626795648139296),(1749,11142045110595588571147),(1750,113811198918822),(1751,1116971878398484496),(1752,131955220938833),(1753,1121523314097201318),(1754,423369154452783121),(1755,842269349196734606),(1756,539769060394598570915472228362),(1757,1085496717980688557),(1758,86441664446142054620454934),(1759,824254950418817166),(1760,28413151371728746969301023),(1761,1085492866602901649),(1762,15369650290),(1763,1116992772810154000),(1764,96723215973965194959642656),(1765,9150404767373192331294),(1766,8412557571909225906329),(1767,119856431865872),(1768,16107405373),(1769,409870998947749905),(1770,15089981642829000548386),(1771,3189142690793705849381308992230424573366091786),(1772,806196014372839450),(1773,3468397745862233817119),(1774,206716307021912),(1775,792372905794208177751364730894),(1776,8043744286519219970071),(1777,16617195854582279560451134474103775242),(1778,1441283832623333408),(1779,30226576909058900492615714),(1780,1103507265045233832),(1781,8707655931444491026493),(1782,6863008500583537827867),(1783,55617266144289887205113992),(1784,247613398288011824690650169360),(1785,65288783476248604570755222),(1786,2069053383902744706180982057000994),(1787,596758130264273693579135918225),(1788,63228026216522),(1789,13208332681419566997542),(1790,851283145185796126),(1791,1117005969499996217),(1792,539769061058762446553242501160),(1793,7674638256168252833807),(1794,544750745893543643508466991252),(1795,19109680895795185690677187267669409802),(1796,1026919682966642856),(1797,108203104088588605979025455),(1798,1080992565912002603),(1799,927843781712404495),(1800,10551960980964509982742),(1801,1245217),(1802,131953476337832),(1803,1080990360245231687),(1804,1117005967486820430),(1805,981883686357368922),(1806,871584748658467005220657004576),(1807,136349911810141),(1808,113260167405646),(1809,16107405405),(1810,2170450588126765901213887908495374),(1811,56826155070416369027842188),(1812,8670987648569691291822),(1813,1094477526070509711),(1814,1117026313419038930),(1815,8523418197380820164758),(1816,8043428985614150918159),(1817,74962256293718162583183510),(1818,1026938926433222801),(1819,1117012018358452376),(1820,1089984369185931345),(1821,74962256302714915336290446),(1822,9150666051479267508375),(1823,3468199575932750782475),(1824,127008962789574),(1825,1040450275608486038),(1826,9150553451042148909206),(1827,69823878775441777262977166),(1828,8043618171433854951451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561603,get4 s2561603 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561603 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58a725c41f1b1d 0x2c345c04e4d8fc2 0x330a727c33b0746 0x122c44d4e5189ce) (w 0xfc46d84e538f8e 0x122c42d4e5587ea 0x122c3ed4e578f6a 0xf2c0f74e598f56)) (q (w 0x194a0f7c5af0b5a 0x7d466a45ad8786 0x7d60fa83d28b5f 0x26a1e9c5371a65) (w 0x140c61c409b84fe 0x30e627f8c728ca7 0xe5a639c4fb1c21 0x93458243978a02))) (q (q (w 0x2b4627c8ad08a03 0x2c9a582c22d1bed 0x5446384b278a62 0x1a0e298868298e3) (w 0x351266ac8711b71 0x13ec56a4d33825e 0x28b60a78a2c89f7 0x2eb2283c5071875)) (q (w 0x13d44cd45058a0a 0x13e627c86669337 0x3262333c30d1609 0x14cc6384ad589fe) (w 0x13f627e880a960b 0xeea27ac4f51579 0x2aac72743bb8276 0x13fe27f8ab89017)))) (q (q (q (w 0xf8a281c5030d21 0xcec5b3469187f6 0x2ae65008433089a 0x254e65d800f12a5) (w 0x7320f4c1e902c5 0x34744004abd83c6 0x2eb6335886e96cf 0x26ea0f9c1f31995)) (q (w 0x60c66249bb82ea 0x216e244885a9877 0x2c8258ec0011639 0x68471e4b218686) (w 0x31c65d08c0d1c66 0x2ce264cc0cb01e1 0x25644014cc58906 0x1a1c2448ccc92b3))) (q (q (w 0x351601e8a329a3b 0x36e646984891135 0x1f8a6fbc85b10d5 0x58a708c801156a) (w 0x140465c4e3d8386 0x4cc4024e4f8a4e 0xc7417c88689cb7 0x397e12988449cbb)) (q (w 0x1812730c2f10e91 0x133c265841309a2 0x122423d81688c0b 0x50c0834e638906) (w 0x4ec09987cc9ccb 0x39a609987f69ccf 0x12e2735c1331001 0x240c21f8a93198a))))) (q (q (q (q (w 0x2022662cac70126 0x5442e84e6d8266 0x180c27a4e6f829e 0x26ae20d89aa9ce3) (w 0x94c17781c91c9d 0x366615a8d989c9f 0x2f7c4ea8dd50641 0x2a641c786df0dba)) (q (w 0xe3e48586c7174a 0x37563fb8a971005 0x1b743018bdf0641 0x2a6448c83af0c4e) (w 0x1db436384d7174a 0x39ce249848f1216 0x39d611481750419 0xe2273bc2bb052d))) (q (q (w 0xfaa012c571004a 0x74c3bf43899456 0x39e61fa85c08ae3 0x39ee4018ad50fed) (w 0x334273ec7fb1942 0x23c42764e7f8a3a 0x3a0e09987fe9d03 0x381a742c40b07e1)) (q (w 0xbe44cd4e07883e 0x85469d4e87931a 0xe944f08a8a9a77 0x3a2e1d28a209d13) (w 0x28cc5d383630a51 0x61c5814e8d874a 0x3a3e0c08d689607 0x84410981a31c79)))) (q (q (q (w 0x3a4e18487d49d23 0x55c14c8d1304b1 0x14dc2bd861b02b2 0x302c21a8a708c37) (w 0x3a5e45c83409d2b 0x2e0274cc4510181 0x1e3a5c0c33b078a 0x2c04589478f9c82)) (q (w 0x2c4e2098a1e9603 0x35c2720c2150419 0xf0c5e6409b8136 0x5b44b04d719322) (w 0xea74dc851118a 0x3a76034806f03da 0x235a41cce9b1071 0x9dc0484c0f981e))) (q (q (w 0x165274dc0c1018e 0x4dc6e543cb8796 0x3c005847e9b97 0x4bc09287889d3f) (w 0x37566ea87fa9d43 0x3a8e09b80dd0971 0x2d32752c413152d 0x256c3cd4b4d85f2)) (q (w 0x20245a687ac92b7 0xbe46e54b4d826e 0x3aa609987fa9d4f 0x2cea755c1331005) (w 0x4dc4824b3b826e 0x3ab609587aa920b 0x345a757c1371525 0x23726ecc1371bb2)))))) (q (q (q (q (q (w 0x237609b8d3d012e 0x13b269ec2f91bb1 0x34f2758c335066e 0x3746ec4eb381ba) (w 0x1d244d98b5a9d6b 0x2d6e09b8abb1526 0x1a7e09b816d0d3d 0x3ade27c859f1685)) (q (w 0x1dd429283cf1d01 0xfe45db85f08eeb 0x1b444d9844107ee 0x2aec27a89171232) (w 0x3c2740c1370c5e 0x1ace09b83fb0d66 0x2a624adc4d112b5 0x3a9c1c880ad1672))) (q (q (w 0x3ad43fb8803169a 0x3adc3164b3985f2 0x26cc4be80df0bda 0x240c6ea8dd909ea) (w 0x200c3fe85c31576 0x117c4048b4d826e 0x134459c8e6905f2 0x18c426882f91d6a)) (q (w 0x37441b8ea29673 0x17b427c88de906f 0x13d454c897d01be 0x1fdc40489031bb2) (w 0xbe441b87fd0fda 0x16640d78837826e 0x113427683cf0786 0x134459c8afd0826)))) (q (q (q (w 0xbe45ad48df8c62 0x237c3fd8ea9115a 0x201446fc4d10c62 0x237c45484d11d66) (w 0x58429a8cb891bf 0xaac0b5828c9673 0x3ace75987f69d6b 0x19dc4cdc98d1335)) (q (w 0x3ae609b89189d6f 0x3ab2585ce9f1615 0xbe45a64ead824a 0x2d3669e80dd1012) (w 0x2024743813315b9 0x4dc3be87c69a7b 0x3ace75988809d77 0x2d3475ecea91525))) (q (q (w 0x4dc241845f1d66 0x39a47438adc969b 0x2b7609b84d10fee 0x17b427c8b43106d) (w 0x13d44be80df0a66 0x4dc2e189031bb2 0x34f206fc45f05f2 0x6bc06f4837826e)) (q (w 0x134456e88370b32 0xf0c1e783ad0906 0x120c2688b4d1d7a 0x4dc46f845309da) (w 0x20de318888a81bf 0x128c24184d11d75 0x37e46f80df0c62 0x1f1246fc35b1509))))) (q (q (q (q (w 0x2a5c4be88cf15a6 0x2b3a569c1371206 0x1df256ec5350a6e 0x1df609b87bd18de) (w 0x18f25a6c22b0421 0x2bc5b84d3d8562 0x3766602835096e3 0x22d264bcc970f71)) (q (w 0x279644289e51d4a 0x1d1a4eac13713a9 0x2b6a3a3cabf04a6 0x4d43e64adb826e) (w 0x46a09acead0f5a 0x29a453d4e039c06 0x85414f8b6a9d0f 0x3ab6026869e9d4b))) (q (q (w 0x2c9271ec2511c79 0x323448e4b2587f6 0x2b5401380e09d67 0x1bbc4c383e3096e) (w 0xe441fd85150e3a 0x4dc59240e1826e 0x2d0c06b8ad4964b 0x123c249843f07ee)) (q (w 0x245c65b8919152e 0x18c44354ebd826e 0x134422f87f31d7a 0x3afe432885f0b86) (w 0x3afc760c1330fe5 0x248275fc0df10b2 0x87c247849307fa 0x245c48c8303060e)))) (q (q (q (w 0x210c3cb8b5b14fe 0x21b4409888f0fee 0x1e2a761c1371106 0x200c3fa87ed01c2) (w 0x1ea43ce8ebc9d8b 0x3b0c7628dd30f46 0x38f41744dd388be 0x13446e94e3d85d6)) (q (w 0x37c27780ef0b86 0x3b0c1298ae49d87 0x38f275fc6311d7e 0x123c56c4ec3990e) (w 0x1ff46ea8e7d15b3 0x4047014e7d9012 0x3a02080c1370196 0x40476182f116b6))) (q (q (w 0xfe44e2864b1cfa 0x279427283f507ee 0x245c48c8abb1206 0x40609b84d10b86) (w 0x2796115818517cd 0x27946584e039d7e 0x256c4404e039c06 0x380c75489e5026e)) (q (w 0x380e09b8e2492b7 0x117c4358ebd0fe5 0x219442f85c309a2 0x389631880df10b2) (w 0xe3c5dc80d70849 0x123c2498303198a 0x210c549874914fe 0x223c44487f71bfe))))))) (q (q (q (q (q (q (w 0x117c441886d1026 0xe3e09b80730b86 0x2a4c55d89c51cf9 0x4dc75c83f707f2) (w 0xf9c2098afe884b 0x2bfe09b8391152e 0x39cc5a1c48f1685 0x2bfc40e88b3119e)) (q (w 0x192c049811b01ae 0x120c1b783f71302 0x29b4481850709ca 0x170c22f8a931232) (w 0x1c52272c137009a 0x4dc23d847f0826 0xe3c27284248e2b 0x256c03985c308be))) (q (q (w 0x1c52212c13709a2 0x2bc53d47158906 0x38942128aff830e 0x2edc70044258c62) (w 0x124c1fb89b30d8e 0x242c10c8217091e 0x29fc54989191576 0x2bfc09b88ad108e)) (q (w 0x2204318882f10ba 0x256c06f84d1084a 0x248c1d68590884b 0x20457e848311ea) (w 0x1c742098ad509f2 0x2aec4858a97138a 0x20243fe87f10552 0x384c22f81331006)))) (q (q (q (w 0x170c2688add026e 0x3b0457f84251cd2 0x18c475480df084a 0x2a5c4324425884a) (w 0x256e268859190b2 0x374c1288dc3190d 0xbc472782e91c7a 0x1fdc6628b5b0196)) (q (w 0x4dc07785c3111e 0x50c115810095bb 0x170c22f8dd315a6 0xcf44ad8add01de) (w 0x104c06f84ef09da 0x109429388f1162a 0x104c4ad8af909a2 0x149c47880df162a))) (q (q (w 0x4cc6ea4101884a 0x104c268810112b7 0x109429388f1162a 0x3754272838e8203) (w 0x1cc2938b150826 0x256c2938747026e 0x2c5420981010b22 0x149c47880df09a2)) (q (w 0x1b2080c631084a 0x1e6c0a1822b00a2 0xf44754891907f6 0x1344276877d0792) (w 0x77c655438f826e 0x2b84315824b0ac2 0x32e42f0825b0c12 0xa3411c807b0bb6))))) (q (q (q (q (w 0x26cc3ae864712c2 0x242c4a482a902da 0x20bc3a388471576 0x170c26888ad071e) (w 0x217440b88a111e2 0x363a1c7c137114a 0x38fc283811b013a 0x192c3fd8ea9009a)) (q (w 0x21c4077816d1206 0xe3a272c137102e 0x149c08088810c62 0x40627780df084a) (w 0x18ca1c7ca971195 0xe4446544258202 0x1df61b2895c8b23 0x156a4adc1791b65))) (q (q (w 0xf9a569c365030a 0x36f22c8c1370b22 0x214440287c7012e 0x120c75d4add826e) (w 0x4c45924cab8946 0x2bf4209838e964b 0x404212888b1956 0x404454438f89a2)) (q (w 0x62c2a44101871e 0x1a244dc83210a46 0x189c4da86df0c06 0xfdc183848f0eb6) (w 0x2b445ad8a93174a 0x25f43638a5d1232 0x242c4a481331366 0x218c3f98abb1206)))) (q (q (q (w 0x15f42e184d10eea 0x217c42c880f0202 0x4dc06f886b10ae 0x109610a8c52871f) (w 0x24661e783c31379 0x13b4381c44d0e05 0xe3c0808919137b 0x29e61548a789527)) (q (w 0xc7410a806d1961 0x329c39a4cab8636 0x4146708cab053e 0x3a7c17482f10616) (w 0x104c2eb84b90196 0x2aec4e284d115fa 0x41609b890b0d8e 0x306c53f816d1cd5))) (q (q (w 0x24342ae85c1042a 0x202225cc1370552 0x120c13284b915ce 0x6bc09b84d1020a) (w 0xf0c2d585990b2a 0x13b41e483cf07a2 0x1cc1c784ef0e06 0x4dc08087751526)) (q (w 0x5b46968800820b 0x416082863284cb 0x12bc0bd8cd719c1 0x16ac0578e8714f6) (w 0x1c0c27687470786 0x41425cc1011d62 0x18c44334105871e 0x21421c7c10501be)))))) (q (q (q (q (q (w 0x20123a3c8c502da 0x222c46288511d5a 0x166409b81af00e6 0x4141c789190c62) (w 0x1c0c27683c3079e 0x2e72485c1010eea 0x16541c785ab1a42 0x1c0c27683cf0786)) (q (w 0x4164858101020a 0x217448c84e5105d 0x13bc3ba88a5137a 0x211c06f88810202) (w 0x18c44544101820a 0x37c42e81010972 0x4dc4a440df820a 0x41609b8a7e8203))) (q (q (w 0x3a843e681390f15 0xe3e21283208273 0x1bc2212c6d70e89 0x23ac3fb44b9826e) (w 0x31ec44744e5826e 0x13be09b8bba89db 0xa7414f82391411 0x4622d5c1831812)) (q (w 0x4dc08e4119826e 0x11a609b8468823b 0x144a28bc1370a2d 0x4dc08d4513826e) (w 0x47e09b811e8237 0x12da25dc1370975 0x4dc28a44b7826e 0x144609b85108a2b)))) (q (q (q (w 0x11ba236c13708d9 0x4dc235446f826e 0x12f609b84bc88d7 0xf921f1c13707c5) (w 0x4dc1f043e5826e 0xf9e09b83e687c3 0x23aa36bc1371211 0x4dc4eb46f1826e)) (q (w 0x1dd609b89b68e8b 0x2a42417c137151d 0x4dc55a48eb826e 0x242e09b893c9213) (w 0x18ba48cc1371245 0x4dc55d462f826e 0x240e09b89029247 0x2bd249ec13714d9))) (q (q (w 0x4dc0c74949826e 0x26de09b8ac6831f 0x1ca1bcc13706f1 0x4dc5d94073826e) (w 0x275e09b8c42937b 0x312248dc1371235 0x4dc2214a09826e 0x15b609b856c8887)) (q (w 0x1ec2536c1371715 0x4dc47e47b1826e 0x159e09b856691fb 0x2b82091c1370245) (w 0x4dc68a4a7f826e 0x1af609b86bc951f 0x293a548c1371a2d 0x4dc5a84a4f826e))))) (q (q (q (q (w 0x2ad609b8d729527 0x370255dc1371835 0x4dc4d44ac7826e 0xeee09b83ba9353) (w 0x2ca2570c1371b2d 0x4dc56b4ae7826e 0x19ae09b866a95af 0x2b2a57ac1371a65)) (q (w 0x4dc70e4acb826e 0x238e09b88e29653 0x12ca5a8c1371bb5 0x4dc49f44b3826e) (w 0x2cb609b8b2c927f 0x30fa348c1370d21 0x4dc4864b8b826e 0x2b7e09b8ade921b))) (q (q (w 0x25da5d6c1371759 0x4dc6da4977826e 0x2b8e09b8ae29767 0x36f2483c137120d) (w 0x4dc3024bbb826e 0x306e09b8e108c0b 0x283a09bc13717ed 0x1c242364a0f920a)) (q (w 0x34a404d87f097ef 0x30fe00a8cfe8137 0x8440394c4387e2 0x31ee4d0846e9893) (w 0x472653c34b08dd 0xe7c4c84cab8086 0x254e0058952998b 0x1452590cb2107c9)))) (q (q (q (w 0x2b143934cff9202 0x124424a86de958b 0xc844bf85168923 0x34565b58072892b) (w 0xf9254dc0af1535 0x135428a4d17809a 0x9cc6724d2d87ee 0x46a139c29708f6)) (q (w 0x2543214ce581a2 0x35ce0738cf89a67 0x365e33a871d0a2d 0x36ce21d80811415) (w 0x282a100c18d0401 0x290a223c44700ea 0x80c03c802d031a 0x1a8408e811b040a))) (q (q (w 0x190a505c2630cfe 0x46c1018079005a 0x13433a88f71776 0x15ac15f80b491ef) (w 0x270c28a40b582fa 0x8061008bf29387 0x1b441908a0b063d 0x2dc03a81189417)) (q (w 0x1a846ef4075812a 0x9cc30e4a438da2 0xdfc587829a84e7 0x128c161847f04e6) (w 0x2c3e647871c86ff 0x4cc4034db58a22 0x36d62448db49b7b 0x4426e0c3eb1119)))))))) (q (q (q (q (q (q (q (w 0x19fc3174dd380c2 0xc6a6efc11f1bb7 0x26cc4914e118ed2 0x42405e80709c3b) (w 0x8544ea4e25806e 0x393e17889d49c7f 0xe061c0837d1515 0xc8418e818b1371)) (q (w 0x39f626b84b69ce7 0x12f2740c181126d 0x60414d4e87938a 0x3ab60c1855a9d43) (w 0x20c2758cc7b023d 0x106c25e4ebb8e12 0x3afe28e88ce9d7b 0x12f2761c22900e5))) (q (q (w 0xf44d147118e22 0x19fc08d49a38686 0x16bc0354ec58dea 0xb1c16281628b5f) (w 0x3b2612188669d8f 0x1ca765c98f0d89 0x75c16d4ecd8426 0x3b141f14ecf83be)) (q (w 0x374388894c9d8b 0x2bbe6478aee8e23 0x20fa768c0410235 0x351e6a388631352) (w 0x2b6a769c0cb136d 0x89462a4ed585e2 0x3b663a981009daf 0x237276dc4d10a29)))) (q (q (q (w 0x7241c748dd8256 0x3b7e1a485469dbb 0x6fa770c7091205 0xc41d8839b195e) (w 0xb6475184bd03aa 0x1d54326843f05be 0xc606e85d10eae 0x242a1cdced90ba1)) (q (w 0x4ac3364caf8486 0x3b66770846e9d47 0x18a2771c6b70c5d 0x28c4db4ee59c3a) (w 0x47c23383e69dcf 0x306449144678de6 0x12f41cb8de29833 0xd144e284db09b2))) (q (q (w 0xe443928923152e 0x14cc2968a6c868b 0x5340a8858c872f 0xe5c191834489b3) (w 0x1d0426c841b0e4a 0x11ba1a2c3911246 0x47e25e811f07be 0x33c21cbc0d30245)) (q (w 0x24f226dccfd04a2 0x2cbc47547259302 0x3b740394b2f9372 0x1ba6f1c9f519e3) (w 0x24f2774c0510032 0x2a44bd49bf937e 0x135c289401d803a 0x3bae46d811892f7))))) (q (q (q (q (w 0x472592c3911649 0x10340384eed91b6 0x574118440d806e 0x13408d4eef82b2) (w 0x3bce3a1893c9de3 0x18fa77ac7331279 0x97c31f4ef780f6 0x3bee0c28dac9df3)) (q (w 0x2b6a595c1971655 0xfd448d4efd8552 0x26fe1c889be9dff 0x46a780c769154d) (w 0x135c75c4f039bb6 0x3c1e1c884bc9e0b 0x211c421884f0836 0x387670e862c9e13))) (q (q (w 0xe62785c11d0fe1 0x6d45064f0d875e 0x192c08d82db0052 0x3c3e491898d1206) (w 0x3c4624284870dbd 0x3ae2383c7250e0d 0x2fdc4814f1389ce 0x283278ac34b17ef)) (q (w 0x2dc0ca81d904d2 0x65605c832100ea 0x29fa134c2f91c39 0x87c69e4a0d8bc6) (w 0x29fe18f831d043a 0x38761fe83ff1369 0xfbc1f8837d0eb1 0x3c5e10a8aee86fb)))) (q (q (q (w 0x2014097829f041a 0x60474880510f4a 0x3c6645c8ea1049a 0x40446287531869) (w 0x3c640e4852b1856 0x93411c88b91d22 0x60453d88d31d42 0x1e9464c8804986b)) (q (w 0x82c178805105d6 0x222c5778215063a 0x1b44481864b1b5a 0x4ac402420b8c5e) (w 0xb0c3e3829f0416 0x30d41608e150386 0x82e0c0824d1d42 0x30d615d82bf1c29))) (q (q (w 0x82e0c0820b0539 0x1b1c0cac1950639 0x26dc01386630c96 0x4ac36b8903191e) (w 0x22dc40f8879100a 0x1234572889a9933 0xa4414f80931932 0x30d43e388d30416)) (q (w 0xaf41608e149933 0x3bac18e4c999932 0xbc4065812b1e33 0x24c17382ef100a) (w 0x70c1058291053e 0xa4616187c71932 0x326414880a914e5 0xd1445442918416)))))) (q (q (q (q (q (w 0xa461488b9c9933 0x12cc2358adf1c95 0x9c05487c71ca6 0x117c09989b70dae) (w 0x24c166881f10f2 0x234448187090416 0x82c057889b0522 0x4943a2420b900a)) (q (w 0x3c6e00483f08523 0x163278ecee108d1 0x37843fd4ef39de6 0x21aa78fc83108da) (w 0x4943f54f218552 0x201c6de8bbe824b 0x3744334f2390a6 0x2b040394f259152))) (q (q (w 0x3c9e1de86829583 0x6e47794f298c52 0x3cb62f185cc9e57 0x1dba4a4c2431291) (w 0x26645c1476f931e 0x161443b498f9a3e 0x22724ccc3250652 0x28c36b4f2f92e6)) (q (w 0x3cce6ed894c9e63 0xcb45dc82f31935 0x255408d82170432 0x1a8464786c70372) (w 0x326e317864d0cfe 0xa9417a8b590235 0x2bbc4ea867f0542 0x28c7974f358c5e)))) (q (q (q (w 0x18f2797c8bd0126 0x45c5cf82d905e6 0x242c1968da29e6f 0x19345168f37136e) (w 0xa940248da38c5e 0xc7c1908f3505ea 0xc7279acc8f0d8e 0x62c0c98289059e)) (q (w 0x2d1e1e08b46859f 0x324a79bc01f0189 0x25c3784c938286 0x67449b4f39854e) (w 0x24fa79dc1c9041e 0x298a79ec2a70256 0xe1e05f80c3070e 0x1663428a2b00b1))) (q (q (w 0x374a480c9010231 0x1341f34a6380ca 0x2cce1c58b329ba7 0x3cfe15d824d052d) (w 0x3d060518c7b177d 0x8347a1c22502c5 0x11aa7a2c24d1cea 0x26dc4cf80471c96)) (q (w 0x122c56f81010dae 0x392e3de87fb1122 0x260e18f89831b39 0x267c7578d1108d5) (w 0x32c7298f478202 0x5a47098805136e 0x2bc05480930c62 0x22ac40b8e4a9e93))))) (q (q (q (q (w 0x392c729897a9c97 0x2eb4709890312fa 0x82c0398101133e 0x2a404982cd0c62) (w 0x392e1298f49015e 0x73201dc3c70075 0x3aba7a4c06b03ce 0x113c21a4f4b971e)) (q (w 0x3d366e8831e889f 0x272e5dd89cb1ba5 0xfb27a7c4d71101 0x7242cb43cd879a) (w 0x39de1278e769ea3 0x2b1a7a9c4d71649 0x3bac4044ac789ae 0xa7c6908093063a))) (q (q (w 0x2022775cb6914f6 0x3484049831d1dda 0x2da65b48a7b053e 0x3bb60cf8a0702c5) (w 0x3d560c18c2b18cd 0x21547abc63110a1 0x2996532829a9eb3 0x3d6e1f983c107e1)) (q (w 0x2c1a484c76f1211 0x251435e4b07802a 0x392c14d4945936e 0x1f641868cd89c97) (w 0xa741dd8ce1030e 0x2e74054829f0576 0x3d761298af90ec2 0x18c4447887f0912)))) (q (q (q (w 0x3d8620984689ebf 0x39c53e85930c09 0x1fdc29384b31102 0x29ec04980130ab2) (w 0x2e7409f817b0356 0x104c63a88809ec7 0x281c6a480cb01ce 0x2be47b182cb04f2)) (q (w 0xadc1dd87d9173a 0x12247af87b9027e 0x9e6318888f10fe 0x22047ae84d7192d) (w 0x2984602842f0906 0x94c057829d002a 0x246a13cc2790c62 0x11c66a413d827a))) (q (q (w 0x3bac519897b00ea 0x1cc493880916d2 0x26ec05780130016 0x19d4330897d14f6) (w 0x1b3c0bd81a301de 0x58c18886c70d96 0xb341788275169e 0xa7c57c82531672)) (q (w 0x1d65ce80b314e6 0x145c2418a9b124d 0x1ea46f186cf12fa 0x164c56683f50816) (w 0x2be405980751276 0x2a4203acb9d053e 0xbbc26e88ad0196 0x71c1868a3305e2))))))) (q (q (q (q (q (q (w 0x1d2c0b1801519b2 0x1d8405482bb053a 0x2ce429380750f96 0x1d657c8b9d04a6) (w 0x156400585bb13e1 0x13760c3836314f6 0x24ea03ace6d00e9 0x399c2c987611bfa)) (q (w 0x4cc2058acd1c26 0x4c53d49bb9962 0x2b1449d4a73802a 0xfd42c98a918a2e) (w 0x2c49383f107e6 0x2e7414f80a9015e 0x12245484ac594e6 0xfcc1fa81690b26))) (q (q (w 0xa740068b071612 0x2ce403a89bb158a 0x149c5ce829f04a6 0x29cc3188af909ba) (w 0x185c2bd407584f2 0x9e64a88559153a 0x13765ce85270c21 0x3ac1868d210c65)) (q (w 0x21142c9893b05de 0xfcc13c84dd1466 0x44057800b07e2 0x9e65398b9d04a6) (w 0x318c670830d01d5 0x2e742c9893b05de 0xa740068a3302f6 0x13743088a7304a6)))) (q (q (q (w 0xa74006818707e6 0x29cc5ce825304f2 0x13760068e2a84f3 0x1d603a82791115) (w 0x7947768ce10d15 0x9d40cf825314fa 0x94c14b829d172a 0x1f1c336889a83cb)) (q (w 0x32c317867f100a 0xb0c2538f3684f3 0x1a2e1718c528cdb 0x15c1b0839f07e5) (w 0x2a4624485129377 0xa52562c4890a2d 0xafc1494b399c96 0x2ce25a7c0a902f6))) (q (q (w 0x29325b4c17b0582 0x14e40f44b9580a6 0x10bc717852683d3 0x8bc05a4c75947a) (w 0xf3e1e78b80816b 0x3ce246fc33511bd 0x4c43594b818256 0x2dbe0a68b6e8d67)) (q (w 0x12ca595c52f1655 0xcdc01244b3825a 0x325e1938db2804b 0x3c7a66cc1431c49) (w 0xc9c7034d2188be 0x36ce0a58e729a93 0x83a6c8c3131b21 0xce446f420f8392))))) (q (q (q (q (w 0x9620780248673 0xdfa207c0a90cd9 0xe1430d437f815a 0x38659280e0870b) (w 0x10410d88e10235 0x19b62518b408c37 0x237e6c78027177d 0x352a470c3570681)) (q (w 0x12242774b2580ae 0x69c02b8e3a9c0f 0x38961b1895d1906 0x1fc2048c0fb0121) (w 0x85c59540fb8552 0x38be4bf8a909c57 0x34d2653c0a3194d 0x8545084e3b95c2))) (q (q (w 0x392e04e824a9423 0x3012739c9350f09 0x3034615835f1c8e 0xbf617e8a389c8f) (w 0x3aba51cc17500e5 0x1ef2728c91b1ca2 0x145c28a848b09ae 0x3bb657688089dd7)) (q (w 0x1dee17c8eb70ef5 0x3ade3d68eed0ff5 0x3bb63de8097108d 0x42a749c2f91d25) (w 0x37442c4e059c0a 0x3c1a78fc7f71102 0x6743824f0781ba 0x32844828e7a8e0b)))) (q (q (q (w 0xfec75c4f378ff6 0x9746c14f398262 0x4840868e669ebb 0x3d8e07d88089ebf) (w 0x234a790cf21107d 0x2e0a7b2c8510552 0x3da64568f678552 0x1ee26cbcd970235)) (q (w 0x222a7b5c8430ace 0x2caa7b6c805009a 0x8a47a14f6f8eb6 0x3dc61a584689e87) (w 0x133a7b9c0370219 0x166a618c4cb1862 0x222a0f4c59503d2 0x28c4004e179c2e))) (q (q (w 0x2440634f75909a 0x103c05482c3003e 0x30f463f8f74803f 0x11a45b3846b08d2) (w 0x145c1fc857e8123 0x77431e440f8a26 0xc740c9862d176e 0x74c5b7462d863e)) (q (w 0xb6416b802d16cf 0x1eb415b880898ff 0x3d61b780f49eeb 0x191404381db01f1) (w 0x21e19986df0cb2 0x20f207cc1cd1275 0x76e10b81b105ea 0x20f6111822718ad)))))) (q (q (q (q (q (w 0x2c142c34c899912 0x32260ac8c889eef 0x20f417384db1a15 0x7e44a18cd30456) (w 0x102c79b44db859a 0x8ac06580e71dd2 0xdc64683869287 0x250c0838a070216)) (q (w 0x48404588050456 0x37f426d8e130ffe 0x7ba1c3cc891cce 0xd40fb8ed700a2) (w 0xe1c41e8c570386 0x32246fe84db0242 0x645cd41ef9cce 0xe1e770882a83ef))) (q (q (w 0x136e05682c31709 0x20ae49e898107cd 0x9de06382770181 0x119a41ecd271c91) (w 0x3c43c844678c96 0x240c051864b1086 0x6e456b4943936e 0x322615387bc970b)) (q (w 0xc72685cded108d 0x119c7434d279eca 0x1341c889231206 0x232c4d588c488cf) (w 0x26ae44d88d11152 0x7b60f680690465 0x24ea119c2c31a7d 0x13826f6c1f103ce)))) (q (q (q (w 0x392628a88ff090e 0x1eaa743ca5b01bd 0x35bc31e4f37856e 0x35be15082a51772) (w 0x3de61d783b90b09 0x66e0cd818d0a91 0x3dee215849d08f5 0x14941ac8ca31bb1)) (q (w 0x25fe4bf897a9bb3 0x2aec363828112cd 0xbe40dc8c8f149e 0x219428e88629efb) (w 0x3206640884e9eff 0xd027c0c4891235 0x111a1c0cba30702 0x100c5e54f8386e6))) (q (q (w 0x3e1e39e85649f0b 0x3ae27c4c6990381 0x32c7814f8b89a2 0x3e3e2178cba9f1b) (w 0x44c1f2836b0a21 0x240c75c898112fa 0x2012089c3f9127a 0x34e27c8c7a5025e)) (q (w 0x18543c74d398586 0x135c6da45558aaa 0x3e4e1fa8f808f1f 0x375a09ec3fb0279) (w 0x121c06d84d5022e 0x12f425b846f0a16 0x12f2285c41b1062 0x15c7404dd781ba))))) (q (q (q (q (w 0x3e561eb80749d03 0x281c073813915dd 0x84410a829f1d22 0x125615b84949f2f) (w 0x1f127ccc7c31192 0x3e6455a88cf092a 0xfd41c58cb1106a 0x2a40098cc907e6)) (q (w 0x36b40d7824d0526 0x2c0c02b8211042a 0xf5c03a8e810a56 0xa4a24ac1811672) (w 0x30c41f982e50026 0x36b402b83d700ea 0x8a410548358302 0x36b40e1849502c6))) (q (q (w 0x12560c080570422 0x2bbc15b8dcd0f91 0x2ce424a8dbd11aa 0x8546d681c31f2e) (w 0x1d402b81810422 0xa7c41a449587ae 0x2ad4097838b15de 0x22f445888b50ffe)) (q (w 0x8546d681af0f3e 0x2c0c02b81810422 0xf5c03a8e810a56 0x20d424a8168906b) (w 0x77c4ee8398892b 0x1f8a1d9c5310766 0x14b428e8201060a 0x52c0c683b30b0e)))) (q (q (q (w 0x1a841018abb0056 0x98c49e87430c5e 0x1e841da805e860b 0x66c0cc8f0d0732) (w 0x107c32187810dda 0x8e42e685d10a66 0x6bc2c181bb05ce 0x24f43998305029a)) (q (w 0x2bbc13189230ea2 0x17e19289d505e2 0x1e9c0ccc0411415 0x22ec4108305900e) (w 0x4e4317832500be 0xc1643d830480bf 0x1e04173841f17b1 0x147455a819b035e))) (q (q (w 0x248c3a8893d0e66 0xe640cc88008733 0xbc457782630c5e 0x24f43a184d913aa) (w 0xecc76887f48767 0x1e541cc87a08767 0x5a431783050766 0x27541788aef04c6)) (q (w 0x267449e874309b2 0x39c0b4813900be 0x24f43a184b10196 0x8041cc830480bf) (w 0x7446a685310652 0x73410185891de6 0x98c17882eb035e 0x1cc13f8aef13aa))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c26c862f0d42 0x30c41c58cb1127a 0x192c32a827f00be 0x1cc2958b031206) (w 0x17e1eb8075092a 0x26dc08d804712d1 0x4e43c4878b1c92 0x2b3406580e707ea)) (q (w 0x1e343ca879d1862 0x2e943ad42018f32 0x1ea421b8cb10b3e 0x15742e086311456) (w 0x16140fd859d0a92 0x1474100838b156a 0x1e543c687a70f42 0x295410d82170f3e))) (q (q (w 0x25f4325805f042a 0x1ccc31786d11206 0x14ac581893d0e86 0xf5c03a849500e6) (w 0x66610d819880bf 0x20743d18803025e 0x18bc02f88771166 0x80202fc49500e6)) (q (w 0x192c4be811b0082 0x4e406580731206 0x8061d28c3101ce 0x2c683872b1501) (w 0x27a454e8a330b76 0xe94566818706c6 0x1f3410d874484c7 0x39c09c82010f16)))) (q (q (q (w 0x1cc02f83a51862 0x17e1eb8075092a 0x540098c330b35 0x98c5198c310a52) (w 0x14c1eb8075074a 0x98e6dc891a8403 0xb0c062845d0c39 0x394c182c0a90032)) (q (w 0x98c2418b690aee 0x1024481897d0a2e 0xfd420588b9126a 0xf5c03a852b1606) (w 0x23422580c08733 0x399c0548019193a 0x24d41cc81211c26 0x3ae21ccc40b1172))) (q (q (w 0xe642688b6d1cce 0xfd420584091172 0x370c40243998402 0x7bc3b1806f049a) (w 0x384c09980e70032 0x14c0908e831cce 0xece02f83990402 0x3d221dac0531e35)) (q (w 0xbc410882eb157a 0xa7c5778adb042a 0x5400480130536 0x804073805307e2) (w 0x10261d9805f0732 0x2bbc10a85af0b81 0xa6c3b0829f0af2 0x3a7400a8013028a))))) (q (q (q (q (w 0x2e54318877107e2 0xed42958b0300a6 0x29921dac3d700ea 0x30fa1f6c3ed0026) (w 0xe641f8845d853e 0x379224ac05f00a6 0x10241da862f0da2 0x8041cc84950766)) (q (w 0x185c59c405f80be 0x24c24684fc8403 0x8e446888a911a6 0x1d844a88d130f8e) (w 0x16ec3f781570356 0x55e0c382010a6e 0x1d746f18c7d0c11 0x3cb43ab89fd0da2))) (q (q (w 0x27d438784b68733 0x22b43d48d850836 0x12244bf43998732 0x22ac3d388d513ea) (w 0xa7c11c8cb10732 0x2c683838b053a 0x8040ab89f1159a 0x14ac740807302d2)) (q (w 0x27a4581855d0a36 0xf5c03a818706c6 0x36ec671415780be 0xd5c005874b12ca) (w 0x15e42dd8335149a 0x1d429486170aea 0x17c0d5853707ae 0xe0c684439982ae)))) (q (q (q (w 0x2da42bb43b3866a 0x336c44943b58ae6 0x14cc29688a11176 0x125624484688813) (w 0x1e9c3cd8d810f51 0xe0c2dd83b489fb 0xe646838c3f07e2 0xb7430e438382ae)) (q (w 0x1c7c4f389ef049a 0x30fc1f883d700ea 0x66440242dd9a0e 0x13f443c881f1f22) (w 0x1024317807302d2 0xf5c03a89230ea2 0x1c7c11c838305ba 0x17c7ad83ab1d02))) (q (q (w 0xb766838c3f07e6 0x1414a81ad19c5 0x228a1cccd411a02 0x36ec1cc88bd1bf2) (w 0xeac1c582dd0b7e 0x30fc7ad83f107e6 0x55c294805f1a0e 0x5a41c183d700ea)) (q (w 0x50426b8e0682af 0x1e7c45188c119ba 0x27ec1268afa85bb 0x15c0c08e811d22) (w 0x245c5d98dae8707 0xe645d9879a8733 0xb741c180731962 0xa7c1eb80750c62)))))) (q (q (q (q (q (w 0x29547c88aee85bb 0x70c0ad82368733 0x6046d683830422 0xe64039438380ae) (w 0x55c14f82dd0706 0x29920abc05f02d2 0x3af216ec3ed0016 0x166c175838b0196)) (q (w 0x1e9402088048707 0x225c56288c88733 0xa740d58ce2876b 0x2bba0d5c5370536) (w 0x98a1f6c29f14ae 0x55c1fa840b1c26 0x12ce259880889fb 0x22b43e58cef1011))) (q (q (w 0x20222b9c89f11aa 0x37c22bac7cb0256 0x3abc1a483b709a6 0x384c49388311236) (w 0x1edc3e489030e12 0x1ef43dd87bf0f86 0x17c0ab805b07ae 0x3b844a088308b07)) (q (w 0x764135875a8b5f 0x246448684d509a6 0x231c7578adb15de 0xadc2d7882110f6) (w 0x8642f38e008b5f 0x11141b883b703b2 0x2b6c5778919121a 0x19564558eaf1236)))) (q (q (q (w 0x249c32a85af02d1 0x17c0ab80531c26 0x22b22d7c583056e 0x160c2d7889f0966) (w 0x3e5402f807309fa 0x20c4242850a8967 0x32dc3258709087e 0x235445688231012)) (q (w 0x13f644f88bf10fa 0x12244188dbd12f5 0x13f4481870912fa 0x102c1f883430716) (w 0x55c029840b159a 0x117432a450b80be 0x13f42858ea90912 0xfc41a18acd0716))) (q (q (w 0x17c0ab80530816 0x13f626b8a0c88bb 0x3e54039845d02d1 0x2f3c22b88e088bb) (w 0x67400e8021002e 0x1bc0f6823102b6 0x7b602980190152 0x117405487050461)) (q (w 0x78c67642318966 0x8544ea82f10462 0x7b40a1812100be 0x78e259815708ba) (w 0xee01d8c3505b9 0xec0f881e705d5 0x50c07581e300d6 0x6422e805f03da))))) (q (q (q (q (w 0xee259815700a6 0xec1fa8e5b04c5 0x249c48d403b88ba 0xec62e83f51c26) (w 0x14c01d89f102ae 0xecc2bd403b82ae 0x93415b8d2283c7 0x2bbc14f82950ae6)) (q (w 0x8546db8e13124e 0x36fc48187090422 0x55c029803b0302 0x27a42938e5f00be) (w 0x14c6df8b4d03c6 0x6040ab8cfd00be 0xaec14941e38076 0x20c20f3ce0919c6))) (q (q (w 0x225445e88a31a3a 0x5c1a181e702c2 0x78c054801914f6 0x8446db89030e12) (w 0xec0c08dad1b7e 0xee0ab805300be 0x78e0d782151575 0x18740f6c48315d1)) (q (w 0x14ec29b88a30ffe 0x24d4253830483e3 0x8c60298b071eb6 0x277c19b86310aed) (w 0x98e06380c50286 0x8c413184a51265 0x6462e8b6900a6 0x2a414b8b3902ae)))) (q (q (q (w 0x7c401d82c3187e 0x55e01d805f0586 0xfd4481897d1dd5 0x2ce40b48b071c26) (w 0x7c60ab803b00be 0x22a417881c70705 0x2b6c4d588d11136 0x240c21f85290472)) (q (w 0x18c412989230ea2 0xa7c0ab8e1300be 0x2da40f882bd02c6 0x9e462d43058076) (w 0xc1401d863102ae 0x2da40f882bd02c6 0x7c601d81571c26 0x7c40c3820113d1))) (q (q (w 0x122c4bd403b8076 0x55c3e088a31c26 0xec44a890312fa 0x2a9470d403b80be) (w 0xcf42458631166a 0x58c6918c4f19c2 0xec0e78c6702d2 0x15c0c08211042a)) (q (w 0x3a4c3ba41579c26 0x9e672981f198f2 0x389c4e383cd0071 0x28cc18780ed04f2) (w 0x8a46df8c3f0292 0x73c63381570346 0x60410882150076 0x41a01cce1300ae))))))) (q (q (q (q (q (q (w 0x8dc664806500c2 0x9bc0ac80570422 0xaf414a82710536 0x3b463386310302) (w 0x6040e78c3f1466 0xec01c82bd00ae 0x395c48487ac80c3 0x1840f88e590916)) (q (w 0x384c108821502d2 0xa5411c829b0126 0xe415e8c3f1466 0x15c0c0803b039e) (w 0x18ba01cc1811a72 0x40c27940618332 0x129c06280c708b6 0x22e2032c2c30152))) (q (q (w 0x3d6c00380650c62 0x19669c8015001a 0x8e445a82f9149d 0x21840e5871f0b2e) (w 0x40e29a815f0a72 0xb0c05482630461 0x1c00a817b030e 0x2cec339885c820f)) (q (w 0x311c2ea84c9100a 0x27bc2088a57003e 0x1c7c1388259020e 0x19458383f50c62) (w 0x129c0638121018a 0x3d6c01d80730206 0x1c01c8015001a 0x7e16180a91a72)))) (q (q (q (w 0x2ee4402832d1d45 0x22dc40f886717b6 0x192c36887c710f2 0x1cc481862f15de) (w 0xfd46214065853e 0x394c68381039236 0x7c0b48065003e 0x1d32032c03b0072)) (q (w 0x193a083cb8311b6 0x38c410241578016 0x3abc14d86a102ca 0x295c21788050c5e) (w 0x2a6c24180af14e2 0x7c631881f900ca 0x7c474a839f1d2d 0x2bc60583f505ba))) (q (q (w 0x18c40328a9b093e 0x19454d84831236 0x18c40fc83ed0c62 0x8c6318806483e3) (w 0xc8418e82151bd5 0x8c430c8a9a84c7 0x1940578e348463 0x1874241810280cb)) (q (w 0x8c4029853b0a6e 0x18c40f8806503e2 0x5c03183f080cb 0x2a6c057836113ce) (w 0x15c0c082110072 0x19403940398c62 0x128c54d40398072 0x7e01c8e13003e))))) (q (q (q (q (w 0x2a1449a8b470a31 0x3a0c00c805306c2 0xe60548c0b0242 0x298a031c2bb1bdd) (w 0x24d404680c108a6 0x2e6c01a81eb00d2 0x2341ab84a880cb 0x5ec00e8021002e)) (q (w 0x3a0c031806502c6 0x14c00c80391cce 0x2a400f81211962 0xe60578a708043) (w 0x832010c0211c25 0x1960c081c3044a 0x1ca081c05100e5 0x28c76c417b991a))) (q (q (w 0x32c36287cc83e3 0x9be31887e68463 0x29ba13cce9315b5 0x345c3e6429582b2) (w 0x5a4056847f0686 0x1fac241848918da 0x39c475742dd84de 0x16a42cc430595b6)) (q (w 0xbc41758e92861f 0xece57e81688707 0xf361a1803d1e81 0x8441f6c5bd0aad) (w 0x15fa22dc1851856 0x11a44b083691b66 0x2e3c17484130472 0x1fac24487d70fbe)))) (q (q (q (w 0x1adc4d2823104de 0x1d7417886d10cfe 0x182c4cb88fd0ece 0x2be43e98d7f1c0e) (w 0x9bc3f584891cce 0x282462087e48463 0x1cc726845d949e 0x1c8c0c08239049e)) (q (w 0x35fc054829b0ec2 0x3a4c4cb829f1e6e 0x122473382310faa 0x1ca118c26f0fd6) (w 0xa6c726818108ba 0xa7c79b80a90ec2 0x1f54749826f0fd6 0xda403c8d6488bb))) (q (q (w 0x11ac5488517005a 0x25f416c82d708d2 0x1b1c36786bb134a 0x93c22e449f8912) (w 0x3a4c24f8b831afe 0x1f5c3e787df0faa 0x8e413787eb1cce 0x17842ec84130bb6)) (q (w 0xd0c6d3445d8462 0x11a465281650a86 0x26544d288ef12c2 0x1fac24486c70d96) (w 0xdb4595449f84de 0x25842348ca50a86 0x1c8435b89a511de 0x188c28987270e3a)))))) (q (q (q (q (q (w 0x127c18e8321060e 0x117457c87d31afe 0x176c2ec82390826 0x122411885e10bde) (w 0x399c13787eb0f9e 0x1e401786348463 0x1f7463c894f026e 0x18f44b18b15085e)) (q (w 0x2584145818b0126 0x1fac3eb87cf0fbe 0xc0c11881691cce 0x2be46bf87d3060e) (w 0x144a22ec26f1d26 0x26544be875d1b0e 0x399c3f5845d0d6a 0x9bc7498af91afe))) (q (q (w 0x4046d98a7888bb 0x1f8c1d6875b0dbe 0xce47bd891d0682 0x31b4249848f0156) (w 0x1f3c3ef87e10906 0x127e13787eb0fae 0x25ea252ce2d15f9 0x104c733845d11d2)) (q (w 0x5a4252842f0fba 0x3a4c57c8d7f0462 0x1da424f445d84de 0x11740178d82893f) (w 0x35fc24f894f026e 0x3a4c1838af90fa6 0x170c3eb82f90606 0x1f7463c84131cce)))) (q (q (q (w 0x5a413784a5085e 0x399c63c83050462 0x5a4252842f0fba 0x8c613787eb0462) (w 0x160222ec0111859 0x1f9a24fcc2b030a 0x245c3ee42318462 0x11fc2408483085e)) (q (w 0x12a600480051cce 0x9bc14f829b1afd 0x142e53d82788967 0x1428cc4b31cce) (w 0xfc47284543800e 0x12245a682110b7e 0x15ce13787eb0fb6 0x28cc3ec8ef51b41))) (q (q (w 0x15cc3e889170fba 0x14f429385430fa6 0x1f6c24480030012 0x1f9c733826f0fd6) (w 0x1c118851b0952 0x15642ae890c8007 0x122425980030fc6 0x1fac0048007000a)) (q (w 0xe13784a90fb6 0x1adc1908e3b177d 0x35fa254c6d10cfe 0x1fac14f8f371a7e) (w 0x61c285454384de 0x2e3a285ce670a86 0x3a4c75786bd0196 0x175c1298e630faa))))) (q (q (q (q (w 0x8c413787eb0472 0x189c16e45439cce 0x103c2bf85ff091e 0x8644dc8ad10a92) (w 0x1bcc4be876d14ba 0x323c0808aef15b6 0x1f5c3e787df1206 0x15f428d826f0fd6)) (q (w 0x1d40b282310a4e 0x150c14b829f04f2 0x1f8c28c81810fa2 0x55a16ece670a16) (w 0x1e243ec850b8816 0x24c7338af50a0e 0x1f4478b8c8c8a33 0x2a479b87cd0a32))) (q (q (w 0x9bc3f58e6705ba 0x162c3f242dd8fce 0xb9c1c58593035e 0x1894178873f098a) (w 0x265c3ae84d118f2 0x146c3f5860b09de 0x9bc16e8d7f0462 0xeca28cc5dd0bc2)) (q (w 0x3a4a1d9c4830912 0x17841d989970a32 0xb746bf87eb0bba 0x1c2c61e454384de) (w 0x31e44a745738952 0x15cc3ed457b8fba 0x1f4c2bd842f0f9a 0x32c13782dd1afe)))) (q (q (q (w 0x31e425c45738826 0x12240b4842f0fba 0x32c2a184130ae6 0x150e733826f0fd6) (w 0x35fc56d8a1904f1 0x150c733826f05ba 0x398c7338f4a8a87 0x1fac11885430bae)) (q (w 0x2b243e6457b84de 0x35fc3e9857b0196 0x150c11c8e6705ba 0x370c037457b84de) (w 0x9441fa8cc3028a 0xe8c13c88e511ea 0x29c41b287d90a4e 0x31e4262838b1976))) (q (q (w 0x35fc00187e109a2 0x1f9c7318e6705ba 0xd0c23d826f0fd6 0x175c2bd81690902) (w 0x398c75782310a86 0x1fac73385430bae 0x3aba001c26f0462 0xa2c73389951b16)) (q (w 0x35fc3e987eb0472 0xc049826f05ba 0x26943688d888463 0x15cc28c42798e16) (w 0x8c41788e9305d2 0x10bc23587da8a33 0xc0498c7904f2 0x265c2f085dd0826)))))))) (q (q (q (q (q (q (q (w 0xb746bf87eb0a32 0x25f4289823104de 0x35fc28c831d0d9e 0x5a2118c26f05ba) (w 0x8c42448c6d0156 0x9bc3f580031cce 0x18245d48a0c8007 0xc0c10a875d0bf2)) (q (w 0x2b6c5778c8f060e 0x1f8c3f38d7d0966 0x2ac23f891d002a 0x1224636848f02d2) (w 0xc3f487d70f9e 0x399c241826f0fd6 0xc47587e88463 0x9e6118826f0fd6))) (q (q (w 0x32f216ec0a91d41 0xb746bf44b38152 0x1fac13c829f1e6e 0x3bc43ec427984de) (w 0xfd431e8b07065a 0x18bc48d864b03b6 0x1f540548b751206 0xc3eb87cf0fbe)) (q (w 0xa7c3e887cd0462 0x1fac15a82b11e6e 0x1f620edc26f1afe 0x25f41fa8b07081e) (w 0x8c43eb89031236 0x35040e886450536 0x76c3f08f370152 0xad46bf829f04f2)))) (q (q (q (w 0x1fac15887cf0fbe 0xc3f488eb04de 0x399c118826f0fd6 0x76e0f985968007) (w 0xa0c42488411e1d 0x87c12e814d00f6 0x2b6c56b86bd136e 0x2c220f9c2f91676)) (q (w 0x303400682318022 0x9e67ad834084df 0x1a8c6b88ca30eb1 0xb7606f835f07d6) (w 0xb7451588d913b1 0x1bbc1f042dd81be 0x307c13c45198e3a 0x262425b427986be))) (q (q (w 0x544668881c8a87 0xcb408c4573829a 0x16065ed8b588af7 0x3dba2c1c4891715) (w 0x9ac0ec844506e2 0x2b6c5778919121a 0x2c3c2898517076e 0xadc09f887b1042)) (q (w 0x235209fc7c9092e 0x4fc468858b8c62 0x16be31888d0827f 0x175610c82b315dd) (w 0x35c4db807d0979 0x162a2ecc903087e 0x22722c5c89d0912 0x3274434461986c2))))) (q (q (q (q (w 0x11c2828c9b0fd2 0x1bf438088cd0002 0x2084455842705fe 0x36f441d88bb10f6) (w 0x27c21d84d70826 0x192c37c846d08d2 0x13441f883430e12 0x36f4481897d0a26)) (q (w 0x234420583f10c32 0xfc41b0858a8a0b 0x14c46885050816 0x6b40468bd08a0b) (w 0xd4626801d057e 0x64006807100c6 0x2f4037813f0286 0xd0200ec13f0286))) (q (q (w 0x2f7c01186dd086e 0x1d2414f82b1017e 0x3c8c00e810b05e2 0x23d4253889d11aa) (w 0x141c04988bd19b2 0x18bc43d8a0b042a 0x46c06588bb1042 0x50c325883b009a)) (q (w 0xfe41fb83f5027e 0x1344282888d1236 0x36f4481897d0a26 0x42c14f8ed4803b) (w 0x9462640bd8186 0x1c41a0800f006a 0x22f400c840d00de 0x23404580258286)))) (q (q (q (w 0xfd4268801d017a 0x25f4468891b0a26 0x282c10a85070126 0x22ec410862f10f6) (w 0x2234026811b0196 0x192c6de883b0a0a 0x7609f81431206 0x23404586850049)) (q (w 0x10dc36f4025917a 0xbc41fb89b91a86 0x2db456d8eb90226 0x30c05e829f09a2) (w 0x7424180251926 0x234409f88bd0286 0x86410a85070126 0x2084317887b1416))) (q (q (w 0x13408d80cb1176 0x36f441d8505111a 0xca00ec9030c96 0x2f7c32880850602) (w 0x190431a86df09c2 0xf8c1b483f719ea 0x1e410b804d1ba6 0x11040434025819e)) (q (w 0xfdc5db83090c56 0x13447578eb90226 0x22ac012838b0996 0x1e400e87e901a6) (w 0x282c08d82190196 0x1414446804d0a0e 0x192c37989b30d8e 0x248c647862f0ce2)))))) (q (q (q (q (q (w 0x22ec43d88211206 0x4fc6de80b31076 0x270c1f1401d80b6 0x133c264838b09a2) (w 0x1c7476d84c4804b 0x46c76286750716 0x182012c0250196 0x36f445d887b1042)) (q (w 0x7641d801d0f4e 0x201a019c38b0ef1 0x19c407a401d803a 0x240c56f8f1315b6) (w 0x44109406f89ce 0x24c00e86d7007a 0x38e411588d0810b 0x7475c83f51992))) (q (q (w 0xd1c61c40879b7a 0x3bcc4da852107f2 0x12d444686350e5a 0x35c26a8bc509a6) (w 0x21ec41088ab13f6 0x240c37988cd1176 0x162431289d4817b 0x134405e84cb0716)) (q (w 0x21c3a180cb004e 0x85449e89b70dae 0x74009800b191a 0x2140d788cd0126) (w 0x24da042cdbd100e 0x214043c0110016 0x1243b54085803a 0xa24446825f0496)))) (q (q (q (w 0x27401e8ae11e5e 0x21ec41089b70236 0x2f631786b70cfe 0x30e04582c504f9) (w 0x33e20e809f023d 0x1242089c26d1359 0x3b7472e411f9a66 0x214a09fcdbd003a)) (q (w 0x4fc14f82a91aa6 0xaa409f41ad803a 0x18c40d688d4827f 0x6b64688c8f0d8e) (w 0x3bf2180cc850039 0x2b414d43479372 0x2b6c429829f02ea 0x20840c489b9068e))) (q (q (w 0x22746de801d1176 0x316462a8ce282eb 0xa22206c0ad197a 0x3ad40b58b831c96) (w 0x20845d283470552 0x4043238dbd1176 0x10344298c8f0d8e 0x201c18088c702ea)) (q (w 0x1f245cc857f0d56 0x122424b8493113a 0x6b429585af11aa 0x7445e88bb10f6) (w 0x5d66de8eb91236 0x2b40d6cc2f08fd 0x4145778853053e 0x22740ba82150906))))) (q (q (q (q (w 0x246c24b87c90912 0x5d62d788d51b7a 0x41444e81ad10a5 0x120c2d788d50912) (w 0x21a40428aef053e 0x36f464786c7170e 0xbac55988cc810b 0x33dc073838b17d6)) (q (w 0x3abc45584d10c4a 0x1fa44348085122e 0x1b1c00e8309170e 0xbc449e8743191e) (w 0x2caa042cdbd13aa 0xf646e041ad86e2 0xc061c583f50686 0xdbc247826b1241))) (q (q (w 0xc74486860903b2 0x323c363810111de 0x1076028801c881b 0x2e6436e848f1d5d) (w 0x8741ff83fd02aa 0x323c3638ba51b32 0x2cf405e88c6886f 0x1a0440381970a96)) (q (w 0xc7443482f103b2 0x214c15489611706 0x107410881650302 0x40452e864703f2) (w 0x1b1c5d2801d042a 0x235421b87a7191e 0x36f40ba80850c62 0x2f6410887b1176)))) (q (q (q (w 0x162408d80291895 0xa3404e8621167a 0x62c403860912c2 0xbc40ec8681032e) (w 0x23345c1831d10d2 0x21ec410813f0552 0x23bc00e81f91176 0x24f43a181010c8e)) (q (w 0x36f45d289030c96 0x2f9a09fcc8f0d8e 0xc0409f88530302 0x235421b87a7017a) (w 0x22ec43d88210c62 0x8540ba8dbd003a 0xfc200ec8d1010a 0x301a042c211002a))) (q (q (w 0x6742ac40bd86aa 0xb44485413f834e 0x32aa0bac9b715b6 0x93c7a141298252) (w 0x2fda0cecd0f16d6 0x237c08c41a7891a 0x107610680728603 0x36f42f0842f16a5)) (q (w 0x1b445c1891911d6 0x110617c862f0c9a 0x32aa246c2391a1d 0x7225ac0431642) (w 0x13544da44c598be 0x146428844cf89a6 0x14462ce82688a0b 0x303a28cc1b91525))))))) (q (q (q (w 0x162627584e916f6 0x30622c5ca3d0039 0x16be1218949155a 0x7230ccbfd1681) (w 0x10c42146259336 0x10c447464f8f22 0x14ec6f446518f52 0x177e2ef801c8cab)) (q (w 0xb5a338c51d0039 0x19c477946bb945a 0x233c29389fb147a 0x23240d781c905ca) (w 0xd8402b83f30716 0x19c41188dac8ce3 0x3b2118c0571182 0x19c61b080571466))) (q (w 0x1d0c2c286210b99 0x2cb4080893d0ea6 0x215400e82430a3a 0x149c4fd8e8f14ce) (w 0xe2c06588c9119e 0x21ac1b0805707e6 0x118c2310ce2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(1,1277980),(14,1982578),(15,16711803063),(16,13893034017),(18,66196436616743308373516302),(24,19109802617489906538005272892369387551),(25,190229135450138),(28,118211594543287),(29,117661637238967),(34,113259361722383),(39,193138595101796551330933891082),(44,8892357580805304074383),(47,986405980031377591),(48,30225580672271335360290833),(49,55315034689386229911437448),(50,1085470326815842477),(55,247607957346929680281940238362),(57,1425454),(58,133603213631566),(66,936862533759131790),(67,129205167054999),(72,103371644007166285533864018),(77,117659959230487),(83,14462634693044667080722),(90,8892371075658583056529),(94,1085494517682487497),(97,75264635128894884081279129),(103,7018560560291902968517781446934547),(111,1094496220117393614),(112,17780290650635751623875466738102665233),(114,282277532887434866873424109578),(120,10551893412126692425745),(122,25942769225122153660669548427196984680334556897306),(123,12214255649),(124,73450877464594764998754476),(125,100063678767134),(128,420),(129,9731956782),(130,66524144861216),(131,3357573164581626568726),(137,8523229028602338467990),(138,113652309244507546731610184),(140,1288047087694594070),(141,1288047087694594062),(142,1288047087694561294),(143,2028461336664185536118772591681546),(145,10551785325185745502233),(146,1116978477548183583),(148,10551893411576533925905),(154,10470228001),(155,3394610785512663367712),(156,10470162465),(158,48383813427217),(159,127006882013353),(169,155186539809360768382819225098628385595426),(170,14905419600110310195234),(171,13960339607),(180,1753174),(183,1378133375638200343),(184,1324114368627277863),(185,1324114369164148775),(186,2176968032515577339926),(189,11812397102),(191,127008761258153),(199,846853145309220565352855535686),(202,29233222134314316329596796922178171858345584148490),(204,1072086299601811589398001868817),(205,1612345298024603689),(206,73451135912689120964960431),(211,544983388365463574),(213,8597025012095827361942),(214,31738066265495212992593954),(222,10994520702001000833034),(223,10994736874783114616842),(224,10994736881380184383498),(226,1085496717980590253),(231,1053944579131490446),(237,1080993118353334442),(240,8356652368420498398775396960296989),(241,97318255058982),(242,1094477526070411414),(243,37886791143605540932545076570524688534),(244,1058470170803470504),(246,14563368991),(247,842269347316768798),(248,391858252256043039),(249,55010072661427373574668305),(250,16108069005),(251,53199119357155449502834830),(256,1121524412870746278),(261,131953946189999),(263,1058448728581857422),(272,747805852612901954708832616486),(280,74961887286768646308978808),(281,136904701304985),(282,571996609764109550677930729494),(291,11289668611578937106450),(292,11289920813158069854226),(293,11289920815357093109778),(305,96722773211589328304013344),(306,8486186851289478258711),(308,7248511035),(311,1040456873416515791),(313,616567288136468207895427080342),(315,7969808679346279465096),(316,69823399137573463825432678),(317,136355885252797),(328,3221479453),(330,131953543487632),(342,127001244287006),(348,614054529363309102598229131288),(359,792375319070627035314632597536),(361,91276150149420264703877134),(366,73451135912689123448275159),(381,1414162722278776874),(382,1711431637256331309),(383,1058466322915647630),(384,3189129079498663883898924197570815715130392594),(386,544986138554105888),(391,1085496716369961130),(406,14351864159359312584731),(409,14794739153262386675778),(412,14430052505),(418,4243233072146943696927),(419,123617129618051872816644128),(422,1468220762757857351),(423,1468229558850879559),(424,127008761258150),(444,1504253408134668358),(445,1094495120404390089),(446,8412710712440176369806),(447,75264561576132710384459929),(448,8670996655769617293516),(449,93468958605373),(450,5030636817228774789258891844960406),(451,517963990832963606),(452,8892357580805170086086),(455,1441248099434954784),(459,10551947467966604615705),(460,131951059394575),(461,63228495937586),(462,12175328519691929477130),(473,14093852761),(474,106394622747093496196890656),(477,5906038813),(479,120410617782426),(485,1058470171273437386),(486,60149335686491133622616095),(487,1090001416650145997),(489,1094502817254269082),(496,1504246261309063238),(497,1504246261309063182),(498,1504246261309030414),(499,1504245711217672206),(502,1085494518957351078),(514,70730204169238078947467406),(516,1666464917665529957),(518,164713947582120949846178128612222078042144),(519,123323420558928413895180320),(522,247615514129579597174357114890),(526,96768433111086),(529,12470404365078758055954),(530,2990435),(531,12470512453668838203410),(539,299611715641222196711626375185),(543,3514715),(544,66499000721049335636647992),(545,5905973277),(547,2028471240184721324206693776793610),(551,134706416533715),(554,175934545469472),(556,1103511116020621519),(557,132506655146159),(558,15503999127),(563,32342123373969347006685210),(564,1540279456911474758),(565,1540279456911474710),(566,1540279456911376406),(567,1540278906820018198),(568,8412692696942356586638),(574,972895731106496535),(582,1040432681274695731),(584,15052993573043099418649),(586,1540297598853333062),(588,2434136767347830231678982132613144),(591,1117024664487215279),(594,1117026313419022546),(595,1121521666105114777),(596,15975272211790069760031),(597,136354006220952),(598,9150404814659709632569),(601,1089973376687399065),(602,6775032974612055878588697816588305),(603,1558296054712647754),(604,50583642456090),(605,1558296054712582170),(606,1558295504352788506),(610,1058472919313989746),(614,990912328638873675),(615,14315123812294747291714),(620,199018785882147),(621,75264229494199290384801945),(622,133603213631631),(624,15052993575241854238749),(626,62262557654456870746898446),(630,1117025762320228430),(631,4464634533977927385120),(632,1094495120471548054),(634,7785373756),(635,62476170260686008290953803965177364546),(636,1585333595462557769),(637,3394561215127013769238),(638,66528171884635),(639,7017998479299053705295269300813850),(640,8966135536155247419546),(641,3813882065134531181969828853543102339344777250),(642,3394597270315533418566),(643,355810211233259542),(645,132505043918993),(648,15905554491),(649,193520221224992),(650,193520221159456),(651,193519952724000),(652,2170465435548038798584885272657951),(655,194620672491619),(656,194621209362531),(657,194621209395299),(659,15705358563),(660,16242229475),(661,16242262243),(671,13872496538914858180664),(673,1589821252104241226),(682,1080990919330308294),(689,1621353597059530792),(690,1621361843598065704),(691,3691380761),(694,517972787932479526),(696,2312442299146564760276648040136722),(697,1630431714076123171),(698,136349643374625),(699,1080992019110232232),(700,1117020816129196200),(701,963203791195364248659031220246),(703,1837523629790265410),(704,435578046347533668746836626380672779640857),(705,1585333595126628381),(708,616567590331083669901714055325),(709,1017933926738837618),(712,100954161428869262558674958),(721,129207784399023),(722,1639370194860736556),(725,571983612963129055019895357466),(726,128657693171867),(727,66499000275189672045895722),(728,130307833036972),(729,131957301805228),(746,25841274978329),(748,409868250168680467),(751,124258908258418),(760,297140974714950986839901093940),(761,1121529913046376658),(764,72844274430690835927859232),(765,136355885252788),(770,66196141802109452939427862),(776,1094498966815842487),(777,34760011924705551143452694),(780,73450914551760238799413452),(781,2213820975621899239441),(786,15385098017863092363295),(787,7707602883516972952303497768403010),(790,960756330244685100811729256480),(791,432),(794,1751936541212688394),(795,1085497266527871025),(796,1769950939722170378),(797,1787965338231652362),(798,14315123789751604543522),(799,2312442300355490579888528234397714),(800,1823994135250616330),(801,1842008533760098314),(802,15089887040847405711394),(803,3449143),(804,3481903),(805,3514655),(806,3547451),(807,7600878292668978028559),(808,9150512881256066441231),(809,12322888959833724805134),(810,134702188298408),(813,166029410197518),(816,3449113),(817,3514649),(818,3547417),(819,8892389092256384262289),(821,188022327369750),(822,1121529912576630937),(823,3416349),(825,50033148035103),(826,3383583),(829,23879015370781403396653070),(830,109411771653782901061181479),(831,3547423),(832,247603725700719154157431570448),(833,32947139636544433371283490),(834,1085492868750647441),(835,963869287847886934),(836,3187043),(837,851283145722814619),(838,3186983),(840,1504245711217238030),(842,3186987),(845,3350827),(846,2213825487468602064910),(847,463901001343385614),(848,3547439),(849,118761685909711),(850,11289920815357093109783),(851,3186995),(854,3350835),(855,2892087),(856,3039543),(857,414374598507970577),(859,3547447),(860,1121496924475826326),(861,52174227238944534428444760434744295434),(862,32989308665882),(863,1040450275608510671),(865,1711434386572542012),(866,10551929453568162258970),(870,2213825487468333629454),(872,3547457),(873,3187015),(874,1085494518957334697),(875,17594266599438),(876,14647165200672710262850),(877,3285329),(878,14942313105852063088706),(879,15052993570294320398402),(880,3318099),(883,396360199998488593),(884,1121523315976298665),(888,2066251526631850164238),(889,3514703),(892,396364600662482975),(893,3187027),(895,2039838),(897,14832820437),(899,3948067152569081397327),(900,3514711),(902,52174511276858908223245567086349860904),(904,27506087995559712257204238),(905,1693481561117065304),(906,532359555005559852862892752910),(907,11437373169657520209951),(909,9150548933140145455136),(911,12349530290),(914,335),(916,9150548930945954291766),(917,1121524412602171542),(920,1288059732078305294),(921,3481959),(922,136351656902713),(924,916177787583101432530488442964),(928,3416427),(929,3481963),(930,3221487645),(931,1080990366620311591),(932,4026990623),(933,100617260548239),(934,10551947470165694996502),(935,133055538471123),(936,3416435),(937,3449203),(941,2454431560583041301546289728946210),(943,6789122479188201341073),(944,12282306713),(945,1053945129088696474),(948,321),(951,1292565532004048925),(952,120410483581133),(953,207261968826400),(956,190221619118106),(957,1094424741189771278),(958,127558852731055),(959,282280554095039643588122443794),(960,264949393987766175309473579026),(961,4243215057748501389391),(962,118211460325521),(963,10201727009),(967,66526561099856),(984,4464634540574997348384),(1029,8929282601847367581901),(1034,995359293350281248),(1043,7711135357172067811350),(1045,43435675926542),(1046,1085496717511073962),(1047,2176940997723270815758),(1048,12618090910408166268998),(1049,4464630028177397710880),(1051,16711794766),(1052,93700606493217123155779634),(1054,981886983817388059),(1058,1094498968896454834),(1069,963872582959571002),(1131,1094495120471548102),(1132,125359158403281),(1133,2629919),(1134,270246216292581401),(1137,12987624852550708854816),(1138,3246987288378746650656),(1139,1058459725644046478),(1141,66528171720760),(1142,102816283074587),(1143,3449209),(1144,133605831188693),(1145,1094503917638443206),(1146,1026940026482163865),(1147,8377647825138995449960361045000223),(1148,3088737),(1149,127558852665510),(1150,4464634531778367258656),(1151,193519952723999),(1152,1589788262728417302),(1153,428),(1154,347),(1155,409860003831472150),(1157,30790016974870),(1158,66527433523256),(1159,3088695),(1160,103915862761628),(1161,113813011087511),(1162,3246987262537337356310),(1163,6107627552),(1164,66528238829624),(1165,5906235424),(1166,127008090284182),(1167,16309330098),(1169,416),(1170,4464634531776756580384),(1171,136353804386393),(1172,1058466873409683663),(1173,614091710584585833374241325254),(1174,1094495670428688586),(1175,114363102445719),(1176,1026940026280878283),(1177,8412692695292820635790),(1178,1026937277300465809),(1179,1058448728514674830),(1180,11142297321521979711530),(1181,1094478076094898346),(1182,424),(1183,16926990841650492131713038),(1185,62266394973562410019053594),(1186,55617339480852335115362330),(1187,108205613165563492789141574),(1188,517946396431958042),(1189,13318999609771288756258),(1190,10551947470165694996494),(1191,3394610785512663023642),(1193,133055538454671),(1194,11142315338119512449038),(1195,91280762051611474205589518),(1196,91282533294896190184472590),(1197,1121523314097250473),(1198,127558852591791),(1199,1950089428668301334),(1200,1396182408629731366),(1203,175925820325936),(1205,8634058129426230091926),(1206,8296213655892576140887563882840074),(1207,2629947),(1208,265743167696224287),(1209,8523422700980246069390),(1210,1044962122311065775),(1211,4464630030378300047392),(1212,65289669010057027776749704),(1213,193520154116128),(1214,3514721),(1216,3481935),(1217,522467588580966432),(1218,4464630029825859649565),(1219,3383643),(1221,1117024664621359281),(1222,3416379),(1223,4243016880121228558358),(1224,1040449725382910154),(1225,83571004612638),(1228,199027308986435),(1231,3449175),(1232,2810143),(1233,60149335690997480485543961),(1234,3383639),(1235,2547999),(1236,463901001410535438),(1238,1040432131183337622),(1239,1117010367546597430),(1240,2892119),(1241,3416445),(1242,14315123807345938333762),(1243,17594266632214),(1244,1842027227269890082),(1245,986406529787338927),(1246,846849518089030855946956030024),(1247,486447589735653418),(1248,1094504467595583658),(1250,3416411),(1252,1094503917571162290),(1253,23879015370789649801011222),(1254,1085494517078286505),(1255,1044962120432017583),(1256,1040432130981970062),(1257,8486484121853924925523),(1258,4026925088),(1259,100954161410918086504693774),(1261,1053905541636317214),(1264,8412701700842472407194),(1265,66196252509633430609363084),(1266,132506654728337),(1267,8855414550312466382990),(1268,127558852665527),(1269,72846304000435343800713352),(1270,131957301846188),(1271,131955691233424),(1272,127007553347726),(1273,94909827478753528008081455),(1275,120410080493651),(1276,8634058125027915120782),(1277,1053962173465280654),(1278,3383667),(1279,3039553),(1280,1053962723422486682),(1281,522468138336845856),(1282,113812742193233),(1283,102816753819802),(1284,3959832618),(1285,8782530966338077492384473463119886),(1286,66528171884636),(1287,481935193209561117),(1288,96218407903247),(1289,13872496542212319518776),(1290,1693419988129865753),(1291,136347294523422),(1293,11142315338119445266446),(1294,1117021357562339383),(1295,1666398390298755122),(1296,8412701699742960402574),(1297,136349642858551),(1298,265738769112760346),(1299,9150639005139001606187),(1300,127008023134391),(1301,1085492868750647503),(1303,1062978719844098255),(1304,13208332681418425950255),(1305,1058466322848465038),(1306,11806461172968749006865),(1307,1094498968359354550),(1308,100616656707630),(1309,96218408665131),(1311,1094498968963571893),(1312,69823878784448976383066262),(1313,130872972157180921396854798),(1314,103915594293390),(1315,96218677321870),(1316,11585073225236054728730),(1317,134706416500947),(1318,132505044328590),(1319,481918149437308975),(1320,8375664079363223412878),(1321,1058466323049865370),(1322,131951059410991),(1324,972895730905194646),(1325,1094495120404332698),(1326,3449191),(1327,1040449725315760270),(1328,14430126247),(1331,8966135553749580988598),(1332,118761685573782),(1333,118211594494102),(1334,63779392733266),(1336,118211594543254),(1337,133604018970807),(1338,133606435258599),(1339,1914056233065988110),(1340,127248408177052279909048358),(1341,1094477526070509718),(1342,1094477526070542490),(1343,960738189015586722443776229393),(1345,481935193277063182),(1347,1526756559844163594),(1348,1094498968963555482),(1349,1058466322915647686),(1350,6715263390866586460175),(1351,66528171753532),(1352,1585333595462623264),(1354,792729753094307879),(1355,481935743771099215),(1356,6107578442),(1357,118761685901495),(1358,127007620407462),(1359,1099011915513651410),(1360,1292566082363932698),(1361,8634067138824709456076),(1363,175925618802717),(1364,7505387856700126030729720984199195),(1365,1085496717980950733),(1367,208914994790459),(1368,74962366992199753001500882),(1370,517972787932512298),(1371,1040449725517127830),(1372,8929278094399113904282),(1373,26391433527334),(1374,128654740144299),(1375,1099011914909311159),(1376,1058448728715903022),(1377,1089973926376063130),(1378,1585333595127021600),(1379,409875398806208543),(1380,26296202859679909463449626),(1381,355801964828868625),(1382,13960339658),(1383,15571149026),(1384,1585333594590093344),(1385,127008761372847),(1386,12765628834750780792858),(1387,32989308600346),(1388,2454453842597238586166346861051931),(1389,4026990624),(1390,86447051359340066943393824),(1391,5905842205),(1393,522468140215926816),(1394,118209782366383),(1395,50032946708506),(1397,1121511219872202896),(1398,66526560649241),(1399,3758489632),(1400,1094503917571096746),(1401,118211594543306),(1403,14020043460559512240179),(1404,1117026313418793143),(1406,14497276114),(1407,1094501717473976503),(1408,8929264587446643253417),(1409,127008761307319),(1410,4464639043075850993704),(1412,1026938926433222798),(1413,65289927295978364233457804),(1414,1080993118353596618),(1416,1058466873409683661),(1417,1666447868724928562),(1418,1117026313418997970),(1419,6862873409089941487648),(1420,891425031574011810672575840326),(1421,132505044361418),(1422,163425616602537183590800834570),(1423,1080993118353457354),(1425,12415623199),(1426,113811266068649),(1427,32947139672586426409041964),(1428,106394622638973023098208288),(1429,31738066224962816346259490),(1430,517946946456313882),(1431,62476170260689937373708558354300076066),(1432,252563344724350999822212415498),(1433,120402764980251),(1434,8855495625552529318092),(1435,10552235715936553009183),(1436,1121499123901980838),(1437,3959816224),(1439,118211594076303),(1440,133605361385687),(1441,2454453842597238586166346861051922),(1442,108816532174561988472799270),(1443,7564079388915934544008),(1444,1666456664415027250),(1445,1094504467595583690),(1446,1085463728604979342),(1447,100617260703897),(1448,409860004838113311),(1450,8929206035155875692742),(1451,8966176069101918019757),(1453,544986136473501727),(1454,1085494518957662409),(1455,972895730301067417),(1456,14905419605058649391138),(1457,118761684885527),(1458,127008090284185),(1459,262473513392673069347169959946),(1460,136901748514985),(1461,1040432681274704047),(1462,1026942225773822109),(1463,262473513392659557448776220682),(1464,118761685852343),(1465,152227352245898735853383168924944594676844371489284072748893200456),(1466,1089973376687325334),(1467,12618090908207934595091),(1468,1085496717980852429),(1469,1121521666105204940),(1470,8670987640872774353070),(1471,127008090284215),(1472,247724369865023502),(1473,175925820325920),(1474,481918149437284378),(1475,175925820260384),(1476,8929070911221921120426),(1477,193519952330781),(1478,15089733922307694649371),(1480,130306826453197),(1481,8966144560948835467414),(1483,1121529911972421813),(1484,1824012830908153922),(1485,53199119357155448965939336),(1486,133603213639863),(1487,117570471175457090184601610),(1488,1044962122311327951),(1489,1058466323519676623),(1490,175929981050912),(1491,1058470170803519662),(1493,11437526291494759424041),(1494,188030850195478),(1495,8412701696994047139994),(1496,1666395090622799925),(1497,30789479956497),(1498,129207314809039),(1499,1711543786435682336),(1500,14315123789751940145186),(1501,10551893420373096783894),(1502,13208413748962376736809),(1503,10551929453568162258958),(1504,282280554205729115229634494482),(1505,113808983597131),(1506,14942272563556993196059),(1507,63140763971218915807341201539184787522),(1508,1121529913046393045),(1509,1058460275534569670),(1510,70730683825120790760251596),(1511,136354006221005),(1513,1441184319505956881),(1514,118761685901393),(1515,1630397080533745738),(1518,127007486197935),(1519,14905419600110645796898),(1520,102816485294234),(1521,1666398390298886226),(1522,133605831155925),(1524,1711434386572542011),(1525,1058449279075868826),(1526,117655865073694),(1527,1085463729074946190),(1528,109413152407694),(1529,411078048925814595148352666896638757109794),(1530,4464630028177330602016),(1531,48384350666774),(1532,8670987648019868508330),(1533,8670987648019868377263),(1534,8966176092744169758924),(1535,1121529913046163637),(1536,1040428282691272873),(1537,66498447071048940483936400),(1538,118761685827751),(1540,1040432681274695830),(1542,1040455773166624934),(1544,1058470171944542378),(1545,1666447868322136114),(1546,2089335797133173826439968242941962),(1547,11031603344631304355874),(1548,63779392602162),(1549,86446682307337513307734038),(1550,11437499272096421175334),(1551,125908511481958),(1552,3652689537967054798858),(1553,1044962121573064870),(1554,6369444173129812637842476311650351),(1555,8855495625550381531290),(1556,1089973376687194255),(1557,15503999119),(1560,1089991520709853338),(1563,129207784546474),(1564,12322906976431257542726),(1565,74962256293718160435437736),(1567,13356171447),(1570,1441237646423883806),(1572,96768164479022),(1573,19949416053143706691321866),(1576,3039585),(1577,11812593834),(1579,98967590600734),(1580,100617260753049),(1582,1040445325658235025),(1584,1094503917638443174),(1585,102816753819818),(1586,8375664084311025746090),(1588,842269349196808334),(1589,131955220422673),(1590,1116978479696125980),(1591,1117012564556595289),(1592,9150666051479267893455),(1593,1288061931101593622),(1594,73450877604221746274427030),(1595,8929070911222122463386),(1596,14631010397),(1597,1292580927314640918),(1598,1089950282781990928),(1599,52174349017582079009859655311515041832),(1600,8634112154473641828406),(1601,127007485984943),(1603,96768768680081),(1604,981868287690743863),(1605,96218677321873),(1606,11812593815),(1607,413),(1608,1085466478122246174),(1610,96768768688143),(1611,247616118444883924500303011850),(1612,72543592475266674705686559),(1614,990912328639144093),(1615,13355929156955920621615),(1616,14630494238),(1618,1693419987324821559),(1619,103366957998188231465033759),(1620,129208119345182),(1621,10551893412126692392977),(1622,128104850071694),(1623,517946396499173398),(1624,1179681),(1625,927841582420713487),(1626,9150562451642387767445),(1627,3506207),(1628,1117026313418735794),(1629,14430126223),(1630,1089973376687399062),(1631,120410617364573),(1632,13208386729564038815782),(1634,8523382168583667310797),(1635,8707921672960638042284),(1636,114363102257303),(1637,1080993118353195178),(1638,1116991675178483832),(1639,213862125977699),(1640,13355924648408021327914),(1641,129205167063215),(1642,65889777844154731103141898),(1643,1094492919233421465),(1647,9150675030637351862389),(1648,124806650757288),(1649,8412557571359201657000),(1650,10551803340134145040398),(1651,133057014079605),(1652,7859263338288086687922),(1653,1116992770998689846),(1656,11806974655894640771104),(1657,1099011914909573335),(1659,990912328102273181),(1660,68915671624569631903293594),(1661,1085463728873414798),(1663,157786093256736),(1664,8412557571909225906343),(1665,8412710711340798935190),(1666,127558852731046),(1667,12349530255),(1669,8043618185727237677083),(1670,120410617364555),(1671,1040432681274720431),(1672,120406858768467),(1673,69823878640316744065187990),(1674,1040432681274703918),(1676,111833718681875605451677746),(1677,118209849516198),(1678,9150548929847785488473),(1679,11437499272096421175318),(1680,103371201177185291808202822),(1682,927840490828922958),(1683,11807033231835310555168),(1684,963870386016215063),(1685,8633913996085943459883),(1686,1585317101915709472),(1687,1035926881885814886),(1688,9150620988537844391975),(1689,123615100178952994213257226),(1690,11437373169657520111647),(1691,411077715929231053555777641852316439298066),(1693,8892393620597304860721),(1694,117270269065076169429549090),(1695,127005942538393),(1698,1058466322848464911),(1699,747786514375157185341655736334),(1700,284756435391235138336973930506),(1701,96768768680078),(1703,1666447868389384290),(1704,1950125162796302374),(1705,101167352119471),(1706,1040455771086053551),(1707,127007553347729),(1708,549957784193497929607120731413282958934050),(1709,127008761307311),(1710,1914089222441812010),(1711,13872496542762075299913),(1712,175929981108249),(1713,747804643539490373091471999016),(1715,13893189713),(1716,1053956124741853350),(1717,113811735838895),(1718,122406174417886809864421391),(1719,7870322672225898957079418149060642),(1721,68916852234211894783967389),(1722,123323642009937538569273382),(1723,59485386955573298366970991795922845730),(1724,86441553765684210439553055),(1725,2028404384168196360188290884845583),(1727,1116992773615460380),(1729,34456821090472030252523530),(1730,136354072559709),(1734,66526561099808),(1735,222849156487367541195838472202),(1736,4237277715955412646778460564567175162835099682),(1737,113811266068646),(1738,113811198885937),(1739,3246987262537337356302),(1740,1441218403963764753),(1741,1441182120080048145),(1742,208914994651196),(1743,113260167282749),(1745,136123914096138964260731154650880610000906),(1746,14955417426364607916704153666395979791),(1748,8195034411022887072626795648139296),(1749,11142045110595588571147),(1750,113811198918822),(1752,131955220938833),(1754,66526628208720),(1755,842269349196734606),(1756,136355549724761),(1757,1085496717980688557),(1761,1085492866602901649),(1762,15369650290),(1763,1116992772810154000),(1764,96723215973965194959642656),(1765,1116992767172804638),(1767,119856431865872),(1768,16107405373),(1769,12322780866295170981919),(1770,8634058124470709272606),(1771,12765556771658043711519),(1772,1094503917571203273),(1773,287),(1774,206716307021912),(1775,17044175241230),(1776,8043744286519219970071),(1778,1441283832623333408),(1779,30226576909058900492615714),(1782,1094477526070567053),(1785,65288783476248604570755222),(1786,2069053383902744706180982057000994),(1787,1117010367815032890),(1789,13208332681419566997542),(1790,851283145185796126),(1791,1117005969499996217),(1792,539769061058762446553242501160),(1793,264946977058585738679398121486),(1794,66497783078335928956305556),(1795,4464634533977860276256),(1796,1026919682966642856),(1797,108203104088588605979025455),(1798,1080992565912002603),(1799,927843781712404495),(1800,4026990640),(1801,1245217),(1802,131953476337832),(1803,1080990368231252039),(1804,1117005967486820430),(1806,14315123807346273828881),(1807,136349911810141),(1808,113260167405646),(1809,16107405405),(1810,1117024664487059631),(1812,8670987648569691291822),(1813,31738066224962816346284066),(1815,1445722007014137888),(1817,74962256293718162583183510),(1819,1117012018358452376),(1822,73450656103665879947215002),(1823,11878760480),(1824,96218677297201),(1825,1040450275608486038),(1826,9150553451042148909206),(1827,8523422707028097401039),(1831,12683968544),(1833,131955757875289),(1834,1080972771884908625),(1837,1966113),(1839,8966135553199758074039),(1840,12684034079),(1841,115458788237401),(1842,56825306493165181198278796),(1843,1277985),(1844,13825064993),(1845,15435874337),(1846,16643981345),(1847,203417369329699),(1849,1026938926769234065),(1850,1085468127255675049),(1851,1094475326912929942),(1852,1085497268139065425),(1853,104580717400684026562592794),(1854,190221619183690),(1855,109412029908202684592807978),(1857,1876001),(1858,1085481322938507406),(1859,8966113033551817031834),(1860,71032804604059206840533146),(1861,8670996655768945770638),(1862,73148683042801838890270862),(1863,1053956124741918895),(1864,68915671633582329186009230),(1865,12483526717),(1866,1089990971021189270),(1868,65289853522512868277403784),(1869,65289816399338940839149704),(1871,14497276047),(1872,101167352111254),(1874,1040432130981044273),(1875,1116992767105695774),(1876,14630469665),(1877,15704342561),(1878,1040455772025577647),(1879,6174736416),(1880,26297162157915291007500302),(1881,1040450275608232111),(1882,11437526317883373985814),(1883,1117012564556120094),(1884,6174670880),(1885,15827824379233628250182),(1886,12765664862997775466522),(1887,9150638968851158327395),(1888,12482723873),(1889,132503030800430),(1891,1121521663957368985),(1892,1080966172868272179),(1893,11621840609843316252698),(1894,93469629595694),(1895,1414190210337841178),(1896,10551749296938616569873),(1897,85214298890262),(1898,12684034080),(1899,132503701938349),(1900,47834259308566),(1902,11806974655902626807840),(1903,13208337187768711700553),(1904,343),(1905,311),(1906,7785513020),(1907,391843406298734618),(1908,7674638264415596781713),(1910,8043600154838469697559),(1911,131953543487662),(1913,58830449360938),(1914,359),(1915,2312442300355490579888528234397719),(1916,2312442301262406305528384630046738),(1917,127007485976746),(1918,66524480462880),(1919,14026473504),(1920,3758358557),(1921,17594266632206),(1922,6107562016),(1923,104576031409769848825667615),(1924,7018293144695921571928420030791706),(1925,10552357294983006568462),(1927,1193225992035504769351963476334033625973735442),(1928,15052993573043837698114),(1929,5368971293),(1930,463919145969901590),(1932,2213861508018545573910),(1934,48384350765126),(1935,981897980947316763),(1936,1116994974383554617),(1938,1080983769818849307),(1939,32947139713105627036581922),(1940,7707602883516714553753683089489954),(1941,481939041164943407),(1944,391843406298734606),(1945,409860003831472142),(1946,2028436574840827119644608366379039),(1948,50582836731921),(1949,1058448728514699406),(1950,247725469376651278),(1951,842273747780182166),(1952,26297162157928485549760526),(1953,1085492866602901679),(1954,596756014607177867081553363110),(1955,8080367507011749019670),(1958,1441283832623267872),(1959,119860592615502),(1960,1062978719843836079),(1961,481935193209561105),(1962,8523413677836462317741),(1963,16711598134),(1964,12214796342),(1965,113813212414094),(1966,34456821090474779031592970),(1967,990895282450432033),(1968,1540347076943732806),(1969,136351656124446),(1970,136355549462585),(1971,1441218405171912736),(1972,96723216136065094663987232),(1973,927841588997636144),(1974,131955220144143),(1976,12618036865563303231567),(1977,66498484090639526938230929),(1978,136349642858526),(1979,7342531893376476957884493351698472),(1980,1630361895557537869),(1981,1094492921246458006),(1982,481917599413043247),(1983,8634112156672665083962),(1984,66526292607008),(1985,16617236411973846406574652797659201545),(1986,1085496716705767622),(1987,1837534625711849512),(1988,14905446625006609326090),(1989,14831714336),(1990,85214298890254),(1991,133605361377423),(1992,16107307041),(1993,114907085987872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561603 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c01d8ee710a9 0x3bec118889f0196 0x19c602b8a468463 0xbac66680571489) (w 0x8c2376c67117c2 0x7ac666830b024a 0x15d2377cc530ce2 0x4840088007017e)) (q (w 0x333413682710462 0x1bbc1738dad0ce2 0x4bc118426d8dda 0x314c13682230f52) (w 0x22b2118c8090dda 0x234a136c8cf1506 0x5dc0068ccd17de 0xbac17889d51c82))) (q (q (w 0x322c666457597c2 0x494097830d0f52 0x20241758be10aea 0x3c0a2bac1c9024b) (w 0x20242ba80cb025e 0x19c601e80510f52 0x1bb63d4812f1011 0x19c47c7852b15a5)) (q (w 0x1344184862c8ddf 0xe542658d8f0c6a 0x14740d78ef30716 0x1e437788c9024a) (w 0x1db432580f10196 0x323c4818acb0d8e 0x21f41668f8f003a 0x20244678823117e)))) (q (q (q (w 0x1ea42588671111e 0x2ae2377c0510dda 0x240c32580f10196 0x1ea4338888f1012) (w 0x3c637780510dda 0x24c05181e510a9 0x227c0788f8d1596 0x1443d486ed0dde)) (q (w 0x3c64478809007a 0x223c01e83fb04d9 0x1ea2078c0f10ce2 0x3c602b80f100a2) (w 0x2bda136ce630a25 0x323c35e84b90eda 0x1bb60268f028ce3 0x1bb44408b5110b1))) (q (q (w 0x1c064b387f28ddf 0x1c164028c991195 0x1ca387c1dd0d05 0x18842c247239d5a) (w 0x1d5e2f18a6c8e7f 0xbe416c47598836 0xe4c25e476781ba 0x35c067476b81b6)) (q (w 0x1dd61858ce0819f 0x17de55885f7153d 0x64c12182a118fd 0x1e9e4e0801c8f33) (w 0x1eee2768f4f09dd 0x723e4c9931011 0x170c12c442f885e 0x93e127801c84b3))))) (q (q (q (q (w 0x72128c2510039 0x176c00e45f58bea 0x17762ee801c8bb7 0x14aa292c5250039) (w 0x175c00e452b8b86 0x174e2e9801c8baf 0x10d212bc5c304ad 0x10ac00e44358b86)) (q (w 0x10b6216801c8857 0x72219c5c30865 0x296c00e425384a6 0x1f462e18a4a8f9f) (w 0x72294c5c30a51 0x2c5400e47db9512 0x1f7e53d801c8fbb 0x723f0c5c316a9))) (q (q (w 0x23c400e47e391e6 0x1fa65e4801c8fcb 0x723f7cb4b0039 0x2e7400e480791ae) (w 0x20d6495801c9043 0x7241dcbe50039 0x28fc00e485394ce 0x21ee2e18b7490d3)) (q (w 0x30a2446cbff0039 0x2ff400e48938b86 0x22762e18c76912f 0x72455c5c318f9) (w 0x29d400e48bb9972 0x231e5a0801c917b 0x339a466ccf30039 0x170c66f48d18b86)))) (q (q (q (w 0x235e55f801c91ab 0x7246fc93b0039 0x28dc00e48e1972e 0x1406280801c91d3) (w 0x72478cb570039 0xf4c00e44f189e2 0xdee1bd801c87a7 0x72479cb930039)) (q (w 0x211400e46118c22 0x2426578801c908b 0x2e22490ccd70039 0x2a7c00e492b8b86) (w 0x202e2e1880a9277 0x254a1e7c5c3079d 0x170c74a49418b86 0xe162e1838492a3))) (q (q (w 0x724a9c5c31d19 0x170c580496395f2 0x37e06f801c92cb 0x724b4caff0039) (w 0x38f400e492d925a 0x262653c801c92ff 0x72276c5c309d9 0x170c55c499394fa)) (q (w 0x9ce2e18272932b 0x721bfc5c306fd 0x318400e49979392 0x1d603a801c9337) (w 0x2b0a0f2c1e50039 0x170c3a7499d8b86 0x26ae63a801c8e9f 0x72336c66d0039)))))) (q (q (q (q (q (w 0x247c00e44dd89ba 0x113e2e1844e923f 0x724e0ca730039 0x170c61845f38be6) (w 0x271e743801c9387 0x7207cc0f90039 0x1dec00e49c99bda 0xb7616e801c8ef7)) (q (w 0x10224eccdd90039 0x170c65e44098b86 0x12ce2e184b293bb 0x724efcf7b0039) (w 0x397c00e44a5894a 0x28667c7801c93eb 0x720cec19d0039 0x186400e45898b12))) (q (q (w 0x28b673b801c8c33 0x1eea00ec5f70039 0x50c4f145c38b86 0x1eee20983b28bef) (w 0x28024f1c5bd1315 0x178c3044a37885e 0x28fe154890c947b 0x3572522c73515dd)) (q (w 0x22b2525c93d0a3a 0x35443174a578912 0x281601e8a0494b7 0x21944318e0b107d) (w 0x29962688eae94c7 0x2b7a533c73511d5 0x29be3e984830276 0x1fc2539c3351c6d)))) (q (q (q (w 0x299c42a4a75936e 0x23c13882e894cf 0x112c53780e70216 0x299e2418a668217) (w 0x29e60b48d291e8d 0x42453383c716f5 0x112c085830b011e 0x39c4258cf7193a)) (q (w 0x4b453c8a6514de 0x29bc07384830f66 0x181c31b88508213 0xbc4675813313aa) (w 0xf1c647810d0eba 0x2ebc42a83c1078a 0x23d425084a309d6 0x29bc07384831096))) (q (q (w 0x112c21941098212 0x120c75784d1193a 0x426084813314de 0x46c085c02b1d79) (w 0xda4267863501b6 0xe1c04f891b1d5e 0x112e481843f0c96 0x240c3848d210266)) (q (w 0x2104406884902d2 0x18de42387f10906 0x7b642381ed0fe1 0x1912084c7f10212) (w 0x2cec2bf862903ba 0xac415a860105f2 0x20fc420880d1092 0x3abc647876d10aa))))) (q (q (q (q (w 0x181a532c3710906 0x20fc5c18a650bc6 0x323c3ae86c710aa 0x1c7409988ff0906) (w 0x4243f88483191e 0x9d613a82c891ff 0x652164c2390bb9 0xbe456d4a658e6a)) (q (w 0x29ee41f80f714f3 0x21253ec5250b45 0xf82042c0550816 0x14847794a819cf2) (w 0x2a1610c8d769507 0x1dce15487730c11 0x1c2544c1710511 0x1aa116c22d006a))) (q (q (w 0xfec42887911b86 0x24045c54a939096 0x13243e980cb0fe2 0x120404980f7193a) (w 0x214c4038483085e 0xefc5bd88c6900f 0x1a2480c84b085e 0x29c4004864f028a)) (q (w 0x46c049803d0902 0x19d43f880f70232 0x19b424185130e3a 0x13cc1e483d1118e) (w 0x1f7448080cb01ce 0x1344429842f01ee 0x2a4c47241458fca 0x24c41a08843078e)))) (q (q (q (w 0xd8400484831076 0xd0c50c88c706b6 0x51449688070716 0x51642580f710d2) (w 0x12040558f57095d 0xcec1d1852706ca 0x231c4968145066a 0x209c4f843d1885e)) (q (w 0x132406585251546 0x19d438e8b8a8fcb 0x21c42188251776 0x24c3f28527074a) (w 0x2864496814501ee 0x1fc464e87d30906 0x1f9646383d1085e 0x24dc4128cb30cf5))) (q (q (w 0x29c41a188431546 0x1fc41e887e50902 0x32c496838b01ee 0x10bc5308a190992) (w 0x215439a844087a3 0x149c1d18b7b11ea 0x10bc425848106ca 0x231c241892d028a)) (q (w 0x29d20a2c3d1107e 0x32c0a2809301ee 0xb220a2c42f0992 0x9c53242c98bc2) (w 0x24c3d98119023a 0xf0c4798b7b11ea 0x210440688490982 0x1c9c332867f0da2))))))) (q (q (q (q (q (q (w 0x120c07b884b0a26 0xf0e3f8814509a2 0x1e446598b4d1049 0x1acc08d8a1914c2) (w 0x1fc41e189c70196 0x19fc217884310a2 0x120c07b85130e4e 0x3c2a1e1c14509a2)) (q (w 0x19fc26088f30126 0x3dc42585130e4e 0xf40a284d10906 0x32c08d87f087a3) (w 0xdf401e83d10f9e 0x144c393867f11b2 0x134424180f71096 0x51646383c3028a))) (q (q (w 0x1240c789a10235 0x26d45c686430df6 0x137c1bec09f0dbe 0x2a445688517076e) (w 0x3dc420880d1092 0xf0e0a281690962 0x1784303855d1179 0x23bc23484131276)) (q (w 0xf0c38e8721134a 0x5a43188855135e 0xfdc1be43c3828a 0x21544d78f8115a2) (w 0x3dc420880d1092 0x25f40a281690962 0x10ec7b8437d9206 0x21544d7837d1522)))) (q (q (q (w 0x1c240a2816901ee 0x2e0a1bec90312fa 0x18c41be43d1853e 0x20fc42883c3109a) (w 0xd0421688e886fb 0x1f8c4288aab0ad2 0xd0c1a5884d0a4a 0x5140b4884b06fa)) (q (w 0xf0e1cf8b1a86fb 0x212c5bd88f514cd 0x187c6a78c9c8883 0xe2c55a85851a56) (w 0x13443a98741159a 0x320475781011246 0x29bc24180f7109a 0x212c1e18381109e))) (q (q (w 0x130639d81148787 0xedc26f88ef09ed 0x33ac75781011236 0x212429e863110aa) (w 0x214424180f71082 0x187c77f83c28c3f 0xf0e24180f710a2 0x105e20b844514d9)) (q (w 0x91a222c3711dbd 0x97420f875b05fa 0x1aac53685cd0c0e 0x111436e8ceb11d6) (w 0x21244268c81082e 0x3abc1db8841101a 0x23bc24180f71236 0x26cc080875314ba))))) (q (q (q (q (w 0x105e42788551246 0x212426f8ceb09ed 0x21541db84831082 0x13de20d89bc888b) (w 0x21245cc8ceb0981 0x23fa260c8551082 0xe0420b46b39eae 0x1e441fd88430c3e)) (q (w 0x5a425586b30286 0x7b4537884b0882 0x3d5c24180f71236 0x29bc0a188fe83db) (w 0x111220bc1ed14e6 0xccc37e87390a3a 0x2154477860706e2 0x21041d688491236))) (q (q (w 0x3abc26f81010ea6 0x3dc241891719d6 0x11060f68bcf08be 0x11044278aab10a1) (w 0xccc37e87390a36 0x23bc3a9860706e2 0x40448d884709be 0x33ac22f89171d5e)) (q (w 0x21242418855179e 0x7b41d680f71082 0x2aac30f8c808883 0x245c42381ed0a36) (w 0x111642880f70906 0x213c30f8b731099 0x1d4c52e84410bfa 0x111449187410202)))) (q (q (q (w 0xccc37e8b990e76 0x20941e1884307f2 0x212448d8917108e 0x3dc2418eaf09be) (w 0x110642081ed075a 0x11041d185a707a9 0x210c1fd8791006e 0x13441fa88510786)) (q (w 0x245c757891b108e 0x7b453780f70906 0x3d5c53943c3904a 0x1dc431b444183da) (w 0x3dc48d83f503da 0x10dc18f44458906 0x128c42a8d991bce 0xfec1ff8843088a))) (q (q (w 0x3abc647891b0d8e 0x210440688490906 0x11040a1879101ee 0x3ba2084c10914de) (w 0x21443c8822b0286 0x3dc48d83f507f6 0x3bcc42743ff8906 0xb7c25e88e70b92)) (q (w 0xa401587911086 0x263406e803f0092 0x3ccc01e8923138a 0x26ec42142df81ee) (w 0x2f3c1e18a6f07fe 0xf0e7ab81ed14e6 0xfd420b83ef0c9d 0x1fc4799803d1236)))))) (q (q (q (q (q (w 0xf0c4238109107e 0xffe07b84831eae 0xe2c70e85d90c69 0x134c20b83ff0f22) (w 0x246c1e1884705be 0x42441f8f571d5e 0x203442484830fe2 0x4260f680f71082)) (q (w 0x2a620f6ccad02c5 0x50457742df8716 0xffe4d885168787 0xc7220bc0931485) (w 0x10942d244418552 0x38bc22044258a3e 0x12ae2b08608888b 0x13410281650aad))) (q (q (w 0x25122d2c5370a6a 0x2b6c065861f853e 0x193e38b87fe8c6f 0x1ace29c8535145d) (w 0x2b3c697816d14b5 0x56c29b853500e6 0x1b76425815f02c2 0x18c42568ee30c9d)) (q (w 0x2334343891f0472 0x212c0ad816102be 0x193e29a853b11ae 0x23ac7578315151d) (w 0xb9426483b309a2 0x104c28e88b50b2e 0x4043a98a1f0b9a 0x235446085390a6a)))) (q (q (q (w 0x8e40ad815f02c2 0x22c40c385568767 0x18c429b85350766 0x11b434343b38c9e) (w 0xa5c3e08093015a 0x56c475829f056e 0x4044cf815f02c2 0x2b4534829c8d0f)) (q (w 0x120c68e84970f82 0x57c0ad81610d0e 0x11fc68e46879182 0xb2c47580a90906) (w 0x1a1c1a1871f053e 0x23040af815b02c2 0xb2e32786310766 0x85459585f91495))) (q (q (w 0x2e9457781af060e 0x1824741838f063a 0x23ac47786c70926 0x193c40c8101191e) (w 0x14d47a888b51182 0x12b432788d50a72 0x57c165815b02c2 0xe2c54088848767)) (q (w 0x165c0f486b303c6 0x11fc1a1856d116a 0x120c68e828d0126 0x23ac0b686471302) (w 0x2b3c6978101127a 0x230425683b300e6 0x212c29c85370a6a 0x57c0ad864f0596))))) (q (q (q (q (w 0x1e7a0f1c63102c2 0xb2e10a822b0786 0x17041fa8e831e09 0x78c45185370596) (w 0x18c425642cb8a72 0x5840ad827f0596 0x346c44a42cb82be 0x18c446087590302)) (q (w 0x1eec53643b3853e 0x18c446088d511d6 0xecc0b0815b02be 0x212c4ba8d2f0a3a) (w 0x14d47a888b50596 0x57c0ad85390a6e 0xb2e0f188a302c2 0x221459585a518ad))) (q (q (w 0xc0c4778c1f0c12 0x1a8468e8493060e 0x18bc4758a8f0202 0x57c0b0815b1032) (w 0x1cc45888c109ae 0x3a0c1dc8eb88767 0xc0c47786090eb6 0x2834080848f060e)) (q (w 0x23541d988eb151e 0x21cc40c86311182 0x56c0f188a309ae 0xb2e165816102be) (w 0x2a418a897d04d9 0x10d426b8a8f1206 0x230425682b70f82 0x5840ad833f0c62)))) (q (q (q (w 0x78c16588a302be 0x3ae41d58d6684db 0x22d47418a97110a 0x18c446086dd1ea2) (w 0x371446b82390826 0x228c26b826d123e 0xcf429d853503c6 0x3a0c5c341e38a72)) (q (w 0x1b1c0d7820d042a 0x78c4308c8f1412 0x247c11c82550302 0x212a12ac1e302c2) (w 0x28242d7823918b2 0x13d44518a8f09a2 0x323c3638d610f82 0x3a3c425426d85f2))) (q (q (w 0x173420982431546 0x165c45a851d14da 0x1d4c451826d035e 0x2a3c08084f509a2) (w 0xcf429a825511aa 0x78c43082f90a72 0x23040b0815f02b6 0x104c26642558c62)) (q (w 0x13445368ef31146 0x2354547851d09ea 0x2e1411c80cb0bb6 0x331c45a8a4f0372) (w 0x14ec29a825500e6 0x78c43082f90a72 0x23040b0815f02b6 0x2b3c458415b8c62)))))))) (q (q (q (q (q (q (q (w 0x56e29a853702b6 0x25420afc0af13b9 0x56c45c4161815e 0xb0c251827282b7) (w 0x1bfc40441e3815a 0x9b6515880484ab 0x1452165cee108d5 0x11cc54d433d8a86)) (q (w 0xece09586d6867f 0x4044cf892708d5 0x104c049801f02d2 0xd0219fc0a9067e) (w 0x3d6c2958a9d085a 0x2c2ad8a3302ae 0x104c76c43c382b6 0x13366c98072895b))) (q (q (w 0x55c219833715d5 0x14d6009800b1eb6 0x3a4229bccad0aed 0x14dc30e8d69058a) (w 0x57412b453782b6 0x7364ce8763039a 0xb147028e671bc9 0x2ee30e829f0176)) (q (w 0x306c46587471981 0xb1c06481210286 0x2ec2ae857714c6 0x297429b8073039a) (w 0x18bc080864b0da2 0x114429a840b1206 0x24c21987d1066e 0x55c51980050022)))) (q (q (q (w 0x129c1f984bf0986 0x4c0058f5b0162 0x472002c15b067e 0x1cc4028ddb0732) (w 0x379c75c40b19962 0x22dc3d289d51b36 0x365431786d110a2 0x1c243a08bad09b2)) (q (w 0x4404989031246 0x232c658836707ea 0xd0449a8a2b0162 0x28cc0498005085a) (w 0xfcc1c581571eb6 0x56c19f800b0026 0x10b45158632800b 0x2c60ad800502ae))) (q (q (w 0x1cc64786c71b91 0x55c2df8c8c8177 0x147439f8a6c8193 0x248c38e8741076a) (w 0x27bc06480bb191e 0xfd420980b10866 0x4c1f9838b02ae 0x32c4002833f0016)) (q (w 0x12241ff846a8163 0x32c405880bb919e 0x28cc0b484130126 0x55c1fa800b0026) (w 0x122473640b1800a 0x267438d41cd82d2 0x14740d785d10486 0x73405d83b5156a))))) (q (q (q (q (w 0x1c243a9846b135e 0x323c48181010e3a 0x140588935085a 0x28cc0b484130126) (w 0x130c1c5815707ea 0xcfc005801307e6 0x4c00883c302b6 0xcdc2088156800b)) (q (w 0x2c600284310676 0x1c7405dcdcf0a29 0x32c436b8c8f0082 0x324039815707ea) (w 0x2c600280b10126 0xcf2064c2df07e5 0x55c1f983f50716 0x1fea0e6c00b0026))) (q (q (w 0x4c20980b10192 0x1fea058c0050016 0x4cc0e640c99532 0xe2c06488a909ae) (w 0x2c009841307e6 0x1600280b10a16 0x56c002842b1ce5 0x32605580048163)) (q (w 0x22a4163c4d70399 0x28ac05884130f0e 0x11cc06486a30856 0x13ea058c15b000a) (w 0xa9c4c742df907a 0xb7c3f887ad0fe6 0x3b40a48c0318f2 0xb7e3c38093010e)))) (q (q (q (w 0x7363fd8ca10399 0x3224020821b0de1 0x73416388470f36 0x1a8c1fa82df00e6) (w 0xcfc20980930f0e 0x1f8422684510676 0x1423984770162 0x19ca058c0050156)) (q (w 0x104c0e688a907ea 0x1405887850816 0x2c40648e128163 0x2c40058a328163) (w 0x244a058c00508ee 0x472064c00508ee 0x1cc3d283990262 0x736481864b0126))) (q (q (w 0x9c130807f1639 0x26dc53685d11552 0x3dc4278c810dae 0x4043a9880d1082) (w 0x1632163c9230e82 0x248c3a088cb1476 0x364c10a856685bf 0x1f0a1b3c7c5066f)) (q (w 0xb7c1b3851d066e 0xb1c2958c0d0156 0x104c049800b039a 0x3240088c0d0716) (w 0x10bc19f80b10a56 0x28ac0ab41cd800a 0x56c0028429039a 0x73449a892e839b)))))) (q (q (q (q (q (w 0x56c002842908ee 0x6bc4ce87f2839b 0x1d042e8858d0486 0x40449189db0ea6) (w 0x7343f888031002 0xe2c2618011181a 0x104c217852b0192 0x3260588005067e)) (q (w 0x180414f861d1011 0x5b4705828d0aba 0xe2c1f9805700e6 0x113c4ed8a6d1532) (w 0x1adc3fd88030826 0x7360808a5d0c5e 0x7342158a2b0d45 0x11cc0498801100a))) (q (q (w 0x324058800508ee 0x7360ad833f0fe2 0x11cc351842b04d9 0x3032136c15b000a) (w 0x734136852b180a 0x2c4002847708e6 0xcec1d58912839b 0x32423984770fc2)) (q (w 0x1e1a136c0b1000a 0xf44fd42c78156 0x11dc04982c70dae 0x140e680b10192) (w 0x24d423b83f08163 0x14136842b0162 0x24ca002c00b02b6 0x2c60ad8475093a)))) (q (q (q (w 0x2bf2064c43501bd 0x32206fc15b16f6 0xd02064c33b09d6 0x56c47a41cd82b6) (w 0xb1e0ad893284db 0x2dea0b1c15b02c5 0x56c46c42df82b6 0xcee0ad8b6c866f)) (q (w 0x20d219fc15b094d 0x56c584434182b6 0xf0e0ad897286cf 0x28821ffc15b13c1) (w 0x56c520441182b6 0x10d60ad88968867 0x28aa227c15b08e1 0x56c671445182b6))) (q (q (w 0x11ce0ad8cf888e3 0x340a23ac15b1a01 0x56c68944a782b6 0x13ee0ad88f289b3) (w 0xe22285c15b175d 0x56c744438982b6 0x14de0ad897e8a6b 0x3b1a29cc15b1b85)) (q (w 0x56c342453b82b6 0x15de0ad8d728a87 0x39ca2d2c15b1c11 0x56c7a245af82b6) (w 0x1660ad80588bf3 0x3d0a300c15b1c8d 0x56c745464f82b6 0xb760ad82dc8ce7))))) (q (q (q (q (w 0x79a137c15b04dd 0x56c1c041e782b6 0x18660ad86188703 0x722c4c15b0b11) (w 0x56c0ce401d82b6 0x56e0ad81ec833b 0x10e40408a87084d 0x9c1a58f151db2)) (q (w 0x2e20f6c6d7136e 0x109e1db80b71f06 0x32c2342c9b90639 0x11d459c468783de) (w 0x2bba0aec15d057a 0xca45f14475850a 0x3cac03946b3864e 0x1b7642b8329064a))) (q (q (w 0x1afe35f80051c85 0x1bcc0d78c9507cd 0xc9419189031de6 0x18c443e46f18652) (w 0xf8402e81050e37 0xc8c48186f307ce 0x8541158795064a 0x374c3fa405d8de2)) (q (w 0xc9419189030de6 0x21b402e80730de3 0x308c24a886e80bb 0x1c2435b896102ca) (w 0xc9c19189030c5e 0x1cfe3278c828e3f 0x7ec2ae853f0635 0x25844cc82a90e3e)))) (q (q (q (w 0x1d7435b874110fa 0x248c77986310d8e 0xca41928c8f0c5e 0x14fe039805d0afa) (w 0x14fa38fc6bf10dd 0x17411c82510e7e 0x1cfe16f86be8a7f 0x21f41548e6105cd)) (q (w 0x3bcc0d787f50c62 0x14fe29f83250652 0x15c64185bf13e1 0x120c244871e8b7f) (w 0x1acc4fe875d0c16 0x18c443e82a90bc6 0x1fd229fc53f00ba 0x1d54384866b0146))) (q (q (w 0xc9c19482430ba2 0x1b14168831c8e3f 0x1c6a168c7170266 0x19fc35b82d10552) (w 0x28c335870b0da2 0x14fc42b87f505a3 0xf438888708eab 0x100c7ad8133198a)) (q (w 0xd7c193832504da 0x183443e47638d7e 0x19e43188b2b11de 0x1cc43ca823b043a) (w 0xf402a8f3d1702 0x1b7429e832b1022 0x1edc15386bf0906 0x215c3aa886f0ec6))))))) (q (q (q (q (q (q (w 0x1f5a11dc05d0a7e 0x52406580d11806 0x115c1fa840b122a 0xb1c7ad83f108a6) (w 0x1afc241835f0476 0x1d8c3db812b012e 0x14fc42b875510de 0x195202ec7f500ba)) (q (w 0x24ec4cb81c50daa 0x215a0a4c42f0a4a 0x21c211dcedd1706 0x27f435981491cfa) (w 0xaa411d86c7130e 0xc9c192863110fa 0x2e1a0a4c05d10ee 0xcae17c8b830f32))) (q (q (w 0x83c42b8f670e35 0x10c36887950456 0x19ac7a0870b007a 0x4cc0a4886f0146) (w 0x17443b83270646 0x1afc168886e8293 0x14945bc8434841f 0x115e5d1838885a3)) (q (w 0x21bc438835f074a 0xb44121871f0062 0x21dc1938329041e 0x52443681f900ba) (w 0xc466988568063 0x8ea0a4c05d10ee 0x1e9c15486b313fe 0x72431885b910fa)))) (q (q (q (w 0x1e54097805d10ee 0x215a0a4c1490456 0x374a018c1490062 0xc946eb41498e4a) (w 0x49c3eb420f864e 0xd54437833b1e82 0x113422883891322 0x19cc52984cb007a)) (q (w 0x21dc1938323074a 0x2aac30c412780ba 0xc8c0a4423b8a4a 0xd7c22b4149864a) (w 0x3ac2226c3a50d7e 0x21bc05183631a8a 0x21b409380cb089a 0x21dc19383230292))) (q (q (w 0x49e018882900ba 0x115e193832303e1 0x384c29fc4d7026d 0x120c193832504da) (w 0x21bc1af86bf1f0a 0x21c402e887708ae 0x524436405d824e 0xc4414805d024f)) (q (w 0xca43ab40318fea 0xc9473e405d864e 0x231c4384149864e 0xc9c19284831532) (w 0x14e41fd879488af 0x21b45f085c10a0a 0xdec3ee85930b1e 0x13a41e987cf14a6))))) (q (q (q (q (w 0x327407384d10676 0xdee21783250646 0x215c17c87490fe9 0xc9454c887106f6) (w 0x115c1dd87d7064e 0x10bc252437b8c62 0x149c54c887108af 0x18c4193832506f6)) (q (w 0x21bc2448f1c894b 0x21f4154805d094a 0xc419383230c62 0x1fd4482820e8063) (w 0xc9c191849480bb 0x1afc41d8600841f 0xd8416344958a4a 0x15c1b342c780ae))) (q (q (w 0xc60188878894b 0x21f43db82b706f5 0x231c1d182df04da 0x1aa1bdc92d10f2) (w 0xf041e387950a72 0xea443486e70012 0x149c241848110da 0x28a446380af0072)) (q (w 0x1fd401888411432 0x1324065892d10f2 0x3a2035c37b085e 0x13ec3ef84a709d6) (w 0xc44208a61015e 0x21e2035c06b085e 0x3b84107437b8c62 0x21f2035c06b10de)))) (q (q (q (w 0xcf2035c06b06f6 0x842107c327064a 0xc9454c42298452 0x1ae0358871064e) (w 0x1ac19383290735 0x251a1bdc239067b 0xcf4080823914ba 0x3b64057886e867b)) (q (w 0x21041cdc3270646 0x21d419e80930062 0xc442083290646 0x1e5420588788653) (w 0x1fd401e804105fe 0xd541c48878867b 0x32c265850b09d2 0xcf4672811b0fae))) (q (q (w 0x1fd40998cb70c96 0x17443883a50652 0x1763fa812710ae 0xcf635f83371321) (w 0x11341c2405f80be 0xec5bf818713d2 0x2104378886d003e 0x174194806b0062)) (q (w 0xd5454c887086ab 0x21b21aac327064a 0x21bc33f86a31776 0x184c38c848307ea) (w 0x135c0a48137041e 0x1ac19383250646 0xd5404987f50266 0xc9419189ca826f)))))) (q (q (q (q (q (w 0x24a20a4c7f50266 0x4dc43883a500be 0x24c0a4886d000a 0xc4420805d06aa) (w 0x2c0c420405d8652 0x17429583290062 0x1763fa812700d6 0x2bc306829f1811)) (q (w 0x1afc61184830aba 0x284408e405f8306 0x1ae368867f0642 0x174414837b1359) (w 0x17601888410652 0x210402e80930735 0x36c08d40318062 0xc4699405d8092))) (q (q (w 0x4de0bc8228824f 0x32b40ad830b0a6d 0x56e3ba85368293 0x2b6a107cb6902c5) (w 0x68c0d480670f0e 0x20840b1829f057e 0x3fc185830d09ba 0x19e46f82f101fa)) (q (w 0x183430585e71655 0xe941e58bb481fb 0x86432240ff966a 0x1c0c26441a9842e) (w 0x12fc25342298852 0x31a45f081628647 0x1f3a192c1c91e76 0x102c3c24327874a)))) (q (q (q (w 0x11ec2298e448653 0xdee550811886ab 0x3d721c2cc9708d5 0x2efc1478d35004e) (w 0xc433f86b70d8a 0xea624189168737 0x245a1e0c2a714f1 0x1be40b443c7935e)) (q (w 0x211a1e5c34306be 0x114e29f88ad147e 0x114c0908b471961 0xd042d387ef0716) (w 0x10bc30a87e30aba 0x12040c380070826 0x120c21a87e3098a 0x24741b28c2b13b2))) (q (q (w 0x3d9c43340078a4a 0x12021a0c85111a6 0x24741b285550bae 0x323c3638d2688a7) (w 0x11d44248a0a894f 0x141c02682050296 0xc449e86490c5e 0x1bb40168b9e897f)) (q (w 0xb408d44e98062 0x20145cf8d6d040e 0x1ec12f8bb917be 0x19243258839051a) (w 0x240c25381050c8e 0x7e43a38101127a 0x234c428881f116e 0xf0a282c0311eca))))) (q (q (q (q (w 0x2efc049816900a6 0x240c32588510dae 0x2e7c12f863c8a73 0x7fc023828d0512) (w 0x85c52a82190a72 0x40425381050c8e 0x234c428881f116e 0x14e601885051eca)) (q (w 0x5a429fc0930785 0x2bbc0ff839a8aab 0x163e05186d70c5e 0x169e0188bc50231) (w 0x121c01380d71661 0xe1c36b89b71db2 0x181a2dcc0310836 0x151e2af854706d6))) (q (q (w 0xf82107c15d041d 0x206a1f0c4b70a12 0x18060a581511bf6 0x3e02309c61f15b5) (w 0x2e7c267461987f6 0x3abc32583f900ba 0x187e01889031236 0x1b1401e80cb0649)) (q (w 0x269c08c4655977e 0xd94262466b8516 0x297a351c0070022 0x4ac56e46b393f2) (w 0x1b5644588050f8e 0x524065812b0231 0x156436a80731b6e 0x4a41cb87a50fce)))) (q (q (q (w 0x1f1c4b4885106ca 0x1acc6ed888b100a 0x24c00580ab0022 0x4a635183651152) (w 0x232c45483911531 0x4a424084130d46 0x4c429c412b86ca 0x29545c041318f4a)) (q (w 0x201409884a30f8e 0x16bc01e805700e6 0x10ac095888b0786 0x2144094891d0902) (w 0x1c32094c96906ca 0x193418f831d0326 0x1b441a0412b8da2 0x52639e85628263))) (q (q (w 0x39921a0c0a31215 0xf7448d4397806e 0x1b5c72985af97ee 0x4cc44d87c70132) (w 0x60c1f481ce8d67 0xf3454543e99d5a 0x35ec55d43cd8ce6 0xc449e86491436)) (q (w 0x1b7628e88ca8dab 0x1ace40286b31115 0x2d22378c76f18e5 0x12a431747038826) (w 0x110446d8bbe8e1b 0x1c6e24186f88e33 0x1c7e018806100e5 0x219c79282430cd5))))))))) (q (q (q (q (q (q (q (q (w 0x1d5601e8f328e4b 0x1d8e33a871d12f5 0x2144099876f8d8a 0x1d8c08c47759b72) (w 0x17401f84008ec7 0x133c36c8b9f0dee 0x1e0201fc03109a6 0xc40f044d38062)) (q (w 0x18ee018863a83c3 0x1902000c0310001 0xc432146418062 0x1b66018896c8c87) (w 0x26d2199c0310665 0xc436f46f78062 0x18d601886348dbf 0x2f1a31cc0310c71))) (q (q (w 0xc42f847818062 0x1e160188bc48be3 0x312a3c3c0311719 0xc460a47958062) (w 0x1d6e018875a8f3f 0x2c9a0a9c03102a5 0xc45cc47a78062 0x1eee0188d368f6f)) (q (w 0x15fa281c0310a05 0xc46b6457f8062 0x1f160188b9e8f83 0x1382196c0310659) (w 0xc46c844e18062 0x1f460188d8e8f9f 0x360a313c0310c4d 0xc46d247d78062)))) (q (q (q (w 0x38601880e08fc3 0x12423f2c0311415 0xc422344918062 0x1fbe01888f6888f) (w 0x368a3fac0311e1d 0xc40ca47ff8062 0x201e0188f34832b 0x3c4224cc0310931)) (q (w 0xc402748118062 0x3d601880f4809f 0x182207c031081d 0xc40cc40618062) (w 0x160601885808333 0x1ba40cc0311639 0xc42bd406f8062 0x1036018840c8af7))) (q (q (w 0xc0221bc031086d 0xc46f343018062 0x1aee01886ba904b 0x47a267c031099d) (w 0xc428c411f8062 0x112e018844a8a33 0x109a0f6c03103d9 0x64c34040318062)) (q (w 0x1a9414644278b42 0x1d1c4af862e8d4b 0x264a413c85100e6 0x9c08c406780ce) (w 0x19fc33281950e62 0x144c51187270da2 0x134406f88510f8e 0xefc04980af0156))))) (q (q (q (q (w 0x207c45b84fb0992 0x4cc4638483085e 0x2dc079851281bf 0x19e433a86610e3a) (w 0xa9c04b88dd0246 0x2bc14e40f38266 0x3d941dd412384a6 0x1f9c07987c70cda)) (q (w 0x120c06f80cb01ce 0x29840918851118e 0x84206fc805085e 0x141a079c073042a) (w 0x20144d48bb90f8a 0x2edc1ed893700e6 0xe4426b8f051196 0x22dc48b83e10726))) (q (q (w 0x222c72d88a9103e 0x240c21f86f3118a 0x18bc36889231366 0x270400a885101be) (w 0x104c1b081291d3e 0x37c23f847b0686 0xe4e1ed811a8247 0x396c06f89171151)) (q (w 0x1ca091c1230906 0xb1c03943e18a72 0x209c04389fa858f 0x2c09487c7054e) (w 0x24c06f80ab0026 0xf5c03a88510246 0x2464164890a8017 0x4644768ada81bf)))) (q (q (q (w 0x24c48582391cb6 0x240c32588050246 0xb2605581228253 0x4a416482a70f8d) (w 0x3db41d9412990a2 0x2b403987c7100a 0x24c00581290416 0x61c43d400b8246)) (q (w 0x4a6169831e8247 0x192c36886a10236 0x2562164c9030c5e 0xb4e039878b0436) (w 0xece0518c7b0d89 0x213c4328f67119d 0x2efc1fa8cfe8cc3 0x3c4c3e643cd879a))) (q (q (w 0x209e05188508e63 0x2caa414c245051d 0x2bbc1fc826b03b2 0x3e0448c890d0e92) (w 0x10bc264426b8266 0x91431a86f6906b 0x2d1a41cc28b1426 0x75c3ca483b8032)) (q (w 0x16161c88cd10b0a 0x18ba3cacef51981 0x6bc56b483d8fca 0xda41db8c969083) (w 0x182c2e3828a9097 0x16bc36b48578552 0x21860e98bc08b5f 0xad431e48698326)))))) (q (q (q (q (q (w 0x2e944ea8aef060e 0x2d32436cc8f0d8e 0x2bc1b3486f80a2 0xb5c01682d886cf) (w 0x1af414189b690e3 0x1c94564855490e7 0x1c9679288670486 0x25f42358d110a25)) (q (w 0x21d636386cf134a 0x145c1b984d5088d 0x25f405c80b70a26 0x19ac01386b50cc6) (w 0x25c096893f0516 0x145c06d803086e7 0x192c4be81190a26 0xc604b812d0cc6))) (q (q (w 0x36c26a85c7129d 0x1a9c31a83330496 0x112404486570cb2 0x2e405b837700ee) (w 0x1f5a03bc261025a 0x36c26a83711072 0x1c9c08c85130a2e 0x1dc32f86650cea)) (q (w 0x1ad450a860d04c2 0x25c1b980310eca 0x18f2018c497025a 0x149447440778c6a) (w 0x3d8c47585028113 0x1be437987090fda 0xd2c244878f1206 0xc2403789d4816f)))) (q (q (q (w 0x2e61a5882a80df 0x4b635f8a730701 0x30221b9cec910a1 0x25bc22041138226) (w 0x2cac30443779492 0xf8c1d88eb8888f 0xec648186f307ee 0x34521f1c0d70c69)) (q (w 0x22a2224c21517be 0xfc27f44978b22 0x29a01fc9b70236 0x1743a680a78c72) (w 0x187c24786f689ab 0x240c325805d0f8a 0xfdc1fc803e89ff 0xfe481843f0c96))) (q (q (w 0xbcc17a818b0d01 0x140e220810512c2 0x156a2c8c6ed00e5 0x9da2e3c18706ca) (w 0x1ca13bc0ab0032 0x14cc31e461f9c4a 0x6c40db85cd0c6a 0x1b8a0d8c14d0486)) (q (w 0x75c34146578c72 0x1966055875e83af 0x198e74d8e9908f5 0x2c61e180b10d7d) (w 0x13c2332c3590399 0x2e44136466b84da 0x9b235ac4f1085e 0x24b47098cb11076))))) (q (q (q (q (w 0x1b8e50c88c70242 0x1b8c19d84a11c25 0xcea371ce67118e 0x1d7e7098e670672) (w 0x130c6a3852916f9 0xf465d887b0ab2 0x2ac039800f001a 0x39c371862f0d42)) (q (w 0x1c4034821500a2 0x484733826d006e 0x1b8e6588e130032 0xf5437185b51315) (w 0x128c3af8cbb0986 0x9b401b806900e2 0x384c00c81211cce 0x8bc72d43d59962))) (q (q (w 0x43404581eb02c6 0xdc03883d50bee 0x399c3af812104da 0xf567098cb10032) (w 0x4340d181eb02c5 0xd6c4bc45b580e2 0xdc01a81cd02c6 0xd6c74f806886b7)) (q (w 0x9dc06080c7011a 0x32c4055801907aa 0xf560908e131cce 0x384c65881211615) (w 0x304046835a8bef 0x32c400c8277018e 0x4842fb8e130156 0x2ac00c866284ef)))) (q (q (q (w 0x48413b81350272 0xf44d48e6a826b 0x32c40288073042a 0x196413a81108273) (w 0x8bc0b1808b00c6 0x1c425180ab045a 0x9b401b81210032 0x44609a8cb11cce)) (q (w 0x137414d80ed0b69 0x278c2ac813901ee 0x3c00684a30156 0x44477783d51282) (w 0x1c40298cbb0192 0x48400c806900a2 0x32c4733826d006e 0x384a028ce13026a))) (q (q (w 0x1692034ccb10032 0x1c610882130346 0x30404685431cb5 0x399c03480510242) (w 0x1a670980ab1962 0x12742a184a30c65 0x14470980691962 0x1a624186be80a3)) (q (w 0x11e2046c2f9151d 0x32c4a440c1800a 0x3b62f18aae8193 0x39b2088c6450dbd) (w 0x136c139408d811a 0x8ac03941358586 0x84e2688a8e8273 0x4be6e3812f1ec5))))))) (q (q (q (q (q (q (w 0x8be23f844f0901 0xeaa139c03b1d1d 0xd8c20242758986 0x2d8c25c42779aae) (w 0x1bac1ce435b936e 0xda428b439d8c76 0x138c2bf881108da 0x101606b89b687ab)) (q (w 0x113e016802f1de5 0x2f7a25cc243051d 0x89403944db8f0a 0x70e0e18072844b) (w 0x1ca032c06500e5 0xbe430944dd98d2 0x16d64ad80728ab3 0x17de40b81ed1149))) (q (q (w 0x2b6a24fc49f00e5 0xadc75789190c46 0x198e06e87628cb3 0x1ca32ac65500e5) (w 0xc94039438f871e 0x56c1868536864b 0x1b8e76e87f282b7 0x233c4048345111d)) (q (w 0x215c23546eb915a 0x1d7e4778647133e 0x3aea3b1ca7d00e5 0xe12225ccb70896) (w 0x1c241b48027076e 0x2fdc4db86d71d5e 0x205c450891b1206 0x204c4254385870e)))) (q (q (q (w 0x16bc757891b1106 0x11ac4db86d7004e 0x17ca1c3c9030e12 0xe1c23643b7885a) (w 0x133a2f9c9030e12 0x20c41b484f70da6 0x240c757891b0e12 0x1fdc3c187fa89ef)) (q (w 0x1bda369c7f91002 0x137c1fc818f0df6 0x246c4cf898106f2 0x1d96080893d1d5e) (w 0x12408d802f0171 0xde41fc8f711a92 0x246c33f899f1302 0x18bc080893d1d5e))) (q (q (w 0x190434943798696 0x1e620b8c1710f07 0xb146f947998626 0x20ae0658d96858b) (w 0x18d40aa82f514fd 0x1c9c3688d990c82 0x1b9c28b80d501b2 0x2034424879107f6)) (q (w 0x259461d46e79086 0x18344878c1c9063 0x203c1bc48398aba 0x21ac42c885b10be) (w 0x12e605184b89077 0x2174425cdf7122d 0x216e244897a90af 0x20ee0b4883b0fe5))))) (q (q (q (q (w 0x2b9c408809f0c85 0x1e5a27bc4f70b72 0x19045ef487780c2 0x323c363832a90f3) (w 0x211a195c923131a 0x1b8a1a2c84f068a 0x42c79946e39ece 0x10fc41f8d0b09ee)) (q (w 0x248c3a88e6f1206 0x28c2dc410b8836 0x1d442048e6f0216 0x42e0b4841b1246) (w 0x302243ec6c51e11 0x2874427488580e2 0x215244acef315de 0x1b9e41f89af0dce))) (q (q (w 0x194424483870df1 0x192c37380a3177e 0x1fca1c3c1691206 0x20bc3d448979d4e) (w 0x2efa417c86b1012 0xe1c5d288550ca2 0x18bc36889030c96 0x1ea21c3c89702d2)) (q (w 0x192c404888f1956 0xf92451c9031f02 0x1194404888f0ca2 0x228c48d8f810de6) (w 0xdf442143e59206 0x12242d7437d8146 0x23240f6888e9147 0x22c62f984891046)))) (q (q (q (w 0x18bc095c2170255 0x22e659d81b9116b 0x148e29186430e5d 0x34d2460cba51771) (w 0x377445f48c78632 0x60c0898884919b 0x3ae41ed84ba8227 0xf45a68650910b)) (q (w 0x24c01e811291ab 0x240c32589b70236 0x2c5c056887a8227 0x374435885709ae) (w 0x2e0a46bc1130306 0x235c42e8b3b1d4a 0x13fa46bc62f0da2 0x217c435883f15a2))) (q (q (w 0x2366481897d1a5a 0x2b44223c307088d 0x11042f18ba515de 0x342c4078f2110d6) (w 0x1b44481897d01ba 0x236e647875d0c5e 0x192c08d84d71109 0x14f446d88859206)) (q (w 0x236e46b8923138a 0xfec25ac4830969 0x32bc28180fd1bc2 0x2b44121844103b2) (w 0x22b442388070552 0x236c40b88a110ba 0x1bcc325853d11ae 0x1adc368890312fa)))))) (q (q (q (q (q (w 0x7e4647875d0c5e 0x1d64767842481fb 0x3c1c25e838d01da 0x3b04736841b01ba) (w 0x3f402881691d52 0x26cc4e2898d0a7a 0x123c36f40fd9246 0x245c18289b9071b)) (q (w 0x2b443f2821909ae 0x253442f886b1a5a 0x196c481897d0c96 0x1a8407e8073009a) (w 0x147c3ac43058c5e 0x3c1c3b586430e5e 0x3b04736841b019e 0x14f4182805102d2))) (q (q (w 0x1c243258923138a 0x1cc026865b1206 0xc1631786a101fa 0x1794179877302e5) (w 0x1b7c5dc868f0ac6 0x190c31a86390e7a 0x19046ac44258432 0x286c16ac20705aa)) (q (w 0x35410c8217084a 0xec4376812901b2 0x3aa442e88ad15a2 0x13432d83051142) (w 0x1b4435080fd00e6 0x240c317875112fa 0x116a07ec53d1246 0x12f607e83058a4a)))) (q (q (q (w 0x2a4427c8b43152d 0x25ec42f886b10ca 0x37406b8d2d09ae 0x3f425e88850a07) (w 0x240c4be8923138a 0x245c0038df6897b 0x141c6bc85030126 0x25f425e80730dda)) (q (w 0x12f607e89030c96 0x377c3bc83db0f1d 0x271406e80f70146 0x1440b48e6d1246) (w 0x83417c88408a07 0x32c411585030306 0x8e4422420d81ba 0x3aac29285038ece))) (q (q (w 0x2634106807308ce 0x5a476080dd1246 0x3f607e84bd00a2 0x211c106c7b70891) (w 0x2d6c5688ba5053e 0x25f436887490882 0x240c3178b3b05f2 0x2284754885d115a)) (q (w 0x16aa07ec0fd102e 0xbe45244449815e 0x21245b3446790aa 0x158e04985aa897b) (w 0x41c3b3829f0919 0x12363a68677131a 0x12321bbc2f906ed 0x123606e82f90ac6))))) (q (q (q (q (w 0x24c051800702d1 0x31bc15b88328ac7 0x12cc2d5c8ad0f7a 0x14fa2f2c85d05f2) (w 0x39bc27b453f807a 0xf0c0b484090836 0x1d44049803d008e 0x14f449189071e66)) (q (w 0x1bbc03944f781ba 0x1bbe07e8f1f0226 0x21ac48b805f1bed 0x323c3ae811301ba) (w 0x123c0ef87a680bf 0x13f46ce836f0772 0x21ac2f18f05122e 0x26cc02f807309ee))) (q (q (w 0x15f437780fd1246 0x303406e884a80bf 0x5a20efc1830226 0x216c26b8eaf00d2) (w 0x77c03984f710d6 0x1bbc07e890312fa 0x210a02fc05f0a56 0x1a642c888f1ece)) (q (w 0x77e4358f2111d5 0x77c483853f1e65 0x1a408586bf0906 0x14f402f862f0da2) (w 0x1234039405f81fa 0x37fc56d410b96a2 0x3f442c82f90216 0x14fe2928b0289ef)))) (q (q (q (w 0x1e4c0cc872712f5 0x120c74780730652 0x14fc407885f0d7e 0x25ea377c05f09ee) (w 0x1bbc425473d9bee 0xf142e046ef8216 0x8542ae84510712 0xc84306849d04da)) (q (w 0xc436888ef0f6a 0x25ec1dd87270e42 0x3c84407885f0906 0x2ada018c86b107e) (w 0xf438884130156 0x26441f88a730716 0xe261af86bf179a 0x1cd455b8093020d))) (q (q (w 0x100c228826d0856 0xc435f82d10712 0x13dc02f86bf06be 0x65c31f40318dde) (w 0xc1c1908717194a 0x17bc36886b711de 0x1c9c390844501ae 0x1cf426b876f1c0e)) (q (w 0x203c42f81691bee 0x17c41f8f2110d6 0x2b1c0b4405f8dde 0x2f2a018c03100be) (w 0x2c4136849d00b2 0x16635f835f0b56 0xbe4419829f1a7d 0x1640b48a570b56)))))))) (q (q (q (q (q (q (w 0x16642e82f9115a 0x8fc02fc32d1771 0x229c5278b3b170a 0x205c2f2807300b2) (w 0x16642e82f91142 0x220402c853f1d1d 0x41c45c8072820f 0xbe402c853f114e)) (q (w 0x3f444088a104fe 0x20e202cc03110ba 0x30345d0848302ca 0xaa453c41078d7e) (w 0x21744568059108e 0x102c6ab40318062 0x3f47348cb100b3 0x8ac04240318062))) (q (q (w 0x3742468590810b 0xb4604989ac81fb 0x1ca07ec0fd1115 0x22a21c4c6ed0226) (w 0x3f6018886701fa 0x374481843f1109 0x223c1bb8842878b 0x3f443380dd078a)) (q (w 0x3f601888a90062 0x42c201c03110cd 0x120c35f8df68217 0x123605783c2888b) (w 0x42e018810b1151 0x219c7b287550e49 0x42c07e803110a2 0x3f609980311152)))) (q (q (q (w 0xe24098c1310c5d 0x1276018888b1e4a 0x92427bc6410d55 0x15602a82768a7f) (w 0x1433180071b71 0xc442888e90ac6 0x3f4292810b093a 0x15c4f340078806)) (q (w 0x1cc35f835f00aa 0x1dd40b440558a72 0x42c24e803100aa 0x22a420180dd000e) (w 0x1a42003c1330062 0xe240218f391666 0x240c37988590f26 0x10e0c1887a8063))) (q (q (w 0x8442de8c3f12b9 0x1b5c035803d053e 0x18bc0c180430126 0x35421282d480ab) (w 0x18bc350865b01b2 0xec437682170432 0x1e5c3d4879d15a2 0x1cc02282c90436)) (q (w 0x1c743a8803100aa 0x15f429e8c8f1246 0x138c28a4055800e 0x1244207406b87ee) (w 0x1ac157864501fb 0x5cc5ef86cc8217 0x103a108c2b3055e 0x1b3c4be806b023e))))) (q (q (q (q (w 0x190434782111706 0x47e17c81270c72 0x8fc108c10b0571 0xc84223831c855f) (w 0x2dac14f85e3174a 0xb56407853d0456 0x1f5474984e7151d 0x1a0c3db8a0c8807)) (q (w 0x86410b8ba517be 0x1cc70787e50762 0x21644358ad105aa 0x1b442be885f101e) (w 0x323c3ae871d0c5e 0x8ac1e88b6a85ab 0x8fc68c8bb68457 0x2e0c08f82b90bd6))) (q (q (w 0x1341648219042e 0x35411580730a0e 0x223c1c480cb01b2 0x9fc29e88bf1046) (w 0x323c3b6862f0da2 0x8aa24ec9230ea2 0x7f456b422b8da2 0xcb44608b3a8a73)) (q (w 0x164602688831026 0x178c5d28f29151d 0x4a410c821705f2 0x1a8436885910cb6) (w 0x1646647876d0c5e 0x46c17c85391675 0x127411580730b22 0x154317867f05aa)))) (q (q (q (w 0x1ce202ac57d000e 0x2e94793422b8a3e 0x26cc36386290c56 0x209216ac6770cea) (w 0x1d2479c8493043e 0x203c42f81df020a 0x1276790883f10d6 0x2cac28a88f90c11)) (q (w 0x23f42498303104a 0x1e4c24e88588a73 0x1f142bd449d80aa 0x1b0431e864b0af7) (w 0x87c10e87990542 0x179632086988b57 0x3542d58971037e 0x90c10e882f01b2))) (q (q (w 0x208c42a87a90ca2 0x1bcc25a41bf917e 0x18bc481891b0cfe 0x35643588a88896b) (w 0x12d41c345ab8d26 0xac4419438787f6 0x24c48e86e7135e 0x87410f82d51956)) (q (w 0x15f440681090f22 0x178c24e82f900aa 0x74c3db85aa843b 0x14bc0cb8375029a) (w 0x1dcc4b888331406 0x178c10e82430552 0x2cec0df853d05f2 0x6fe2be8055093a)))))) (q (q (q (q (q (w 0x6fc441832b1085 0x6fe24e80550afa 0x22fc41180610f51 0x87e2c886ec843b) (w 0x87c441881310ed 0x15f424e81bf043a 0x876082886a837f 0x1d742498303088d)) (q (w 0x203c64781df15b6 0x111e43585e31e42 0x15429e883f043a 0x22fc2be832a843b) (w 0x13a46b7449d90aa 0x2b6c50482850d42 0xbe424e85070c5e 0x208c44788550486))) (q (q (w 0x1bf4115449d917e 0x1edc19984890e5a 0x1ac56884df0982 0x26cc477897d0d86) (w 0x1b2436586cf13fa 0x8ae2f188490d8e 0x64c34081dd1dc9 0x8ac5d28b871706)) (q (w 0x212440682f90bc6 0x8ae2be84b10a7a 0x124c29786430afd 0x280c06c80d5029a) (w 0xddc4b888330ee6 0x90c15482f90bc6 0x12742be821f0456 0x1540df805b043a)))) (q (q (q (w 0x138c64b41bf800e 0x280c06c8a1f0926 0xbe41bb89fd1066 0x37fc27686c70486) (w 0x220c40980691086 0x15410e849d037e 0xac410640558c66 0x3abc1fc87e5053e)) (q (w 0x14f47c0862f04d6 0x8360b98daa837f 0xc140398e0f037d 0x876435880f10be) (w 0x37dc10e8f2104d5 0x1c29e823b02d2 0x219c435880f00aa 0x7340c38350843b))) (q (q (w 0x8ae2928aab0fb6 0x8ae11580cb0711 0x196c135832d1a79 0x85c3ae86a1119a) (w 0xb24647862f0432 0xcce244804d0dda 0x8ae02a822b000d 0x1c743c3806b1021)) (q (w 0xdde2d78c8f136e 0xdf445188bf1046 0x1c11d81690456 0x876319821d00aa) (w 0x2b6c19682b11771 0x8ae02686ed0592 0x63a182c30500e5 0x2f7c37d87b706d2))))) (q (q (q (q (w 0xac438484df1772 0x1d2465b8b3b16b6 0xdf624482f91f02 0x12c44418813111e) (w 0x1c11d8169060a 0x15410e888b10b2 0x186c06589c280ab 0x87603983a50f52)) (q (w 0xfac49389a30f95 0x8742058c5d05fe 0x11340b483a50b7e 0x2ed210ec86b05f2) (w 0x15743d8423b8816 0x178c5da83f513d2 0x87422681690912 0x20aa10ec055000e))) (q (q (w 0x14d4182c03d07ea 0x12344c884830942 0xe9409686bf06be 0x127610e88d2825b) (w 0x2ed4182c30512a5 0x5a424483a51386 0x874712849d025a 0x119a096c00700aa)) (q (w 0x1fac28580cb1d96 0x90c0b480a30de2 0x4b44358855089a 0x15400383a5017a) (w 0x181433c8b36817b 0x11340b480a30ebe 0x8761d28445107e 0x127617c848912ed)))) (q (w 0x132a29ac3a517b9 0x12242688bb5060a 0x14d42268169093a 0x1c1d2812d043a) (w 0x1d7a05ec0bd00aa 0x2f741f0421d8146 0x15409680bd074a 0xbd800e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(1,1277980),(2,14161666199),(3,1117019715812147231),(5,131955825270898),(14,9150643533480057020530),(15,16711803063),(16,13893034017),(18,66196436616743308373516302),(24,4685778898447285587678943852625951),(25,190229135450138),(28,118211594543287),(29,117661637238967),(31,19109680905698101652654307808546906138),(33,8523233532201562980467),(34,113259361722383),(39,23575750736072334194630666),(40,1761313),(42,74962071826266428423798815),(44,132506654990481),(46,10551947481160811274251),(47,247605841431597456648491491355),(48,3689560502618242146321),(49,55315034689386229911437448),(50,1085470326815825966),(51,842273747042017394),(52,96723216082074683948253216),(53,193519348719648),(55,450378656582443034),(56,833264898855452814),(57,1425454),(58,102816619053134),(59,30225064149929771279728650),(66,132505044115601),(67,129205167054999),(68,8671010161618616500338),(70,1116955935680978977),(72,103371644007166285533864018),(77,117659959230487),(83,25993897523210070901538826),(88,1040449725315358862),(90,8892371075658583056529),(91,5030488228453720608040050741600311),(92,463918595677175822),(93,12987489691780497276944),(94,74962071826255428542791711),(96,972895730905170071),(97,75264635128894884081279129),(100,698121168120897578),(103,856757880895007686586643243027),(111,63473070155292609173970966),(112,2170445636063934488356869393055761),(114,282277532887434866873424109578),(118,1711434386572673083),(120,1116995523670302840),(121,91268994965550),(122,3166841946426044148029137236295895989476368410),(123,12214255649),(124,70729097265501268822294642),(125,100063678767134),(126,123323420558923465891250201),(127,1080993118353580239),(128,420),(129,9731956782),(130,66524144861216),(131,4685796232328693161147684136353847),(132,119309226369078),(133,7139655792371633129678117485674521),(136,247613398103517349159771635746),(137,8523220016995036815386),(138,113652309244507546731610184),(140,1288047087694594070),(141,1288047087694594062),(142,1288047087694561294),(143,76334596774162143097303294291166861748482557996023818),(145,1040433780786118771),(146,9150427329908933083256),(147,15089589791725851959306),(148,792372901218956279758641651726),(149,71946777714159531832676183560560132128),(151,1116992772810154017),(152,1117024661466955808),(154,616563963000163936112596926579),(155,1085494515534733454),(156,132503030603822),(158,48383813427217),(159,127006882013353),(162,986406528108871734),(164,1837526379173314600),(169,18943669410320545996094440448819847202),(170,14905419600110310195234),(171,13960339607),(173,68613440133636077340803186),(174,136901748514997),(175,968376186748395635),(176,981902930159788147),(177,12081004712),(180,1753174),(183,1378133375638200343),(184,30829305680793253087166474),(185,1324114369164148775),(186,2176968032515577339926),(189,11812397102),(191,127008761258153),(199,846853145309220565352855535686),(202,3568508561317665567574710873074544053856681994),(204,130869909533786226404089873),(205,1612345298024603689),(206,8892371076209278574706),(211,544983388365463574),(212,15089887040847741313058),(213,8597025012095827361942),(214,31738066265495212992593954),(216,61479127524810860449049741262502297618),(222,10994520702001000833034),(223,2575985177229474994913592361016800409377038350),(224,10994736881380184383498),(225,102815948431406),(226,1085496717980590253),(230,14228750536),(231,1053944579131490446),(235,32947139636544433304174626),(237,1080993118353334442),(239,9150422830153904881722),(240,1020099166066955370942114816029),(241,9187523502030688821363),(242,842273745968218226),(243,3793263735438554786575352534868118),(244,1058470170803470504),(246,2312449737668424247267662166745110),(247,842269347316768798),(248,391858252256043039),(249,55010072661427373574668305),(250,16108069005),(251,53199119357155449502834830),(256,1121524412870746278),(261,131953946189999),(262,6126015639875505131857889691025419),(263,136901748514988),(264,3925268734989823617211900736698347801448562720),(265,121504155983932),(270,127243907144467899847467039),(271,4178475994602279548840683860394015),(272,747805852612901954708832616486),(274,132503030833198),(276,120410953392282),(277,2454419173928208009768587397169183),(278,72845455256526777952116872),(279,968387732626915470),(280,9150517408498885935224),(281,136904701304985),(282,571996609764109550677930729494),(285,1085496717511090321),(291,11289668611578937106450),(292,11289920813158069854226),(293,11289920815357093109778),(295,100617462112370),(296,102816485367922),(297,102816619585650),(298,983070),(299,100067639189619),(300,102266662445171),(305,96722773211589328304013344),(306,8486186851289478258711),(308,7248511035),(309,299612320362481013144473059359),(310,119311441690777),(311,127008761372879),(313,1053959974441902255),(314,1053958324973297819),(315,8634116677870652891278),(316,69823399137573463825432678),(317,136355885252797),(328,3221479453),(330,131953543487632),(342,127001244287006),(343,263420325699904534943146476355993456343124481075855392),(348,614054529363309102598229131288),(354,75263602079690012673384598),(355,977399330868158510),(356,2176931999320511864846),(357,48384350765078),(359,792375319070627035314632597536),(360,1040432131183337495),(361,91282533294896196626923534),(362,5821351172800296222507428781244448),(366,8892371096552592826482),(367,136903762043084),(381,1414162722278776874),(382,1711431637256331309),(383,1058466322915647630),(384,389297983337219435691907692157065935110162),(391,1085496716369961130),(401,8154447287109207810198),(402,1058448727105191982),(403,8670956121173276180594),(404,132505581248657),(405,34760528474056617219178528),(406,1751932692922097691),(409,5030337194025939816624122633650207),(411,14832836817),(412,14430052505),(413,121510733349021),(414,1040453024387555530),(415,136903761952921),(416,391843957598208031),(418,579421831557859770564293869599),(419,123617129618051872816644128),(422,1468220762757857351),(423,1468229558850879559),(424,127008761258150),(426,9150580474289180573846),(429,65289926773522866186215450),(435,118211393020046),(441,1080966177365057587),(443,247614304908503967882344128534),(444,2332732150294427396269865938714655),(445,18136064199188913963876374),(446,20106885878556880766115002953924608031),(447,75264487744112170787610739),(448,1058466323519627468),(449,93468958605373),(450,65890700316498841330507798),(451,5030547669223565717297042857123857),(452,8523219964218478682138),(454,15053088154683460649032),(455,1441245343005392928),(457,86441184830811531334901786),(459,61964384938171274156474513),(460,131951059394575),(461,8782565635006407006921444039057430),(462,32039854976035746497052682),(468,14563368992),(472,43435876941838),(473,26297162157928485549760538),(474,106394622747093496196890656),(475,1121520566727778418),(477,5906038813),(479,120410617782426),(480,32439284269081),(481,1040449725315334286),(482,409871000759697439),(483,9150548930941860364320),(485,8523328116583991533599),(486,319901816720906869024092501516591881773070),(487,1067473522573025395),(488,175934276067360),(489,1049459124130234482),(490,1010265470147019749198259290134),(497,14351976735605900140554),(498,9150512881253852250144),(499,1504245711217672206),(500,579425762190501391540126408879),(502,1085494518957351078),(511,986403230916870298),(513,837755300718993466),(514,409845160357314579),(516,1666451723256750181),(518,20106683054458123760474751245190709280),(519,15054128486197316149280),(520,986402131404865678),(522,247615514129579597174357114890),(523,130872971697813208642543630),(526,96768433111086),(529,12470404365078758055954),(530,90553455116416544154235866884780719657412182260465674),(531,2211047596191687800993332804730896),(533,118211795902578),(534,120410819158130),(535,120410953375858),(537,8523382168583801094294),(538,1058472920589369458),(539,36573695756975784579039249),(543,3514715),(544,1441218405239021600),(545,5905973277),(546,9150625505885796638778),(547,614074481251293509472999579680),(548,571993284664946467223330095130),(549,284756435538831614969550995487),(550,8892389116448727556303),(551,58830448975883),(552,132505379938511),(553,8855477605104021061746),(554,175934545469472),(555,1117016967100424306),(556,1103511116020621519),(557,132506655146159),(558,15503999127),(563,94909827244530060749135898),(564,1540279456911474758),(565,1540279456911474710),(566,1540279456911376406),(567,1540278906820018198),(568,842273747646120104),(569,6899906535768945041562),(570,247724370401951767),(574,972895731106496535),(582,1040449725315604622),(584,1837523629521862681),(586,1058472920455176306),(587,100954161428939081547038734),(588,297135835857889432578000748568),(591,1117024664487215150),(594,118211392954518),(595,1117024661197520928),(596,15975272211790069760031),(597,13872496542763081728041),(598,116004315774998),(601,837770147750158451),(602,7932460283098153869329),(603,1558296054712647754),(604,93695994163116321102151711),(605,1558296054712582170),(606,3691661007475349764659511394893834),(607,6714970653592272502815),(608,7626800084242881631041392283811894),(610,1058472919313989746),(614,113811265994798),(615,1747451637243011144),(617,32342455257719094366240786),(618,389298149470488493894053819065873750753298),(620,8523238036351483216022),(621,247615512838154373681889140763),(622,842268248410013742),(624,1837523629790265373),(626,62262557654456870746898446),(628,7890052946971171092316472484290583),(630,1117005965138223182),(631,4464634533977927385120),(632,986407080079573106),(634,7785373756),(635,168777316712458),(636,1585333595462557769),(637,986406526230118514),(638,66528171884635),(639,164713282785576419195440857789105092943895),(640,8338770595064497520754),(641,777494657023771288320912875551),(642,9150666050926557913120),(643,355810211233259542),(645,986399382491603098),(648,15905554491),(649,193520221224992),(650,193520221159456),(651,193519952724000),(652,264949393729525270725957795871),(655,194620672491619),(656,194621209362531),(657,4206335084794386464778),(658,129208120270962),(659,15705358563),(660,15436898419),(661,15705333875),(667,6936818041063652671602),(668,1349352992479039400816844978545012863190450208),(669,136901614207129),(671,34456378341592112562323466),(673,132505379938449),(675,113652235457531251960594505),(682,1040445322906222615),(684,824191169549557786),(689,8671010108833265868823),(690,1621361843598065704),(691,3691380761),(694,517972787932479526),(696,2312442299146564760276648040136722),(697,1630431714076123171),(698,9150643509288452178040),(699,8080516178031825715357),(700,1117020816129196200),(701,963203790937091817228588015626),(703,224307083714632),(704,53171148218447224378777976373722177561),(705,1585333595126628381),(706,7342497225312352008643822783447050),(708,75264155662188648540119154),(709,1017933926738837618),(711,282276625233717865230715060255),(721,129207784399023),(722,98967926169768),(723,122414291183437625738649622),(726,128657693171867),(727,3247018813573319352342),(728,130307833036972),(729,131957301805228),(730,1121523314097201198),(732,2332729671694228797331117286088726),(735,132506654990511),(737,5030577385826887031120355440132128),(739,127008761372855),(745,134705409843314),(746,25841274978329),(747,124808731189362),(748,409868250168680467),(749,134155586650226),(750,134154512908402),(751,124258908258418),(754,164379270201354),(760,36272091640008665385730100),(761,7600454922966447415318),(762,136905640812658),(763,4665493985154719288114523450630166),(764,72844680538322124993282214),(765,136355885252788),(768,1612415116274950179),(776,1017916332539568242),(777,6751778579393078878234),(780,544983388969500689),(783,1117024664487059502),(786,15385098017863092363295),(787,940869492616817987341735567432),(790,960756330244685100811729256480),(791,432),(794,213857293451274),(795,6752206421909246836767),(797,218255339962378),(798,14315123789751604543522),(799,2312442300355490579888528234397714),(800,222653386473482),(801,224852409729034),(802,15089887040847405711394),(803,3449143),(804,3481903),(805,3514655),(806,3547451),(807,132503232192687),(808,9150512881256066441231),(809,12322888959833724805134),(810,708172733762614003680923615263),(811,179772432990218),(812,66526359322649),(813,166029410197518),(816,96723216208175473514856480),(818,1040449725651321031),(819,8892389092256384262289),(821,8080642290365123182706),(822,1121516718168154226),(823,3416349),(824,4243165518150721036314),(825,1058466322848104590),(826,3383583),(829,23879015370781403396653070),(830,109411771653782901061181479),(831,3547423),(832,247603725700719154157431570448),(833,32947139636544433371283490),(834,123624471422193758974001184),(835,102816081518622),(836,3187043),(837,851283145722814619),(838,3186983),(842,3186987),(845,3350827),(846,2213825487468602064910),(847,463901001343385614),(848,3547439),(849,129208120172658),(850,6288304630892586417713187142393894),(851,3186995),(854,3350835),(855,2892087),(857,131955758317720),(858,8744743097464490475634),(859,3547447),(860,1121496924475826326),(861,6368924221690545846916723656425482),(862,32989308665882),(863,127008090284239),(865,1711434386572542012),(866,10551929453568162258970),(872,3547457),(873,69521278372140892583297054),(874,17780452830676257372643791779796344850),(875,17594266599438),(876,1012721393541430119660534218762),(877,3285329),(878,1080992561147732067),(879,1837523629186318408),(880,3318099),(881,792352655991451127542725214238),(884,1121523315976298665),(885,74962034874231481420374103),(886,355810211233259546),(889,3514703),(891,1747451636638908488),(892,396364600662482975),(895,2039838),(896,1441254139098431518),(897,1666456670857748530),(898,8855491117547875131471),(899,3948067152569081397327),(900,3514711),(902,391843957598060575),(903,32947139636544433706827810),(905,1693481561117065304),(906,532359555005559852862892752910),(907,11437373169657520209951),(908,36573216047057574356574222),(909,977328952593276959),(911,6419917316307506421777),(913,1040455772025577518),(916,9150548930945954291766),(917,1121524412602171542),(920,85767275937822),(921,3481959),(922,136351656902713),(924,916177787583101432530488442964),(927,1121523315238363340),(928,3416427),(929,3481963),(930,3221487645),(931,1080990366620311591),(932,4026990623),(933,100617260548239),(934,10551947470165694996502),(935,119861331779699),(937,3449203),(939,66528171802706),(941,299613227610234533879222730786),(944,12282306713),(945,1058472918575366190),(946,282280555423367366275353853984),(947,1414180314733232159),(948,321),(952,120410483581133),(956,190221619118106),(957,513460389258977294),(958,127558852731055),(959,282280554095039643588122443794),(960,7707612789455434058513330266013768),(961,162180246945802),(962,1824007879146070043),(963,1842004685469507611),(967,66526561099856),(970,517972787999858726),(975,255045873156951779398740230154),(979,4021867635813772754988),(987,222657816272968),(989,50180385232885341968731617219062284306),(992,14942074387581001416719),(994,14351814606019314769930),(996,136349643120670),(999,517245814935963457858698758852144938737698),(1000,27202970916779489044348938),(1003,4206118886174890352650),(1005,1017933926604423282),(1006,1117016966630621298),(1007,842273746773524594),(1008,1825612476385536330874805383479311),(1009,1058473471284658290),(1010,1072086298937728802744458010638),(1012,1121520566459342962),(1015,1022662088029581465168818470943),(1018,145657469609199642671983077534381105168402),(1023,16616546745664767841152858179516882954),(1027,247611886318976968973818789919),(1029,8670987648570161209459),(1032,1837523629521952844),(1034,995359293350281248),(1036,17531416866987304116437002),(1040,102816686727282),(1042,3689767689093768347682),(1043,1080963971965771799),(1044,11437499269896189689875),(1046,1085496717511073962),(1048,614090803558139171936910303347),(1049,4464630028177397710880),(1050,990912328974418034),(1051,16711794766),(1053,614082944617794290138669858848),(1054,30224916589484681816432654),(1058,1017933376915914866),(1065,8338914727845095194738),(1067,9150566962938931265568),(1072,2312442300053332911963914759372818),(1076,282280554205729115229970063378),(1078,14315218391732326776864),(1079,132502896558225),(1080,1414163272303001611),(1081,18136064266755552825303066),(1082,97024377391581003019190294),(1084,30225064172451617707278346),(1085,837770147146154099),(1086,470998320466051795553780915749505871372314),(1094,1121520564580032626),(1097,837770146072354931),(1098,614088988361052308435596820512),(1099,1116994974383341598),(1102,6936818046562150334579),(1109,648584874647511056),(1112,5030607096387571513239377558102038),(1114,2312442300960211757626422886481952),(1117,1117016964482875506),(1118,129208187412594),(1123,93694961001327506592374815),(1126,206724829847640),(1128,131949516464243),(1130,614091104867027177328385187855),(1132,41209840848156351547838317052777717783),(1136,1121511768487010418),(1137,12987624852550708854816),(1139,1058459725644046478),(1141,66528171720760),(1143,3449209),(1144,8670816494190054449266),(1149,127558852665510),(1153,428),(1156,1058472919582457970),(1157,30790016974870),(1158,66527433523256),(1160,103915862761628),(1162,3246987262537337356310),(1163,6107627552),(1164,66528238829624),(1165,5906235424),(1168,968374537346556018),(1169,416),(1170,4464634531776756580384),(1172,1058466873409683663),(1173,6936818044912748806259),(1174,990912328974811250),(1179,1058448728514674830),(1180,11142297321521979711530),(1182,424),(1184,119861197004915),(1185,62266394973562410019053594),(1188,517946396431958042),(1189,13318999609771288756258),(1192,981902930159517811),(1194,11142315338119512449038),(1195,91280762051611474205589518),(1198,127558852591791),(1200,1396182408629731366),(1201,1117016964952678514),(1203,175925820325936),(1205,8634058129426230091926),(1210,1044962122311065775),(1211,4464630030378300047392),(1213,193520154116128),(1214,3514721),(1217,522467588580966432),(1218,4464630029825859649565),(1220,127243907139973097386860582),(1222,3416379),(1224,1040449725382910154),(1225,842273747041992818),(1226,8634062632476034154611),(1229,1058473471284396146),(1230,842273197286178931),(1231,3449175),(1236,463901001410535438),(1237,70730241089731879131857010),(1239,1117010367546597430),(1241,3416445),(1243,17594266632214),(1244,1842027227269890082),(1245,986406529787338927),(1247,486447589735653418),(1248,109413957820530),(1249,986405979695562867),(1250,3416411),(1252,842273747243212914),(1254,1085494517078286505),(1255,1044962120432017583),(1256,1040432130981970062),(1257,8486484121853924925523),(1258,4026925088),(1259,100954161410918086504693774),(1261,1053905541636317214),(1263,968391028141899890),(1266,132506654728337),(1268,127558852665527),(1269,72846304000435343800713352),(1270,131957301846188),(1273,94909827478753528008081455),(1274,8338910223695779127410),(1275,120410080493651),(1277,1053962173465280654),(1278,3383667),(1280,1053962723422486682),(1281,522468138336845856),(1282,113812741693455),(1283,102816753819802),(1284,3959832618),(1286,66528171884636),(1287,481935193209561117),(1291,136347294523422),(1292,120410952818802),(1293,11142315338119445266446),(1294,1117021357562339383),(1295,1666398390298755122),(1297,136349642858551),(1298,265738769112760346),(1299,9150639005139001606187),(1300,127008023134391),(1302,824258247879999602),(1304,13208332681418425950255),(1306,11806461172968749006865),(1307,8634062633025789968498),(1308,100616656707630),(1310,1693419988063158328),(1314,1116992773346951200),(1315,96218677321870),(1317,517973337956999210),(1318,132505044328590),(1319,481918149437308975),(1320,8375664079363223412878),(1321,1058466323049865370),(1322,131951059410991),(1323,1117012560395837527),(1324,972895730905194646),(1326,3449191),(1328,14430126247),(1333,118211594494102),(1334,63779392733266),(1339,1914056233065988110),(1340,3959881760),(1341,102266795655222),(1345,13060808273374600577066),(1346,487304289940056460222226387314046782455842),(1348,767611684168065468537604784168),(1349,1058466322915647686),(1350,6715263390866586460175),(1351,66528171753532),(1352,1585333595462623264),(1354,792729753094307879),(1355,481935743771099215),(1356,6107578442),(1357,118761685901495),(1363,175925618802717),(1365,1085496717980950733),(1370,517972787932512298),(1371,1040449725517127830),(1373,26391433527334),(1374,128654740144299),(1376,1058448728715903022),(1378,1585333595127021600),(1379,409875398806208543),(1382,13960339658),(1383,15571149026),(1384,1585333594590093344),(1385,127008761372847),(1386,12765628834750780792858),(1387,32989308600346),(1388,2454453842597238586166346861051931),(1389,4026990624),(1391,5905842205),(1393,522468140215926816),(1394,118209782366383),(1398,66526560649241),(1399,3758489632),(1401,118211594543306),(1406,14497276114),(1409,127008761307319),(1410,4464639043075850993704),(1414,1080993118353596618),(1416,1058466873409683661),(1417,1666447868724928562),(1420,891425031574011810672575840326),(1423,1080993118353457354),(1425,12415623199),(1426,113811266068649),(1428,106394622638973023098208288),(1429,31738066224962816346259490),(1430,517946946456313882),(1431,62476170260689937373708558354300076066),(1436,1121499123901980838),(1437,3959816224),(1439,118211594076303),(1441,2454453842597238586166346861051922),(1442,108816532174561988472799270),(1447,100617260703897),(1448,409860004838113311),(1453,544986136473501727),(1454,1085494518957662409),(1455,972895730301067417),(1456,14905419605058649391138),(1458,127008090284185),(1460,136901748514985),(1461,1040432681274704047),(1463,262473513392659557448776220682),(1464,118761685852343),(1467,12618090908207934595091),(1468,1085496717980852429),(1470,8670987640872774353070),(1471,127008090284215),(1473,175925820325920),(1474,481918149437284378),(1475,175925820260384),(1477,193519952330781),(1480,130306826453197),(1485,53199119357155448965939336),(1490,175929981050912),(1491,1058470170803519662),(1493,11437526291494759424041),(1496,1666395090622799925),(1497,30789479956497),(1498,129207314809039),(1499,1711543786435682336),(1500,14315123789751940145186),(1501,10551893420373096783894),(1502,13208413748962376736809),(1503,10551929453568162258958),(1505,113808983597131),(1511,136354006221005),(1513,1441184319505956881),(1514,118761685901393),(1515,1630397080533745738),(1518,127007486197935),(1519,14905419600110645796898),(1520,102816485294234),(1524,1711434386572542011),(1525,1058449279075868826),(1526,117655865073694),(1528,109413152407694),(1529,411078048925814595148352666896638757109794),(1530,4464630028177330602016),(1532,8670987648019868508330),(1533,8670987648019868377263),(1536,1040428282691272873),(1538,118761685827751),(1544,1058470171944542378),(1545,1666447868322136114),(1547,11031603344631304355874),(1548,63779392602162),(1550,11437499272096421175334),(1552,3652689537967054798858),(1553,1044962121573064870),(1554,6369444173129812637842476311650351),(1555,8855495625550381531290),(1557,15503999119),(1563,129207784546474),(1564,12322906976431257542726),(1570,1441237646423883806),(1572,96768164479022),(1576,3039585),(1577,11812593834),(1579,98967590600734),(1582,1040445325658235025),(1585,102816753819818),(1586,8375664084311025746090),(1589,131955220422673),(1590,1116978479696125980),(1592,9150666051479267893455),(1599,52174349017582079009859655311515041832),(1600,8634112154473641828406),(1603,96768768680081),(1606,11812593815),(1607,413),(1608,1085466478122246174),(1611,247616118444883924500303011850),(1614,990912328639144093),(1615,13355929156955920621615),(1616,14630494238),(1618,1693419987324821559),(1619,103366957998188231465033759),(1620,129208119345182),(1621,10551893412126692392977),(1624,1179681),(1625,927841582420713487),(1626,9150562451642387767445),(1627,3506207),(1629,14430126223),(1631,120410617364573),(1634,8523382168583667310797),(1635,8707921672960638042284),(1636,114363102257303),(1637,1080993118353195178),(1638,1116991675178483832),(1639,213862125977699),(1640,13355924648408021327914),(1642,65889777844154731103141898),(1648,124806650757288),(1652,7859263338288086687922),(1653,1116992770998689846),(1656,11806974655894640771104),(1659,990912328102273181),(1661,1085463728873414798),(1666,127558852731046),(1667,12349530255),(1669,8043618185727237677083),(1670,120410617364555),(1671,1040432681274720431),(1672,120406858768467),(1679,11437499272096421175318),(1680,103371201177185291808202822),(1682,927840490828922958),(1686,1585317101915709472),(1687,1035926881885814886),(1688,9150620988537844391975),(1690,11437373169657520111647),(1693,8892393620597304860721),(1695,127005942538393),(1701,96768768680078),(1705,101167352119471),(1706,1040455771086053551),(1707,127007553347729),(1709,127008761307311),(1711,13872496542762075299913),(1713,747804643539490373091471999016),(1717,113811735838895),(1722,123323642009937538569273382),(1723,59485386955573298366970991795922845730),(1727,1116992773615460380),(1730,136354072559709),(1734,66526561099808),(1740,1441218403963764753),(1741,1441182120080048145),(1742,208914994651196),(1743,113260167282749),(1748,8195034411022887072626795648139296),(1752,131955220938833),(1754,66526628208720),(1757,1085496717980688557),(1765,1116992767172804638),(1767,119856431865872),(1768,16107405373),(1769,12322780866295170981919),(1770,8634058124470709272606),(1773,287),(1774,206716307021912),(1775,17044175241230),(1776,8043744286519219970071),(1778,1441283832623333408),(1786,2069053383902744706180982057000994),(1787,1117010367815032890),(1790,851283145185796126),(1791,1117005969499996217),(1792,539769061058762446553242501160),(1793,264946977058585738679398121486),(1795,4464634533977860276256),(1797,108203104088588605979025455),(1798,1080992565912002603),(1799,927843781712404495),(1800,4026990640),(1801,1245217),(1802,131953476337832),(1803,1080990368231252039),(1804,1117005967486820430),(1807,136349911810141),(1808,113260167405646),(1809,16107405405),(1812,8670987648569691291822),(1813,31738066224962816346284066),(1817,74962256293718162583183510),(1823,11878760480),(1831,12683968544),(1834,1080972771884908625),(1837,1966113),(1843,1277985),(1844,13825064993),(1845,15435874337),(1846,16643981345),(1847,203417369329699),(1850,1085468127255675049),(1853,104580717400684026562592794),(1855,109412029908202684592807978),(1858,1085481322938507406),(1863,1053956124741918895),(1865,12483526717),(1871,14497276047),(1872,101167352111254),(1875,1116992767105695774),(1876,14630469665),(1877,15704342561),(1878,1040455772025577647),(1879,6174736416),(1881,1040450275608232111),(1882,11437526317883373985814),(1883,1117012564556120094),(1884,6174670880),(1887,9150638968851158327395),(1888,12482723873),(1889,132503030800430),(1894,93469629595694),(1896,10551749296938616569873),(1897,85214298890262),(1898,12684034080),(1899,132503701938349),(1900,47834259308566),(1904,343),(1907,391843406298734618),(1910,8043600154838469697559),(1913,58830449360938),(1915,2312442300355490579888528234397719),(1916,2312442301262406305528384630046738),(1918,66524480462880),(1920,3758358557),(1922,6107562016),(1929,5368971293),(1930,463919145969901590),(1932,2213861508018545573910),(1935,981897980947316763),(1936,1116994974383554617),(1938,1080983769818849307),(1944,391843406298734606),(1948,50582836731921),(1951,842273747780182166),(1955,8080367507011749019670),(1958,1441283832623267872),(1959,119860592615502),(1961,481935193209561105),(1962,8523413677836462317741),(1963,16711598134),(1964,12214796342),(1965,113813212414094),(1967,990895282450432033),(1968,1540347076943732806),(1969,136351656124446),(1970,136355549462585),(1971,1441218405171912736),(1972,96723216136065094663987232),(1973,927841588997636144),(1974,131955220144143),(1976,12618036865563303231567),(1977,66498484090639526938230929),(1978,136349642858526),(1979,7342531893376476957884493351698472),(1980,1630361895557537869),(1982,481917599413043247),(1983,8634112156672665083962),(1984,66526292607008),(1986,1085496716705767622),(1987,1837534625711849512),(1988,14905446625006609326090),(1989,14831714336),(1990,85214298890254),(1992,16107307041),(1993,114907085987872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561603 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f42928d5b1c51 0x22202ac00700aa 0x4cc02a4089885a 0x2f61ae89ea80ab) (w 0x27ca096c40310d5 0xa7c5b58073151e 0x275456d864d042a 0x134402a8e930c5e)) (q (w 0x3445478466860b 0x18bc56d864d1afe 0xc14268812d1d26 0x4b6548886a81a3) (w 0x223c467804d1435 0x1c74350812d1522 0x5940398c8f0c5e 0x15a41a8816912ea))) (q (q (w 0x77a182c52b16ba 0x28c1bb435d9bee 0xf8645f882310aa 0x1b1c38e80691522) (w 0x5a41ae8403991e 0x1542958b5d060a 0x238c2508b5e860b 0x2a44469435986b2)) (q (w 0x323c38e835902d2 0x34419d83050262 0x3b02068c4d1000e 0x23626880d1011a) (w 0x3abc068c48316fd 0x1cec06881148263 0x217c29e81310f6e 0x21ac647875d0bc6)))) (q (q (q (w 0x37dc3898ace822b 0x25f43ae8ad1022a 0x21ac65b85e3191e 0x21ea08ac52b10b2) (w 0x24c021413188ee 0xf9c37a867f023a 0x235409884c70716 0x3ab40c180cb0686)) (q (w 0x47c05340438892 0x10c039804d0a0e 0xe2417c80d901aa 0x14f445f8823111e) (w 0x10e22f827f0a56 0x60406581310991 0x47e29581131d5a 0x196c0c5878302e5))) (q (q (w 0x286c06c80d512aa 0x14f410f8389009a 0x4c631786a104fe 0x2cec5d2805f15ad) (w 0x204c44481b905f2 0x323c36381311106 0x4c408f80728263 0x154003808d0086)) (q (w 0x236408840e8087 0x1ac06c81170db2 0x208c447838906ee 0x192c647871d117e) (w 0xa7c6aa411f9206 0x47c0988a3d00e6 0x10c0b48acf0aba 0x4542958c8f0eba))))) (q (q (q (q (w 0x16c1c3404380aa 0x64c15081b50d02 0xbe45c18a4f1412 0x21ac42a8243100e) (w 0x198403488bf1046 0x10c02a8c8f0d8e 0x20fc2238104822b 0x87e1fd84b48263)) (q (w 0x212440682b50d01 0x3d9c5c18ba505fa 0xcc439c43058bc6 0x109437e85330a5a) (w 0xec406c80d50002 0x13450d86ed0cb6 0x1b1c568821f060a 0x1d4c647876d0e3a))) (q (q (w 0x117c31786a10202 0x198408a81311676 0x1c258853d00d2 0x1540218c8f0d8e) (w 0x3e041fd83048263 0x323c3b686c70666 0x198408a835d1676 0x1b1c098816900d2)) (q (w 0x15429e8043191e 0x232c2128a1a8087 0xec406c80d5116e 0xe2456882c90cb6) (w 0x18bc350853d009a 0x219c4458c8f0e3a 0x14ac418807311a6 0x2a2208ac04300aa)))) (q (q (q (w 0x18f4346832d0dda 0x307417a82f30316 0x3d941b981050882 0x222c40f88b710a2) (w 0x4043238c8f0d8e 0x10c08a88d310ce 0x7743d340438a7a 0x4cc021411589be)) (q (w 0x1b7c247840e8087 0x2c0a098c06b15a2 0xcb602a83058a56 0x1ffc17a81b505ad) (w 0x2efc38b80d9054a 0x193413781690d8a 0x18bc121864b0c8e 0xcb442a89030202))) (q (q (w 0x22fc411886b119e 0x5ca196c0550a56 0x27543e087bb0d26 0x3d8426343318592) (w 0x44c1f483430196 0xd6648187091d5a 0xac41988df50da9 0x2822198c1b9056a)) (q (w 0x10a1aec331029e 0x6b21c3c055060a 0x246448681d90bce 0x3c8448d81050882) (w 0x14f44078445107e 0x424154810687d3 0x357c26041078d7e 0x122410e85e3084b)))))) (q (q (q (q (q (w 0x40429e8f811522 0x5a4647875d0e3a 0xe1c1f4852b020e 0x154196862f0da2) (w 0x92021c1330086 0x223c3d4865107f6 0x13445a869c820f 0x41c4f28073144e)) (q (w 0x22fc0b4842f05f2 0x41e447827f10d6 0x39b4083811f10d5 0x18cc00380550086) (w 0x10bc0578ab6820f 0x153c69d82c8823f 0x327c1f5803d0b3a 0xe2c3a0840b07de))) (q (q (w 0x18477989230f52 0x146c7478073144e 0x233c4358823117e 0x41c581863300aa) (w 0x32c51b41079cda 0x1b1c17c8b8310e6 0xf840b4421d991e 0x39b40218007043a)) (q (w 0x223c083885510d6 0x32c41a421d80aa 0x24c75789b709a2 0x1afc2178483156e) (w 0x17c21c3c007065b 0x3ae4134862b0772 0xf86647876d05f2 0xf542f882fd0c89)))) (q (q (q (w 0x121c24283e109c6 0x32c15282a11e8e 0x5d438e876d0e12 0x28c6478903136e) (w 0x22fc1c3816902eb 0x154467886b1046 0x41c10e800710aa 0x28a2083c0431cda)) (q (w 0x6fc039421d885e 0xe242d789e5022e 0x8740b48df70062 0x217c08380070086) (w 0xc64338859101e 0x6fe021821d000d 0x1d2210ec9e500e5 0x2c8c0ce438785f2))) (q (q (w 0x220c409837c87ab 0x14f41ea80730666 0xc402180070962 0xc608381bf02d2) (w 0x13247a385d705a1 0x3abc08984d10196 0x4cc01886328227 0x1ab435289608063)) (q (w 0x191c34081310316 0x87c18181d912fa 0x4143a48cb70202 0x20fc42c880f10be) (w 0x5a46fb826a8317 0x203c42c8f210316 0x10c01881070a7a 0xaa41c3418b83f2))))) (q (q (q (q (w 0x1e1c3fa41bf828a 0x2e942bf880d056a 0x28c04f82f91706 0x198446685af07f2) (w 0x323c363875d00d2 0x122401884031f02 0x6fc02a810702d2 0x10c003818b037f)) (q (w 0x5a20c5c031020e 0x24c06581d989f6 0x3c8428386ed0b1e 0x1cc0df8859107e) (w 0x41c02180070316 0x146c2ed40318062 0xc609980308317 0x3174139871f0f25))) (q (q (w 0x5a424486590f6a 0x6fe407885f023e 0x9ae4db80cb1e8d 0xd72168c81d06f9) (w 0x67403982d10372 0x1a8413f853d053e 0x9ac04f8b830c5e 0x323c363875d119a)) (q (w 0x1540df84890962 0xc4003811f02d2 0xd620cec043020e 0x44e75784d10226) (w 0xcc457781ad1219 0xbcc17a862f0d42 0x232c40f83310e92 0x2334433811300e6)))) (q (q (q (w 0x9ac3ae86a1013e 0x12247c08c8f0c5e 0x15429e811f02d2 0x10c018827f000e) (w 0xc4010819d020e 0x2adc04980de8227 0x51421784830552 0x2143c840df8d7e)) (q (w 0x2cec198843700e6 0x27c41f880d14f6 0x9ac7c088cd0146 0x198406f81690912) (w 0x18bc363875d0d42 0x10c02a853d191e 0x44c0188107000e 0x24541fa815681bf))) (q (q (w 0x24c35f84830196 0x144c357828c823f 0x20d461184d102ca 0x2adc049811f07a6) (w 0x51421784830552 0x37c428411f8d7e 0x122413540df8226 0x5a406f80a3033b)) (q (w 0x41c0898031023e 0x1e09980070086 0x17a018c787136d 0x10e08d81290cb6) (w 0x383459d82f90255 0x1cc3178867116e 0x37e0658ad680bf 0x5a2083ca9500e5))))))) (q (q (q (q (q (q (w 0x38a40af8bb51f26 0x32c33941138a52 0x2b442478626823f 0x178c26b8f05122e) (w 0x217c435885d10b2 0x4a6647876d0e3a 0x6b645683c5111d 0x1e1c56b82b503ad)) (q (w 0xbe45c18ba50c52 0x22842f1806b0262 0x1c7436383c5102e 0x2fa20dfcc8f0eda) (w 0x4a40d681bf1e9e 0x2c4a094cc8f0eda 0x32c03c84c9048e 0x2e9c19185070dda))) (q (q (w 0x9fc0af80af00e6 0x12ac1a341ad8a52 0x1ab40d6883f1e42 0x20ec2f18131174a) (w 0x203c435886310b2 0x1d7438e86c710be 0x1c0808753191e 0x17342f58c7e835b)) (q (w 0x4043a982970472 0x18a20dfc62f0c9a 0x31fc2e281d78e1e 0x28240d78e7484d7) (w 0x9ac12d823f199a 0x7e40e28c8d037e 0x19343b6857d0a52 0x1ac41188bf0c5e)))) (q (q (q (w 0xa7c17c871d111e 0x323c3638b830326 0x30620dfcb3b042a 0x17ac11f8bb71a22) (w 0x85c065810b0572 0x64c0df80730dda 0x208c4478b831676 0x1db438e86c7117e)) (q (w 0x18a20dfc27f191e 0xbe459d862b022a 0x15f456885e300d6 0x456647876d0e3a) (w 0x18a415a84e30e1d 0x2e0c59d8ba50c56 0x45440984ed05f2 0x1db4363857d037e))) (q (q (w 0x13a45dc4115991e 0xcac1508a090a0e 0x21545c18b3b0486 0x323c36388bf1046) (w 0x203415a870e837f 0xbe45c18ba50c52 0x2cec2f18f6700d6 0x6b408a8069037e)) (q (w 0x323c3b6871d0d8e 0x14a42be81291556 0x3743384115800e 0x2152094c8ad1b0a) (w 0x38a40fc832b1ad6 0xbe459d82150252 0x4a62be88bf10d6 0x245c24784930c4d))))) (q (q (q (q (w 0x323c3b684d71e0a 0x28342b08824835b 0x167424984410c12 0x16540ef883f1e42) (w 0x6b442e83a50226 0x217c40788630bc6 0x1d74363857d0a52 0x205c3414113991e)) (q (w 0x13d415a84e303ba 0x2e0c5d28b5b0c52 0x1b1c2f182f91676 0x3b20dfcc8f0eda) (w 0x6fc1d285950b3a 0x15f429481290226 0x4540038c8f0eda 0x10dc20040ed8c66))) (q (q (w 0x21b45068eb90b3e 0x1a9c36d87b70262 0x44e35486ab0d5a 0x123c3ad8f791d71) (w 0x77c3048307104a 0x9fc1548441177a 0x17340418113048e 0x1d4c3a08ba50a8e)) (q (w 0x1b444be875d14ba 0x29b464781011246 0x3dfc31785e31206 0x203c435886510c6) (w 0xabc2e6411390be 0x45641188bf05fa 0x4a60da85a10b0d 0x45408585eb0571)))) (q (q (q (w 0x35aa08ac823117e 0x1e7c36a41bf842a 0x293c06c80d5047e 0x22fc0398a27170a) (w 0x223a0e2c8cf1046 0x1d4c13f8115037e 0xbe456d81930202 0x15ec31e41159676)) (q (w 0x215423382a101b2 0x64c09481c5022a 0x25f43b6864d0e82 0x248c59d8adb0c96) (w 0x240c647851d0c5e 0x22fc41188c9119e 0x1c076811305f2 0xac415a81d6822b))) (q (q (w 0x2d6c56d876d09c6 0x6fe17c8c8f1676 0x6fa0e2ce8f00e5 0x53c03b41d7903a) (w 0x2e1452780d901aa 0x7740eb8d5300e6 0xac415a86290a62 0x2b6c3b68215053e)) (q (w 0x77e17c8c8f1676 0x212440685470221 0xad417e8c81109a 0x138c26f82a90562) (w 0x75c3ae876d14ba 0x323c0808b5b15b6 0x178c0ef85e305f2 0x1c0768113022a)))))) (q (q (q (q (q (w 0x144c1b7862681db 0x5ac4b041138a2a 0x75e05784fa822b 0xadc75080a90f71) (w 0x28c0ec41df853e 0x93c03841d98126 0x2bc0c08ae50536 0x1c2135c073047f)) (q (w 0xa72157cea10302 0xabe0c082af049e 0xe215cc4a500e5 0xfd45da42d1885e) (w 0x13413542fd958a 0x21ac456877b007a 0x21cc56d432381da 0x189433b433190aa))) (q (q (w 0x21a2199c2f90e9a 0xb6c5c18b8700f6 0x19d44c686c70ece 0xb6e06e82f90cee) (w 0xb6c08d803d06cd 0x22b406e88bf0666 0xc8c447827f10d6 0x22b406e833101da)) (q (w 0x218216dc86b05f2 0x1af456d8193013e 0x5a459d89b715ae 0x374198827f05b6) (w 0x22fc43588ad05f2 0x190c09842db81da 0x35c199c71d0647 0x203c42e8c8f01b6)))) (q (q (q (w 0x323c199435990be 0x36406a88171142 0xd661ac833381ba 0x21741aec3a91535) (w 0x4721c3c3591e3e 0x117c1b3803d014e 0x2b6c32582b704fe 0x36406a88171206)) (q (w 0x3c7c1c382f901ba 0xf4157435986b2 0x192c04980730236 0xd6448189b70dda) (w 0x2162157c0ed05b6 0xabc2ac885d06ba 0x1032157c2db06b2 0x6b40358eb50bfe))) (q (q (w 0x1c7446c89171e0a 0xaa408281010c8e 0x3d9c42e880f10be 0x15f464786c71a16) (w 0x1b1c6858f6710c6 0x120c5ea4359991e 0x3c7c42e89171e0a 0x1b1c6858f6706b2)) (q (w 0x236442e4359991e 0xad425e435d901e 0x2cec5c18f6715ae 0x1bb4024835d05f2) (w 0x323c3638ba50afa 0xb6c1ac811b136e 0x1c15789030c96 0xfbc1fa8f0486bb))))) (q (q (q (q (w 0x1ed44ef81cd0742 0xd4c42e883f012e 0x29a1c3c093045e 0xadc406807b0052) (w 0x2e0c7b386bd15ae 0xd74034838705f2 0xd644db811b007a 0x323c48186c70c96)) (q (w 0x3b4003845f055e 0x14fc63f406985b6 0x2e0c45082b50456 0x37406c80d51676) (w 0x15f4300885705f2 0x40452e816901da 0x1b1c5d2862f0c9a 0xb6c0038069191e))) (q (q (w 0xc1c4ea40a784fe 0xd666b580728457 0xd7659d821506fa 0x215c06e88171142) (w 0x5a416d80a71e3e 0x215a053c0ed00d2 0x29e03480a70ab2 0x1b1438b80db0fad)) (q (w 0x3b442e883f1e42 0x2b5c04f8570870f 0x342c42489b70d7a 0x2cec5c18f67056a) (w 0x2e94053838705f2 0x404363864b0c8e 0x1a40b48c8f1206 0x3c7a034c0ed05b6)))) (q (q (q (w 0x205c450833306ba 0xbe430980dd115a 0x3b4157816910ae 0x3ad477c828a814f) (w 0x1f5c08a863c855f 0x36c06b82af0f8a 0x245c241835a822b 0xc1c08a82af89ae)) (q (w 0x20fc7908ba50882 0x203c435886310ba 0x1b1c080864710be 0x3b40538007191e) (w 0x342c06e8f68822b 0x13c26a884681bb 0x21cc0a7807b0052 0x1af456b811b170a))) (q (q (w 0x2cc06e81f3136e 0x45417c8b830e6a 0x1984481864b08be 0x29c0348c8f0d8e) (w 0x21ac5d283868053 0x1b14563884680d3 0xa40b4806901ba 0x404363864b0c8e)) (q (w 0xa60538c8f1206 0x3a3c0398bdf0fc9 0xd2442c8a8b0f6e 0x104c2348f710686) (w 0x13441fa81170992 0x37dc0968f811e8e 0x18bc431880f10be 0x2e9448187090e3a)))))))) (q (q (q (q (q (q (q (w 0x32c4358c8f0d8e 0xa406581d702d2 0x9aa034c00701da 0x29e01e82d11c1e) (w 0x216406ec0490645 0x21ac407885f05fa 0x5a404f8c8f0e3a 0x240c325811b014e)) (q (w 0x2f7c4364115936e 0x2e9402387c10c6a 0x2162096cc8f0d8e 0x203c42f80dd1d1e) (w 0x27c08a812d00e6 0x26dc08d80a702d2 0x240c38e864b00d2 0x217c01480ed191e))) (q (q (w 0xe72034c86b101e 0x194c1f383af005e 0x37606581d6814f 0x22c41a58117014d) (w 0x208c48186f3111e 0xee440841159192 0x1b641348eaf1d72 0x19cc265803d09a2)) (q (w 0x12c42be8115074a 0x192c06a80d90196 0x45641188bf1206 0x3dc408b86d91021) (w 0x1c7444788b100d6 0x240c384864b191e 0x7ce4648823117e 0x9cc0398a270255)))) (q (q (q (w 0x1f6c3ee841303e6 0x9fc25881150a4e 0x2cec0b480d90196 0x22fc17c80dd0c5e) (w 0x55429981be822b 0x1aa41248a0903a6 0x64c30080010c82 0xac40808a5d1676)) (q (w 0x1ca095c2f915b6 0x220c409837d03be 0x2b6c13f812b037f 0x15f417e812b85f2) (w 0x1c7406a80d90962 0x3a8403941df991e 0x1aa41248a4f03e7 0x180445880930002))) (q (q (w 0xa7c0808a5d04fe 0x4ac17c8adb0562 0x4ae17c8adb037e 0x240c384848908d5) (w 0x23340218072837f 0x6fc08b84891d1e 0x1f6c3ee84130256 0x32c25881df0a4e)) (q (w 0x1b1c0b480d501b2 0x240c3258c8f0eba 0x454158862f0d42 0x10e17c80dd15b6) (w 0x37629985310c51 0xa407680070085 0x74c108404380d2 0xb645c3825d0326))))) (q (q (q (q (w 0x19d44c686c70e3a 0x46478c837b0cee 0x45641188bf05f2 0xe2c039804d0cf5) (w 0xcec1a1892d047e 0x29ac59f848101d2 0x9fc08a809309f6 0xb4444740e9885e)) (q (w 0x3743bf40e981d2 0xac403d811583a6 0x1af456b81930eda 0x2cec6478adb136e) (w 0x3a617c827f01d2 0x1db404f825d0229 0x26dc35e8ad70326 0x5a459d8c8f15b6))) (q (q (w 0x1a417c804301d2 0x10e01480ed04fe 0x242c36b807f0fc1 0x203c27980ef00d3) (w 0x8a442c8093107e 0x20d41df8527064e 0x1c217885309f6 0x3c8407680290962)) (q (w 0x3be2074c0cb0086 0x191c183807f1d6a 0x28c0808adb1216 0x217c07680e902d2) (w 0x1c431886b101e 0x3a60218f21107e 0x13ac3ea4115936e 0x9b41d183bb125a)))) (q (q (q (w 0x25c27887b50906 0x214c29381150126 0x20fc01480ed000e 0x5a208ac0431e42) (w 0x20fc07481151dce 0x2ac27d40e98086 0x2b6c0a288730196 0x5d4467411585f2)) (q (w 0x7b401e888f0ce6 0x232442a80a3177e 0x240c32584b11046 0x5a4647876d01ba) (w 0xbe456d8735022a 0xa4003804301d2 0xda4234400781da 0x132436c84130afe))) (q (q (w 0x3e047a384d1022e 0x3d9c40689af1522 0x1b1c06580d9000e 0x240c384864b0e3a) (w 0x5a4647876d01ba 0xbe456d8735022a 0x3b4014804301d2 0xac403d8570800f)) (q (w 0x21cc35e8ad7136e 0x1db406e80070662 0x2cec6478adb0326 0x3b402180e905f2) (w 0xa602b8366800f 0x10e1368a590399 0x18c4003c133000d 0x1a8432d87e481d3)))))) (q (q (q (q (q (w 0x214417c8b2c81db 0x222a08acf2510ce 0x3a44548867078a 0x6fe0c38d048257) (w 0x132a0efc0e910cd 0xf40124211961a 0x48e0578122804b 0x22dc03587870119)) (q (w 0x323c38e808d903e 0x77c09181690712 0x48e074888b01d2 0x266c26280130e55) (w 0x36c4012423f830e 0x3d5411189d10bae 0x343c12781630b4a 0x962b7861716d6))) (q (q (w 0x944e7800f039d 0x17c318823f0306 0x1c318823f04fe 0x1c41b812b0246) (w 0x17e2848626804b 0x1f1a091c81106f1 0x86410b88b70b02 0x134376865b0592)) (q (w 0x1a840af807306fe 0x1c647862f0d8e 0x57e01280e910ce 0x46c3c388b70245) (w 0x73e481864b0762 0xbe403580dd0245 0x2ddc0e780490c86 0x323c3b6871d0696)))) (q (q (q (w 0x180446289030e12 0x57c0b4810114ba 0x57e01280e910ce 0x57c0e7c0e91115) (w 0xbe431b81d682bf 0x4ac0af863110ce 0x23408d41d7800e 0x240c3258c8f0e3a)) (q (w 0x7b408b85588447 0x40452e8601118a 0x75c0b488670446 0x57c31880250962) (w 0x960e780070256 0xcaa034c069136d 0x3741bb415f9166 0x323c3b680a305f2))) (q (q (w 0x75e45b8806839f 0x940f6c0e910a1 0x74c06a80768447 0x2cb443882a50542) (w 0x75c17c8b831412 0x323c363881f116e 0x77c121862f0c9a 0x3a444580e90446)) (q (w 0x12e40a581ce83af 0x73e080864710ce 0x219c1e0866d0f8d 0x9409581450c62) (w 0x219a095c00703ae 0x1c7405189b7011a 0x3a4428888b191e 0x236012812b02d2))))) (q (q (q (q (w 0x4ae0c6814b02e1 0x11ec23f84290cc9 0x354095828e82e3 0x246a06ac2431a3e) (w 0x4ae1e586d7140a 0x14f435f849b04f1 0x77e1368170831b 0x322111cbcf0869)) (q (w 0x107c1338a530362 0x17442e681670826 0x242c32387530972 0x32605182430202) (w 0xa3414f8011018d 0x7341a8802302ca 0x4629283a3086a 0x108a011cbf107e5))) (q (q (w 0x6c62e885cd087a 0x2ad211fc2af1149 0x19cc44542498716 0x76436b8507007a) (w 0x9b43dc424f8196 0x3abc26889291622 0x5a4278842f0906 0x26dc3628093012e)) (q (w 0x240c325824f0dda 0x99e1578880849f 0xf32135c1510a45 0x48a139c41309a2) (w 0x195c1a641238db2 0x1f5a13cc0a3013a 0x5b4147828d04ba 0x19047c4425d804e)))) (q (q (q (w 0x1a7c4d4802d03a6 0x10a164c09d022e 0x7341a9826d0182 0x46412e811c8087) (w 0x19aa060c67f0d6e 0x178c0d6425d905a 0xe7c1e4892c85a3 0x18c44d742d9998a)) (q (w 0x123c08942db9d5e 0xd2c3968a828227 0x2a443b287b707b2 0x25f45688f810912) (w 0x245c3b243279206 0xcce28f85d08663 0x3bca1a6c85302d1 0x1d4c2e884131a1a))) (q (q (w 0x4f43ec43518202 0x4f63d5878918da 0x4f609e84e71651 0x1ca0e4c1c900e5) (w 0x15c03941818302 0x6160c2807280af 0x1ca0bbc17700e5 0x7e40e5435392ba)) (q (w 0x60e0c180728397 0x1ca104c20900e5 0x89c039417982f2 0xd6e5238072844f) (w 0x1ca1aec1f916f9 0x29440394369939a 0xde6600807286ef 0x1ca1bdcc5300e5))))))) (q (q (q (q (q (q (w 0x24dc039437d97f6 0xe265728072870f 0x1ca1ceccfb00e5 0x25d403943a19992) (w 0xebe6a580728753 0x331a1ddcc6500e5 0x7e471443c583f2 0xf2e73a80728793)) (q (w 0x1ca1e6c53700e5 0x2b4c03943d38dd2 0xf66759807287ab 0x1ca1f0c77d00e5) (w 0x82c03943e797d6 0xfa60fc8abc8417 0x1ca1f5c68b00e5 0x17e403944019a1e))) (q (q (w 0x10d64dd80728807 0x1ca222cb2500e5 0x7e407c41ef83de 0x111e327807281f3) (w 0x1ca224cc8700e5 0x168c03944678966 0x116e22d807288d7 0x1ca043c08700e5)) (q (w 0x49403944778aea 0x3c60788072824b 0x1ca118c23100e5 0x3b5c039447b9ab6) (w 0x127634380728937 0x1ca250c5bf00e5 0x56c0394137826e 0x7e60fc82d282b7)))) (q (q (q (w 0x1ca169c6e300e5 0x21bc039407180e2 0x12ae5ee8072894b 0x1ca011c02300e5) (w 0x21403940298052 0x216028816880e7 0x12ce1e487031251 0x32c225ac007112d)) (q (w 0x1e9a11dc4b50476 0x7742f6855f0772 0x13d43c7890d04d2 0x21424482f91c22) (w 0x8ec3fd8ca11d4e 0x3d8c40088090afa 0x77600388050fe6 0xfd428685110b81))) (q (q (w 0x157448c843d016e 0x85465284891ee2 0x38443ae8709010a 0x1fdc647890315b6) (w 0x3d8c17c880503ba 0x9fc3f988091002 0x277c02141dd800e 0xc1c10b8e108087)) (q (w 0x3d607a85148477 0x17321dcc27f0969 0xcac21ec5330a5a 0x15f408087530657) (w 0x201225ac8670486 0x9fc1e484b9822a 0x75c40244bd8a52 0x12f625a84bd0983))))) (q (q (q (q (w 0x7d413484d11ebd 0x32c2cb81db0b3a 0xbe45048b2d035e 0x12f42948ec10486) (w 0x1cbc20f833283b7 0x7d6322863d0c6a 0x2314018826b1ae9 0x40452e887301b2)) (q (w 0x9041418281029e 0x18bc32682a118fe 0x1b1c5c18b3b0326 0xbe4647876d01ba) (w 0x7742fe857d100a 0x9ca018c86703b6 0x19cc52984cb007a 0x2d444544193874a))) (q (q (w 0x219c402824f04d7 0x3122018c1db0062 0x396c01841db802a 0x1b1406581928063) (w 0xc431881dc849f 0x38c00086688063 0x242c35e88710142 0x1f22050c62f0c9a)) (q (w 0x3ec5fa848316ca 0x2fd2071c27f1012 0x38c0b441dd8912 0x9fc40480fb03ba) (w 0x77624488ea81c7 0x202407d80e3010a 0xc402a87f304fe 0x1934612896681c7)))) (q (q (q (w 0x9ce17c86d10d6e 0x18ba140c7cf0a29 0x2fe4484427384e6 0x1db4140831e8507) (w 0x58a140c6c70e3a 0x38c654419f833e 0x216202ac03100aa 0xcaa071c7f3039e)) (q (w 0x1d4c2be80e30486 0x18c407f80e38202 0x28220e7c05502d2 0x6bc0e78ec10486) (w 0x332c2d983c507aa 0x73e01880550c62 0xe8c405835d07a9 0x27da0e7c031039e))) (q (q (w 0x90c4a485d10196 0x1fca195c1010ea6 0x153c23c41d783ae 0xa7c2f084130c3a) (w 0x90c68f85cd0ba2 0x1d4c31786b70a36 0x1440e781d70202 0xb7c0b880930e7e)) (q (w 0x93a199c03100aa 0x6bc19587f31d82 0x18bc33f83a50b32 0x6bc2c9832a849f) (w 0x396c071432b8a36 0x1662071c51b049e 0x93e1d281cb8396 0x396c1aec08d1009)))))) (q (q (q (q (q (w 0x5a40e780e3049e 0x18c42d9833301c7 0xe8c255424f80aa 0x75a199c031049e) (w 0xccc07180510656 0x93c1d181cf0b32 0x174412181d681c7 0x331420981010ea6)) (q (w 0xf3c4f68b9100a2 0x73c28d803101c6 0xe8c0e540e3849e 0x1742071c0e3049e) (w 0x104c080875306e6 0x146c13f80e31722 0x154318824f039e 0x72e13f84b881c7))) (q (q (w 0x72a0e7c3431db1 0x38e02a863101c6 0xfd42598c510a2d 0x1afc4c8833d0906) (w 0x3240b441d7874a 0x146c433824303ae 0xc425a81cb0792 0xd7402a8631100a)) (q (w 0x2dba064c0550c62 0x28401682a1054a 0x1ff417c8a090d7a 0x12c4042857d0fda) (w 0x7d2050c1330276 0x21c421e82d7029a 0x1d4c18a82a1054a 0x18bc08082730c9a)))) (q (q (q (w 0x90c042857d0142 0x38c0e8853d1d82 0x72a050c0310192 0x28605080550c62) (w 0x219c135852508f5 0x15f4156852501fe 0xab404680310142 0x23601880a10afa)) (q (w 0x242410881af01bd 0x48429280890022 0x1adc13f80310142 0x3aa2008c08d0c5e) (w 0x18bc32680110a06 0x32c4709856305f2 0x144292857d055a 0x23476080310142))) (q (q (w 0x2012008c0550c62 0xb7c23c4031800e 0xae41b08435000a 0x4a2044c03100ab) (w 0x36406a87ff0a3a 0x19fc0518bbf0d8a 0x248c3a0862f0d6e 0x4043a98243087a)) (q (w 0x201459d8a09059e 0x323c363815f103e 0x219c121862f0d6e 0x1304008808902d2) (w 0x22413f81148113 0x1b744624089900a 0x2860038a16811b 0x232a044ce5b0111))))) (q (q (q (q (w 0x201421e881f0a32 0x4043a988670486 0x1afa044c0110112 0x5d41a640c98946) (w 0x21cc40f88cb1e4a 0x9fc17c8b8301ba 0x18cc2fe88670112 0x323c3b686c70a4e)) (q (w 0x3c9206ac8050022 0x17f4044887302ea 0x1db406e8adb0c66 0x207c43382f9191e) (w 0x5a440280111196 0x18cc06a87c70192 0x396c1ae88670782 0x32611c818a8113))) (q (q (w 0x24e206ac94b0ac9 0x2a1206cc1b3042e 0x1b1c18e8aef0606 0x37e0808a5d191e) (w 0x222071c2a51aed 0x3bda08ac7f301d2 0xa2414683030432 0x323c363831d15de)) (q (w 0x3a9a09dc62f0d6e 0xcc20afc27f000e 0x18c40af41758696 0x2220afc089022a) (w 0x1434134418b8c62 0x17b434080b70b42 0x39a40cb89190bde 0x16c652848912ce)))) (q (q (q (w 0x3d8c3f687fd00e6 0x9fc6588e6b1cda 0x214647875d0d8e 0x57c00880891d56) (w 0x18d202dc115000e 0x2e141208bb9004e 0x3df450482fb0d3e 0x39ac3f687fd05f2)) (q (w 0x16c0dc862f0c9a 0x447558007022a 0x282202dc18b02be 0x1a040da81290192) (w 0x23ac30585e10bde 0x5046528489032e 0x248c3a08c8f0eba 0x1fb43fe8701010a))) (q (q (w 0x3b047b188091006 0x323c363800704fe 0x2aea05bc3b90022 0xaac0b3890d032e) (w 0x1b841b6818e8193 0x45610b8bdf1656 0xee2094c9b90291 0x113c35d41419d82)) (q (w 0x53c322872f0a42 0x85c10c8b8501ba 0x3df417c8a0905f6 0xaa40a081b904e6) (w 0x323c3b6805b0a7a 0x3aac05b862f0c9a 0x1c40483b90022 0x23ea008c0890c62))))))))) (q (q (q (q (q (q (q (q (w 0x44428405b830a 0x440e287f08113 0x7c04440b7800e 0x1cfc19a818c8113) (w 0xc604480308283 0x22600887f101d2 0x245c512811f0ff5 0x3b342448215035e)) (q (w 0x6040b4835900ae 0x1fcc40480890052 0x18c401840e9800e 0xc431880b701d2) (w 0x2de01080f68063 0x3282018c0110062 0xd9c0b48a9105fa 0x1fc4481897d1012))) (q (q (w 0x1e2a074c0070022 0x1fcc074805317a6 0x1c0188c8f0d8e 0x541e8829a81d3) (w 0x3e041fa815707e2 0x323c363836702d2 0x1fcc00887f11012 0x14c0fc411f800e)) (q (w 0x1a84074811f007a 0x2dc00380310c5e 0xc6044801f0022 0x9601880251009) (w 0x9400881ed0fe1 0x2267ba8a78804b 0x96205bc0a903e5 0x2a400c829900c6)))) (q (q (q (w 0x4407b8121030e 0x9672d802481d3 0x2e6a08fc1810949 0x32445a781631126) (w 0x2a40318259004a 0x52600887f10032 0x5220abc7b717bd 0x277c0b44149800e)) (q (w 0x941fa85431f02 0x8b43b08c5682bf 0x2a4031814902be 0x1fc440480250032) (w 0x1fcc0448011000e 0x50c0444063800e 0x18e00387f300c6 0x119c4908e9f00e1))) (q (q (w 0x3e042418169016e 0x443f881811236 0x1fdc1fd80071012 0x18c044c78b0062) (w 0x3dd45c140b7800e 0x1fcc64786c7016e 0x123c08840b7800e 0xac415a82f50926)) (q (w 0x2ecc1d889d51236 0x86c3fe87ed1012 0x1e2c02287f707f6 0x2dc00387f30062) (w 0x47c044406380c6 0x1c01280110fe2 0x1fcc17b8adb1eea 0x1c03187cd000e))))) (q (q (q (q (w 0x3abc1fb838c8113 0x191456884e11d72 0x25f415882b5042e 0x20244818adb13aa) (w 0x1fcc17b87fd0fda 0x1f3401880070fee 0x18e003808900c6 0x1fc4012811f1961)) (q (w 0x2260318011000e 0x2e418b802f15ad 0x40db804b0406 0x3dc403e80a50cba) (w 0x18bc78a87090d42 0x122404280111206 0x1fdc3f687f31012 0x22403180850062))) (q (q (w 0x384c05980071002 0x28448c40a580c6 0x28600388090912 0x214050829f01d1) (w 0x1dfa050ccb11cce 0x98403f82170432 0x2ce5278b8502a6 0xc5c5f981911575)) (q (w 0x243405982f505e6 0x6e431786a11232 0x1a4c03f86408167 0x358c5278b850096) (w 0xc6418a82b512ae 0x28415681b90166 0x1fcc40480110912 0x14f404287fd0fda)))) (q (q (q (w 0x1c3fb862f0d42 0x29404480630062 0x3f2003c0631c26 0x18c4003401180d6) (w 0x18643d14007804a 0x1f62012c8cf1112 0xb34003403195be 0xbc471f841c80c7)) (q (w 0x72419283e7001a 0x1d14001400d800e 0x341bd80e7042a 0xc92006c0070392) (w 0x399c65880e70206 0x1a006c007001a 0x9244e14089933a 0x6bc0738055118a))) (q (q (w 0x33431a40a1800e 0x3744037844f0c5a 0x22dc04687e71c46 0x323c3b686c7103e) (w 0x3446588050142 0x1a050ce5b0c66 0x94400340a5849a 0x2de18580068167)) (q (w 0x1a05cc1c7000d 0x39c00340cd8392 0x3a6172800681cf 0x1a088c2e7000d) (w 0xbb4003414985d6 0x57e174800682a7 0x7020c5c2ef000d 0x18c125418d80c6)))))) (q (q (q (q (q (w 0x6460318246831f 0x1a0dac0630379 0x70c00341b784a6 0x6f617080068373) (w 0x1a0e0c30d000d 0x1f7c00341c385c6 0x71e4108006838b 0x1a0e4c377000d)) (q (w 0x223400341cb984e 0x75e44e800683a3 0x5ba0f6c37d000d 0xe1c003416f80c6) (w 0x7d626e800683e7 0x1a0fccc9d000d 0x318c0034203940e 0x9062388006845b))) (q (q (w 0x882121c473000d 0x2384003422180c6 0x92626c8006848f 0x1a125c501000d) (w 0x1844003424d91e2 0x9461dd8006849f 0x1f42129c06319a9 0x18c072425980c6)) (q (w 0x986333800681cb 0x1a134cdfd000d 0xf34003426b92c6 0x38603180e084e7) (w 0x1a14cccf7000d 0x24ac00342ab9326 0xb361f380068563 0x1a167cac1000d)))) (q (q (q (w 0x82c00342d78aee 0xb8667880068417 0x1a03ac075000d 0xfac00342e396d2) (w 0xb9e59c800685cb 0x1a174c403000d 0x18c31f41e583ca 0xbb66dd800685d7)) (q (w 0x1a177cf3f000d 0x7bc00342f39382 0x3e607c800683df 0x1a17ac9c9000d) (w 0x18c40c41ab8356 0xbe6235800685ef 0x1a0f3c1e7000d 0x27d400342018402))) (q (q (w 0xee01d800685f7 0x1a032c065000d 0x11dc0034087810e 0xc06031830085fb) (w 0x1a092c125000d 0x3c4003430b97c2 0x8c6118800681e3 0x1a186c49b000d)) (q (w 0x5740034317893a 0xcae3b1800682bb 0x1a0adc15b000d 0x19c003420f841e) (w 0xc96192800680cf 0x163a198c0630735 0x1954003433380c6 0x1e0058006867b))))) (q (q (q (q (w 0x1a2005c0630b09 0x18c164406980c6 0xd360318ef88593 0x4ea060c0630181) (w 0x34465406380c6 0x3ae412c83928277 0xa641a884d1048a 0x19fc25880ef01ce)) (q (w 0x3bcc1ca838b0c5e 0x3ce415286808533 0x388c7a68aa7176e 0x292c2d082990fce) (w 0x22dc44588c5011a 0x1db43638851103e 0x3409d8805191e 0x28672d80a1035e))) (q (q (w 0x174209dc35b02c5 0x27403d807d1902 0xc2c0fa813a8533 0x22dc03787e68277) (w 0x22406580e7103e 0x1f4a050ce5b0142 0x3ae20fac8550b06 0x5c72a8005197e)) (q (w 0x10441cf81cd06ae 0x26c30780c686a3 0x26dc2ed81470126 0x201406580e901ce) (w 0x89c0d183b706a2 0x1542228177034a 0x18cc0e8816300ae 0x6e4050800d0a4e)))) (q (q (q (w 0x162c0748a3680ab 0x51e1138448818f 0x28042098e171db1 0x19fc05186c50196) (w 0x5a442888050c5e 0x3402a8527018e 0x15c09d400d8142 0x41e01e810680ab)) (q (w 0x2012050c0a1000d 0x41c14741778d8a 0x1adc33f80a3177e 0x8e422a880510a2) (w 0x1f4a083c1490316 0x68e406884900de 0x41c06580e702ee 0x19fc64786c702d2))) (q (q (w 0x396c00680a10c5e 0xa6014803a801b 0x2012006c20b0019 0x18bc33f803d0236) (w 0xb9a083cecd0143 0x3e2a0bbc2c11472 0x10a41f884c907ea 0x3b0c22241a586c2)) (q (w 0x287455a88c8844f 0x7d46e587490882 0x5a464786c70e3a 0x6941138163016e) (w 0x10441c5839f039a 0x341868057149a 0x57c17880cd035e 0x2324653888e86a3))))))) (q (q (q (q (q (q (w 0x2444d784891012 0x1104084409182d2 0x3b0c1d780f11d3e 0x1b1c17880b702c6) (w 0xd5e186815f191e 0xd666408ceb0b95 0x292c10f84270e91 0x2324467888f0522)) (q (w 0xc22088bf1012 0xbc40d7816304b6 0x87e0668c8f0d8e 0xd6410f81590621) (w 0x1d4c737809106ae 0x104c48181010e12 0xc340af83511402 0x26da10fc0cd001a))) (q (q (w 0x246c398848308fa 0x7341f8842907ea 0xa4602b843506c2 0xd463f687fd00dd) (w 0x7d41abc6c50006 0x1c7433f829102d2 0x15c5268c8f0c5e 0x194408d41f5801a)) (q (w 0x4e419081051ec6 0x76c23f4291842a 0x5ec56f84831d3e 0x5a4362835083b7) (w 0x68c148800303b6 0x19fc64786c7001a 0x32c07381f50c5e 0x1dc40e641db843e)))) (q (q (q (w 0x87e02b8451149a 0x87c048cee10121 0x342ef8413085a 0x33429381db0b16) (w 0xe7c0d281cc83b7 0x2ad446741a58822 0x320210fcf81076a 0x22540628f630e36)) (q (w 0xd0c0048a450642 0xe842e083f1042a 0x1b1c38e821f07ea 0x15c06681af191e) (w 0x9c40eb81a502d2 0x16c41c581590af2 0x33412b81bd149a 0x3a402b8411073e))) (q (q (w 0x26006830d03b6 0x178c062cebf1191 0x40460c87530ba2 0x3340048a010826) (w 0x260ed80e90472 0x280406384130121 0x6f40048273044e 0x33429381db01d2)) (q (w 0x38fc1724009801a 0x246088818b05e2 0x1b1c32582910345 0xdec0fa8c8f1206) (w 0x3404480cb01ce 0x111c1bd40c78012 0x2406380910166 0x40c1ce4009801a))))) (q (q (q (q (w 0x3406680919962 0x28041a584ac818f 0x7bc05180731cd2 0x399c6588e6b01ce) (w 0x2404280f7018e 0x18c40064009801a 0xd5c0d140098012 0xa4a063c62f0cfe)) (q (w 0xc4411680870302 0xdec11282410222 0x21e06683cb05ae 0x3c20d1c0290011) (w 0xe246248239143e 0x18c408087530302 0x26540438a010826 0x92c45d41a5810e))) (q (q (w 0x57a0ebc631036e 0x89476182411c9e 0x149c0eb81a5042a 0x104c3ab41a5810e) (w 0x3aac735851d1402 0x68c0eb81a51cda 0x3404385270c62 0x5ec14e40878012)) (q (w 0x21c1bd80e90302 0x2a40f341a38012 0x4f6647871d027a 0x38fc09e82f10221) (w 0x89409c8ec30482 0xa40738e670346 0x3431880870302 0x544fd40098012)))) (q (q (q (w 0x2982006c057099a 0x312400a8c050e9e 0x110442840579282 0x4461788148810f) (w 0x21344238e7f1085 0x22a473f888a8273 0x4143f8413d918a 0x69620d88a88347)) (q (w 0x3b620ebc8270dad 0x27ec1a181a5834a 0x19fc0518bbf007a 0x1cdc58c41db8c5e) (w 0x7d63e2827903cf 0x27ec31a834303cd 0xdbc0fa86d7007a 0x21440468f05122e))) (q (q (w 0x36c40f88b7118a 0x1ccc1eb85fd01ae 0x22a429482f9127a 0x21420f3c8a9055e) (w 0xbe40f3816903b6 0x18cc00488050a52 0x8c0198de083b7 0x24c08d803d0572)) (q (w 0x18bc4db89c50cfe 0x7ca011c0cd1246 0x8c4024015802a 0x2406680550196) (w 0x141638afc8047 0x1052002c7e90572 0x3b641d6814b116e 0xfbc1a183ab0662)))))) (q (q (q (q (q (w 0x28c5df803d13f6 0x1b1406d862f0cfe 0x245c1fa848710a2 0x18bc33f88a91e0a) (w 0x2014293800502d2 0x18cc00481db0046 0x8e09e88ca800b 0x234445800b1195)) (q (w 0xbe415780d701b6 0x15649e87430a52 0x36c25b83db009d 0x21f420d8bbf01ae) (w 0x8c0a6805502d2 0x22a478284d718d6 0x214433f843f0e86 0xbe43178903127a))) (q (q (w 0x11fa011c529100a 0x1a00ace9f002a 0x13e00480050046 0x1560b48ddb0679) (w 0xc92027c851009e 0x46408e80cb007a 0x76e2fb8880827b 0x34b426b8415152d)) (q (w 0x207c45b888b1196 0x17cc013848703b6 0x5a436280a3177e 0x323c33f871d000e) (w 0x201402788510c5e 0x1600480050046 0x160028133062d 0x18bc15486d105c1)))) (q (q (q (w 0x120c00a4023915a 0x25f409e897b0126 0xb8436386cf0cea 0x32c15740158552) (w 0x154011801505fa 0x1b44301838e802b 0x211c3178917035a 0x15f400a884910aa)) (q (w 0x1da41694015819a 0x543f888091ec6 0x24400286310012 0x3ae200ac005019a) (w 0x10dc4dc85470afe 0x110428e85e31b32 0x2294453879b020a 0x1b4445688171142))) (q (q (w 0x1ccc647875d0c5e 0x8540064023927a 0x2f0c779400d820a 0x31446781af1e0a) (w 0x8c00680f10462 0x2400a800500e6 0x2e946cc86448047 0x124c24786df0da2)) (q (w 0x3c141fe862f0b42 0x211c3c884fd122e 0x2034424884f10aa 0x5400280730046) (w 0x10e436f40238012 0x16841c586451532 0xdbc1fa878107de 0x3c145db83fd1b36))))) (q (q (q (q (w 0x36143d488cf122e 0x22fc41180f1115a 0x323c368876d001a 0x5400280730c5e) (w 0x26e2006c0230012 0x2d6c36f86d11b32 0xff43178493091e 0x1e4448b84d71e0a)) (q (w 0x21243f88855108e 0x14039800d101a 0x3600286310012 0x32011c23902bd) (w 0x3600280731962 0x14740988bbd1371 0x228445288a70882 0x211c44088ad102e))) (q (q (w 0x323c38e862f0da2 0x5a2027c93d0e66 0x41410a84a900ae 0x2a02ac62f0552) (w 0x31454b805d0842 0x1546c2888f119e 0x24f43a1862f0cfe 0x1a6c0da400b809e)) (q (w 0x17409884f503aa 0x21544218ceb0272 0x13c0058849109e 0x323c38e862f0cfe) (w 0xd1a005c93d0e86 0x1fdc4ed8131177a 0x1fb43fe88011012 0x323c38e800b0fe2)))) (q (q (q (w 0x34004893d0e66 0x63c4b0400b802a 0x26e4356809d02d6 0x4c45d28aa700d2) (w 0x228445282a90882 0x1b4444088ad102e 0x323c38e862f0d6e 0x3a7c1d78272809f)) (q (w 0x12240b482af0196 0x85417889170906 0x18bc36881050882 0xfe41f186f680ab) (w 0x34b456a8a970872 0x233c48b8f0500ba 0x22fc4118d85111e 0x18bc33f804f00aa))) (q (q (w 0x240c21f8c8f0e3a 0x2a642448b42809f 0x34b456889170bb2 0x215442388430722) (w 0x1c740278849109e 0x34b456c404f991e 0x39ec7578a9109f2 0x1fec65087f71baa)) (q (w 0x2c02787fd1012 0x323c481871d087e 0x18c400a800d0012 0x143c37c4005800a) (w 0x39a438381ef0696 0x3aac7358ea91962 0x34002808501ee 0xa4002c009002a)))))))) (q (q (q (q (q (q (w 0x2429481ed0017 0xaac03380ea801b 0x1400480cd001a 0x560128898801b) (w 0x22043cd86191121 0x21fc244844a804b 0x106454b40299026 0x190c31a86df099e)) (q (w 0x34b402e8ad10bb2 0x9401483910ae6 0x18bc33f8409002a 0x24f43a18c8f0e3a) (w 0x90200ac1010ea6 0x1941c480571d86 0x545f686d2804b 0x3b3200ac11f004a))) (q (q (w 0x233c73f81af0302 0x3c446488ad111e 0x52012c93d0e86 0x18cc012811f1962) (w 0x2c00680050012 0x6dc1c482fa8017 0x2400685270016 0x26e44ea4009800a)) (q (w 0x58c15e82e68017 0x360bb81b90412 0x1400486310415 0x2dc0e08162800b) (w 0x5613d85da8013 0x960928111010d 0x2022014c1d702d1 0x6f400a404f8346)))) (q (q (q (w 0x202407d8c44802b 0x3ec78087cc80ab 0x39c73340579012 0x6e40a3816280cb) (w 0x26bc20d81f080d3 0x1c240b48d2114ae 0xf407940739206 0x127c002408793aa)) (q (w 0xbc425340918a56 0x1a47c840f382be 0x57c0798e67016e 0x33404840f38316) (w 0xd9409f817a8123 0xf940b4411188a6 0x4bc1a0411f9b62 0x5a408f80f7100a))) (q (q (w 0x9cc30f80690222 0x140de80910166 0x224088c0f30472 0x1b440888024823f) (w 0x3c09f40258c5e 0x399c0e0816306f2 0x2cc0a4813b004a 0x140798111023e)) (q (w 0x14ac23d8004804b 0xf544ca40f3819a 0x446066852b000a 0x3c4c36b83dd1db1) (w 0x47e404888f0146 0x208c45680d300dd 0xd14421406f917e 0x211c50787d2824b))))) (q (q (q (q (w 0x4be3f8884f1086 0x116a070c0e10f15 0x33400280250a56 0x4f610e8cb08273) (w 0x12044c1390111 0xd4a09cc0250942 0xf40e485bd039e 0x2b7a09fc0a30e32)) (q (w 0x56c001813f135e 0x5a40af82f11b96 0x4dc0078368827f 0xc08f8854826f) (w 0x5409b815b027e 0x28dc209842d02d2 0x4e401280051402 0x56044815f019a))) (q (q (w 0x1ba08fc13702c5 0x372c001812f1dfa 0x1bc05b811e80df 0x140af82f1002a) (w 0x4e40dc80cd004a 0x6f409b8272802b 0x2dc034406f800a 0x57c00a8e671962)) (q (w 0x56012808900de 0xc2c22381850839 0x560028025002a 0x33429583d50009) (w 0x5a44a18056804b 0x6141ea847b094a 0x54065800501ce 0x15e04880cd0a56)))) (q (q (q (w 0x381a034cee70249 0x178c0348f631942 0x3cc01281690dd6 0x33400a80cb00ae) (w 0x960028091027a 0x128402bc61f0009 0x16f40e44069800a 0x1be22d8a1907c2)) (q (w 0x1bc044c0c702d1 0x18cc00a80cb01ce 0x2432037c005004a 0x32ec2e9827d053e) (w 0x7242418cb501e2 0x15742b485bd07b2 0x116c09b83e102c6 0x5407481c30372))) (q (q (w 0x3ac00280250c66 0x382048c06f002a 0xab43fd87f71942 0x61425289430fda) (w 0x1a400a80cb01de 0x1bc00280250c66 0x5a4063809102d2 0x1a600a80cb0122)) (q (w 0xa2c18d8303031d 0x33440008a1d0d52 0x12445480cf0ae6 0x72428d82151116) (w 0x192c02881af108a 0x1b44481843f0e12 0x24f43a1862f0d6e 0x2140518ddf007a)))))) (q (w 0x201406580cd01d2 0x5403280f700ae 0x32c2000c02500d2 0x1a40c28001094a) (w 0x16f41a94001800a 0x96766800f002b 0x24c185020d 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351657058350),(1,1277980),(2,1884206),(3,16107888754),(4,12684951709),(5,15089887038648113971232),(6,1121496924005982254),(8,15054128486196711784473),(10,1085494517078302766),(14,9150643533480057020530),(15,16711803063),(16,13893034017),(17,12617728051),(18,8892371072360115388462),(20,8855401025758547927054),(24,927827291051507744),(25,190229135450138),(28,118211594543287),(29,14362992823),(31,19109680905698101652654307808546906138),(33,7933032308978427805810),(34,113259361722383),(36,8855477580356082991130),(39,1116992766367498270),(40,1761313),(42,11807033199947728289822),(44,132506654990481),(45,127558852665390),(46,10551947481160811274251),(47,940869492616817985692468125768),(48,3689560502618242146321),(49,2312442299751138332531257260654624),(51,100616723734642),(53,193519348719648),(56,833264898251276334),(57,74961444560393529729794079),(58,12281856078),(59,30225064149929771279728650),(66,704545),(67,747630526579605519),(68,963870386284658714),(70,1080992568865349731),(77,117659959230487),(80,131950992162842),(82,12282405043),(83,454634856566628982002629350540937854599182),(88,1040449725315358862),(89,12148170866),(90,8892371075658583056529),(91,12685058205),(92,15772000427),(93,12987489691780497276944),(94,8892371093803142553736),(96,1072090532207275337998464704534),(97,75264635128894884081279129),(98,9150639029324633497699),(99,819740899927130138),(100,4464508412844644319273),(102,15771983918),(104,127008022913113),(106,297137347420929252496962289698),(108,11142315362309238022189),(110,25502195772),(111,19940509272580542821514415495455195168),(113,487304289940056460222410881779130421264418),(114,34457706651298199509360650),(115,14698127515),(116,12013887643),(118,130869909538296972857040910),(122,3925317732327428008371228157758173362503524378),(123,12214255649),(124,8633923003842873409583),(125,100063678767134),(126,123323420558923465891250201),(127,1080993118353580239),(128,420),(129,9731956782),(130,66524144861216),(132,119309226369078),(133,7139655792371633129678117485674521),(136,8080601739826601812014),(137,7708187195749577834217659880382496),(138,31240868783359909914327059339065503328946188836898),(140,1288047087694594070),(141,1288047087694594062),(142,1288047087694561294),(145,3189163110394501643049403820638840879067545610),(146,579421832443605242671085830175),(147,15089589791725851959306),(148,31738066351074601834184738),(149,69823103431138356519755798),(150,299611714386699475165250732047),(152,15054128497742993547296),(154,616563963000163936112596926579),(157,93468824289326),(160,1121523315238363278),(162,986406528108871734),(163,11342585902),(164,12617859226),(169,103366039781530),(170,14905419600110310195234),(171,30226576909051203105972258),(174,16711606453),(175,12617924762),(176,981902930159788147),(177,12081004712),(180,1753174),(183,168229104672791),(184,8523382169133892862102),(185,1324114369164148775),(186,34458186338704462734549024),(187,136901479964718),(188,127004935774254),(189,11812397102),(191,127008761258153),(193,127005875298350),(194,15503515694),(197,11946770586),(198,1342130966025822218),(199,1378164161628233746),(200,1378131176279400466),(201,581898014790398278840720031775),(202,3568508561317665567574710873074544053856681994),(204,130869909533786226404089873),(205,1612345298024603689),(206,8080218887670598983702),(207,101716906573991),(209,819721655856398366),(210,8855419003327109185558),(211,544983388365463574),(212,15089887040847741313058),(213,1049439330035351702),(214,4464634541675314372640),(216,916177787546131378791088799762),(219,12282388594),(220,11611234350),(223,127558852731063),(226,100616455241842),(227,12349530226),(228,1022413883913125934),(229,1080993118353178778),(230,14228750536),(232,136904365744242),(235,8855256858343669751822),(236,8080367521303252688919),(238,66528171712568),(239,8523382168583398432918),(240,1020099166066955370942114816029),(241,9187523502030688821363),(242,100615649935474),(244,1058470170803470504),(251,53199119357155449502834830),(252,120960977617053),(256,136904835522726),(257,12416622746),(261,16107626542),(262,6126015639875505131857889691025419),(263,16711606444),(264,8855495625552529277082),(265,121504155983932),(272,91284894117780385517895718),(273,9150643533480527052914),(274,132503030833198),(276,120410953392282),(277,3221594144),(279,968387732626915470),(281,136904701304985),(282,571996609764109550677930729494),(285,3758481453),(287,69521278376587312035520538),(288,100617327837352),(289,824252201572737178),(291,136903292002418),(292,1040432681274671254),(294,1058449278807416946),(295,124257230577778),(296,1022418831782789166),(297,8043185755498802724874),(298,983070),(300,3320567071050024763402),(302,596758131408097923638817374322),(304,1085496714423672977),(305,96722773211589328304013344),(306,8486186851289478258711),(307,65894390196733391468224538),(308,103915124400158),(309,136354609946738),(310,119311441690777),(311,127008761372879),(313,846769099258085422),(314,1053958324973297819),(315,8634116677870652891278),(316,193140409412957761349448032266),(320,560801957901843578461484892612726463152160),(321,71032915316054894205812850),(330,131953543487632),(332,916146359717950851494646571027),(341,100616723710066),(342,127001244287006),(343,968323949811458074),(344,846776797584769139),(354,75263602079690012673384598),(356,262474420197709230964178378775),(357,48384350765078),(358,129205233991726),(359,129204562903086),(360,4464630038075687002144),(362,5821351172800296222507428781244448),(363,986388935117963421),(364,8523382168583600185458),(365,8892294513909993750560),(366,8892371096552592826482),(367,136903762043084),(369,16711606441),(371,136901547188390),(372,8892154900677513232430),(373,282280554021248159845097685010),(374,132506923581613),(375,100617461899414),(377,13356163186),(378,100616924930162),(379,1992482575181083197450),(383,1058466322915647630),(384,47521726481593261926847855885872709650),(386,1053969320290738291),(389,12148097178),(391,1085496716369961130),(401,871546361352655673867836211210),(403,2454453844713264616878167260741664),(404,132505581248657),(405,129208119345198),(406,69823546725036846611693599),(408,1072090531616979522691956727830),(409,34457595844717575797997599),(411,14832836817),(412,14430052505),(413,121510733349021),(415,136903761952921),(422,282280554353289553171869614098),(423,1468229558850879559),(425,127558852591662),(426,9150580474289180573846),(428,916150591106109664907825397814),(435,118211393020046),(445,11812552750),(447,75264487744112170787610739),(448,1058466323519627468),(449,93468958605373),(450,65890700316498841330507798),(459,61964384938171274156474513),(460,131951059394575),(468,1044962122311065646),(472,43435876941838),(473,26297162157928485549760538),(479,120410617782426),(481,1040449725315334286),(483,9150548930941860364320),(489,1121523315976249390),(490,127008761372718),(500,128654740119599),(502,1085494518957351078),(511,986403230916870298),(512,1040432681274720302),(514,409845160357314579),(516,1666451723256750181),(518,20106683054458123760474751245190709280),(519,15054128486197316149280),(523,130872971697813208642543630),(526,96768433111086),(529,12470404365078758055954),(530,511825889608658945858178486160667854905398),(533,118211795902578),(534,120410819158130),(535,120410953375858),(537,8523382168583801094294),(542,203417369485362),(543,3514715),(544,1441218405239021600),(545,5905973277),(550,8892389116448727556303),(551,58830448975883),(552,132505379938511),(555,1117016967100424306),(556,1103511116020621519),(558,15503999127),(564,1540279456911474758),(566,1540279456911376406),(567,1540278906820018198),(570,247724370401951767),(573,127008761307182),(582,1040449725315604622),(584,1837523629521862681),(586,1058472920455176306),(587,100954161428939081547038734),(588,297135835857889432578000748568),(596,15975272211790069760031),(605,1558296054712582170),(607,6714970653592272502815),(610,1058472919313989746),(617,32342455257719094366240786),(621,247615512838154373681889140763),(626,62262557654456870746898446),(630,1117005965138223182),(631,4464634533977927385120),(632,986407080079573106),(634,7785373756),(635,168777316712458),(637,986406526230118514),(639,164713282785576419195440857789105092943895),(642,9150666050926557913120),(643,355810211233259542),(645,986399382491603098),(655,194620672491619),(658,129208120270962),(659,15705358563),(660,15436898419),(661,15705333875),(668,1349352992479039400816844978545012863190450208),(669,136901614207129),(675,113652235457531251960594505),(682,1040445322906222615),(691,3691380761),(694,517972787932479526),(700,1117020816129196200),(703,224307083714632),(705,1585333595126628381),(708,75264155662188648540119154),(723,122414291183437625738649622),(726,128657693171867),(730,1121523314097201198),(732,2332729671694228797331117286088726),(737,5030577385826887031120355440132128),(739,127008761372855),(746,25841274978329),(747,124808731189362),(748,409868250168680467),(750,134154512908402),(754,164379270201354),(762,136905640812658),(765,136355885252788),(791,432),(794,213857293451274),(797,218255339962378),(800,222653386473482),(801,224852409729034),(802,15089887040847405711394),(803,3449143),(804,3481903),(805,3514655),(811,179772432990218),(812,66526359322649),(813,166029410197518),(822,1121516718168154226),(823,3416349),(825,1058466322848104590),(826,3383583),(830,109411771653782901061181479),(831,3547423),(833,32947139636544433371283490),(834,123624471422193758974001184),(836,3187043),(838,3186983),(842,3186987),(847,463901001343385614),(848,3547439),(849,129208120172658),(851,3186995),(857,131955758317720),(858,8744743097464490475634),(859,3547447),(860,1121496924475826326),(863,127008090284239),(865,1711434386572542012),(866,10551929453568162258970),(872,3547457),(873,69521278372140892583297054),(875,17594266599438),(880,3318099),(885,74962034874231481420374103),(886,355810211233259546),(889,3514703),(895,2039838),(898,8855491117547875131471),(900,3514711),(902,391843957598060575),(906,532359555005559852862892752910),(913,1040455772025577518),(916,9150548930945954291766),(920,85767275937822),(921,3481959),(922,136351656902713),(928,3416427),(929,3481963),(930,3221487645),(931,1080990366620311591),(933,100617260548239),(937,3449203),(944,12282306713),(956,190221619118106),(962,1824007879146070043),(967,66526561099856),(970,517972787999858726),(975,255045873156951779398740230154),(987,222657816272968),(992,14942074387581001416719),(994,14351814606019314769930),(1005,1017933926604423282),(1009,1058473471284658290),(1010,1072086298937728802744458010638),(1015,1022662088029581465168818470943),(1034,995359293350281248),(1044,11437499269896189689875),(1046,1085496717511073962),(1049,4464630028177397710880),(1050,990912328974418034),(1054,30224916589484681816432654),(1058,1017933376915914866),(1082,97024377391581003019190294),(1084,30225064172451617707278346),(1109,648584874647511056),(1117,1117016964482875506),(1118,129208187412594),(1123,93694961001327506592374815),(1128,131949516464243),(1139,1058459725644046478),(1141,66528171720760),(1143,3449209),(1153,428),(1157,30790016974870),(1158,66527433523256),(1160,103915862761628),(1163,6107627552),(1164,66528238829624),(1168,968374537346556018),(1169,416),(1170,4464634531776756580384),(1172,1058466873409683663),(1182,424),(1192,981902930159517811),(1200,1396182408629731366),(1205,8634058129426230091926),(1211,4464630030378300047392),(1213,193520154116128),(1214,3514721),(1217,522467588580966432),(1218,4464630029825859649565),(1220,127243907139973097386860582),(1226,8634062632476034154611),(1231,3449175),(1236,463901001410535438),(1237,70730241089731879131857010),(1239,1117010367546597430),(1241,3416445),(1243,17594266632214),(1244,1842027227269890082),(1247,486447589735653418),(1257,8486484121853924925523),(1258,4026925088),(1259,100954161410918086504693774),(1261,1053905541636317214),(1263,968391028141899890),(1268,127558852665527),(1278,3383667),(1280,1053962723422486682),(1281,522468138336845856),(1286,66528171884636),(1291,136347294523422),(1294,1117021357562339383),(1295,1666398390298755122),(1297,136349642858551),(1302,824258247879999602),(1304,13208332681418425950255),(1306,11806461172968749006865),(1314,1116992773346951200),(1317,517973337956999210),(1321,1058466323049865370),(1322,131951059410991),(1323,1117012560395837527),(1334,63779392733266),(1339,1914056233065988110),(1349,1058466322915647686),(1350,6715263390866586460175),(1351,66528171753532),(1352,1585333595462623264),(1355,481935743771099215),(1357,118761685901495),(1363,175925618802717),(1365,1085496717980950733),(1371,1040449725517127830),(1373,26391433527334),(1382,13960339658),(1384,1585333594590093344),(1389,4026990624),(1391,5905842205),(1393,522468140215926816),(1398,66526560649241),(1399,3758489632),(1401,118211594543306),(1406,14497276114),(1409,127008761307319),(1410,4464639043075850993704),(1416,1058466873409683661),(1423,1080993118353457354),(1431,62476170260689937373708558354300076066),(1442,108816532174561988472799270),(1453,544986136473501727),(1454,1085494518957662409),(1456,14905419605058649391138),(1458,127008090284185),(1464,118761685852343),(1467,12618090908207934595091),(1468,1085496717980852429),(1471,127008090284215),(1477,193519952330781),(1490,175929981050912),(1493,11437526291494759424041),(1496,1666395090622799925),(1497,30789479956497),(1499,1711543786435682336),(1500,14315123789751940145186),(1501,10551893420373096783894),(1502,13208413748962376736809),(1503,10551929453568162258958),(1515,1630397080533745738),(1519,14905419600110645796898),(1544,1058470171944542378),(1545,1666447868322136114),(1547,11031603344631304355874),(1548,63779392602162),(1552,3652689537967054798858),(1557,15503999119),(1563,129207784546474),(1564,12322906976431257542726),(1592,9150666051479267893455),(1600,8634112154473641828406),(1607,413),(1611,247616118444883924500303011850),(1616,14630494238),(1620,129208119345182),(1621,10551893412126692392977),(1624,1179681),(1625,927841582420713487),(1638,1116991675178483832),(1639,213862125977699),(1648,124806650757288),(1652,7859263338288086687922),(1653,1116992770998689846),(1667,12349530255),(1682,927840490828922958),(1687,1035926881885814886),(1688,9150620988537844391975),(1690,11437373169657520111647),(1695,127005942538393),(1707,127007553347729),(1722,123323642009937538569273382),(1730,136354072559709),(1734,66526561099808),(1742,208914994651196),(1743,113260167282749),(1748,8195034411022887072626795648139296),(1752,131955220938833),(1754,66526628208720),(1765,1116992767172804638),(1767,119856431865872),(1768,16107405373),(1769,12322780866295170981919),(1773,287),(1774,206716307021912),(1778,1441283832623333408),(1791,1117005969499996217),(1792,539769061058762446553242501160),(1793,264946977058585738679398121486),(1797,108203104088588605979025455),(1800,4026990640),(1801,1245217),(1802,131953476337832),(1804,1117005967486820430),(1807,136349911810141),(1808,113260167405646),(1809,16107405405),(1813,31738066224962816346284066),(1817,74962256293718162583183510),(1831,12683968544),(1837,1966113),(1843,1277985),(1844,13825064993),(1845,15435874337),(1846,16643981345),(1847,203417369329699),(1858,1085481322938507406),(1871,14497276047),(1876,14630469665),(1877,15704342561),(1879,6174736416),(1883,1117012564556120094),(1884,6174670880),(1894,93469629595694),(1896,10551749296938616569873),(1897,85214298890262),(1898,12684034080),(1900,47834259308566),(1910,8043600154838469697559),(1913,58830449360938),(1922,6107562016),(1929,5368971293),(1944,391843406298734606),(1955,8080367507011749019670),(1958,1441283832623267872),(1959,119860592615502),(1961,481935193209561105),(1963,16711598134),(1964,12214796342),(1965,113813212414094),(1969,136351656124446),(1970,136355549462585),(1973,927841588997636144),(1974,131955220144143),(1976,12618036865563303231567),(1977,66498484090639526938230929),(1978,136349642858526),(1979,7342531893376476957884493351698472),(1984,66526292607008),(1986,1085496716705767622),(1987,1837534625711849512),(1990,85214298890254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2561603 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c2802506f5 0x82c000c0010c66 0x1c8c00981aa804b 0x3340dc852b0aae) (w 0x4e00280010306 0x894200825107d9 0x60c009841d05d2 0x4e0028001004a)) (q (w 0x714179801502f5 0x40c180250026 0xa941454001800a 0x2a5c2e48155022e) (w 0x125c01f84d70f0a 0x3bcc4df8c390b42 0x232c44588a90722 0x1adc428881f116e))) (q (q (w 0x240c31788050de6 0x692009c0cd035e 0xd0c40281250146 0xf542ad811102d2) (w 0x14ac002818508f6 0xf540444015819a 0x32c066852b01ce 0x4a00ac005002a)) (q (w 0x61423d855b0686 0x14ac1e9816304b6 0x1400a81b9019a 0x117405f40138002) (w 0x32c429d80190116 0x4c0908e671c26 0x6e429583d302c6 0x4e0008005019a)))) (q (q (q (w 0x8dc14a81eb0561 0x1074081800f0b6a 0x400981851d9a 0x21c0eb4013800a) (w 0x175c0af880505e2 0x32ac6e7401582d2 0x3ae432580a31e9e 0x36c4402890310a2)) (q (w 0x9400a8a00804b 0xd8c0a3836502d2 0x58c1e985b502f2 0x4c19580010372) (w 0x7ac6704015800a 0x3c615841d0b6a 0x540a4813b030a 0x16a00ac0050002))) (q (q (w 0xfe00280010ade 0x5a401280e7018d 0x16d401f814706ca 0x1400081b902c6) (w 0x32c02480150196 0x5672d8005002a 0xa2012ce4f04e5 0x20141a986151d3e)) (q (w 0x8540e4803d001e 0x140ac830b004a 0x4c000801503a2 0x214414f84a8801f) (w 0x10c467488050c5e 0x2dc073800702d2 0x54123800f0166 0x222012c0130002))))) (q (q (q (q (w 0x32c01280eb085e 0x400a8247001e 0x2dc061400f8026 0x17d40078e671c26) (w 0x400980150166 0x2442007c0010c62 0x4e16782cd0486 0x4c29582010751)) (q (w 0x341558177083a 0x60c17382bd00e2 0x4e00780050002 0x32c1618e130141) (w 0xb9c15e80710026 0x1400781830002 0x4c11281628027 0xaf4038800d083a))) (q (q (w 0x3c0c1817705ce 0x242a000c0050002 0x404323828904ca 0x1d1c7b28d34800b) (w 0x141404280f7100a 0x3600081010c8e 0x3e36b82c90235 0x882009c23902a5)) (q (w 0x1e140aa4015982e 0xa22014c8a5004b 0x88201fc23d0542 0x1a5c5ef89d5060e) (w 0xe2c2ec863b0f82 0x3fc47388a9163e 0x3c01e8f6d008e 0x207c03087a50afa)))) (q (q (q (w 0x24f432488b7100a 0x36407180de8093 0x12402bc08d1196 0x19243998647007e) (w 0x240c49e81010c96 0x22dc42888c50e8e 0x17f40008529103e 0x4a006ce5b001a)) (q (w 0x196c0074013835e 0x24f432489030c96 0x14bc0a8812c801f 0x8bc1a1854b0a9a) (w 0x24f43998093013a 0xaa4146803d02da 0x191c0b6857d001e 0xa3202dc0010202))) (q (q (w 0xfc0828bb90f8a 0x191c6ff88831026 0x196023804d0202 0x16c0b482a91a69) (w 0x5b4080864700ca 0x16e000857d001e 0x1f046108bdf0455 0xe2c1a185d90a9a)) (q (w 0x102c45683ef07e2 0x1ea401f81890ce6 0x22fc4118ccd111e 0x134023804100b6) (w 0x40b6800f007a 0x3429482ed0afa 0x404323893d0e66 0x1a61ba812880b7)))))) (q (q (q (q (q (w 0xaa42208189165d 0x22bc4648d2f0bc6 0x1b1c3ae805b1036 0x14a400682ed191e) (w 0x1824034860a80b7 0xaa4363875d0882 0x191c011896080d3 0x5b456d810105e2)) (q (w 0x16c400880901f6 0x294c6ff405b8002 0xbc30488471ba6 0x1e7c2a085450f0a) (w 0x1be42a8849101a 0x1bc103802d0319 0x64460c85cd0826 0x2f7c5dc86950d4e))) (q (q (w 0x46c0768079042e 0x2124406857d0dae 0x240c379864b0c5e 0x24f43248c8f0eba) (w 0x1762037c1010ea6 0x102c42383ef0716 0xf4659812d0ce6 0x1b1c3c88ba500de)) (q (w 0x21546758c8f00c2 0x2034424884d0fe2 0x16e006800100b6 0x1c611e82a30511) (w 0x19045de852f02a9 0x6ec0d9851d1c16 0x196c34f800f0532 0x24f439986490dae)))) (q (q (q (w 0x191c0b680710ea6 0x190c6ba40878202 0x1a7c14c81970376 0x4043a986d71352) (w 0x24f4399816d0a92 0x24629786088113 0x1d7414c82a9025a 0x178c0808753191e)) (q (w 0xa34144814f010e 0x5b408086470552 0x134742888e810f 0x2243d48343007a) (w 0x31446780611462 0x1ccc04388bf1046 0x8640344087927a 0x22bc46485e3020a))) (q (q (w 0x464780871036 0x168401580768113 0x134c34f8a4b1de6 0x2ef42e68071048a) (w 0x202440189db02da 0x1fb43fe8801142e 0x191c49e87330112 0xae00081010ea6)) (q (w 0x2a3c31483bd192d 0x113c04182f704be 0x1db4481864b0236 0x151c08087530b9a) (w 0x323c3ae893d0e66 0x97c2bf8a8e80e3 0x1c402382f70c86 0x213c2e685470106))))) (q (q (q (q (w 0xd64640885519d6 0x2034424884d0fe2 0x1d7439987530056 0x16c647893d0202) (w 0x2ea02dc00d0002 0x1de1f883f50816 0x352041c03d0ce6 0x26a434f81970366)) (q (w 0x65c3218f868113 0x15b43ca820506da 0x34318805a8143 0x2ee18c89a880b7) (w 0x19cc1f8834300e5 0xf40268e690816 0xa340288cb10176 0x21405181010c8e))) (q (q (w 0x18c407b800102da 0x16c735800d00b6 0xaa40cd8b44817f 0x1cec3188a1d0a3a) (w 0x53c12280bb0f82 0x28c0b6828d051e 0x24f4399808501ee 0x39ac00081010c8e)) (q (w 0x2ee02d800d017e 0x21440480fb03b9 0x3402d80bb0c62 0x16e0d7830a801b) (w 0x240c325816d0091 0x3412d8529118a 0x9e2024c8510002 0x22dc02b40bb86da)))) (q (q (q (w 0x5b428285fd103e 0x24f4399864904b6 0x40248851118a 0x5b455d4049801a) (w 0x2fe53b893c80af 0x221c08c86730051 0x59c23a803d060e 0x2fc4ea84bf0c96)) (q (w 0x96c00089031576 0x2004457881b001a 0xa1c3c281b08053 0x1b5c5df811b013a) (w 0x240c32586e103fe 0x20a2061c1010ea6 0x81c02387c10f8a 0x40432486470186))) (q (q (w 0x2ee4344851f127a 0x96c000802917be 0x22bc40d857d001a 0xa6006805b1002) (w 0x30e01685e50319 0x52063c6310091 0x4141528307117e 0x15c0a68aef13aa)) (q (w 0x15f449e864902da 0x27441440158002 0x20c032888e819b 0x334610854d0686) (w 0x31c00a8219042e 0x3c02680470082 0x15f4024800d04b6 0x1ccc481897d02da))))))) (q (q (q (q (q (q (w 0xa40808647127a 0x16c02b40158002 0x258405b802280b7 0x54063880900aa) (w 0x323c363816d001a 0x401481010c8e 0xb443398846802b 0x96c037803d1966)) (q (w 0x43f888490afa 0x340638ceb10aa 0xaa00ac015109a 0x8e00a80490c62) (w 0x6ec0d982990f3d 0x192405f82050dae 0xa60808753127a 0xfbc1c58bd70615))) (q (q (w 0xf46598a8d0816 0x213c3f8893d0e86 0x28410b879e8057 0x2124406825b0bfa) (w 0xd64675807080df 0xa64227806f10aa 0xac36b811b0052 0x1924481864b04b6)) (q (w 0x20340808753127a 0x32043f8884d1092 0x12400a8023109e 0x39aa00ac00d0002) (w 0x5407b800100b6 0x191c4634023801a 0x4735816d0202 0xa600a80f7010a)))) (q (q (q (w 0x20241cb833f0589 0x399c0ee80b70116 0x191c14680930136 0x86c18c81010f16) (w 0x4014880102da 0x2140288121001a 0x36011801501ee 0x26cc26b811312f5)) (q (w 0x5633a871d0cee 0xeca011cf8d0019 0xca40b4402993a6 0xbfc1f883430052) (w 0xf402087a10816 0x437688870046 0x1a2011c00d0196 0x4b43d440298bc6))) (q (q (w 0xae020878d0f3a 0x204c0968631111d 0x1de445640499106 0x28c40a8852d025a) (w 0xfc41f783430716 0x18c4015840b05fe 0x10fc2be800f007a 0x27449e87331206)) (q (w 0x2740248001136e 0x1bb4011800f136e 0x15f400680cb0002 0x1fec65084ba801f) (w 0x166c60880238716 0xae294800d0196 0x102c17f802307dd 0x1a7c10d803d0f16))))) (q (q (q (q (w 0x401581af00ae 0x8e400800d0196 0xe9c073863100a9 0x1a7c0d78c370b36) (w 0x323c3638529001a 0x2004481843f0046 0x1902015c00f0002 0x3d8c5ef8289048a)) (q (w 0xac0258631009e 0x191c01f80230fee 0x5b44818101087e 0x3c3f687fd1002) (w 0xcc423400f8002 0x46c01e82ff07de 0x1e44325843f0816 0x1bb403089031086))) (q (q (w 0x3c40688490fe2 0x3e00680cb0002 0x26dc04980ff12a1 0x240c32586c502d2) (w 0x14a408d8f6d0196 0x240c325800d0196 0x3c4028001001e 0x1522007c00f10a2)) (q (w 0x207c0468a310176 0x8e0b6893d0e66 0x221c46283290f41 0x192c0008ed10dda) (w 0x21a015c0cb1206 0x1b140b4802b0c62 0x3c06589030c96 0xac011800d0002)))) (q (q (q (w 0x46c362804702d2 0x3406586ed136e 0x400789030c96 0x173412284d28047) (w 0x1a7c04485e3177a 0xdb408087531762 0x1ccc705816d0ada 0x7e4398402b927a)) (q (w 0xfd42d682750756 0x1ff43f6802a8067 0x3d6c01983f08057 0x18c4027403387e6) (w 0x1fdc1ef858d03fa 0x1d0c015803d0066 0x15b41a1893d13b6 0x2014400816d1006))) (q (q (w 0x4007800d0046 0x20340968f588047 0x26dc08d82991092 0x19fc3a980230fe2) (w 0x3c065862f0202 0x222a006c001001a 0x1b1404981690786 0x19fc026803d136e)) (q (w 0x504638400f8c5e 0x26dc36285548047 0x412015c62f0cfe 0x134447806503fe) (w 0xfe0ff828c8067 0x812011cc2b0045 0x3cc40b4404988ea 0x15635b803e8097)))))) (q (q (q (q (q (w 0x15e511862f148a 0x2d9202dc5070001 0x1b5c04b87c70946 0x2f7c28f8bb080cb) (w 0x5a2037c7850e5a 0x234a032cf3100ca 0x86440f88b70052 0x21e4458c8f097e)) (q (w 0x3429e800100ca 0x74c0614065900a 0x1742044c205040e 0x6bc2098207050e) (w 0x2aac41683bf0a36 0x4043a9862f0d42 0x288c47587ca8117 0x22c0b881df0906))) (q (q (w 0x22b2045c0930002 0xa2037c8bf00de 0x24615485e30122 0x22c10c875d00de) (w 0x46c024865b0196 0x25c32586a10ea6 0x240c3178c8f0202 0x15f429e80010dae)) (q (w 0xa2037c6310096 0x367c40a40298432 0xcd41d1850b0996 0x1bc006408b83be) (w 0x18c4032406f80ca 0x1fb4014804e80cb 0xa64048c8f0ffa 0x14f4000806f00ca)))) (q (q (q (w 0x18c47b64065801a 0xcc037c00100ca 0xa2032c0650002 0x14f4000806500de) (w 0xa845534065801a 0x1f1412c806f9772 0xd0c6e983950722 0x232c3e384a308fe)) (q (w 0x24c32d8049116e 0x1b443798097013a 0x192c5df81690236 0x18bc35086d71206) (w 0x3db4445800100ca 0x14f404340b78002 0x21e00680b70002 0x1fac0a1833b1ee5))) (q (q (w 0x1b4456d8aa705e2 0x134c10340b78c5e 0x2fe15082850177 0x1e1445680b703bd) (w 0x2fc56d830317be 0x233c45f87cb0f52 0x25c04e80930cb6 0x240c325811b0196)) (q (w 0x1b5c02482190436 0x244000862f0d42 0x1d7429e80490432 0x432d86d7191e) (w 0x3aba024c62f0d42 0x22b46c283910e2a 0x2d7431880488123 0x240c3258bbf02d2))))) (q (q (q (q (w 0x21c31880330a56 0xce0328001001a 0x18c40144049900a 0x3429e80490053) (w 0x222019c0330002 0x146c20985d1050e 0x207c0b48023156e 0x24c04e80a30236)) (q (w 0x1b5c32586a10ea6 0x4481862f0202 0x8c02540498afa 0x15a024c0490a56) (w 0xcc00081410162 0x22a2025c03d001a 0x19cc02581690b72 0x3c0658117103e))) (q (q (w 0xf41eb853d0002 0x15e00680330092 0x59478980cd0601 0xd8c6ab855b07ea) (w 0x1adc481864b0962 0x207c1cc82770c5e 0x8c0078169022e 0x12401e80570a56)) (q (w 0x3e00680330002 0x10141a78e6f0cad 0x1cc52b836b08c2 0x5a40808753070a) (w 0x5a422689508047 0x3c36b80930146 0x1d12024c00d0066 0x205c129863500de)))) (q (q (q (w 0x5a45bb846f0836 0x19cc02583430812 0x1d4c06581170106 0xac384897d0da2) (w 0x3c481862f0202 0x11c01e800d0066 0xae00080490082 0x674024c0590f51)) (q (w 0x5a405186d70082 0x18c4000852b04de 0x28c1eb80228097 0x1b5c025804702d2) (w 0x28c00786310a7a 0xac295826f02d2 0x3e000800d0066 0x40078029100a))) (q (q (w 0x6a2007c00d0a7a 0x18bc36884bf174a 0x2034014c1310047 0x25f43f888551092) (w 0x214442186311206 0x2142015c00f0002 0x10945484033801e 0x21540b489af1f02)) (q (w 0x323c38e875d19d6 0xac35f80330c62 0x3429e800f0212 0xadc69f87b8801b) (w 0x8040df400f853e 0x8cc359402b830e 0xae00686330056 0xce160817d05cd)))))))) (q (q (q (q (q (q (q (w 0x13431784170a0d 0x5f405c81628097 0xa5c14e818b0406 0x1965d284da80af) (w 0xb7c1d384c315f9 0x7a405c81cb186e 0x14a4171815d041e 0x4c2037c00d0056)) (q (w 0x20e5d280738352 0x3db444588d3107a 0x25f4368881f116e 0x403789030c5e) (w 0x21e5b881cc80df 0xec408d802f0245 0x222c44d88c513ae 0x1bcc40f88b71eda))) (q (q (w 0xac00089030c96 0x1f1a015c80500de 0x103c2488483026a 0x8cc047402f916e) (w 0x2401a8429021e 0x18ac2688e2303f2 0x191412d85eb1c2a 0x46c04980cb005e)) (q (w 0xc743638675023a 0x2954019881f116e 0x1ddc0008219042e 0x1f1a01ac72700d6) (w 0x103c248802f015a 0x22a2017c06b116e 0x191401a85eb1b3a 0x1c9c3bb802f1372)))) (q (q (q (w 0x86410b881f116e 0x5cc10340358002 0x1ae13f82d7035e 0x1a3403587851151) (w 0x46c1818bdf1772 0x1a8433f831d1bca 0x207c45b80350da2 0x864019853d1116)) (q (w 0x154423f40338002 0xd625181e3015a 0xcc14f818705cd 0xb9c01a87c68067) (w 0xc844dc829f0566 0xbc3f786c7063e 0x401980ed0e4e 0xbe445881f116e))) (q (q (w 0x1c1437680cb1329 0x3f2019c88b1136 0x1f1c4be844f024e 0x240c1d886d70dda) (w 0x4017808d06fe 0x232c445881f116e 0x1b444be8082805f 0x234c3178903107a)) (q (w 0x3db44458033005e 0x400688b7103e 0x1c4536402b8056 0xae0158804805f) (w 0x42c34240338c62 0x4600882170432 0x2ea01ac6c70e3a 0x8645dc868d02e6))))) (q (q (q (q (w 0x287c209843280d7 0x1262037c0570472 0x3ae475785e907f2 0x98428d8e1f0b9a) (w 0x1f2c05a8ccd05da 0x323c3d483b1006a 0x4043a9843d0436 0x1c631786a10cb6)) (q (w 0x178c5dc8ccf0b99 0x29421e8071174a 0x32c32d80570472 0x1b4435087530126) (w 0x40428386ed0096 0x13429e845f0c5e 0x11946e940718afa 0xc3c70f838b1d5e))) (q (q (w 0xbbc66680b904c2 0x1bcc3d487cb016a 0x141c04c80931206 0x12c10d807102d2) (w 0x1904346820c8107 0x196c10c8bdf1772 0x2242448ddc8113 0x1d7404f8083174a)) (q (w 0x1bb402586d10d42 0x5a43178c8f0a0e 0x13429e827f00e2 0x3740ab40718002) (w 0x38ac3048313151e 0x1d74481897d15a2 0x1b445d28c8f0eda 0x171a041c5e30c5e)))) (q (q (q (w 0x1baa047c0710a56 0x20c065889f132a 0x1a8432d804b011e 0xcc038862f0dda) (w 0x134006802b0a7a 0x63410340718002 0x22603c80888107 0x92414d855305d9)) (q (w 0x280c241829f08fe 0x23e2f5830315c6 0x18bc350865b00d5 0x123c02f40b7809a) (w 0xc4c30585390926 0x19e416a89b311de 0x1d4c50f405f8cee 0x4b4080808100fe))) (q (q (w 0x86402f811d0232 0x3c27240bb842e 0x182c0568e18817f 0x1b2c4fe88ef00de) (w 0x3c44783210d8e 0xc82061c88f0bc6 0x122443a80c7801e 0x33644780c310fe)) (q (w 0xd94057801b002d 0x57c0528163030e 0x5a400182f104c2 0x22046c680d31306) (w 0x15f405d80cb019a 0x220c409888f0bc6 0x31a00bc0010a7a 0x5c08c86750d8e)))))) (q (q (q (q (q (w 0x2ec05f803d008a 0x204c441853d0002 0x1c4019888f0bc6 0x5e006802b0afa) (w 0x223c305808b1c31 0x1b0c1308e208037 0x6c14f83130492 0x1bc4fe875d0eda)) (q (w 0x86c3cb888f0bc6 0x38844bb401b8002 0x349405c82610706 0x12243dc80b505de) (w 0x136a022c0930132 0x6c7a78881011e 0x220c065804502d2 0x1e5c049888f1026))) (q (q (w 0x287a00dc0010436 0x4b43a9807b00fa 0x17c00d811b0202 0x14f400082170432) (w 0x223c2f188131106 0x3c492401b8afa 0x30c022c87f0912 0x32c00d888f0bc6)) (q (w 0x61c0d581be80bf 0x5a417881490172 0x17c4408d8d1306 0x24c44785e30196) (w 0x120c419405f8036 0x39c5bf800f1b3e 0x178c022888f0186 0x3442e1400f911e)))) (q (q (q (w 0x1e5c1308249053e 0x26140b48ed10006 0x3c4408d8d002a 0x5c049801b00be) (w 0x178c44180010afa 0xac0388033111e 0x1fc50f400f801a 0x26dc36b812d0102)) (q (w 0x1aa00ac1010ea6 0x306200bc11700f2 0x46a00dc07b00fa 0x6c5ef80170f82) (w 0x4b441e4017802a 0x2e9400a801b002e 0x18bc36886a10cfe 0x9fc000800f1112))) (q (q (w 0x178c40988830a7a 0x340388033111e 0x1f945d28088801f 0x196c36888af1192) (w 0x9b404340178d42 0xd2c05340458452 0xd43e5405f80f2 0x2aac02f889f008a)) (q (w 0x4026857d0962 0x21e2022c8bf0196 0x17445f8d85176e 0x22fc3f28045115a) (w 0x1b4448186f30c96 0x1a8432d8c8f0eda 0x141c376801700f2 0x413f862f009a))))) (q (q (q (q (w 0x10ec3418a0c808b 0x64450f8423065e 0x2f7c5dc86e10d4e 0x196c3f282170432) (w 0x1be3688ba50d42 0x37430483130095 0x9fc02f806f0a5e 0x1db43ae89030de6)) (q (w 0x196c0808753191e 0x1e431786a1009a 0x12e2f185070dda 0x2ee43cf86950105) (w 0x1a8432d87e5042e 0x17c17b843c80bf 0x1145d2804b00ba 0x1bb432d8079002e))) (q (q (w 0x14a413f804d0a0e 0x1a8436889030c96 0x408087530c5e 0x150430340178afa) (w 0x64450f85cd08c6 0xb4353806f040e 0x1f9402f8bb901b6 0x1a84481864b0236)) (q (w 0x4043a98c8f0eba 0x6c31786d1174a 0x6c096802d802a 0x204c44784ed002a) (w 0x15f400b88871106 0x2b6a00bc00104fe 0xc0c35585cd02de 0x2843cf86410bd6)))) (q (q (q (w 0x3143f2844f042e 0x1d4c45f88cf1192 0x1a84026865b0202 0x141c37680790c5e) (w 0x230c05b87e4808b 0x1a84026865b115e 0x141c37680790c5e 0xb428e802e8097)) (q (w 0x178c31786a10cb6 0x10f422782f6805b 0x12c016852d1166 0x196c03c8045174a) (w 0x1b4402685070dda 0x4043a9862f0d42 0x5400d812c805f 0x204c44784ed005a))) (q (q (w 0x5c01788871106 0x9fc0008033001e 0x4c2007c02b001a 0x1fb403940158c8a) (w 0xad400a40178ffa 0x5c4ea8aef060e 0x18bc4be86d1174a 0x1fdc3fe87ed1206)) (q (w 0x3c01988090002 0x56006801f001f 0x2adc28d82391825 0x32c01d8e3300ae) (w 0x192c3a980930236 0x5448181010dae 0xea00dc00f001a 0x3400d803d091a))))))) (q (q (q (q (q (q (w 0x340078305001e 0xec07f81608037 0x2344536401f8a52 0xe420988d3011a) (w 0x3c00d801f0076 0x2a2a00dc015001a 0x27a401d81610b76 0x6c006830506c6)) (q (w 0xe040b0401f801e 0xae5bc803b1536 0x34007801f0a52 0x22ac062402d8036) (w 0xa7c2e885cf1766 0x104c3a58d070472 0xca401c80af06ce 0x1d4c00d8001005f))) (q (q (w 0x3c00a801f0202 0x3401d802d001a 0x6e4028015801e 0x32841368f7509dd) (w 0x1afc2268f850906 0x285c01d880906be 0x3400a801b0c62 0xac402401f801e)) (q (w 0x54007801f0a52 0x2c0c0074015801a 0x7e00a852b001a 0x4043a98631005d) (w 0x5400f801b0076 0x36000800d001e 0x4cc006400f9cb6 0x90405c8994802b)))) (q (q (q (w 0x2d400482d702be 0x1447338e1301ce 0x6e7b188ea8013 0x243fd8a1709e9) (w 0x122447580fb062a 0x16404286311012 0x3c0068cb1002a 0x104c10981f88013)) (q (w 0x23ac3698f71062a 0x1fdc31888090912 0x1c240078e6700a2 0x5400488011206) (w 0x3a004c00d010a 0x8400d400f8c62 0x2400788090912 0x2600a800d010a))) (q (q (w 0x46c04980cb03c9 0x2403a80011776 0x2403a8001009a 0x210a007cddb001b) (w 0x22f200ac7b9054e 0xbb400e81630ad6 0x24003401b8a4a 0x212400887b2803b)) (q (w 0x7e060862e8023 0x2bbc010c21700c5 0xb617984808057 0x71a017c1af00cd) (w 0x2bc01640338012 0x20143188eb7085e 0x196412a402d8012 0xb43fc40398916))))) (q (q (q (q (w 0xb600787ad0072 0x16c42180150665 0x3dac25f8000802b 0x1efc19187ca8073) (w 0x44776809701b6 0x1e4049865b09f6 0x25f436886a10196 0x240c31786ed0a0e)) (q (w 0x40038631009a 0x7fc36b40118012 0x1ee4421809700c6 0x1cd400888831026) (w 0xe410b80070c62 0x4670980010012 0x26c00080090029 0x46709801102d2))) (q (q (w 0x1fb464780350acd 0x1eb43fb87f10ffa 0xb40008e130022 0x5fc0b140119c26) (w 0x1f6c1d180b9039a 0x149410881cb03a2 0x15bc45e40158012 0x14940e880b902c6)) (q (w 0x3842016c5250506 0x2419640358252 0x2415383328073 0x201442887c70002) (w 0xf5c03a801d02d2 0xee31880090022 0xaba022c42f15e5 0x1ebc3e1804b8592)))) (q (q (q (w 0xe40084051812e 0x2b6c1b681288073 0x1ca448685d5034e 0x203442487b310aa) (w 0xe40b4809b0e1a 0x1d401d87350002 0x14f4004801107ae 0x15e01e80768073)) (q (w 0x2adc4b5842b095d 0x1c02b86d70126 0xd7c6478bb30e3a 0x2400084950d7e) (w 0x2cc0d0816280af 0xd8c42287e3098a 0x19fc023819480b3 0x1ecc39486c70cbe))) (q (q (w 0x18bc36b880d1092 0x5a404d8333191e 0x1cd4000803900ae 0x441eb80750076) (w 0x2c1433e40398012 0x1a43a080630c42 0x17546478923042e 0xab4404804f1b96)) (q (w 0x1fb43fe87ad0fe2 0x1cd4000853d0072 0x441eb80750076 0xe9402240398012) (w 0x11e00880458012 0x18bc57780550dad 0x1014096404f8002 0x212442388550dae)))))) (q (q (q (q (q (w 0x4023804f101a 0xf5c03a803b0e6a 0x24a2023c0090022 0x156049842f06aa) (w 0xc0c08d80db00bd 0x4b43178adb0cfe 0x1ecc4268855012a 0x3bb4028880d1092)) (q (w 0x42be804700aa 0x1d401d80390e6a 0x11e004801107ae 0x211c028caed10a9) (w 0x1b5c0ff828d0f66 0x18bc35b800115de 0x15600483d700ea 0x143df87af0699))) (q (q (w 0x240008097013a 0x1402887b2800b 0x85c10c80551dda 0x149c22b8aef15b6) (w 0xe439a8001008e 0x441eb80750076 0x20409640058012 0x1ca436b89b70596)) (q (w 0x1c34406884910aa 0x400281690136 0xf5c03a803b0e6a 0x68a002c0090022) (w 0x43fe87ed0042 0x5b4010c7f10012 0x1fc4023c8011012 0xec39a8039000a)))) (q (q (q (w 0x441eb80750002 0xaa002ce130012 0x445f88231a62 0x30444340118012) (w 0x4004862f0a0e 0x2400f80008057 0xe600486a2803f 0xee004866d0009)) (q (w 0x1460b480a30055 0x1e4202acf63008d 0x3d45c540578332 0x22dc7a68e231ba2) (w 0x1b1c38e881f1bca 0x1b1433b86750cde 0x32c07388510006 0x5a40048ca9002a))) (q (q (w 0x14442840158076 0x18cc40280150076 0x28c7698192802b 0x54022816910a2) (w 0x141c4474015900a 0x1c2c23640458146 0x122411a84a90686 0x402280a30552)) (q (w 0x32a400485250c62 0x5401c81690012 0x10b405e81cc808b 0xfec3c8801b0032) (w 0x21544218f8107ea 0x88c5558169008a 0x1400485250072 0x110a00cc0150c62))))) (q (q (q (q (w 0x5642bc85c1042a 0xc2ee83370bf6 0x9b407380e91622 0x277c35a825d0906) (w 0x2ac57e833909f6 0x18c40028009085e 0x21344d781748007 0x5a402888491086)) (q (w 0x18c400c80090006 0x1543f84003802a 0x18c400080190006 0x3a42ee4003802a) (w 0xffc21684590b32 0x2b3420384510b6e 0x2400a8003074a 0x1405486b88007))) (q (q (w 0x563198009036e 0xaec6708ed50499 0x71c3b0826b053e 0x2400180150c62) (w 0x7c4624003800a 0x2d8414040198146 0xa8424384850f82 0x4ac36b8405054a)) (q (w 0x240008c8f0666 0x22dc00dc4d70146 0x5a465488a9103e 0x21440048039005a) (w 0x64428402d8006 0x2014016801d02d2 0x1161e38846805b 0x1567b2833302d1)))) (q (q (q (w 0x24402800710a2 0x12c00f40078002 0x44648823115a 0x5401680068097) (w 0x223a00ac631000f 0x28c28388811b1a 0xc000803902d2 0x864206402d802a)) (q (w 0x12fc1d886030bfe 0x32cc78281ad122e 0x212442388551086 0x15f4000802d101a) (w 0x162016c0150006 0x1494176802d04de 0xb600380030012 0x22bc40d8029110d))) (q (q (w 0x14bc0a7834c8053 0xe60b6898912c2 0x27410b82190052 0x41456d897d0c8e) (w 0xaa448181010056 0x24000857d0096 0x8c4be81308053 0x212442a88431206)) (q (w 0xa40284023901a 0xb400180010046 0xd847c24029802a 0xaa402780930086) (w 0x242be80050096 0x35c096805e8057 0xabc31785ef01b6 0x211c4268855035a))))))))) (q (q (q (q (q (q (w 0x4015880d1092 0xb400380030afa 0x2292014c029002a 0x28c00f88c91b1a) (w 0xa40b480450057 0xa600a8003005a 0x1fc47b18ca9008d 0x2400080150052)) (q (w 0x2e42d48262802b 0xaec1278ce105ea 0x1b1c019829f057e 0x24002800d0cea) (w 0xc82006c015000e 0x1c742f78603002e 0x323c0d68eaf0d8e 0x1ff465088090ff6))) (q (q (w 0x5403a8631001a 0x240008003000e 0x18c472d40038afa 0x360998002800f) (w 0x8ec17540158dfe 0x17bc4b0828d00f6 0x243448c86470ac2 0x39b47b184890202)) (q (w 0x32a4400816d002a 0x3dc00687ed0ffa 0xc04280090002 0x560548004801b) (w 0x71414b8a2d033d 0x6dc03380b9002a 0x399c00680050012 0x162441a40038006)))) (q (q (q (w 0x3d32006c0e70012 0x1b5c363833103fe 0x5a40518c8f0c5e 0x18c40008009003a) (w 0x7fc00586e4802f 0x22dc40f8331069e 0xa9401380e51db2 0x18bc36b8487090a)) (q (w 0x141c7a38333136e 0x3bc29e84b10012 0x39c0ec800101ce 0x5c00681690012) (w 0x640b4400b8c62 0x3d5c318800b0076 0x5542d388a88017 0xcc40ff89d5060e))) (q (q (w 0xa8432588b7103e 0x240c31786d7054a 0x740b480a30666 0x18c400580010012) (w 0x2e31888051eae 0x24000801d00a9 0x14c058400d8016 0x344284017800a)) (q (w 0x37fc01f8104801b 0x191c28386d7111e 0x1bb401840198202 0x13c406580e70906) (w 0x2400c809303b2 0x9b200ec0010016 0x2400e86bf05b2 0x64000401d800a))))) (q (q (q (q (w 0x1241548332804f 0x28c36b8041004e 0x24000801d02d2 0x3b200ec00d0016) (w 0x27c5d2812d00d6 0x18bc0ce86c70c92 0x5140b48c8f127a 0x2034424884f10aa)) (q (w 0xc0048001003a 0x24200ec53d0016 0x9e467888f009a 0x123c29984ff1c01) (w 0x2e94715890d0c12 0x1c7436383b115a2 0x85c1548c8f0eba 0x192432d81050432))) (q (q (w 0x1e146d44029927a 0xa44408f4f1106 0x323c363865b0236 0xa6082893d0c92) (w 0xa4026811704cd 0x192c00c8093004e 0x449189031366 0xc00e853d0016)) (q (w 0x361451a8dce804f 0xca46478eaf0d8e 0x401386bf0906 0x9e00e800d0016) (w 0x295c0a588bf0035 0xccc09583310552 0x28c00480010c5e 0x9c0b480a30032)))) (q (q (q (w 0x6600e800b0002 0x43401b826d16c9 0x380c3c880cb0286 0x465988431ea6) (w 0x1c9a00dc4d7000a 0x120c4bd801700ae 0x2416e801b0d7e 0x44238849101a)) (q (w 0xbc418487d305b6 0x215442384d716b6 0x3400e8019109e 0x2322006c00b0006) (w 0x5e051819d003e 0x2f7c23483490f6d 0x4b40fc80ed0826 0x27c26887d3174a))) (q (q (w 0x3abc56f87090d8e 0x240c647819d0c5e 0x212442a884d135e 0x115c0b48017101a) (w 0xc00085270012 0x9200bc00b001a 0x3641578bb7054a 0x233c4568d850022)) (q (w 0x1b1c45f88c91046 0x449e8649191e 0x1b5a008c02b02d2 0x19411f4019807e) (w 0x1b1c457881b114a 0xe4000401b991e 0x27400d86470012 0x110410b82190032)))))) (q (q (q (q (q (w 0x5a400882a9020a 0x1b1c49189b30056 0x5c0808647191e 0x2c00680030002) (w 0x1b401b8042801b 0x3b436b82150126 0x1f4c06b8143025a 0xfd40f08053055e)) (q (w 0x3c143c889af0926 0x211c0118061122e 0x34406884910aa 0x400b8c8f0c5e) (w 0x3600580050012 0x1d0403486211eed 0x59c0b681fb042e 0x68c6e58923191e))) (q (q (w 0x43fe87ed0042 0x200c4048f630fe2 0x2e005800d0006 0x1405689ab0389) (w 0x149a006c009036e 0x2b445d81c5030e 0x240db80051242 0x3e007800a8023)) (q (w 0x160c193802f0f99 0x343fc8c8f0e3a 0x1ff400480750962 0x1fe2006c8091006) (w 0x202448b84890022 0x3c37f800d0ff6 0x1c005c0030016 0x36099800a800f)))) (q (q (q (w 0x4a45d580130191 0xbc43118db506e2 0x12c407381151c22 0x191c48680090002) (w 0x17bc2f68101133e 0x13da007c4891232 0xa3403d818f0376 0x40b38bab0192)) (q (w 0x4608086470012 0x1e3c1b88e2b0069 0x1ff4733800f1d52 0x24642f78011121a) (w 0x343f68f630912 0x407b80071cda 0x2c04280031d56 0xa3403d82ea801f))) (q (q (w 0x3c0b680d912c2 0x191c32485ef0022 0x1224080893d1232 0x343f687fd1ec6) (w 0x2407b80071cda 0x40058eab010a 0x540e240078006 0x24000820702ca)) (q (w 0x3649e8649035e 0x407c83e903ed 0x3e0048067000a 0x1600387610009) (w 0xf40268269001d 0x1d40338005001a 0x4847338cb1000e 0xc00480010016))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h62 h67 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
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
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561603 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z3975 u79 79),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1151 u31 31) u55 55),(R Z2034 u56 56),Z3086⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1343,(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨Z706,(R u32 Z1512 32),(R u63 Z2398 63),Z3706⟩,⟨(R u67 Z960 67),(R u98 Z1836 98),Z2707,Z3884⟩⟩,⟨⟨⟨Z184,Z4011,Z184,Z184⟩,(R Z1205 u56 56),Z2083,(R u62 Z3195 62)⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R u32 Z1395 32),Z2258,Z3543⟩,⟨Z777,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2512,Z3760⟩,⟨(R u82 Z1000 82),Z1881,(R u62 Z2762 62),Z3912⟩⟩,⟨⟨⟨Z308,Z4036,Z308,Z308⟩,Z1247,(R u34 Z2131 34),Z3325⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,Z1429,Z2311,Z3595⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3803⟩,⟨Z1048,(R u98 Z1932 98),(R Z2908 u119 119),Z3933⟩⟩,⟨⟨⟨Z395,Z4058,Z395,Z395⟩,(R u18 Z1297 18),Z2172,Z3434⟩,⟨Z639,Z1478,(R u48 Z2342 48),Z3642⟩,⟨(R u82 Z914 82),(R u67 Z1790 67),Z2656,Z3860⟩,⟨(R u18 Z1095 18),(R Z1979 u55 55),Z2965,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z3979 u79 79),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1167,Z2044,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4109,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2229 48),Z3495⟩,⟨Z719,(R u62 (R u32 Z1516 32) 62),(R u48 Z2446 48),Z3722⟩,⟨Z970,Z1850,(R (R Z2724 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4020,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,Z2091,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨(R u67 Z546 67),(R Z4129 u56 56),(R u67 Z546 67),(R u67 Z546 67)⟩,(R u32 Z1401 32),(R Z2270 u112 112),Z3559⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R (R Z2538 u81 81) u97 97),Z3765⟩,⟨(R u82 Z1010 82),(R (R Z1901 u69 69) u97 97),Z2783,Z3916⟩⟩,⟨⟨⟨Z315,Z4042,Z315,Z315⟩,Z1259,(R u34 Z2137 34),Z3335⟩,⟨⟨Z617,Z4156,Z617,Z617⟩,(R Z1442 u96 96),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1754,(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨Z1064,(R u98 Z1942 98),Z2932,Z3937⟩⟩,⟨⟨⟨Z401,Z4062,Z401,Z401⟩,(R u18 Z1305 18),(R Z2191 u59 59),Z3446⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R Z1496 u95 95) u125 125),Z2362,Z3661⟩,⟨Z924,(R u34 Z1800 34),Z2679,Z3866⟩,⟨(R u82 Z1109 82),Z1997,(R u62 Z2971 62),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3989,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1180 u95 95) u119 119),(R Z2063 u112 112),(R u128 Z3110 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4114,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1370,(R u48 Z2236 48),Z3503⟩,⟨Z723,(R (R Z1552 u96 96) u126 126),(R (R u48 Z2456 48) u64 64),Z3735⟩,⟨(R u18 Z974 18),Z1866,Z2736,Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4026,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1230 u96 96),(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R (R Z561 u73 73) u79 79),Z4142,(R (R Z561 u73 73) u79 79),(R (R Z561 u73 73) u79 79)⟩,(R u32 Z1407 32),Z2276,Z3574⟩,⟨(R u48 Z786 48),(R u34 Z1726 34),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z1025,(R u34 Z1910 34),(R Z2804 u126 126),Z3922⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z4046 u56 56),(R u67 Z332 67),(R u67 Z332 67)⟩,Z1268,(R u98 Z2152 98),Z3372⟩,⟨⟨Z621,(R Z4162 u56 56),Z621,Z621⟩,Z1453,Z2329,Z3619⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1770 u3 3),Z2630,Z3835⟩,⟨Z1076,(R u98 Z1949 98),(R (R Z2938 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨Z405,Z4083,Z405,Z405⟩,(R u82 Z1322 82),Z2198,Z3456⟩,⟨Z674,Z1500,(R (R Z2379 u112 112) u126 126),Z3684⟩,⟨(R Z940 u3 3),(R u34 Z1811 34),Z2692,Z3875⟩,⟨(R u82 Z1119 82),(R (R Z2009 u111 111) u119 119),Z2989,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4002,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u32 Z1187 32),Z2070,(R u128 Z3116 128)⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,(R Z1391 u123 123),Z2247,Z3524⟩,⟨(R Z747 u31 31),(R u32 Z1623 32),(R (R u48 Z2461 48) u64 64),Z3741⟩,⟨(R u18 Z984 18),Z1874,(R (R Z2750 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4030 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1235,(R u34 Z2119 34),Z3319⟩,⟨⟨Z590,(R Z4146 u56 56),Z590,Z590⟩,Z1418,(R Z2299 u61 61),Z3582⟩,⟨(R u32 Z791 32),(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z1038,(R u34 Z1917 34),(R u128 Z2900 128),Z3928⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4053,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R (R Z1286 u73 73) u81 81),(R u98 Z2160 98),Z3417⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),(R u62 Z2335 62),Z3635⟩,⟨(R u82 Z907 82),Z1780,(R (R Z2645 u119 119) u123 123),Z3848⟩,⟨(R u18 Z1087 18),Z1959,(R (R Z2959 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4095 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨Z697,(R u62 (R u32 Z1504 32) 62),(R u63 (R u48 Z2390 48) 63),Z3692⟩,⟨Z950,Z1824,Z2697,Z3880⟩,⟨Z1129,(R u48 Z2016 48),(R Z3016 u126 126),(R Z3970 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z3976 u79 79),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R (R Z1153 u31 31) u55 55),Z2040,Z3087⟩,⟨⟨(R u1 Z426 1),Z4106,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,Z2223,Z3489⟩,⟨Z710,(R u62 (R u32 Z1513 32) 62),(R u63 Z2399 63),Z3716⟩,⟨Z961,(R u98 Z1837 98),Z2719,Z3885⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,Z1211,Z2086,(R u62 Z3196 62)⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,Z1398,Z2259,Z3546⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z2513,Z3762⟩,⟨(R u82 Z1007 82),Z1886,(R u62 Z2773 62),Z3913⟩⟩,⟨⟨⟨Z309,Z4038,Z309,Z309⟩,Z1248,(R u34 Z2132 34),Z3327⟩,⟨⟨Z614,Z4153,Z614,Z614⟩,Z1430,Z2320,Z3596⟩,⟨Z814,Z1746,Z2604,Z3806⟩,⟨Z1051,(R u98 Z1936 98),Z2912,Z3934⟩⟩,⟨⟨⟨Z398,Z4059,Z398,Z398⟩,(R u18 Z1299 18),Z2174,Z3437⟩,⟨Z640,Z1481,(R u62 (R u48 Z2343 48) 62),Z3644⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u67 Z1791 67),(R Z2670 u56 56),Z3861⟩,⟨(R u82 Z1103 82),(R Z1982 u55 55),(R u62 Z2966 62),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3981,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R Z1176 u95 95),Z2047,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z497,(R Z4110 u56 56),Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2230 48),Z3496⟩,⟨Z720,Z1532,(R u48 Z2448 48),Z3724⟩,⟨(R u18 Z971 18),Z1852,(R Z2725 u61 61),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4022,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1218,Z2093,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u67 Z547 67),Z4130,(R u67 Z547 67),(R u67 Z547 67)⟩,Z1403,(R Z2272 u112 112),Z3560⟩,⟨(R u32 Z783 32),(R u34 Z1714 34),(R (R Z2539 u81 81) u97 97),Z3769⟩,⟨(R u82 Z1011 82),(R (R Z1903 u69 69) u97 97),Z2789,Z3918⟩⟩,⟨⟨⟨Z316,Z4043,Z316,Z316⟩,Z1260,(R u98 Z2145 98),Z3337⟩,⟨⟨Z618,(R Z4158 u56 56),Z618,Z618⟩,(R Z1446 u96 96),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨Z402,Z4063,Z402,Z402⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3449⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z1497 u95 95) u125 125),Z2364,Z3665⟩,⟨Z926,(R u34 Z1801 34),Z2680,Z3868⟩,⟨(R u82 Z1113 82),(R (R Z2005 u111 111) u119 119),(R u62 Z2972 62),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3993,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1181 u95 95) u119 119),Z2064,Z3111⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,(R Z1388 u95 95),(R u48 Z2240 48),Z3505⟩,⟨Z726,(R u32 Z1617 32),(R (R u48 Z2458 48) u64 64),Z3737⟩,⟨(R u18 Z981 18),Z1867,Z2745,Z3902⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4027,(R Z270 u2 2),(R Z270 u2 2)⟩,(R Z1232 u96 96),(R (R Z2114 u73 73) u97 97),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,(R u32 Z1411 32),Z2283,Z3575⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z1027,(R u34 Z1911 34),(R Z2805 u126 126),Z3923⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4047,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1274,(R u98 Z2154 98),Z3385⟩,⟨⟨Z622,(R Z4163 u56 56),Z622,Z622⟩,Z1455,(R u48 Z2330 48),Z3620⟩,⟨(R u18 Z891 18),Z1777,Z2636,Z3837⟩,⟨(R u18 Z1077 18),(R u98 Z1950 98),Z2946,Z3944⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1323 82),Z2200,Z3458⟩,⟨Z690,(R u32 Z1501 32),(R (R Z2381 u112 112) u126 126),Z3686⟩,⟨(R Z941 u3 3),(R u34 Z1812 34),Z2694,Z3876⟩,⟨(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),Z2994,(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4005,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u32 Z1190 32),Z2076,Z3117⟩,⟨⟨Z522,(R Z4120 u56 56),Z522,Z522⟩,(R (R Z1392 u95 95) u123 123),Z2252,Z3525⟩,⟨(R Z748 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2488,Z3756⟩,⟨(R u18 Z985 18),Z1875,(R (R Z2752 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4031,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1236,(R u34 Z2122 34),Z3321⟩,⟨⟨Z597,Z4147,Z597,Z597⟩,Z1423,(R Z2300 u61 61),Z3589⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98),Z3799⟩,⟨Z1039,(R u34 Z1918 34),(R u128 Z2902 128),Z3929⟩⟩,⟨⟨⟨Z353,Z4054,Z353,Z353⟩,Z1288,(R u98 Z2161 98),Z3424⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),(R u62 Z2337 62),Z3637⟩,⟨(R u82 Z909 82),(R u67 Z1781 67),(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨(R u18 Z1088 18),Z1962,(R (R Z2960 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4097,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨Z698,(R u62 Z1507 62),(R u63 (R u48 Z2392 48) 63),Z3697⟩,⟨(R u67 Z951 67),(R u98 Z1826 98),Z2699,Z3881⟩,⟨Z1130,(R u48 Z2020 48),(R Z3017 u126 126),(R Z3971 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z3977 u56 56) u79 79),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R (R Z1154 u31 31) u55 55),Z2041,Z3091⟩,⟨⟨Z478,Z4107,Z478,Z478⟩,Z1349,(R u48 Z2224 48),Z3491⟩,⟨Z713,(R u32 Z1514 32),(R u63 Z2401 63),Z3718⟩,⟨(R u67 Z962 67),(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z186,Z4017,Z186,Z186⟩,Z1212,Z2088,(R u62 Z3197 62)⟩,⟨⟨(R Z533 u3 3),Z4127,(R Z533 u3 3),(R Z533 u3 3)⟩,(R u32 Z1399 32),Z2265,Z3547⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1666 1) 34),Z2525,Z3763⟩,⟨(R u82 Z1008 82),Z1892,(R Z2776 u56 56),(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z310,Z4039,Z310,Z310⟩,Z1251,(R u34 Z2134 34),Z3328⟩,⟨⟨Z615,(R Z4154 u56 56),Z615,Z615⟩,Z1436,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1751,Z2610,Z3813⟩,⟨Z1053,(R u98 Z1937 98),Z2921,Z3935⟩⟩,⟨⟨⟨Z399,Z4060,Z399,Z399⟩,(R u18 Z1302 18),Z2179,Z3439⟩,⟨Z643,Z1490,(R u48 Z2344 48),Z3651⟩,⟨Z917,(R u67 Z1792 67),(R Z2673 u56 56),Z3863⟩,⟨(R u82 Z1107 82),(R Z1983 u55 55),Z2968,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3983,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1177 u95 95) u119 119),Z2053,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z498,Z4111,Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),Z2233,Z3498⟩,⟨Z721,Z1534,(R u48 Z2450 48),Z3726⟩,⟨(R u18 Z972 18),Z1854,(R (R Z2726 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4023,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,Z2096,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1404,(R Z2274 u112 112),Z3561⟩,⟨(R u48 Z784 48),(R u34 Z1719 34),(R u34 (R u18 Z2551 18) 34),Z3773⟩,⟨Z1021,Z1905,(R Z2800 u126 126),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z320,Z4044,Z320,Z320⟩,Z1262,(R u98 Z2148 98),Z3339⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,Z1447,(R Z2327 u125 125),Z3617⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1768 u3 3),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1944 98),(R (R Z2934 u59 59) u61 61),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z403,Z4079,Z403,Z403⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3451⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R Z1498 u125 125),(R (R Z2376 u112 112) u126 126),Z3670⟩,⟨Z935,(R u34 Z1802 34),Z2681,Z3873⟩,⟨(R u82 Z1114 82),(R Z2006 u111 111),(R u62 Z2977 62),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3995,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1182,Z2065,(R u128 Z3114 128)⟩,⟨⟨Z513,Z4117,Z513,Z513⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2241 48),Z3517⟩,⟨Z729,(R u32 Z1618 32),(R (R u48 Z2459 48) u64 64),Z3738⟩,⟨(R u18 Z982 18),Z1868,(R (R Z2747 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨Z287,Z4028,Z287,Z287⟩,(R Z1233 u96 96),(R (R Z2115 u73 73) u97 97),Z3317⟩,⟨⟨Z571,Z4144,Z571,Z571⟩,(R u32 Z1412 32),Z2285,Z3578⟩,⟨(R u32 Z789 32),(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨Z1032,(R u34 Z1912 34),Z2898,Z3924⟩⟩,⟨⟨⟨Z336,Z4048,Z336,Z336⟩,(R (R Z1282 u73 73) u81 81),(R u98 Z2157 98),Z3397⟩,⟨⟨Z630,Z4165,Z630,Z630⟩,Z1464,(R u48 Z2331 48),Z3632⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,(R (R Z2641 u119 119) u123 123),Z3840⟩,⟨(R u18 Z1081 18),Z1955,Z2948,Z3945⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4091,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1325 82),Z2205,Z3460⟩,⟨Z694,(R u32 Z1502 32),(R u63 (R u48 Z2385 48) 63),Z3688⟩,⟨Z948,(R u34 Z1813 34),Z2695,Z3878⟩,⟨(R u82 Z1121 82),Z2011,Z2995,(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4007,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u32 Z1196 32),Z2077,(R Z3121 u123 123)⟩,⟨⟨Z524,Z4121,Z524,Z524⟩,(R (R Z1393 u95 95) u123 123),Z2253,Z3536⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2499,Z3758⟩,⟨(R u82 Z997 82),Z1877,Z2753,Z3910⟩⟩,⟨⟨⟨Z300,Z4032,Z300,Z300⟩,Z1239,(R u34 Z2125 34),Z3323⟩,⟨⟨Z606,Z4148,Z606,Z606⟩,Z1424,(R Z2302 u61 61),Z3591⟩,⟨(R u48 Z795 48),(R u98 Z1740 98),Z2594,Z3800⟩,⟨Z1044,(R u34 Z1922 34),(R u128 Z2903 128),Z3930⟩⟩,⟨⟨⟨Z362,Z4055,Z362,Z362⟩,(R u18 Z1290 18),(R u98 Z2163 98),Z3427⟩,⟨Z634,(R Z1472 u61 61),(R u62 Z2339 62),Z3639⟩,⟨(R u82 Z910 82),(R u67 Z1782 67),Z2647,Z3858⟩,⟨(R u18 Z1089 18),Z1965,(R (R Z2961 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4099,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1337,(R Z2220 u123 123),Z3465⟩,⟨Z700,(R u62 Z1509 62),(R u63 Z2394 63),Z3703⟩,⟨Z952,(R u98 Z1827 98),Z2700,Z3882⟩,⟨Z1132,(R u48 Z2026 48),Z3071,(R Z3973 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z3978 u79 79),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R (R Z1155 u31 31) u55 55),Z2043,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4108,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1355,(R u48 Z2228 48),Z3493⟩,⟨Z718,(R u62 (R u32 Z1515 32) 62),(R u63 Z2402 63),Z3719⟩,⟨(R u67 Z963 67),(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4018,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,Z2089,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R Z536 u3 3),Z4128,(R Z536 u3 3),(R Z536 u3 3)⟩,(R u32 Z1400 32),Z2269,Z3553⟩,⟨(R u48 Z781 48),(R u34 (R u1 Z1668 1) 34),(R (R Z2537 u81 81) u97 97),Z3764⟩,⟨(R u82 Z1009 82),(R (R Z1900 u69 69) u97 97),Z2782,Z3915⟩⟩,⟨⟨⟨Z314,Z4040,Z314,Z314⟩,Z1256,(R u34 Z2135 34),Z3333⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1440,(R Z2324 u111 111),Z3614⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1752,(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z1058,(R u98 Z1938 98),Z2922,(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z400,(R Z4061 u56 56),Z400,Z400⟩,(R u18 Z1303 18),Z2185,Z3445⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R u62 (R u48 Z2345 48) 62),Z3654⟩,⟨Z922,Z1799,Z2678,Z3864⟩,⟨(R u82 Z1108 82),(R Z1984 u55 55),Z2969,(R Z3957 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3985,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R u128 Z3109 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4112,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2235 48),Z3500⟩,⟨Z722,(R (R Z1548 u96 96) u126 126),(R u48 Z2453 48),Z3733⟩,⟨(R u18 Z973 18),Z1860,Z2732,Z3900⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4024,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1227,Z2102,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u67 Z558 67),Z4141,(R u67 Z558 67),(R u67 Z558 67)⟩,(R u32 Z1406 32),(R Z2275 u112 112),Z3572⟩,⟨(R u32 Z785 32),(R u34 Z1723 34),(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨Z1023,(R u34 Z1906 34),(R Z2801 u126 126),Z3920⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4045,(R Z323 u3 3),(R Z323 u3 3)⟩,Z1265,(R u98 Z2151 98),Z3341⟩,⟨⟨Z620,Z4160,Z620,Z620⟩,Z1452,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1769 u3 3),Z2623,Z3833⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨Z404,Z4081,Z404,Z404⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3452⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R (R Z2378 u112 112) u126 126),Z3680⟩,⟨(R Z938 u3 3),(R u34 Z1810 34),Z2682,Z3874⟩,⟨(R u82 Z1115 82),(R (R Z2008 u111 111) u119 119),(R u62 Z2978 62),(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3997,(R u67 Z139 67),(R u67 Z139 67)⟩,(R u32 Z1184 32),Z2067,(R u128 Z3115 128)⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2242 48),Z3521⟩,⟨Z735,(R u32 Z1620 32),(R (R u48 Z2460 48) u64 64),Z3739⟩,⟨(R u18 Z983 18),Z1872,(R (R Z2748 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨Z288,Z4029,Z288,Z288⟩,(R Z1234 u96 96),Z2117,Z3318⟩,⟨⟨Z588,(R Z4145 u56 56),Z588,Z588⟩,(R u32 Z1413 32),(R Z2297 u61 61),Z3579⟩,⟨(R u48 Z790 48),(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z1037,(R u34 Z1916 34),(R u128 Z2899 128),Z3926⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4051,(R u67 Z345 67),(R u67 Z345 67)⟩,(R (R Z1285 u73 73) u81 81),(R u98 Z2158 98),Z3412⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),(R u62 (R u48 Z2332 48) 62),Z3633⟩,⟨(R u82 Z906 82),(R u67 Z1779 67),(R (R Z2642 u119 119) u123 123),Z3841⟩,⟨(R u18 Z1083 18),Z1958,Z2958,Z3947⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1328 82),Z2211,Z3462⟩,⟨Z695,(R u32 Z1503 32),(R u63 (R u48 Z2388 48) 63),Z3691⟩,⟨(R u67 Z949 67),(R u34 Z1815 34),Z2696,Z3879⟩,⟨Z1126,(R u48 Z2013 48),Z3001,(R Z3969 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),(R Z4009 u56 56),(R u67 Z176 67),(R u67 Z176 67)⟩,(R u32 Z1199 32),Z2080,(R u62 Z3194 62)⟩,⟨⟨Z525,Z4122,Z525,Z525⟩,Z1394,Z2257,Z3540⟩,⟨(R Z750 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2511,Z3759⟩,⟨(R u82 Z998 82),Z1880,(R u62 Z2761 62),Z3911⟩⟩,⟨⟨⟨Z302,Z4034,Z302,Z302⟩,Z1242,(R u34 Z2126 34),Z3324⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,Z1428,Z2307,Z3593⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1742 98),Z2597,Z3801⟩,⟨Z1046,(R u34 Z1924 34),(R u128 Z2905 128),Z3932⟩⟩,⟨⟨⟨Z379,Z4057,Z379,Z379⟩,(R u18 Z1293 18),Z2170,Z3432⟩,⟨Z637,(R (R Z1473 u31 31) u61 61),(R u62 (R u48 Z2341 48) 62),Z3641⟩,⟨(R u82 Z912 82),Z1789,Z2655,Z3859⟩,⟨(R u18 Z1094 18),Z1971,(R (R Z2964 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3467⟩,⟨Z705,(R u62 Z1510 62),(R u63 Z2396 63),Z3704⟩,⟨(R u67 Z953 67),(R u98 Z1828 98),Z2706,Z3883⟩,⟨Z1135,(R u48 Z2029 48),Z3085,(R Z3974 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
