import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s1871527 : Store4 := (node (node (node (node (node (lf 548871) (lf 1035941177416278150) (lf 3522845) (lf 548871)) (node (lf 10268893331) (lf 16443416787) (lf 3449251) (lf 10268893331)) (node (lf 98967590600866) (lf 1859683) (lf 16241770610) (lf 98967590600866)) (node (lf 12685058227) (lf 16175145169) (lf 12685058227) (lf 12685058227))) (node (node (lf 13355835527) (lf 58829174300683) (lf 3440973) (lf 13355835527)) (node (lf 972861642219094152) (lf 48934106505241) (lf 126453501706256) (lf 972861642219094152)) (node (lf 15637815465) (lf 15504007335) (lf 15704997994) (lf 15637815465)) (node (lf 101717107974297) (lf 133605831098546) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13624369291) (lf 15906513101) (lf 3473755) (lf 13624369291)) (node (lf 120409073868939) (lf 1558296054712647754) (lf 117658213859356) (lf 120409073868939)) (node (lf 15906218155) (lf 1630361895557480490) (lf 126457662455886) (lf 15906218155)) (node (lf 102816283967642) (lf 1693419988130267224) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 3422740499) (lf 14027399313) (lf 3506539) (lf 3422740499)) (node (lf 1335331) (lf 14832853205) (lf 15436374118) (lf 1335331)) (node (lf 1080961229026328720) (lf 1974479) (lf 136354072559706) (lf 1080961229026328720)) (node (lf 598083) (lf 139104664527037) (lf 598083) (lf 598083)))) (node (node (node (lf 1138823) (lf 14027399367) (lf 3309863) (lf 1138823)) (node (lf 100615582834823) (lf 48934106587159) (lf 3391869) (lf 100615582834823)) (node (lf 100616656707719) (lf 133056343859362) (lf 1491011) (lf 100616656707719)) (node (lf 12685058197) (lf 1990771) (lf 12685058197) (lf 12685058197))) (node (node (lf 7305658333200028598407) (lf 129207314768011) (lf 3457359) (lf 7305658333200028598407)) (node (lf 10537361555) (lf 14564384969) (lf 10939990040) (lf 10537361555)) (node (lf 1342096881098178570) (lf 66528037642343) (lf 16912957564) (lf 1342096881098178570)) (node (lf 136901614297241) (lf 68727329415221) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1171471) (lf 1504246261309063238) (lf 3514795) (lf 1171471)) (node (lf 990878240020267148) (lf 121510733439131) (lf 128653330300956) (lf 990878240020267148)) (node (lf 8707709976289488486540) (lf 1062978719843958954) (lf 119861129461846) (lf 8707709976289488486540)) (node (lf 139100906021045) (lf 136905641238745) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013723795) (lf 50033618214931) (lf 3441009) (lf 12013723795)) (node (lf 811043) (lf 16980353237) (lf 16241680498) (lf 811043)) (node (lf 102816619602099) (lf 1925295) (lf 131956831289446) (lf 102816619602099)) (node (lf 1745101) (lf 139104597278908) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1335435) (lf 15638077641) (lf 3277107) (lf 1335435)) (node (lf 12282159239) (lf 1540278906820018198) (lf 3539325) (lf 12282159239)) (node (lf 127005875298439) (lf 958565) (lf 15436529766) (lf 127005875298439)) (node (lf 101717107859607) (lf 1666395090623021106) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 900812294652559497) (lf 5436448843) (lf 3408215) (lf 900812294652559497)) (node (lf 102814874558603) (lf 119311441666201) (lf 119856968712216) (lf 102814874558603)) (node (lf 102816082649227) (lf 136904835915977) (lf 827459) (lf 102816082649227)) (node (lf 1116994424494424216) (lf 139104664576181) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 11745239183) (lf 1712209) (lf 3457383) (lf 11745239183)) (node (lf 1261718) (lf 120960977551514) (lf 1425571) (lf 1261718)) (node (lf 11745452199) (lf 139104396091627) (lf 131955757547606) (lf 11745452199)) (node (lf 1135011022027194524) (lf 136905573990584) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 14161436819) (lf 133605361377491) (lf 3359091) (lf 14161436819)) (node (lf 1859747) (lf 16980353181) (lf 1425475) (lf 1859747)) (node (lf 133603213631667) (lf 1080992568866095278) (lf 136355146301546) (lf 133603213631667)) (node (lf 47834057990151) (lf 3195139) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 1543626759) (lf 1663051) (lf 3547567) (lf 1543626759)) (node (lf 48929945346069) (lf 118761685926038) (lf 12483428368) (lf 48929945346069)) (node (lf 7046766601) (lf 1612345298024710182) (lf 13825949774) (lf 7046766601)) (node (lf 101167352037526) (lf 134156727894226) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403045515) (lf 100344827939109294114947084) (lf 3539287) (lf 10403045515)) (node (lf 12550627467) (lf 14564270233) (lf 10940022812) (lf 12550627467)) (node (lf 1417261) (lf 136904835670185) (lf 16643981379) (lf 1417261)) (node (lf 846779546229620890) (lf 1117027414004367540) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13892706439) (lf 16174948559) (lf 3359083) (lf 13892706439)) (node (lf 18143888220177) (lf 51133398294557) (lf 13825761358) (lf 18143888220177)) (node (lf 1450033) (lf 139104127393965) (lf 126458467762266) (lf 1450033)) (node (lf 581699) (lf 1711436585663037500) (lf 581699) (lf 581699))) (node (node (lf 954862087250813074) (lf 1089988771796639890) (lf 3506547) (lf 954862087250813074)) (node (lf 1482915) (lf 1802456) (lf 1425509) (lf 1482915)) (node (lf 8929043885775664726162) (lf 1657386792527921200) (lf 136355683172466) (lf 8929043885775664726162)) (node (lf 127007083520135) (lf 3547567) (lf 127007083520135) (lf 127007083520135))))) (node (node (node (node (lf 548875) (lf 1035945575865442438) (lf 3178789) (lf 548875)) (node (lf 10268893319) (lf 14832836821) (lf 3187075) (lf 10268893319)) (node (lf 1368103) (lf 63229100089443) (lf 16644423800) (lf 1368103)) (node (lf 16443154611) (lf 132507057660081) (lf 16443154611) (lf 16443154611))) (node (node (lf 11208417415) (lf 129207314784459) (lf 3359055) (lf 11208417415)) (node (lf 972878684850667668) (lf 66526426882073) (lf 128652524994576) (lf 972878684850667668)) (node (lf 12416524425) (lf 127008828350631) (lf 16107651184) (lf 12416524425)) (node (lf 136901614297269) (lf 2007157) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13624500363) (lf 14027432077) (lf 3490139) (lf 13624500363)) (node (lf 8043618171440365453450) (lf 1558296054712647706) (lf 119857237147676) (lf 8043618171440365453450)) (node (lf 12685025453) (lf 15906726115) (lf 128656685744206) (lf 12685025453)) (node (lf 1548349) (lf 1693419988130267192) (lf 1548349) (lf 1548349))) (node (node (lf 10134659219) (lf 1728595) (lf 3285391) (lf 10134659219)) (node (lf 319523) (lf 14832853197) (lf 15704342563) (lf 319523)) (node (lf 1080961229026295952) (lf 1974447) (lf 138553095848026) (lf 1080961229026295952)) (node (lf 11953940565911115726914) (lf 139104664395965) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1204359) (lf 14564270279) (lf 3326247) (lf 1204359)) (node (lf 12282159251) (lf 1540279456911474758) (lf 3416479) (lf 12282159251)) (node (lf 127005875314855) (lf 133056612294818) (lf 13825917006) (lf 127005875314855)) (node (lf 16443220149) (lf 1666395641519816786) (lf 16443220149) (lf 16443220149))) (node (node (lf 13745036271623) (lf 981897982156300426) (lf 3490127) (lf 13745036271623)) (node (lf 10537361547) (lf 16711885015) (lf 11678187544) (lf 10537361547)) (node (lf 102816082665643) (lf 62129454243881) (lf 13825065027) (lf 102816082665643)) (node (lf 833265998702641304) (lf 139104933028083) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 1215980696489771014) (lf 1504246261309063182) (lf 3359079) (lf 1215980696489771014)) (node (lf 990895282651873420) (lf 120960977617098) (lf 131951865233436) (lf 990895282651873420)) (node (lf 11879702695) (lf 1941613) (lf 14362124374) (lf 11879702695)) (node (lf 103916399599773) (lf 136905641107641) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 14161207443) (lf 133605092925651) (lf 3457393) (lf 14161207443)) (node (lf 1368227) (lf 14832803997) (lf 16644333688) (lf 1368227)) (node (lf 100617462112403) (lf 1892559) (lf 133056342933606) (lf 100617462112403)) (node (lf 14228750536) (lf 139104060407996) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 1335443) (lf 15638143177) (lf 3350935) (lf 1335443)) (node (lf 14429642887) (lf 119311441748119) (lf 3383707) (lf 14429642887)) (node (lf 6715398561535624495238) (lf 1892455) (lf 15704965226) (lf 6715398561535624495238)) (node (lf 100617327796375) (lf 134706483716307) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 2885804043) (lf 6241755211) (lf 3424599) (lf 2885804043)) (node (lf 120409073885339) (lf 16711885013) (lf 128653061865496) (lf 120409073885339)) (node (lf 129205167022219) (lf 136904835915945) (lf 15435874371) (lf 129205167022219)) (node (lf 103916399648939) (lf 139104933028053) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 11745222795) (lf 62127843434569) (lf 3506535) (lf 11745222795)) (node (lf 1261710) (lf 120410617757850) (lf 1491107) (lf 1261710)) (node (lf 11745452175) (lf 139104127639757) (lf 133055269191766) (lf 11745452175)) (node (lf 499761) (lf 136904768684216) (lf 499761) (lf 499761))) (node (node (lf 15944596496403) (lf 133605092909203) (lf 3391859) (lf 15944596496403)) (node (lf 10773348927599370633250) (lf 9298154428528259072156) (lf 13825851470) (lf 10773348927599370633250)) (node (lf 133602945163411) (lf 1974385) (lf 138554169589866) (lf 133602945163411)) (node (lf 118211393167559) (lf 3260675) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 9597689991) (lf 50033081294923) (lf 3178821) (lf 9597689991)) (node (lf 84628054252200188107210772) (lf 118761685827734) (lf 9664225296) (lf 84628054252200188107210772)) (node (lf 12416524455) (lf 128108608643271) (lf 14362820694) (lf 12416524455)) (node (lf 100617260679318) (lf 134156727894194) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 11476787339) (lf 14027432139) (lf 3359067) (lf 11476787339)) (node (lf 14698111115) (lf 16711884953) (lf 11678220316) (lf 14698111115)) (node (lf 7315234859) (lf 1080992019110232232) (lf 16912449603) (lf 7315234859)) (node (lf 103366643826858) (lf 1135041812513849524) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 13892968591) (lf 16174948557) (lf 3391851) (lf 13892968591)) (node (lf 2214830105) (lf 68725718605901) (lf 14362632278) (lf 2214830105)) (node (lf 7583703057) (lf 1080994218401956012) (lf 128657491050586) (lf 7583703057)) (node (lf 614467) (lf 1711436585662906428) (lf 614467) (lf 614467))) (node (node (lf 954862087519248530) (lf 1089990970819895442) (lf 3539315) (lf 954862087519248530)) (node (lf 1417385) (lf 1802448) (lf 15436464230) (lf 1417385)) (node (lf 8929061900174174208146) (lf 1657386792527724592) (lf 138554706460786) (lf 8929061900174174208146)) (node (lf 127008023044231) (lf 3383707) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 548883) (lf 1646665) (lf 3195173) (lf 548883)) (node (lf 12282175639) (lf 16443449557) (lf 3219847) (lf 12282175639)) (node (lf 1324080283297005574) (lf 133606435250403) (lf 16912859260) (lf 1324080283297005574)) (node (lf 12685090997) (lf 132506789224625) (lf 12685090997) (lf 12685090997))) (node (node (lf 13355901063) (lf 120410282221707) (lf 3408207) (lf 13355901063)) (node (lf 1269787) (lf 14564384981) (lf 133050571571216) (lf 1269787)) (node (lf 15637881001) (lf 1044962122311188646) (lf 16241868914) (lf 15637881001)) (node (lf 101717107875993) (lf 68727597867123) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 24740957888523) (lf 15906611405) (lf 3539291) (lf 24740957888523)) (node (lf 85837127663781805736280084) (lf 1558296054712582170) (lf 10469810204) (lf 85837127663781805736280084)) (node (lf 15906250925) (lf 15772442827) (lf 131955220676686) (lf 15906250925)) (node (lf 4094074909) (lf 1693419988130136120) (lf 4094074909) (lf 4094074909))) (node (node (lf 10403094675) (lf 50033618231379) (lf 3375473) (lf 10403094675)) (node (lf 352291) (lf 16980353243) (lf 15704809578) (lf 352291)) (node (lf 1466419) (lf 1925351) (lf 15704342629) (lf 1466419)) (node (lf 1679561) (lf 139104597410012) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1335431) (lf 15638012103) (lf 3162411) (lf 1335431)) (node (lf 14429642899) (lf 1540279456911474710) (lf 3441021) (lf 14429642899)) (node (lf 100617059360903) (lf 827491) (lf 14362787926) (lf 100617059360903)) (node (lf 101717107957927) (lf 1666395641519816754) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 40133852274697) (lf 1053955576194228362) (lf 3539279) (lf 40133852274697)) (node (lf 12550643867) (lf 14564384921) (lf 12483493912) (lf 12550643867)) (node (lf 102815948431499) (lf 108807751488355205353373736) (lf 14362001475) (lf 102815948431499)) (node (lf 1116994424628740248) (lf 136905641320661) (lf 1116994424628740248) (lf 1116994424628740248))) (node (node (lf 9731956875) (lf 1504246261309030414) (lf 3408231) (lf 9731956875)) (node (lf 10403111055) (lf 990912328639266970) (lf 133051376877596) (lf 10403111055)) (node (lf 11879702671) (lf 68727060930667) (lf 126458199326806) (lf 11879702671)) (node (lf 139100906021037) (lf 136905574121688) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013756563) (lf 133605361361107) (lf 3482023) (lf 12013756563)) (node (lf 1400995) (lf 16980353229) (lf 1491118) (lf 1400995)) (node (lf 133602945179827) (lf 1892527) (lf 131957099724906) (lf 133602945179827)) (node (lf 1630279) (lf 1139544861982818492) (lf 1630279) (lf 1630279)))) (node (node (node (lf 89070240874630) (lf 14564270217) (lf 3375425) (lf 89070240874630)) (node (lf 14429905047) (lf 119311441649815) (lf 10939924496) (lf 14429905047)) (node (lf 8486285992611741450374) (lf 1612345848116297798) (lf 16241836146) (lf 8486285992611741450374)) (node (lf 101167352135846) (lf 134706483585203) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 9597722763) (lf 6241787981) (lf 3473751) (lf 9597722763)) (node (lf 12550627475) (lf 14564368537) (lf 133051108442136) (lf 12550627475)) (node (lf 8633913991695816810658) (lf 136905372803273) (lf 15704342595) (lf 8633913991695816810658)) (node (lf 103916399648923) (lf 139104933028021) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 13892706443) (lf 62127843434513) (lf 3309929) (lf 13892706443)) (node (lf 1228942) (lf 1810525) (lf 1523875) (lf 1228942)) (node (lf 11745419407) (lf 139104127639725) (lf 138552827412566) (lf 11745419407)) (node (lf 466993) (lf 2072701) (lf 466993) (lf 466993))) (node (node (lf 29139004497941) (lf 1089990970954121427) (lf 3424627) (lf 29139004497941)) (node (lf 1384611) (lf 14832836817) (lf 14362722390) (lf 1384611)) (node (lf 133603213598867) (lf 62129722695761) (lf 133057014022256) (lf 133603213598867)) (node (lf 127008023060679) (lf 3449251) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 10134610055) (lf 58829979639883) (lf 3195205) (lf 10134610055)) (node (lf 84628054252200188107210760) (lf 118211594469526) (lf 117657408552976) (lf 84628054252200188107210760)) (node (lf 15637749927) (lf 15638257863) (lf 14631256154) (lf 15637749927)) (node (lf 1515577) (lf 134156727763122) (lf 1515577) (lf 1515577))) (node (node (lf 13624270987) (lf 14832738507) (lf 3391835) (lf 13624270987)) (node (lf 14698373275) (lf 9150562459341049888920) (lf 12483526684) (lf 14698373275)) (node (lf 11879686315) (lf 1630362445917470794) (lf 117661569302606) (lf 11879686315)) (node (lf 103366643826842) (lf 1135043461982617780) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7600842263877932630150) (lf 14027432081) (lf 3441003) (lf 7600842263877932630150)) (node (lf 2214830097) (lf 51133398229021) (lf 14630469667) (lf 2214830097)) (node (lf 97318524526737) (lf 1974507) (lf 131956025983066) (lf 97318524526737)) (node (lf 680003) (lf 1711436585126035516) (lf 680003) (lf 680003))) (node (node (lf 1237015) (lf 14564368595) (lf 3375481) (lf 1237015)) (node (lf 1482921) (lf 1769680) (lf 15704899690) (lf 1482921)) (node (lf 7852171315) (lf 1657386792259289136) (lf 7852171315) (lf 7852171315)) (node (lf 1035945575865450695) (lf 3293455) (lf 1035945575865450695) (lf 1035945575865450695))))) (node (node (node (node (lf 9518817198302440800262) (lf 7047028745) (lf 3211559) (lf 9518817198302440800262)) (node (lf 14429659287) (lf 16443482325) (lf 3375485) (lf 14429659287)) (node (lf 100617059377319) (lf 128658297348258) (lf 1523894) (lf 100617059377319)) (node (lf 16443187381) (lf 1085497268139327664) (lf 16443187381) (lf 16443187381))) (node (node (lf 13356032135) (lf 120410416439435) (lf 3440975) (lf 13356032135)) (node (lf 50029725442059) (lf 119311441764505) (lf 85772107743256) (lf 50029725442059)) (node (lf 1400875) (lf 1908841) (lf 16644522104) (lf 1400875)) (node (lf 136901614297257) (lf 66528306159669) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 918820095555379338) (lf 1695823) (lf 3318163) (lf 918820095555379338)) (node (lf 121508719730843) (lf 1558295504352788506) (lf 126454307012636) (lf 121508719730843)) (node (lf 15906349229) (lf 15772442795) (lf 133054732320846) (lf 15906349229)) (node (lf 8389107741) (lf 1693419987324829752) (lf 8389107741) (lf 8389107741))) (node (node (lf 10403111059) (lf 63228026216531) (lf 3408241) (lf 10403111059)) (node (lf 417827) (lf 14832853149) (lf 16107462768) (lf 417827)) (node (lf 1378130076700524562) (lf 1925327) (lf 16241279077) (lf 1378130076700524562)) (node (lf 1745097) (lf 139104597409980) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1204363) (lf 14564335817) (lf 3195187) (lf 1204363)) (node (lf 118209782145171) (lf 1540279456911376406) (lf 3473789) (lf 118209782145171)) (node (lf 127005875364007) (lf 860261) (lf 14631223386) (lf 127005875364007)) (node (lf 101717107957911) (lf 1666395641519685682) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 756688309946753158) (lf 1679437) (lf 3359063) (lf 756688309946753158)) (node (lf 102814874558611) (lf 136903762043081) (lf 10201096216) (lf 102814874558611)) (node (lf 129205167038635) (lf 136905372803303) (lf 14630469699) (lf 129205167038635)) (node (lf 1116994424628641944) (lf 136905641320629) (lf 1116994424628641944) (lf 1116994424628641944))) (node (node (lf 9731956871) (lf 1504245711217672206) (lf 3424615) (lf 9731956871)) (node (lf 10335993998) (lf 120960977617050) (lf 1425443) (lf 10335993998)) (node (lf 96218744414351) (lf 59930564993069) (lf 128657222615126) (lf 96218744414351)) (node (lf 139100906021021) (lf 136905574121656) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14161240211) (lf 120410819158163) (lf 3539313) (lf 14161240211)) (node (lf 1466531) (lf 14832738461) (lf 1523886) (lf 1466531)) (node (lf 102816619585683) (lf 1695919) (lf 133056611369066) (lf 102816619585683)) (node (lf 56630687948871) (lf 3162371) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1105927) (lf 8560262142083443769480) (lf 3522881) (lf 1105927)) (node (lf 118209782145159) (lf 118761685926086) (lf 11678122000) (lf 118209782145159)) (node (lf 7046766631) (lf 1612345848116068390) (lf 1523779) (lf 7046766631)) (node (lf 101167352135830) (lf 133605898215603) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 10403029131) (lf 7315529805) (lf 3490135) (lf 10403029131)) (node (lf 14698111123) (lf 16711885001) (lf 10469269532) (lf 14698111123)) (node (lf 8633859947400709554314) (lf 136905372803241) (lf 16107044931) (lf 8633859947400709554314)) (node (lf 102816351084699) (lf 1135043461982863540) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11745222791) (lf 14027448525) (lf 3342697) (lf 11745222791)) (node (lf 10335993998) (lf 68725718605909) (lf 1335363) (lf 10335993998)) (node (lf 792729753094504590) (lf 139104396091565) (lf 14630559834) (lf 792729753094504590)) (node (lf 1441184869865881632) (lf 1711436585663037532) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 46731190542357) (lf 981902380739747986) (lf 3473779) (lf 46731190542357)) (node (lf 1417379) (lf 14765719760) (lf 14631157850) (lf 1417379)) (node (lf 6863008549520194945170) (lf 1657386792527921232) (lf 138554572243056) (lf 6863008549520194945170)) (node (lf 118210990497927) (lf 3482023) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 11208351879) (lf 50033081278475) (lf 3293509) (lf 11208351879)) (node (lf 119309428007049) (lf 1777753) (lf 119856431841296) (lf 119309428007049)) (node (lf 12416589993) (lf 15504007367) (lf 15436562534) (lf 12416589993)) (node (lf 8120639513) (lf 1099011914909499570) (lf 8120639513) (lf 8120639513))) (node (node (lf 11476885643) (lf 14832771277) (lf 3440987) (lf 11476885643)) (node (lf 120409073868947) (lf 1794139) (lf 10469531676) (lf 120409073868947)) (node (lf 12684992683) (lf 1630362445917274154) (lf 119860592590926) (lf 12684992683)) (node (lf 103366643761306) (lf 2039929) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1187857) (lf 16174948553) (lf 3457387) (lf 1187857)) (node (lf 2214797329) (lf 68725718605853) (lf 14631067738) (lf 2214797329)) (node (lf 132503030849709) (lf 1974503) (lf 133055537627226) (lf 132503030849709)) (node (lf 811075) (lf 139104664527069) (lf 811075) (lf 811075))) (node (node (lf 47830433718291) (lf 14832804051) (lf 3424633) (lf 47830433718291)) (node (lf 1482925) (lf 14765719760) (lf 16107552880) (lf 1482925)) (node (lf 12416622771) (lf 16175177937) (lf 12416622771) (lf 12416622771)) (node (lf 963883583378350214) (lf 3522841) (lf 963883583378350214) (lf 963883583378350214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc522bec15b092d 0x7aa2bfc1d903be 0x15f41be4581841e 0x1616249844a8b07) (w 0x105a2c3c0670379 0x120423f43f987f2 0xac615881ea882f 0x11f21e0c3290781)) (q (w 0xf0418a85898b0a 0xfdc228458b8652 0x65a2c7c3190b1b 0x8ec2c045918236) (w 0x160624984648477 0x5cc1d083230335 0x164e0b881968647 0x160a2cac1710375))) (q (q (w 0x5d400a45838652 0x25406b459781de 0x166e0c383bc8b33 0x83e104820f0535) (w 0xf9a0bbc17f02ed 0xf4a2cec13f0282 0xae417e459f8576 0x136e26d80148b43)) (q (w 0x13b426980530029 0x10a623684288b47 0x10aa2d2c25f05f9 0x124c21d442b8892) (w 0x137e26f80148b4f 0x522d4c5a7090d 0xba40f544d589aa 0xa9c15845ab85da)))) (q (q (q (w 0xac62408432854f 0x11f4217c493085d 0x134e26980148867 0xa3c2d6c2b1084d) (w 0x16c6087819a8b5f 0x34a244c48b0911 0x34a2d9c0b900aa 0x20406845b580a6)) (q (w 0xeac1e845b7816a 0x6f401f81ba8b73 0x16f601d81c08b77 0x66a2dfc0bd01ad) (w 0x137a2e0c0eb01de 0x170e05e80b9016a 0x171605c805301ad 0x134e05c80b509a5))) (q (q (w 0xe6a2e3c05b01ad 0x124c21145c98756 0x10f6245843c8b97 0x173e16185cd8862) (w 0x109a2e8c3ab0799 0x89c16545d38902 0x12ec0e38504844f 0x175e19483168bab)) (q (w 0x522ecc4d10029 0x136400a45c18b82 0x176e075811489b3 0x11aa2eec16f032d) (w 0x124c22c43f787ee 0x6bc07e81ac88b3 0x6be2408474835b 0x8b2235c49308e1))))) (q (q (q (q (w 0x11c616782d3047a 0xf1a23ac459090d 0xfd424645df88fa 0x6f21fac47f07b6) (w 0xfba2f0c17f030a 0x122c23943ef8906 0x11cc245844c8bc7 0x17961c8831908e7)) (q (w 0x179e048808b0029 0xb3a233c48908cd 0xe941ed45e9817a 0x17b603e80d68bd7) (w 0x108a184c0f10611 0xa141dc44238b02 0x17be236845e8b03 0xfac1f2818b0771))) (q (q (w 0x116e245845a8be3 0xd6a245c28104f1 0xa1c1f543838706 0x16402d85d88be7) (w 0x17de2be84fe8beb 0x11922fcc34d07b9 0x82c10045fb885e 0x17fe14e82990bfb)) (q (w 0x113a300c34d06f5 0x16442ed46038902 0x181617182d08b23 0x181e01180270539) (w 0xa64304c28303d5 0xb3a107c23f041e 0xa1417c460b847a 0xa9415481ea8c1b)))) (q (q (q (w 0x184615b81ea8c1f 0xc22309c0fb0361 0xf1230ac34906ca 0x58230bc3a50546) (w 0xcea0b0c16301f6 0x58e1e683d1024a 0x5230cc5910335 0x121c1ee44a98952)) (q (w 0xfbc20d43fb87f6 0xac1f7c1e3000e 0x27403b8073005a 0xc1a015c0d90136) (w 0xef2016c36d06d2 0xbe206cc3e30316 0x3d400a441b84fe 0x186e12f81ea81eb))) (q (q (w 0x66a30ec04d01a5 0x8fc17c461f82e2 0xf92311c2fd0c43 0x18960f5828506b6) (w 0x8ee17d823b05f1 0xf92313c1710381 0x96c1bf81eb050a 0xf8c0c581d086ff)) (q (w 0x7fe10581fe87c7 0xf42314c2870731 0xb4a315c3cd024a 0x5c41d0460b8c16) (w 0x5ae0b581968c5b 0x18be10d821f07dd 0xb3c16580410459 0x60c1ca83b88083)))))) (q (q (q (q (q (w 0x18ce05e81bc8c63 0xfee16083fb0875 0xfba21dc34d0679 0x7aa132c26904ca) (w 0x1842134c2b9056a 0x96c30d42b98566 0x117c236844087df 0x6ea22fc3410582)) (q (w 0xe6a308c1830316 0x13b4277861b82e2 0x18de05680d28c6b 0x10da31cc1330c4d) (w 0xa1c17c44378892 0xd0c1cc463b850a 0x9414c43438c76 0x6ec277463d852e))) (q (q (w 0xa7c17c463f8386 0x18f410082968c83 0x190e15581628c7b 0xbea322c2ab05ed) (w 0x7ac323c2450482 0x8c2ed43438686 0x19260ca819701fa 0x13ba325c0270401)) (q (w 0x90417b464d82e2 0x189c277464f848a 0x194613b84ed00de 0xae4329c28102c5) (w 0x192c14d465583d6 0x13bc0b880950336 0x9f420d464b89da 0xd0c32381eb0837)))) (q (q (q (w 0x191e19483148687 0x6f232bc06b032d 0xcbc1e646598316 0x197614083cc8cb7) (w 0x13ba32fc3ab07c9 0xf2c0cb46618c3e 0xbdc17785d48cc7 0x47419d46218c42)) (q (w 0x199e05e84ee8ccb 0x65a334c25105f5 0x7041e580b90bce 0x18b40b88347073a) (w 0x134417e85e789de 0x179c17c466b847e 0x13b40f5866b09a2 0xbfe12882fe8bcf))) (q (q (w 0xef220fc41f03c5 0x19ae1cc83a10306 0x452336c09509d9 0x65c0ca80fd0122) (w 0x5c41ce859b077a 0xf5426884ed09de 0x9c330466f8bce 0x13b404a829d0402)) (q (w 0x18b4277467186ce 0x140c2c584ed0602 0xf940f783a30c82 0x13d41b385ab09e6) (w 0xd0c33785050ce2 0x162e27f85e709f6 0xc5418c81170659 0x1906155863c8bcf))))) (q (q (q (q (w 0x110a2c5c35d0b15 0x193427644438892 0xb4e06082d28893 0xe722c5c63b0b15) (w 0x162e2c5864d8892 0x19be27d864709fd 0xbf2227c5d3089d 0x7bc12445d38506)) (q (w 0x162e1b2858a8ce3 0x704277441b8836 0x13b2339c27700de 0x5406a801f0336) (w 0x192c149867589a2 0xb8c339827306ce 0xe5c1a3841b03d6 0x2e40e046778b16))) (q (q (w 0xe406a467989de 0x19e433b467b81a2 0x19de2c58347072e 0xa4c13983970ce9) (w 0x19cc33b82f90b16 0x162c1cb83470836 0x162c1a383970cf2 0x94412e8582872f)) (q (w 0xa2c14f82f70b07 0x124c2368465086a 0x7bc337844b08a2 0x19dc1cb827109ea) (w 0x13ec131841b03d6 0x162c180836709e6 0xb42138c35d09fe 0x19441cbc2e30cce)))) (q (q (q (w 0x58c321865504fa 0xd141a382710a06 0x9c61ae858b0726 0x65c0cd811b0229) (w 0x2c035807109da 0x162c268841b04ee 0xd16219828a822b 0xd0c1a4823d0475)) (q (w 0x45413581eb04e2 0x8fc17e423b8b16 0x3440db80c2847f 0x9cc11f82930cf6) (w 0x8fe13581eb05de 0xd0e08a83670c95 0x106e243862107b5 0xaac2cd819709d9))) (q (q (w 0x8fc1cd83430526 0x9ac0f5827105da 0x8ee11d858b022a 0x13fc281858305f5) (w 0x11fc240846909f6 0x13fc15585030782 0xa7c27d83a306ba 0x8ec224839b05f2)) (q (w 0x162c08a826b03d6 0x88c1cb411584e2 0x162c08a826d03d6 0x8ee0788306822b) (w 0x44a0bdc0ef02f5 0x3c4185411381d6 0x5e60778178847f 0x4da09ac0ed0269))))))) (q (q (q (q (q (q (w 0x3bc0bb413781da 0x15602a85f482ef 0x362016c0f10059 0xc3c19640d9850e) (w 0x39e073816684db 0x4a2082c0e30209 0x76c317412981ca 0x9c617a837e82cf)) (q (w 0x1a132c1dd04c9 0xfcc003430787e2 0xc2e20180f2800f 0x78a079c40501e5) (w 0x108411c41e3883a 0xc3e20c83fe8473 0x1032196c4190801 0x121420743438906))) (q (q (w 0xc1e242830686ff 0x78a079c48501e5 0x118c00341e3890a 0xe5e22383fc800f) (w 0x102a1f8c447083d 0x3ac00a43f38826 0x3e607c801481d7 0x52078c0f10029)) (q (w 0x3b400a40e181c2 0x3be077801481db 0x5207bc0f70029 0x138400a43fd89ae) (w 0x1006274801487ff 0x52201c4e70029 0x13ac00a44058972 0x103627280148817)))) (q (q (q (w 0x40200ac4950029 0x44080400d801a 0x4e00981008023 0xe0a080c2810c61) (w 0x97c13843838482 0x9c61a283c084bf 0x19c208ac3650229 0xf062798345843a)) (q (w 0x45411d863b0731 0x103c1408634881f 0x103e0f581150476 0xf02209c43d0849) (w 0x5da1e0c25104b2 0x11241d04419831e 0xe7e224839e883b 0x66a20fc23b0c69))) (q (q (w 0x45420f4421803e 0x4400680ee883f 0x45411d841c8867 0x96c12b8370883b) (w 0x96e01f813684af 0xef40de81bb01fe 0x1862223c5ab01b2 0x742225c00b00d6)) (q (w 0x189c0de8451827e 0x169c20d4463814a 0x14141d784630586 0xb5417785ab088e) (w 0x13dc27784ed05ee 0x95c1ca82630746 0x103c20f841d03d2 0x111c27743af822a))))) (q (q (q (q (w 0x4fc09b441b85f6 0x118e0e081bd088f 0x13bc234c00f00de 0xebc20d82ab04ee) (w 0x103c0f4811504ae 0xebe20f841d072a 0x2f420dc22505a1 0x45412b82fa883b)) (q (w 0x95e1d7840f05c6 0x7040de8225088d 0x199c22484ef05a2 0x103e2d6824e875f) (w 0xe8220fc27f0c51 0x9da223c39b0502 0x1734163446d88d2 0x9fc143864c88ff))) (q (q (w 0x1124306839c8903 0xbe2241c1eb0902 0x7ac240848304fa 0xfa40a3835a8903) (w 0x175405681bc8907 0xe741d183d90386 0x17bc22484ef091e 0x13f4282834d0876)) (q (w 0xeb432d43d989fe 0x24404580f0890b 0x125631184808927 0x169c24381c707b9) (w 0x1164180833c8973 0xf7413184870cd6 0xb5417785d507f6 0x9da268c3d503d2)))) (q (q (q (w 0xe8c1cf44d780d6 0x122421d83d70602 0x9921cfc34d08b6 0x92c127825303e2) (w 0x34c024839f084a 0xb1413180a5014e 0x87426784f90582 0xe640388276814f)) (q (w 0xc0409383a30c7e 0x10ec19f83dd07ae 0x11042d385ef090e 0x7a427a80a703e3) (w 0x8741a682bf045e 0x29e17784bb05aa 0x120405382ab09a1 0x87427f834d092a))) (q (q (w 0x13f412b836b09e6 0xc041ec40a7822a 0xaf42db82770cd6 0xf5424081e9022a) (w 0xf6418083a0845f 0xf54160844904c6 0x7c416f84fd043a 0xb7c24082bf03d2)) (q (w 0x95c1b584f3043a 0x45427e84ff069a 0xe742cd819683e3 0x13b42248263012a) (w 0xb7c1ea81e90582 0xb7c0f882ab0972 0x13cc10e834d092a 0x120427f825706d6)))))) (q (q (q (q (q (w 0x13ba0f8c11509fa 0x62403c422f845e 0x34406480cb00c6 0x18c05684ee80c7) (w 0x1e2064c2bb00f3 0x90c064822f055a 0x29c0f884bb05f6 0x13f41b584f3043a)) (q (w 0xafc24081e904ae 0x4da03cc115092a 0xd7c12b40a78b76 0x342ec407980f2) (w 0xe72064c0110026 0x44433040cb84c6 0x21406a867b00ba 0xbb417d825d09da))) (q (q (w 0xaf424a418986d6 0x95c240818903d2 0x1124236839c83e3 0x4540f883ab09de) (w 0x1e4282848103d2 0xd6412d41f1857e 0xbb41f581bd0376 0x65c08581b0845f)) (q (w 0x8bc0e480950c3e 0x62427684ef0892 0x3520c4c257022a 0x6240f8422f8092) (w 0x62624080790a0a 0x62432f82410c89 0x1e428282ed03e2 0x22c0cb40798902)))) (q (q (q (w 0x4541d7418982e6 0x120403c84f705c6 0x4560fd829c80f3 0x105c1be81d50785) (w 0xf6c247848d07ee 0xe9417582d50baa 0xba428280790a02 0x13fc194825103d6)) (q (w 0x6bc21341d589f6 0x104c16041f18716 0xd741e084fc83f7 0x96427d863d09ea) (w 0x17541ed84870b96 0x9fc14182d503aa 0xe9417084f705d6 0x141403c85010a06))) (q (q (w 0x7aa0eac1eb05d2 0xb020eac1d50ba6 0xd3410e83d70b52 0xd941b584fd09e6) (w 0x13d4336820e8483 0x141416a824104ce 0xe9417084f704fe 0x141403c85010a06)) (q (w 0x13fc0ea81eb05d2 0xd7c0f5828305fa 0xa0c0b141d583aa 0x58e0ea81eb050e) (w 0x83e1a6821d07f5 0xd941b584fd09e6 0xa5a120c2670baa 0x1412121c4f5063a))))) (q (q (q (q (w 0x58c1e682430482 0x9fc174828305aa 0xb8427b82eb050e 0x75403c850103d6) (w 0x110c229416389fe 0x8740f783150582 0xd8427e84f30606 0x1902120c26706ba)) (q (w 0xc9c12084f506c2 0xb5403c8501079a 0x13ec17084f704fe 0xa1c14181630cb6) (w 0x93a0b1c1d503d6 0xfe40eb41d58852 0x1762121c4910483 0xbe2129c0910116))) (q (q (w 0xd2c1bb425782c6 0x10d428283f707ca 0x7bc138828b074a 0x7c07542598652) (w 0x34433d819b016a 0xe3c03e816501aa 0x11f4217846b051a 0x9642794265878a)) (q (w 0x18941b2836709f6 0x14141f483e5028e 0x13b42778265074a 0x58c17d8251033e) (w 0x12ac142829f09fe 0xa9427a8267056a 0x140c03c850103d6 0xfd41e2425984ae)))) (q (q (q (w 0x9961d282df038e 0xf0418183a503e1 0x97c27e84fb0a0a 0x99c17d835d06be) (w 0xa9403c850109ea 0x140c0b181eb04ae 0xd7c31e41f184b2 0x24401e85d884b3)) (q (w 0xb3c06880d304de 0x7ac276866705a2 0x58e0f884f702c6 0x95a0f8c09101a9) (w 0x58e0f581630566 0xecc12bc48307c9 0x9be038844a84bf 0xa72138c1af087d))) (q (q (w 0x12406742bb8042 0x1ac13d40cf814a 0xa6a170c29b052e 0x87427e4087810e) (w 0xcfe1d8839a863b 0x8ce11a82330491 0xa5a08ac0970229 0x166c324423583ea)) (q (w 0x2c40df436b877a 0x7bc14543778266 0xe960388468873f 0xebe0f381f505c1) (w 0x652116c22d05a1 0x73406443b182e2 0xf061d183ce8767 0x5ea1e2c1f70535)))))))) (q (q (q (q (q (q (q (w 0xf660cd819902fe 0x8c08d81910225 0x5e2089c29b064a 0x5e60dd81bf00da) (w 0x4a618583430251 0xf4a185c16f0335 0xfd61998343834e 0xfee0f381e902c5)) (q (w 0xe7a225c02503fd 0x198c1cd439f84ce 0x5c409781ba88d3 0x11b60a383e888d7) (w 0xf9a240c1710379 0x6141d9448386ae 0x123e10482fc8767 0x17c212fc25f03d5))) (q (q (w 0xa621a9c1eb06a6 0xe62248c273011e 0x10440734495875a 0x12e613e827a8823) (w 0xd6a268c43708f1 0x99c14644e183d2 0x21e153808689cb 0x342153c2670515)) (q (w 0x173414844e78116 0x16ac17d44e98582 0x16ac1a942b7856e 0xed61da83d086a7) (w 0xbf2275c28703d5 0x10ac23042b7856e 0xa1614283ba8b07 0x21406a458b879e)))) (q (q (q (w 0x8c03580ea8b77 0x17d609881be8ba7 0x3b2306c2410859 0x4cc0e04621807e) (w 0xbbc17581ea8c4b 0xa9c13385ce8c53 0x135e13e84d68b9f 0xe7a2efc42f0bbd)) (q (w 0xe7a207c1ef081e 0xa2a23fc26708fe 0xc5a317c2c70b9a 0xca42c4c3c70b12) (w 0x5141f54631833e 0x1b40dd46358286 0x48c018463b837e 0xe2a04fc09f0063))) (q (q (w 0x74077412388e6 0x6040e8447380d2 0x702324c1430c7f 0x12e414d464b8326) (w 0x193603480ee8973 0xd22328c08d01a1 0x83414d46558696 0x842fe465b8426)) (q (w 0x136a2fec29d0532 0xb42330c0910116 0xb4e169827904fe 0x6640ca80910c99) (w 0x65c03680d08c9b 0xd641f546638116 0x19c6181838c8cdf 0xdf2339c1ef0499))))) (q (q (q (q (w 0x88c302467584aa 0x181605680d08447 0x140233bc0bd037d 0x100233cc4ed0c5a) (w 0x135233dc011001a 0x70233ec011001a 0x15c06a467f817a 0x92a341c0830d03)) (q (w 0x4c33e44138826 0x1a1e05c81be8d0b 0x37416f82430bf1 0xa1c1dc40dd838e) (w 0x166a121c3eb07ce 0x3e22cdc39b088e 0x66a344c05300ae 0x6140dd468b80da))) (q (q (w 0x163e2c784408d1b 0xee20bcc1cd02f1 0x11b41f245f38be6 0x70409783a487cb) (w 0x1a3e02b80d688db 0x1a461928365047d 0x20c04085a301a5 0x1a32040c0d1010a)) (q (w 0x46c0ab408382fe 0x1a0c269411f823e 0x1a3604084ed0a0e 0x1a321dbc5f3076d) (w 0xd8c29145f38b76 0x180c18b83290d27 0x146c0f7824f084e 0x40c087851f0bfa)))) (q (q (q (w 0x6a42938049010a 0x66c02d85190d1a 0x14741b48521043a 0x1b405b806f0a32) (w 0x1a34042805b016a 0x14c07b80810be6 0xf9a18bc5f300ae 0x99428283b306b2)) (q (w 0xee4050829f04d2 0x140c0ce83fb00f6 0x17f203dc5010976 0x187c03d40a1822a) (w 0x6940d0801b003e 0x13dc34681a9010a 0x2d405c85d90cce 0xc5c04084ef015a))) (q (q (w 0x6e346808501aa 0x1a0203dc0570b81 0x2e42e080c9010a 0x20400d80130cfa) (w 0x1a3404281a50342 0x20615581b08037 0x66c087836f0401 0xa7414c820b00da)) (q (w 0x2542e0809500de 0x43c02e411589de 0xb41cd405d8bfa 0x2040d2c1870343) (w 0x19142e882f284d3 0xc5c0d281b0862f 0x79c104865b04f6 0x6c14d820103ca)))))) (q (q (q (q (q (w 0x17fc08d80ab001e 0x2540c684ef021e 0x9ea0d2c1150176 0x17fc0d2827d04d2) (w 0x45405d800f0036 0x13bc087811b012a 0x696277836f031a 0x12641f380dd0a51)) (q (w 0x148c0ae8143028a 0x12f428e867d0a42 0xdbc0ac85ff072a 0xda40ab836d06c6) (w 0xf640bf84ef023e 0x2ac05d81a50336 0x4540078039007e 0x66a06ec095033a))) (q (q (w 0x16c2fe807102aa 0x166404a80530b82 0x376277836d01ba 0x25406e868109dd) (w 0x24c26940dd8a0e 0x37408ac0d501a6 0x69605a865082bb 0x15c02880530029)) (q (w 0x35404a815c802b 0x57606e81a5002a 0x6ac0bf81850371 0x24c34741b9823e) (w 0x7b40ea84408127 0x4340cd41d58582 0xa410a809e84d3 0x15c2d1409f8536)))) (q (q (q (w 0x4560d28115042b 0x1ee04a807b01a9 0x37409881a5022a 0x1ec05c80d0862f) (w 0x1ee0d28115012a 0x2e402985990371 0x47c04181aa8373 0x6c06e8317042a)) (q (w 0xcec32e827a86b3 0xdb41b181f70532 0x5c404f80810362 0x434041811f017a) (w 0x170402b809304d2 0x57402f8359012a 0x6c06e83170372 0x2c02e830a8127))) (q (q (w 0x17415581ac80bb 0x6e40ae805f0532 0x2d406b805b062e 0x6c049808d01ba) (w 0x17403881c080bb 0x37418b8093016a 0x9c155829a80bb 0x6c405c80b50b82)) (q (w 0x46c0c680830382 0x13b404a801b01ba 0x12e4050405f80ba 0x2f42e080590042) (w 0xc2c30f80d10172 0x174276809500be 0x13b404a80d501ba 0x842e0405980ba))))) (q (q (q (q (w 0x181c0cd405f8076 0x166405c81b70b82 0x69404a829d00be 0x11b42f080c8811b) (w 0xc2c08d84ed02de 0x1640468095016a 0x24e06e805d09da 0x183a040c01b0101)) (q (w 0x20407d81370446 0x187c0cd827b02fe 0x170414d801f04fa 0x25406b803b00be) (w 0x1742768059011a 0xe6a02fc09301ba 0x3fc0c38137068e 0x8ea040c01b0362))) (q (q (w 0x68c23480c9025e 0xa6c13e827b0102 0x66c088811b004e 0x2e405e81b70b82) (w 0x164046809300be 0x17406e84ed012a 0x1760fd824e80b3 0x2e4069803b037d)) (q (w 0xbe431182f280bf 0x34c23981bc8103 0x24e1d583e6811b 0xd6a02fc05f0119) (w 0x854069408d848a 0xa7c17e409f89da 0x92414780a184a2 0x110421f84290562)))) (q (q (q (w 0x142c0f7821d058a 0x1f41b6836f0a22 0x143c06a83690a26 0x29408a850d017a) (w 0x16bc1a240dd89da 0xdb4285851103de 0xbec14f825106de 0x144c06e82d505f2)) (q (w 0x143c06a807d06d2 0x13b408a80bd0a1a 0x27e04f84ed042a 0x34a065c3a30195) (w 0x70206ec09f016a 0x37404f80b502a6 0x79c17940dd89da 0x1a4068411583ca))) (q (q (w 0x27e04f80b501ba 0x2361f3808d07d1 0x37612e826103d5 0xf3c1e882130cc9) (w 0x5fe194837882bb 0xb120d2c335070d 0x48c18a41ad843a 0x6e619881ea8247)) (q (w 0x28a0fdc26709d1 0xa8c25640a38036 0x43401442158a4e 0x139a014c0570122) (w 0x13aa111c08b0d16 0xbf431182f90422 0xe54038817a848b 0x894166425d8306))))))) (q (q (q (q (q (q (w 0x1a40bd426985c6 0xe420bdc199032a 0xb3613384e509a2 0x166405c80b50b81) (w 0x8341e942f3812a 0x22c2ee420d852e 0x2e405a80ea862f 0xc0c2c782c6868b)) (q (w 0xd1406b4359843a 0xe1e1b7850a86f3 0x135a1c1c1450705 0x25433042938526) (w 0x10ce0098432872b 0xe6a106c2af0419 0xaea157c447077a 0x1242f642bb803a))) (q (q (w 0x5ae045816a877b 0xa6a234c21d081d 0x2a4273446d8402 0x576087815c88e7) (w 0x662268c06f0741 0x15c201415d82ba 0x135e01f815689a7 0x7bc19485df051d)) (q (w 0x142e16a866889d7 0x3420b5c16b0025 0x101c082450d810a 0x144e190839a8a23) (w 0x3aa2c7c0eb0c99 0x18ba2d1c64d021a 0x14406a45af84ce 0x52c34580d68ba3)))) (q (q (q (w 0x35a0a6c08b029a 0x8741a045dd8116 0x17b602c81968bbf 0xe2a2cdc1710b35) (w 0xedc24145f384ce 0xbbc30743b786ae 0x55c0c681ba8907 0x4400980f08bfb)) (q (w 0x5a42194607801a 0x18be00980ea8c47 0x151a140c2810775 0xf0a328c4a504aa) (w 0x72c0df43c38652 0x119c300465d8c46 0x19740e044678bf2 0xec401181968cbb))) (q (q (w 0x188c0cb466182e2 0x1822011c0230212 0x82e14c829d0416 0x23412184e10771) (w 0x662304c18709c3 0xeea332c01f003a 0x7021ddc17102d2 0x514121406780ce)) (q (w 0x3cc288466789c2 0x19a608781948a23 0x188a33ec42f09c9 0x1a2e0cb81990216) (w 0x32e16180cb07b5 0xf6e0d181a70c0d 0x186a346c1c90379 0x24425446598cb2))))) (q (q (q (q (w 0x3407646958116 0x61408d86978026 0xf0234cc19b032e 0xeac1e743c1864e) (w 0x1474234851a8d37 0x11a629085250a3e 0xe7233dc0130cf5 0xc5c2d1439d82e2)) (q (w 0xb41a381368d3b 0x184e07f8612868f 0x17e056805f01a1 0xabc2e981330c21) (w 0x5c431685930762 0x5ea2c9c59b0c36 0x2b40df45d38712 0x53e0a783788d3f))) (q (q (w 0x19d2350c32f079d 0x111c13b467582b6 0x10f406544478742 0xad406e40cb8912) (w 0xfa215ac2f905f6 0x8442d543e98756 0x16ac17c46a3856e 0x1a9e1e582f88d4b)) (q (w 0x1aa60c3818507cd 0xcfa355c3030721 0x6140ca416d82da 0x41c0bd433f8302) (w 0x1ab615c82f882f7 0x702357c2610b41 0xe72228c1bd08a2 0x77414846b184c6)))) (q (q (q (w 0x162c1e946b383b2 0x1ad614383ba8b17 0x6ea34bc0110d2d 0xcbc1e940a7814e) (w 0x44311868c865f 0xeee1dd83d08d6f 0x1ae611d811101e1 0x100a35dc1ef0631)) (q (w 0x4e008800d0026 0x17921f5c23d07d5 0x10ea2f2c1ef0606 0xf0c29345838b06) (w 0xed21e1c51f0a46 0x10cc2e443b58346 0x164e18285928b93 0x17fa35ec01d0c3d))) (q (q (w 0x9e0cc829d004e 0x46008800d0c5d 0xeac2dc82930731 0x9414a81fe8c5f) (w 0x30e00480c2804b 0xa562c781110c99 0x13b22f6c0950bd9 0x21434a4387870e)) (q (w 0x161e03485868d2b 0xeda32cc1690cb1 0x39409443b781fe 0x1a6609f86988253) (w 0x3b235fc03d05a5 0x8b2360c0910116 0x11c413c827f03d2 0xaec01084b8845b)))))) (q (q (q (q (q (w 0x198c33285c08577 0xe606880d50072 0x3c35f44b9812a 0x1b1617282f68d87) (w 0x8aa166c3030599 0x146a363c61506ce 0xb7c25e4215842a 0x7bc2ac46c98a3a)) (q (w 0x14b2365c28f09ca 0xa8c25946cd8d66 0x5bc07746cf8a9e 0x1e00384108da3) (w 0x168c086805305e5 0x17b402c816f0332 0x3f40bd4411812a 0x5ee11a81ea81fb))) (q (q (w 0xc2a11ac0590971 0x54430844b98116 0x6842cd82af0762 0xaba0a8c171005a) (w 0x5c431c823b0cb2 0x5c42c8861e8343 0x5bc0478618855f 0x3c42cd858e811f)) (q (w 0x5bc2c8830a8b37 0x6fc0e686b68b23 0x196409686b68cb3 0x6f40b780ec8cb3) (w 0x2b420246b7837e 0x100a369c0b9016a 0x166236ac0b9016a 0x2e420546d780a6)))) (q (q (q (w 0x7bc2a3440b816a 0x79c13e846c8db3 0x99c355427b84f6 0xa3c36c856a88db) (w 0x9ec2ff46ab89ca 0x10c00782d284f7 0x1ada2ffc6770d6e 0x8a416945f58bea)) (q (w 0x1c432b4229801e 0x6860d0859a80e3 0xaea268c06d09a1 0x4c40e042bb8016) (w 0xeb61d686428b37 0x5ce0b982730741 0xb4e00780c105a5 0xb2a017c02f042d))) (q (q (w 0x2140d84217844a 0x3ac077858f0336 0x992075c0f901ea 0x2ec20d40f5833e) (w 0x10610b804081f3 0xbcc0b880b90b79 0x85e0e385f88363 0x126428c86750a45)) (q (w 0x148c10b8528844b 0x1902132c4bd0a42 0x9ae155848504d6 0x86010801d0535) (w 0x2542cc829b0402 0x12c406d84c28597 0x12162d286288837 0xd0a135c26b0101))))) (q (q (q (q (w 0x30c1004343866e 0x25414d81150596 0x8405580ea8187 0x25406180d501a2) (w 0x3ae13082fc8043 0xbac17781b90799 0xf4c1b681128403 0x5ec19881f50726)) (q (w 0x18a2089c2010c52 0x254061829b091e 0xe8403484188187 0x6b2034c299041a) (w 0xe62100c5f90b52 0xa1c14b83cd0636 0x87421d420d84fe 0x1684104808684c3))) (q (q (w 0xa1e04b83c4810f 0xb2e1d586a30799 0x7941cc817b0475 0xaa42d5417b83ce) (w 0xc6e1b184ee8553 0xdae30d817106d5 0x454040827f04b1 0xd8c1b584ec84b3)) (q (w 0xa0c18d835f0476 0xc04130425984b2 0x121c13184590cd6 0x148c0e38265041e) (w 0x14642908529097a 0x4541b6807884cb 0x27c0a8836a8507 0x96413282830476)))) (q (q (q (w 0xc7c31e415185aa 0x9fc20f82a5052e 0x1e20a8c11502a2 0x5460a8811506d2) (w 0x147408a807b00f1 0xaac135407982a2 0x170203dc079022a 0xeb20a8c0950362)) (q (w 0x1ec04082ab041a 0x1e603c82ab022a 0x75203dc59708c5 0x20614c829b04c6) (w 0x25e08880970c3d 0x120401f80af01d9 0x120c24241158b2a 0x19b414d41b180f2))) (q (q (w 0xdb4241862903ea 0x8361b684ec83ab 0x1e2057c0af01e1 0xaac08941d583aa) (w 0x17e2089c2eb05de 0x2c4057425988ea 0xfdc0e9817e815f 0xd3410782c10882)) (q (w 0x148c293851f043a 0xb5428c85210a52 0x36430d809e8163 0x98c058805f0476) (w 0x75411d841f0cd6 0x143a058c0790362 0x8ec02f80d90c36 0x75403c80b10a3a))))))))) (q (q (q (q (q (q (q (q (w 0x5dc0c7865a80bf 0xe8c1cd83d1079a 0xb042d3848707ae 0x18a4034826304e6) (w 0x8741a682d50556 0x146429085290a46 0x165c0e040698476 0x18dc2da805702a6)) (q (w 0x17c0348371015a 0x1a603c81b103aa 0x31c313813101d9 0xa1c0b9811506e2) (w 0xaac314850f0476 0x1a428e81d50362 0xda402fc07900be 0x12440ea802080d3))) (q (q (w 0x8603c84830a0e 0x682058c06909d9 0x18a42488287015e 0x2c42c9836b0906) (w 0x8402f807905d6 0x44c061402180d2 0xaac058849100f2 0x18e407640698042)) (q (w 0x1a408a80c70c4e 0x18a40588491050e 0x8402f80790556 0x17e07582248043) (w 0xb2a034c09f0a0d 0x181c2e440798556 0x147c194805e815f 0xc6c29184ef06da)))) (q (q (q (w 0x98c160844107ee 0x1484293821d02f6 0xdb4277405f8a32 0x13bc05286d68163) (w 0xf0c23e85a7035a 0x67c02f83a30162 0x14642908527095a 0xc6c143849109aa)) (q (w 0xbb415485ab010e 0x1474034802105aa 0x1654143862080bf 0x3642d582a90902) (w 0xb02043c1730c36 0x542061c21d0826 0x8ec15480970922 0x17c0348021010e))) (q (q (w 0x120401f859480bf 0x17c1b484ee807f 0x1244143815080bf 0x17c01085ab0552) (w 0x734235405f80d2 0x8403c805e810f 0x244101802e8043 0x7415d402f812a)) (q (w 0x17e0c381aa803b 0xccc1fa81ff0649 0x25e0ad84a480f3 0x1892059c0b30cb9) (w 0x108430c40c78172 0x19e0b7806681b3 0x44e1c88271058d 0x191a08ac2df08cd))))) (q (q (q (q (w 0x19240ab41518b1a 0x5ce15e864e82a7 0x5de218843d0581 0x3ba0bdc4230495) (w 0x4fc0e0816f0d7e 0x66a0bfc0bd0bfe 0x16b41cf41878366 0x87402e41a18ce6)) (q (w 0x4ec0be81288357 0x4ee11a809e8253 0x8aa0d8c267058d 0xd840b041d3847a) (w 0x10c169416186de 0x2f42314137826e 0x103c067847e83ab 0x37606e82fa819f))) (q (q (w 0xb0a0ffc0eb0d49 0x594052838f04e2 0x4d609b81348407 0xa4209bc0b90cb1) (w 0x2441ec422584ce 0xb7c065422b8016 0x66422583d28197 0xf3402f83d2847b)) (q (w 0xad435785aa80bf 0x1a84142832e84cb 0x17841a8825a84d7 0x9da041c6a90106) (w 0x96e13f82c900de 0x9fe08686d50be9 0x9fc0e481cd0025 0x6140cb427f820e)))) (q (q (q (w 0xa0e08386230026 0x6aa142c10d0da9 0x15740f782df04ce 0x1544024817f0a8a) (w 0x15b420880d70b8e 0xa14313857506d2 0xa0c09f81cb0996 0x15dc0878569021a)) (q (w 0x4342fa410f84fe 0x43e08686d5021e 0x55c0bfc30b09a5 0x43c0098143027e) (w 0x47a009c1850b8a 0x5fe2e2810f02fe 0x5fa067c21d019d 0x6640878013030e))) (q (q (w 0xc0c0894013821e 0x15a4052856d043a 0xdb406b83690a8a 0x5bc201805706de) (w 0x157413385c502ca 0x10442a880130cee 0x66c087861f0aea 0x1a3c2014013821e)) (q (w 0x66c2e2816f036e 0x166a009c10f0026 0x22c04884030daa 0x4c0c7810f8026) (w 0x44c2da864c8227 0x43c0da80130326 0x43c34385a2821f 0x43e089801300ce)))))) (q (q (q (q (q (w 0x43c00981310d81 0xa9c1338176821f 0x77c19e85348227 0x5ec1bd417783b6) (w 0x2fc1d2847082f7 0x73c34f40bf801e 0x61e099868682ff 0xcec0f382130775)) (q (w 0xdb40b481710b16 0xf420d5c18f06c6 0x72e140827904fa 0x19ba0e7c1ef0449) (w 0x16ac12f8213839a 0x1a441998331001a 0x84e1768212844b 0x156a12fc0910da1))) (q (q (w 0x13da13ec55f0ce2 0x13d427e84fb059a 0x7ac134827f8a02 0x1f40b282b3053e) (w 0xcd40b781cb0172 0x97c1ae809506c6 0x63c0b4826b0b16 0xe0417b41cb82e2)) (q (w 0x162c0e583d10d6a 0x72e0c7816902e2 0x1a441ae85e904fd 0x5fc1f18361004a) (w 0xa7c04a807d037e 0xd7c2ff827e804b 0x122c01281b30266 0xcdc1a183cf053e)))) (q (q (q (w 0x2e40e5813701f6 0x5c40b28363012a 0x64c0c7807d02de 0x97a012c25f0012) (w 0x17ec33a417f8b66 0x150425084e50397 0x128a134c56b0ab2 0x163433a83150606)) (q (w 0x1b2c0f7843507ee 0x14fc166854284d7 0x72c355426b84d6 0x9ac2a3855f094a) (w 0x99c13e41cb84d2 0x16d41b84269871e 0x8f605c823d0d22 0x55c09081370355))) (q (q (w 0x48612f81930262 0x5fc11e83c90489 0x64c12f8025012a 0x72a0d5c171031e) (w 0xc9c0d583d1053e 0x18740c98095047a 0x940bf825f0172 0x5940b8807d031e)) (q (w 0x6ac08784fe8357 0x95408a41ab804a 0x13f427b85050976 0x13fc279857d092e) (w 0x4b432e81bf0386 0x1e41b681370866 0x187411f80090356 0x9404a817f0172))))) (q (q (q (q (w 0x5c40b4819304be 0x12409084f480f3 0x95423285cb0496 0x152424e821d0cea) (w 0x1e42a785510a7a 0x5fc30e823d064e 0x940c9818f02e2 0x1e612f80b9012a)) (q (w 0x178c1be83c1071d 0xa4421a843107ee 0x9541b284fb03de 0x13cc133857d092e) (w 0x13d427b83670c3a 0xda427f80b90a02 0x1f40b8816500f2 0x97c04a8025031e))) (q (q (w 0x9435f80d2804b 0x5bc0b880950172 0x4b40a4402584be 0x45612a824c80f3) (w 0x48608d85e10d2d 0x3520bfc1a90b3d 0x2e405a825300aa 0x34a0d4c4ef09da)) (q (w 0x344276808b00aa 0xdbc02ac4f30352 0x55418584d88353 0x146406a815580ae) (w 0x17140d4838700aa 0x6ae0d4851900aa 0x136428c80b90b69 0xe1c0d580910116)))) (q (q (q (w 0x6620d4c1a900aa 0x7c35e41ab804a 0x1ee05a807a803f 0x72e033813f0b0d) (w 0x189c090c13f0241 0x16542c380ec847b 0x72c1a3862c847f 0x3e007806700d6)) (q (w 0x65c0cd823d0901 0xc84157406782e2 0x66c03384d1005a 0x3e0b8800b001e) (w 0x18da0e5c03b01a5 0x3fc0bc423d8076 0x95c08081c082f3 0xb3c168841d0086))) (q (q (w 0x652080c0c105ca 0x24406b41ab8356 0x92e05e8057048b 0x42412bc1a70355) (w 0x97e1d583988213 0x13ba135c3b309dd 0x2c047427d8cf2 0x3e617180f8811f)) (q (w 0x6a211fc03f047d 0x2c2c8405d80ba 0x10611380408017 0x6a2113c0bd0451) (w 0x3fc041422989d6 0x9fe1ac81a88107 0xba0aac36f02a9 0x304361402f810a))))))) (q (q (q (q (q (q (w 0x55602981548503 0x181a141c3330475 0x166a0e4c1cd0392 0x67c29340c18182) (w 0x5d41d04285895a 0x51c32f417584e6 0x71c294428787d2 0x113c2eb4297897a)) (q (w 0x124127424d849a 0xa6e15c83d28533 0xfb20a8c1510869 0xe1419d42a58d4e) (w 0xba40dc42118422 0xbf20dcc63505da 0x6e607d81b90422 0x84605281bf0a41))) (q (q (w 0x86410e86150add 0xd8c3288012854f 0x10a413e80eb0492 0x2940c782c50882) (w 0xf4c28a81bf0376 0x6a40f782a7048e 0x4f4184856b0a4a 0x16ac172855f05aa)) (q (w 0x6e40a181450126 0x4dc07b40eb8c6a 0x6ec0c6869103f2 0x4f407d85150c76) (w 0x14940a181450126 0x18d42d580eb07a6 0x50c0a280930372 0x71408b851081d7)))) (q (q (q (w 0x16340eb86750632 0x11ec23b83f907ee 0x156413481ef0606 0x156c1b6815f0026) (w 0x14fc0e9861509ee 0x7fc00b8161093e 0x5940c781370b86 0x12c40df80db0376)) (q (w 0x56426e85570a3a 0xb9409e813901f6 0x24c31a83cd0746 0x6740bf8143028a) (w 0x1482009c1b907a6 0xdb41b4851f0606 0xe2c0b281bb09de 0x185410840f7871e))) (q (q (w 0xb0c1608219043a 0x10fc0d780f68273 0x99c04981a90272 0xe8c16a813d0026) (w 0x50c0a28635079a 0x99c10140138372 0x12f426181bf0376 0xbc416a813d0026)) (q (w 0x6e41e683a305ca 0x5e2009c1430c6a 0x50c0a28093027a 0x9d407580130a0e) (w 0x50c0a2809305d2 0xe32009c63505ca 0x153c18181ad04e2 0x13d41b683690a9a))))) (q (q (q (q (w 0x6ec05281650352 0x146c2a48553037e 0x24c16a813d0026 0x6e41e683a305ca) (w 0x4e31a81450286 0x82c13d814d04dd 0x7fc2d0805f005e 0x8240fa81f303ee)) (q (w 0x6e400982e10b56 0x50c0a280fb0126 0x18d417282ed05d2 0xbe1d5862a8027) (w 0xbe202fc2130d59 0xf9407f805f0b02 0x3ae12381a880bf 0xd5409781870d8d))) (q (q (w 0x17c17281cd0426 0xae4009807881ef 0xde0e68213006e 0x4c0a583cb0355) (w 0xdc2e880470292 0x4ac0dd81bf004a 0x3fc12183e706e2 0x17c17881cd0426)) (q (w 0x5ea01bc0eb01ee 0x95420684df043a 0x55400a805702b6 0x43c0ae85fd0092) (w 0x18ec0dd802506e2 0x168c00d8612802b 0x4dc31d801506e2 0xd2c1ef81450282)))) (q (q (q (w 0xb940e680fb006e 0x5607580f700be 0x30a01bc60f075d 0x13f424b8255045e) (w 0x4dc0ff825309fe 0xdb416a80fb04ce 0x84c15c80f70352 0xba407f83b9002a)) (q (w 0x541b684f500be 0x7e41128612808f 0xa54077818d0036 0x16740dd863b026e) (w 0x73407d80ff008e 0x17c2d580f7002a 0x13dc00a836d0a02 0x17c00a836d05ca))) (q (q (w 0x11c01b85aa808f 0x17c1728213002a 0x16ac1f781a4802b 0xd5c15c801305d2) (w 0x84c02f8015076e 0x22406a4015839a 0x24c330801f0c26 0xfc007814101da)) (q (w 0x3e0e680150b2a 0x5611882370679 0x16e40178185015d 0x115c136401f87d2) (w 0x18fc0a38348805f 0x7e143801e806f 0x2d4023c05707fd 0x13ec2e280d101aa)))))) (q (q (q (q (q (w 0x17cc2a5405f8a3e 0xc4418685570ace 0x186030800680f3 0x19f420a408982fa) (w 0x1bc03580668127 0x1be0b8862d088e 0x2be0e1803f052d 0x3ae13983230539)) (q (w 0x3be04580910809 0x12ec25580f50a05 0x3de2f5850281eb 0x8fc05c833f08a1) (w 0x5c430f809104a6 0x1ac422f413989de 0x189c22881270316 0x8740b8803f0172))) (q (q (w 0x1ec2ec41278352 0x13f409c8111024e 0x13bc28082df060a 0xf54180836d0976) (w 0x17b4037407b841a 0x49e277850102e2 0xafc106807b06da 0x13f410784fe80f7)) (q (w 0x13d4133836506be 0x12ec16f85d50352 0x4e61ea807b06da 0xa7c15582ad01e9) (w 0xb7c0d4821d0102 0xd9427e40818976 0x44417980490102 0x4e402c80950332)))) (q (q (q (w 0x83403d836d09de 0x189c11e846280f7 0x20627780ad0892 0x1f406180a10519) (w 0x2b431b80d10092 0x99c160843f0562 0x6a410e84ef09ea 0x13f404085010276)) (q (w 0x2061b684ef06ca 0x1ea050c60509dd 0x94a040c0690102 0x14340688063006a) (w 0x13bc05683fb0c6e 0x16d402b84d4806b 0x15c0f8406381a6 0xb541b680348187))) (q (q (w 0x1ee03d80690102 0x2a405580c309a9 0x177412284d48103 0x11cc26a40a98102) (w 0x16d428380a900ae 0x18da040c5070102 0x181404040a980a6 0x10a414c86368157)) (q (w 0x8741338291086a 0x1bc0f7840d0802 0x244249839506d2 0x6a4055807d0116) (w 0xafc04080a90822 0x3d60a781c08157 0x11a09cc09f0101 0x2a4055863708e6))))) (q (q (q (q (w 0x11e03d80810272 0x17602e83bd09d1 0xb7c1078363021d 0x179a040c1a9038e) (w 0x115422d860304c2 0x93c1f88425084e 0x33c02482a10546 0xb5c16d830301ae)) (q (w 0x8740f7826700ba 0x4341a240a98352 0x7bc0fd40ab8336 0x10041338080819f) (w 0xe541b4806f081a 0x22c20882bf0926 0x64c0a940818122 0x4c405c85f50382))) (q (q (w 0x3ba09cc09100a6 0x11c1ea81390102 0x11e422182c08103 0x10342368267043a) (w 0x5bc1ff84db0802 0x1a640de40ef82ca 0x19c1b480ef0382 0x2aa09cc4110352)) (q (w 0xd1430f836901de 0x104403d81a90272 0x20434082df0102 0x2a428684a681df) (w 0xda426484bf098a 0x10442608067099a 0xea40304139898e 0xa441c583910066)))) (q (q (q (w 0xac40d7824f0bbe 0x110421f84290bde 0x99c10e8303058e 0x187c1b484cd0992) (w 0x2943698017021a 0x12fc26081ef0272 0x171407784c7096e 0x1ec0d484110102)) (q (w 0x1482030c09f008e 0x139c031408186d2 0x148c100808080c7 0x20603180a50352) (w 0xac406280990521 0xb0c222843f065a 0x20204cc2670b9e 0xa5c15f86c906c6))) (q (q (w 0x18428383d5008e 0x2e433285d8808f 0x13b42db850d0b76 0x18602384ef0036) (w 0x98c133802709e9 0x13f2013c1a9048e 0x13d40e885e5030e 0x176c2ec827b01f6)) (q (w 0x19940b281690206 0x9c0cb81990016 0x6a412382bf01ae 0xe2427784fb09da) (w 0x4cc32a83dc804f 0x87421884fd0912 0x99c02e82910432 0x19b412984f503de)))))))) (q (q (q (q (q (q (q (w 0x13ec27681a900fa 0xb7c1ea85d509de 0xe2418480470976 0xdc0c3408180f6) (w 0x183408a40378076 0x125c1ae84ff0bee 0x13f401b85d9009e 0x99c02e80a90432)) (q (w 0x67402c84f503de 0x35c013804901b2 0xe2418480810016 0x1ec27d84ed0352) (w 0x175427884f909de 0x12ac06d82df07aa 0x9e02384bb00c2 0x19c11d81330d81))) (q (q (w 0x13b428081270c4e 0xafc013803789de 0x1aea013c04700f6 0x32c08184f5089a) (w 0x112430f83010bda 0x6a415f8501024e 0x175425d807b09f6 0x9c05c8253014a)) (q (w 0x11c27683d509de 0x6a40f78098809f 0x17411a84f480bb 0x36c01380a5009e) (w 0x175416f80610956 0x13ec27683d50976 0x1662013c04700f6 0x254047827b003a)))) (q (q (q (w 0x13b40d4824709ea 0x7601b838909de 0x11c27682d50069 0x9407b4035804e) (w 0x13f41bb80c70386 0x33c218821d0912 0x13b403e82530522 0x99c0d484fb03de)) (q (w 0x9c0568037003a 0xafc03d804709de 0x11c01380a1006a 0x3a42ef84e2803b) (w 0x70c2fa402781ca 0x10b406f83f903ae 0x67400d8673096a 0x104418b856b0aa6))) (q (q (w 0x194405a851506da 0x1442a38401094a 0x12402d805700a6 0x145412285f4806b) (w 0xde41858400806f 0xa8c11440478b8a 0x25c01a404f833e 0x145436080d700a2)) (q (w 0x14940e085010182 0xd62bd801d0abe 0x4c408386c10335 0x1a3434b85010a2a) (w 0x6f40e0813f006a 0x15c01b40358a4a 0x149428085150bea 0xde01a85250366))))) (q (q (q (q (w 0x14602b80530801 0x16e2bc804f0969 0x11c0d5807d010a 0x15ac0288245023e) (w 0x5bc083855306da 0x19ec28085150822 0xdc0df8181039a 0x15aa01bc0350a4a)) (q (w 0x1f4042802500b6 0x154c028804706da 0x1454208816f0496 0x157c01a85250a02) (w 0xd601b857b003a 0x199c084800f0019 0x4342bd836902ae 0x10040288169003a))) (q (q (w 0x2e428085150abe 0x1b40db81b5017a 0xde01a83730a4a 0x145420080910155) (w 0x149405c80b50a02 0x15d201ac037006a 0xd6280803506c6 0xde095800f02f1)) (q (w 0x188c270810704ad 0x11e04681bb0c22 0x232028c0f90b45 0x7940b9405b8c12) (w 0x60c046405d86b6 0xa92030c0a709c2 0xa0c12f406785ea 0xb94167407b8d36)))) (q (q (q (w 0x236140822c8103 0xd2047c01d0a51 0xe2413c4097860a 0x27e0b880348133) (w 0xd2050c65f0069 0xe242f840a78c3e 0x3060c480348153 0xf62062c38906a5)) (q (w 0x198401a40cb8712 0x36e2ca803481b3 0xd2072c3b10069 0xe2423440e9873a) (w 0x3de1c4861481df 0xd207cc16d0069 0xe2436341158a26 0x49e3178034823f))) (q (q (w 0xa0207ec38901f9 0x134401a412b8712 0x8601080348273 0xd201fc03f0069) (w 0xe241134087810e 0x4f61c4822a8277 0xd209fc3890d21 0xe2409a41418c4e)) (q (w 0x51612f8034826b 0xd20a3c4810069 0x125401a4149847e 0x53614380348297) (w 0xd20a7c1750069 0x3ac01a40af815e 0x1e61c4807881d7 0xd200fc01f0069)))))) (q (q (q (q (q (w 0xe2401b406f80de 0x11e1c48046806f 0x18202dc38900b5 0x1ec01a40618712) (w 0x1ee1c4808c806b 0x3c0da81b7008d 0x156c00e8572808f 0x54e120846e811b)) (q (w 0x556282801d09ed 0x1a047c08f0a39 0x874089400782fa 0x2a416a82e509ee) (w 0xfec1b284fd00ba 0x140c09f82a303da 0x1540d3810b024a 0x12ac276835f09ea))) (q (q (w 0x4442ec405d8036 0x178412980b50336 0x1740648623026e 0x24c0eb405d89da) (w 0x40406f81c309ee 0xd9424b85f700c2 0x140c151819f0c3a 0x4dc05c810b0356)) (q (w 0x1f404282530956 0x13d41af805d0d16 0x136202ec36d09da 0x170c0d8840d043a) (w 0x18fa030c0a5016a 0x19dc33f807b0c6e 0x1541238135017e 0x1741b68155017a)))) (q (q (q (w 0x2ec26a405586ca 0x79c329405d816e 0x1ae035829304ee 0x3fc0d180230355) (w 0x92412886c480f7 0x10ea049c1db03b2 0x14ec057853704b2 0xb5417282e706be)) (q (w 0x14d428481df03b6 0x10c0a085168153 0x142405480bb05a2 0x27c0ea404386ca) (w 0x10c1b285090a2e 0x67c257404386da 0xa7c24d83c704ca 0x14ac049824904aa))) (q (q (w 0x11f421d853b06de 0x11342c2842b08b6 0x764323832908a6 0xd8c29b81df03b6) (w 0x2841a581768127 0x76c21d853b05ca 0x12a050c53503be 0xcac0828409072e)) (q (w 0x77c0ec83150632 0x93c12a80030002 0x1184301842b0492 0xdbc29580a108ba) (w 0x76429a80930a72 0x14cc1b1853703b6 0x10e27883690086 0x13c2025c2ff0491))))) (q (q (q (q (w 0x160c124409386c6 0x191400f82510a76 0x77c0ed81d90556 0x91c01080930a6e) (w 0x7e29a81a90086 0x7c037802d09e1 0x13c200fc5090086 0x14ba00fc01f06d2)) (q (w 0x28629d8043003a 0x13c2054c0950a11 0x54435940af86da 0x14e40ef81d90a66) (w 0x1f405480af0a5a 0x2a600f80930a6e 0x72401f80eb0d71 0x27c0cb811b012e))) (q (q (w 0x73401f4097814e 0x53c07c83fd0022 0x46c0508111012e 0x2a4053809f032e) (w 0xa7c02540978a12 0xca422985890856 0x8404b85330c8e 0x10c0ef81db03b2)) (q (w 0x29c081801f0a72 0x27c0548197033a 0x24c29b82470a12 0xfc0078346803f) (w 0x7c03781c901b6 0x65c08d80a10086 0x142405480a7013e 0xff200fc5170352)))) (q (q (q (w 0x2142db86830b8a 0x86284851709e2 0xe9c203837f01cd 0xe2c1c88117020a) (w 0x16342f183190afe 0xa8c14584350862 0x10442968021095e 0x77c0ec85330a2e)) (q (w 0x14240ee80050002 0xdb400f853909e2 0x45c082400589e2 0x77c0ec83190afe) (w 0xdd401740018002 0x40bb811707e6 0x16342f782490632 0x48c1c584770852))) (q (q (w 0x7740ef81db03b2 0x4a2000c01f03c2 0x5dc1a08391022e 0x17bc2f183190afe) (w 0x76421a84310b1a 0xc29881df03b6 0xe29a801f03ba 0x59402480ab01ad)) (q (w 0x11dc2158391049e 0xc9c18a858d08a6 0xa2c03e829f079a 0x41d180030d9a) (w 0x1044299852d06d2 0x77c0ed81d9015e 0xefc278801f03ba 0x14ac00285170a12))))))) (q (q (q (q (q (w 0x41b784f08003 0xe084800c8003 0x1627f810f0a45 0x7e0a6825b0289) (w 0x32c26a80cd09ad 0xc640818223027a 0x148411d801f0606 0xc4c277806306d2)) (q (w 0x141c11a851b03de 0x19c00940218352 0xda401083830286 0xa3c21a858d056e) (w 0x8d428d81ef09de 0x33a009c1a90a0e 0x8ec0a2851d043a 0xb5412d82e50a42))) (q (q (w 0xa7c17c806306d2 0x146c27781a90026 0x4e1898507046a 0x88c144810304fd) (w 0x17426a80ef0a3a 0x12402b8053003e 0x35405285210476 0xc4c277806306d2)) (q (w 0x141c11a851b03de 0x4e009807d0352 0x1474081826704fd 0x168c00f80bb0ba6) (w 0x198c05285210476 0x7bc009806306d2 0x6a434280b10a3e 0x141c11a851b09de)))) (q (q (q (w 0x7bc10e85ae8027 0x8ec28f851d024e 0x35405280bb0a42 0x6a403183690162) (w 0x141c11a851b09de 0x5ac14f85a30d12 0x4c07f83b50346 0x172009c50709de)) (q (w 0x13bc28380630186 0x147c1148692803f 0xa1410a807d06da 0x8d428d85bb01aa) (w 0x8627785070a4e 0x8d414f80a30429 0x14c26a8065019a 0x141c031802100ae))) (q (q (w 0x142c0d0402f89de 0x4e201fc1ef0b9e 0x147c017803f005a 0x33426a806d0b62) (w 0x84024805700a6 0x13bc0d48063014a 0x147428382350a36 0x23c0098021803e)) (q (w 0x54c3004013803e 0x7ac19c829a803f 0x23c02e860b0296 0x2441b4823b006a) (w 0x41c0d380fd0332 0xb627785070026 0x146c10a82290009 0x21404a8363050a))))) (q (q (q (q (w 0x4c083819900fa 0xbe29384ef0a0e 0xb6058802d0041 0x4c28381a70041) (w 0xae2017c02f0043 0x254315806b00a2 0x6640ca807104ba 0x4c083851f005e)) (q (w 0xc6c010850709de 0x4e277836d005a 0x4b434b818b0229 0x27c07281410216) (w 0x1c414a80b9028e 0xdb40b140218026 0x8404c81e703d2 0x67c30b402180e2))) (q (q (w 0x12342558503082e 0x16fc10b8085004a 0x4ac27e82d50976 0x141409d80410166) (w 0xa54096813702aa 0x15407d802102de 0x552012c4f50026 0x94c09681370cfe)) (q (w 0x15407d8025032e 0x42012c36d0026 0x2e40c5864b025a 0x19a408585d90292) (w 0x39406080d9032e 0x8401280e9013e 0xd7c00240118026 0x16fa008c2350022)))) (q (q (q (w 0x140a010c0130256 0x9541f083cf049a 0x13401e849701ee 0x61c09981a90092) (w 0xd7400280d70026 0x13dc13385e509fa 0x8d427a81ef0042 0x4c05c81a909f6)) (q (w 0x24008861902ca 0x940108154804b 0x4d433f4021846a 0x114c21b81cf09ee) (w 0x31c27e83030632 0x474010807d0326 0x4c00485db01f6 0x13ec11a84f503de))) (w 0x2608181a90022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,9187320822455069933703),(2,16107626608),(3,35363515423647906922577926),(4,6789226073525643731059),(5,8486344547653704138899),(6,98967590600839),(7,139100771770541),(8,15503655095),(9,186),(10,1630361895557537869),(13,1515673),(14,1024091),(15,309519165923712734732107513888),(17,6899911046515666509959),(19,1630431714076123171),(20,891813343278465159),(21,3122240455364105195389349438561857214248787978),(24,900821640501395593),(27,1139513521807401075),(28,12349530262),(35,5132043911671789953787130092413043),(39,4464621029226291863574),(42,1040449174217523315),(44,1761465),(45,626472622134709627167687671923),(47,15436267622),(48,7018293141068443015225189143044183),(52,182),(55,8338910223695779127410),(60,1666451723256750181),(61,1121499123834855559),(64,139102919475354),(65,9335137971623983227054),(67,9335110950026084720754),(68,35363515423647907258122246),(70,138554170359914),(79,102816619585650),(83,842273746773524594),(85,6899906540167461298326),(97,12282355847),(98,9335169523211465982067),(108,842274297670066290),(110,14765686929),(112,80273610948643),(118,94018043199622),(120,124804368777350),(121,14499591230488700059682),(122,56523849896095908864639110),(123,1062978718233084019),(130,161630893957126),(132,1121499123834757255),(143,71335294308874645159362675),(144,6973711534708831346842),(160,842273747041992818),(170,16913219758),(179,2028466290842674116885172300431366),(212,78),(213,1121499123901980838),(215,3449203),(216,12765664862997775466522),(229,11476877451),(231,103367400792108542871592982),(241,14499591248083033849922),(281,1504253408134668358),(282,1761463),(284,126941195970631135958482956),(285,15705358563),(297,100616992120970),(309,1139514621990125736),(319,284758551601751306392154980378),(344,3449175),(387,14499438098204019736582),(391,3547417),(395,102816686727315),(398,1053937976423866443),(458,100615448510550),(463,103367400792108542938767439),(474,1139547609419407541),(493,1121521114201645228),(501,1139540461855793340),(509,1745070),(511,1035908187906162790),(517,1116995522328051832),(518,1053922586415644778),(525,981870490875019297),(532,3481935),(535,3383639),(542,3416411),(556,3383659),(566,111829881547431942942285874),(575,284757342233196325944452268058),(585,124806851911818),(596,684627416971264024),(604,102816619479187),(621,963850593868234838),(706,3383655),(710,3481959),(717,842270998598467723),(721,828762948495360138),(730,11745312907),(735,120409073827982),(737,102814740168794),(741,3383631),(742,2842967),(743,34760011924706101771681818),(744,11745280145),(748,95667310641286),(751,13355924648408021327914),(753,3416435),(754,284758551601733291994249576486),(759,3481963),(771,124806650757288),(779,113643639274792352479641625),(785,842273747646120104),(792,36574175471422335722242073),(793,120409141239986),(806,101167352037514),(818,101167351849095),(842,100615448510488),(846,842274297670393994),(869,846820508149126327687409426454),(871,8634040080387332194393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1871527,get4 s1871527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1871527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x3da010c5bf0025 0x4bc1aa811f07d6 0x73413385e509fa 0x594010815509ee) (w 0x17640cb86650046 0x6a4081800904a6 0x13ec11a84f50026 0x98c04040098022)) (q (w 0xc0c236839109ee 0x185c282835d09fa 0x10c421785e308fa 0x67c1518005051e) (w 0x2e40b284ab009e 0x654281807d010a 0x240d581990c9a 0x8d427a81ef0026))) (q (q (w 0x260d4801109f6 0x176405c81cb0281 0x26004801301b2 0x4c004808b0015) (w 0x4c34e80098022 0x24009859b0017 0x168a010c0390326 0x2418b80210172)) (q (w 0x13c00240218026 0xe5434a83ff06c6 0xc5c00880b90816 0xe4048807d0012) (w 0x4601080130356 0x2400885b50015 0x73c2e680608013 0x124c2e1836900de)))) (q (q (q (w 0x6a4123807d0122 0x2f405c800900b2 0x1fc003400b8026 0x11b41c580190066) (w 0x6bc12785df0522 0x10fc21485ef0562 0x99c10e83030882 0x384254840d00c2)) (q (w 0x2d405c82470b86 0x40d481ef0026 0xe2c0198088800f 0xc0c2ef846d049e) (w 0x99c0d481ef043a 0xed400140118002 0x234367800f0ae2 0x2400d80590026))) (q (q (w 0x6bc0084019853e 0x110421f84290bde 0x87413f81b101c6 0x4613381a903de) (w 0x17440fe80310051 0x11fc16c8167040a 0x132400c807f0b9e 0x442b284e30966)) (q (w 0x7bc05680a500b2 0xda400380170016 0x91c00980bd0626 0x46004801b0352) (w 0x6401585d10945 0x87410f84b30992 0x9c16380790436 0xc3c2f7843d0bc6))))) (q (q (q (q (w 0x73c21c84350862 0x1640ce82670022 0x1c00580ad014a 0x6a400980bd06d2) (w 0x4600080090036 0x8cc00a834f0471 0x78c07980450442 0x81c0828407060e)) (q (w 0x46403a807700e6 0x27404d8319062a 0xc3c214858d0bde 0x1b2c21c84350562) (w 0xc0c0d481ef0626 0x71c00f40158002 0x142b1815904aa 0x6dc1b1803702ae))) (q (q (w 0x1744055800d093e 0xa8c2b0810900f6 0x43402b819d0352 0x2b420d84b10986) (w 0x4c05e80090036 0x56c1b18004801b 0x4c311819a8033 0x4241b1805a803f)) (q (w 0x71c2b1800f003e 0x127c00c81d70386 0x434004819d0ba2 0xcc1a040198026) (w 0x101c1838221049e 0xc6418a8117020a 0x10542e5858508b2 0x3400a807f0032)))) (q (q (q (w 0x12c420d855b0606 0x4426e85570986 0x6741b48007002e 0x2b405e80090036) (w 0x2c0d481ef0026 0x27c05540078002 0x1e009800b000e 0x140c00282a30c61)) (q (w 0x21c30383db0106 0x1bc081811b0476 0x7bc1898059014e 0x2400d84ab0352) (w 0xa002c01302aa 0x814062800380f6 0x125c015807f02ce 0xfec007830f01ba))) (q (q (w 0xb7416c821f0872 0x173c23f839f05aa 0x6a40f7819d0026 0x12ac00b84cf09f2) (w 0x600080090036 0xa8c00780030a05 0x2400d84ab0026 0x11fc000831c8007)) (q (w 0x13dc25d80050006 0x1c12985d902aa 0x2f405c80a50352 0x600980ad016a) (w 0x13ec0aa800f00a9 0x4c05e800900b2 0xdb402f40038002 0xdb41ff40058122)))))) (q (q (q (w 0x1400980b50172 0x13ea001c0010006 0x124c05380ab0222 0xc04f806f01e2) (w 0x2e400480590002 0x600980b5017a 0x15541b180470155 0x43400e8369014e)) (q (w 0x13d426d83950a92 0x2e405e80b50002 0x600480590026 0x4c406184b901d9) (w 0x406940038026 0x94c00080d0800b 0xe00180050076 0xc0e0818f01a1))) (q (q (w 0xe00480130002 0x3d2002c1c10025 0xc0c8818d0186 0x1e00080130012) (w 0x4009826b0379 0x24001818d0236 0x484319400b800e 0x1c002800b02aa)) (w 0x240008003031a 0x690026 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h111 h112 h114 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1871527 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1795 u97 97),Z3458,(R u1 Z11 1)⟩,⟨(R u79 Z539 79),(R u98 Z2151 98),Z3861,(R u79 Z539 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2488,(R Z4031 u23 23),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u82 Z1319 82),(R u119 Z2891 119),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1868,Z3674,(R u65 Z127 65)⟩,⟨(R Z613 u80 80),Z2232,Z3912,(R Z613 u80 80)⟩,⟨(R u82 Z1009 82),(R u119 Z2633 119),(R Z4060 u29 29),(R u82 Z1009 82)⟩,⟨Z1423,(R (R Z2964 u123 123) u125 125),Z1423,Z1423⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1943 98),Z3738,(R u65 Z238 65)⟩,⟨Z664,(R (R Z2297 u47 47) u61 61),Z3950,Z664⟩,⟨(R u82 Z1109 82),(R (R Z2726 u55 55) u61 61),Z4108,(R u82 Z1109 82)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3092 u59 59) u64 64),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z420 1),(R u112 Z2055 112),Z3808,(R u1 Z420 1)⟩,⟨Z830,(R u112 Z2356 112),Z4006,Z830⟩,⟨(R Z1232 u96 96),(R u127 (R u119 Z2840 119) 127),Z4131,(R Z1232 u96 96)⟩,⟨(R u34 Z1714 34),Z3221,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u98 Z1826 98),Z3505,(R u65 Z24 65)⟩,⟨Z546,Z2174,Z3874,Z546⟩,⟨Z951,(R (R Z2538 u97 97) u114 114),(R Z4036 u27 27),Z951⟩,⟨(R u82 Z1331 82),Z2912,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z139,Z1898,Z3684,Z139⟩,⟨(R u79 Z645 79),(R u112 Z2254 112),Z3921,(R u79 Z645 79)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2652,(R Z4064 u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1430,Z2972,Z1430,Z1430⟩⟩,⟨⟨Z300,(R (R Z1979 u47 47) u55 55),Z3763,Z300⟩,⟨(R Z719 u80 80),Z2309,Z3956,(R Z719 u80 80)⟩,⟨Z1126,(R Z2751 u125 125),Z4114,Z1126⟩,⟨Z1533,Z3111,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z446 65),Z2077,Z3828,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2367 112),Z4012,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1262,(R u127 (R u119 Z2847 119) 127),Z4154,Z1262⟩,⟨(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1837 98),Z3559,(R u65 Z29 65)⟩,⟨(R u79 Z555 79),(R (R Z2196 u47 47) u59 59),Z3879,(R u79 Z555 79)⟩,⟨Z963,(R u34 (R u18 Z2561 18) 34),(R Z4044 u27 27),Z963⟩,⟨Z1375,(R (R Z2938 u59 59) u61 61),Z1375,Z1375⟩⟩,⟨⟨(R Z193 u66 66),(R u34 Z1906 34),Z3718,(R Z193 u66 66)⟩,⟨Z652,Z2258,Z3930,Z652⟩,⟨Z1063,Z2681,Z4087,Z1063⟩,⟨(R Z1446 u96 96),Z2998,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),Z2011,Z3789,(R u79 Z334 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z2326 u111 111) u125 125),(R Z3982 u23 23),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u119 Z1168 119),Z2781,Z4120,(R u119 Z1168 119)⟩,⟨(R Z1552 u96 96),(R (R Z3120 u123 123) u128 128),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u65 Z452 65),Z2102,Z3833,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2371 112),(R Z4020 u23 23),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1274,(R u119 Z2855 119),Z4160,Z1274⟩,⟨Z1764,Z3319,Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1852,Z3620,(R u1 Z99 1)⟩,⟨Z569,(R (R Z2219 u111 111) u123 123),(R Z3902 u29 29),Z569⟩,⟨(R u18 Z986 18),(R (R Z2620 u55 55) u59 59),(R Z4053 u29 29),(R u18 Z986 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),Z1929,Z3724,(R u65 Z231 65)⟩,⟨(R u79 Z658 79),(R u112 Z2267 112),Z3942,(R u79 Z658 79)⟩,⟨Z1076,Z2693,Z4099,Z1076⟩,⟨(R Z1494 u95 95),(R Z3015 u114 114),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z344 79),(R u112 Z2045 112),Z3801,(R u79 Z344 79)⟩,⟨Z788,Z2336,Z3994,Z788⟩,⟨Z1182,Z2799,Z4127,Z1182⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3199 u61 61) u64 64),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R Z509 u66 66),(R Z2114 u97 97),Z3840,(R Z509 u66 66)⟩,⟨(R u82 Z903 82),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R Z4026 u23 23),(R u82 Z903 82)⟩,⟨Z1285,(R (R Z2881 u55 55) u64 64),Z4165,Z1285⟩,⟨Z1782,Z3339,Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1798 u97 97),Z3488,(R u1 Z14 1)⟩,⟨(R u79 Z543 79),(R u98 Z2154 98),Z3866,(R u79 Z543 79)⟩,⟨Z917,Z2499,(R Z4032 u23 23),Z917⟩,⟨(R u82 Z1323 82),Z2901,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1886,Z3680,(R u65 Z128 65)⟩,⟨(R Z614 u80 80),Z2233,Z3913,(R Z614 u80 80)⟩,⟨(R u82 Z1010 82),Z2636,(R Z4061 u29 29),(R u82 Z1010 82)⟩,⟨Z1424,Z2965,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1944 98),Z3739,(R u65 Z239 65)⟩,⟨Z669,(R (R Z2299 u47 47) u61 61),Z3951,Z669⟩,⟨(R u82 Z1113 82),(R u119 Z2727 119),Z4109,(R u82 Z1113 82)⟩,⟨Z1500,(R (R Z3093 u59 59) u64 64),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z434 65),Z2064,Z3823,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2357 112),Z4007,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1233 u96 96),(R u127 (R u119 Z2841 119) 127),Z4132,(R Z1233 u96 96)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3222,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u98 Z1827 98),Z3506,(R u65 Z25 65)⟩,⟨(R u79 Z550 79),(R (R Z2191 u47 47) u59 59),Z3875,(R u79 Z550 79)⟩,⟨Z952,(R (R Z2539 u97 97) u114 114),(R Z4038 u27 27),Z952⟩,⟨(R u82 Z1332 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z146,(R Z1900 u97 97),Z3686,Z146⟩,⟨(R u79 Z646 79),(R u112 Z2255 112),(R Z3922 u23 23),(R u79 Z646 79)⟩,⟨Z1051,Z2654,Z4079,Z1051⟩,⟨(R Z1441 u96 96),Z2992,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R (R Z1982 u47 47) u55 55),Z3784,(R (R Z321 u15 15) u23 23)⟩,⟨(R Z721 u80 80),(R (R Z2323 u111 111) u125 125),Z3957,(R Z721 u80 80)⟩,⟨(R u119 Z1162 119),Z2753,Z4116,(R u119 Z1162 119)⟩,⟨Z1534,Z3113,Z1534,Z1534⟩⟩,⟨⟨(R u65 Z447 65),Z2093,Z3829,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2368 112),Z4014,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1264,(R u127 (R u119 Z2849 119) 127),Z4155,Z1264⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3227 u125 125) u128 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1839 98),Z3613,(R u65 Z31 65)⟩,⟨(R u79 Z556 79),Z2200,Z3881,(R u79 Z556 79)⟩,⟨Z964,Z2594,(R Z4045 u27 27),Z964⟩,⟨Z1381,Z2946,Z1381,Z1381⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1910 34),Z3719,(R u1 Z206 1)⟩,⟨Z654,(R u112 Z2261 112),Z3935,Z654⟩,⟨Z1069,Z2682,Z4091,Z1069⟩,⟨Z1478,Z3003,Z1478,Z1478⟩⟩,⟨⟨(R u79 Z340 79),Z2017,Z3791,(R u79 Z340 79)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2328 u111 111) u125 125),(R Z3984 u27 27),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u119 Z1171 119),Z2787,Z4121,(R u119 Z1171 119)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R (R Z3122 u123 123) u128 128),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩⟩,⟨⟨Z460,Z2106,Z3835,Z460⟩,⟨(R u18 (R Z900 u2 2) 18),Z2380,(R Z4022 u23 23),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1277,Z2859,Z4161,Z1277⟩,⟨Z1777,Z3323,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1854,Z3632,(R u65 Z115 65)⟩,⟨Z588,(R (R Z2221 u111 111) u123 123),Z3904,Z588⟩,⟨(R u82 Z998 82),Z2623,(R Z4054 u29 29),(R u82 Z998 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1932 98),Z3733,(R u65 Z232 65)⟩,⟨(R u79 Z659 79),(R u112 Z2268 112),(R Z3943 u23 23),(R u79 Z659 79)⟩,⟨(R u18 Z1083 18),(R Z2696 u114 114),Z4101,(R u18 Z1083 18)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3016 u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z346 79),(R u112 Z2051 112),Z3803,(R u79 Z346 79)⟩,⟨(R u32 Z789 32),Z2337,Z3996,(R u32 Z789 32)⟩,⟨(R u32 Z1202 32),(R Z2802 u114 114),Z4128,(R u32 Z1202 32)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3200 u61 61) u64 64),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R Z510 u66 66),(R Z2115 u97 97),Z3841,(R Z510 u66 66)⟩,⟨(R u82 Z906 82),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R Z4028 u23 23),(R u82 Z906 82)⟩,⟨Z1286,(R (R Z2883 u55 55) u64 64),Z4166,Z1286⟩,⟨Z1792,Z3341,Z1792,Z1792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1799,Z3489,(R u1 Z16 1)⟩,⟨(R u79 Z544 79),(R u98 Z2157 98),Z3868,(R u79 Z544 79)⟩,⟨(R (R Z938 u23 23) u27 27),Z2525,(R Z4033 u23 23),(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1325 82),Z2904,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1887,Z3682,(R u65 Z129 65)⟩,⟨Z618,(R u112 Z2250 112),Z3915,Z618⟩,⟨(R u82 Z1011 82),(R Z2644 u123 123),(R Z4062 u29 29),(R u82 Z1011 82)⟩,⟨Z1428,Z2966,Z1428,Z1428⟩⟩,⟨⟨Z255,(R u98 Z1948 98),Z3741,Z255⟩,⟨Z694,(R (R Z2300 u47 47) u61 61),Z3953,Z694⟩,⟨(R u82 Z1115 82),(R u119 Z2738 119),Z4110,(R u82 Z1115 82)⟩,⟨(R u32 Z1512 32),(R (R Z3094 u59 59) u64 64),(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u65 Z437 65),Z2065,Z3826,(R u65 Z437 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u112 Z2358 112),Z4008,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1235,(R u127 (R u119 Z2843 119) 127),Z4143,Z1235⟩,⟨(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1828 98),Z3517,(R u65 Z26 65)⟩,⟨(R u79 Z551 79),(R (R Z2193 u47 47) u59 59),Z3876,(R u79 Z551 79)⟩,⟨Z960,(R u34 (R u18 Z2551 18) 34),(R Z4039 u27 27),Z960⟩,⟨Z1369,(R (R Z2934 u59 59) u61 61),Z1369,Z1369⟩⟩,⟨⟨Z159,(R Z1901 u97 97),Z3688,Z159⟩,⟨(R u79 Z647 79),(R u112 Z2256 112),(R Z3924 u29 29),(R u79 Z647 79)⟩,⟨Z1057,Z2673,Z4081,Z1057⟩,⟨(R Z1443 u96 96),Z2994,(R Z1443 u96 96),(R Z1443 u96 96)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1983 u47 47) u55 55),Z3786,(R u79 Z328 79)⟩,⟨(R u79 Z761 79),(R Z2324 u111 111),Z3958,(R u79 Z761 79)⟩,⟨(R u119 Z1165 119),Z2755,Z4118,(R u119 Z1165 119)⟩,⟨Z1535,(R (R Z3118 u123 123) u128 128),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z449 65),Z2096,Z3830,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2369 112),(R (R Z4017 u23 23) u27 27),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1265,(R u127 (R u119 Z2850 119) 127),Z4158,Z1265⟩,⟨Z1746,(R Z3229 u128 128),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1840 98),Z3614,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z557 79),Z2205,Z3899,(R u79 Z557 79)⟩,⟨Z966,(R (R Z2615 u55 55) u59 59),(R Z4047 u27 27),Z966⟩,⟨(R (R Z1389 u95 95) u123 123),Z2948,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1916 34),Z3721,(R u65 Z221 65)⟩,⟨(R u79 Z656 79),(R u112 Z2262 112),Z3937,(R u79 Z656 79)⟩,⟨Z1071,Z2690,Z4093,Z1071⟩,⟨Z1479,Z3004,Z1479,Z1479⟩⟩,⟨⟨(R u79 Z341 79),Z2021,Z3799,(R u79 Z341 79)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2329,(R Z3986 u29 29),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u119 Z1174 119),Z2788,Z4123,(R u119 Z1174 119)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3177,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩⟩,⟨⟨Z471,(R Z2111 u97 97),Z3837,Z471⟩,⟨(R u82 Z901 82),(R u112 Z2472 112),(R Z4023 u23 23),(R u82 Z901 82)⟩,⟨Z1280,Z2871,Z4162,Z1280⟩,⟨Z1780,Z3333,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1866,Z3633,(R u65 Z125 65)⟩,⟨Z590,(R (R Z2222 u111 111) u123 123),Z3907,Z590⟩,⟨(R u82 Z1000 82),(R u119 Z2626 119),(R Z4055 u29 29),(R u82 Z1000 82)⟩,⟨Z1394,(R (R Z2961 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1936 98),Z3735,(R u65 Z233 65)⟩,⟨(R u79 Z660 79),Z2273,(R Z3945 u29 29),(R u79 Z660 79)⟩,⟨(R u82 Z1103 82),(R (R Z2721 u55 55) u61 61),Z4103,(R u82 Z1103 82)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3017 u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z349,(R u112 Z2052 112),Z3805,Z349⟩,⟨(R u32 Z791 32),Z2338,Z3997,(R u32 Z791 32)⟩,⟨Z1211,(R u127 (R u119 Z2834 119) 127),Z4129,Z1211⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3201 u61 61) u64 64),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z512,(R u98 Z2145 98),Z3858,Z512⟩,⟨(R u82 Z907 82),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R Z4029 u23 23),(R u82 Z907 82)⟩,⟨(R u18 Z1297 18),(R (R Z2884 u55 55) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z1793 u97 97),Z3388,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 Z1815 34),Z3500,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z545 79),(R u98 Z2160 98),Z3873,(R u79 Z545 79)⟩,⟨Z948,(R (R Z2537 u97 97) u114 114),(R (R Z4034 u27 27) u29 29),Z948⟩,⟨(R u82 Z1329 82),(R Z2911 u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1893,Z3683,(R u65 Z130 65)⟩,⟨Z627,Z2253,Z3918,Z627⟩,⟨Z1023,Z2647,(R Z4063 u29 29),Z1023⟩,⟨Z1429,Z2969,Z1429,Z1429⟩⟩,⟨⟨(R Z295 u66 66),Z1958,Z3756,(R Z295 u66 66)⟩,⟨Z707,(R (R Z2302 u47 47) u61 61),Z3955,Z707⟩,⟨(R u82 Z1120 82),(R u119 Z2739 119),Z4111,(R u82 Z1120 82)⟩,⟨(R u32 Z1516 32),(R (R Z3096 u59 59) u64 64),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u65 Z443 65),Z2076,Z3827,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2359 112),Z4010,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1256 u27 27) u29 29),(R u127 (R u119 Z2846 119) 127),Z4147,(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1836 98),Z3555,(R u65 Z28 65)⟩,⟨Z554,(R (R Z2195 u47 47) u59 59),Z3877,Z554⟩,⟨Z961,(R u34 (R u18 Z2557 18) 34),(R Z4040 u27 27),Z961⟩,⟨Z1370,(R (R Z2935 u59 59) u61 61),Z1370,Z1370⟩⟩,⟨⟨(R Z188 u66 66),Z1905,Z3716,(R Z188 u66 66)⟩,⟨Z650,Z2257,Z3926,Z650⟩,⟨Z1058,Z2678,Z4083,Z1058⟩,⟨(R Z1445 u96 96),Z2995,(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1984 u47 47) u55 55),Z3787,(R u79 Z331 79)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z2325 u111 111) u125 125),(R Z3981 u23 23),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1167,Z2763,Z4119,Z1167⟩,⟨Z1536,(R (R Z3119 u123 123) u128 128),Z1536,Z1536⟩⟩,⟨⟨(R u65 Z450 65),Z2097,Z3832,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2370 112),(R (R Z4018 u23 23) u29 29),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1273,(R u127 (R u119 Z2852 119) 127),Z4159,Z1273⟩,⟨Z1763,Z3317,Z1763,Z1763⟩⟩⟩,⟨⟨⟨Z88,Z1850,Z3619,Z88⟩,⟨Z558,(R (R Z2217 u111 111) u123 123),(R Z3900 u23 23),Z558⟩,⟨(R u18 Z974 18),(R (R Z2619 u55 55) u59 59),(R Z4051 u29 29),(R u18 Z974 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2958,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 Z1917 34),Z3722,(R u65 Z225 65)⟩,⟨(R u79 Z657 79),(R u112 Z2266 112),Z3941,(R u79 Z657 79)⟩,⟨Z1072,Z2691,Z4095,Z1072⟩,⟨Z1490,(R Z3013 u114 114),Z1490,Z1490⟩⟩,⟨⟨(R u79 Z343 79),(R u112 Z2039 112),Z3800,(R u79 Z343 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2335,Z3991,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),Z2794,Z4125,(R Z1176 u95 95)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z3198 u61 61) u64 64),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨Z472,(R Z2112 u97 97),Z3839,Z472⟩,⟨(R u82 Z902 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z4024 u23 23),(R u82 Z902 82)⟩,⟨Z1282,(R (R Z2880 u55 55) u64 64),Z4164,Z1282⟩,⟨Z1781,Z3335,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1867,Z3639,(R u65 Z126 65)⟩,⟨Z611,Z2223,Z3908,Z611⟩,⟨(R u82 Z1007 82),(R u119 Z2632 119),(R Z4059 u29 29),(R u82 Z1007 82)⟩,⟨(R u32 Z1413 32),(R Z2962 u123 123),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1942 98),Z3737,(R u65 Z237 65)⟩,⟨Z663,Z2276,Z3947,Z663⟩,⟨(R u82 Z1107 82),(R (R Z2724 u55 55) u61 61),Z4104,(R u82 Z1107 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3071,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z353,(R u112 Z2054 112),Z3806,Z353⟩,⟨(R u32 Z794 32),Z2339,Z3998,(R u32 Z794 32)⟩,⟨Z1212,(R u127 (R u119 Z2837 119) 127),Z4130,Z1212⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3220,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z516,(R u98 Z2148 98),Z3860,Z516⟩,⟨(R u82 Z910 82),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z4030 u23 23),(R u82 Z910 82)⟩,⟨(R u82 Z1316 82),(R u119 Z2888 119),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z1794 u97 97),Z3439,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
