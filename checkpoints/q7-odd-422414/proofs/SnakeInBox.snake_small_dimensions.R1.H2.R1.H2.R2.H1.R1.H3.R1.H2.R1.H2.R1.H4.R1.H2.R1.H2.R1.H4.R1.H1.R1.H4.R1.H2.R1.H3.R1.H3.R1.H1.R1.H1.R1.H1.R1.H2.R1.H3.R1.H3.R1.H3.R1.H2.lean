import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2532280 : Store4 := (node (node (node (node (node (lf 548871) (lf 614467) (lf 3285391) (lf 16644874360)) (node (lf 12282159251) (lf 1728595) (lf 3318163) (lf 12282159251)) (node (lf 12416589993) (lf 51133398229021) (lf 16912449552) (lf 12416589993)) (node (lf 16443220149) (lf 15906709713) (lf 16241279022) (lf 16443220149))) (node (node (lf 10134610055) (lf 56630687899719) (lf 3359023) (lf 10134610055)) (node (lf 12550627475) (lf 981902380739747986) (lf 3244397) (lf 12550627475)) (node (lf 7315267629) (lf 1810649) (lf 16643981336) (lf 7315267629)) (node (lf 31339772813337) (lf 112434676543674628493180980) (lf 12482887738) (lf 31339772813337))) (node (node (lf 9597722763) (lf 15638143177) (lf 3506491) (lf 9597722763)) (node (lf 1400995) (lf 12617969311018801217558) (lf 3449251) (lf 1400995)) (node (lf 3288719377) (lf 57731273482279) (lf 16912449564) (lf 3288719377)) (node (lf 1414163272303001642) (lf 13872528070710125199416) (lf 868419) (lf 1414163272303001642))) (node (node (lf 5570453523) (lf 15906480331) (lf 3457359) (lf 5570453523)) (node (lf 30239724199943) (lf 16711885013) (lf 3539327) (lf 30239724199943)) (node (lf 133603213615283) (lf 1630362445917470762) (lf 16241279011) (lf 133603213615283)) (node (lf 68723570860061) (lf 14020102025498287898684) (lf 14362165334) (lf 68723570860061)))) (node (node (node (lf 1204359) (lf 630851) (lf 3449251) (lf 16241279078)) (node (lf 14429642887) (lf 63228026216531) (lf 3424615) (lf 14429642887)) (node (lf 1400875) (lf 14832853205) (lf 376856) (lf 1400875)) (node (lf 1396146674501828630) (lf 1666395641519816754) (lf 12214362166) (lf 1396146674501828630))) (node (node (lf 13355901063) (lf 118210990497927) (lf 3506479) (lf 13355901063)) (node (lf 14698373275) (lf 6241820755) (lf 3359091) (lf 14698373275)) (node (lf 12685025453) (lf 63229100089443) (lf 376860) (lf 12685025453)) (node (lf 66524279136281) (lf 136905641320629) (lf 15369453626) (lf 66524279136281))) (node (node (lf 11476885643) (lf 50033081294923) (lf 3408193) (lf 11476885643)) (node (lf 1384611) (lf 118761685926086) (lf 3219847) (lf 1384611)) (node (lf 1466419) (lf 1612345848116068390) (lf 12215148598) (lf 1466419)) (node (lf 103916399648923) (lf 136905641238745) (lf 14630469710) (lf 103916399648923))) (node (node (lf 12013723795) (lf 8707854109071898132620) (lf 3359063) (lf 12013723795)) (node (lf 100616656707719) (lf 12765570287955625001034) (lf 376848) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 68726792478797) (lf 16912449571) (lf 6863008549520194945170)) (node (lf 95509714816837451367415836) (lf 139104597409980) (lf 14630559834) (lf 95509714816837451367415836)))) (node (node (node (lf 1335443) (lf 1876169) (lf 3383707) (lf 16643981418)) (node (lf 48932092846103) (lf 120410953392339) (lf 3228009) (lf 48932092846103)) (node (lf 58827831894059) (lf 139103053766861) (lf 639000) (lf 58827831894059)) (node (lf 100617327796375) (lf 134156727894226) (lf 12214640694) (lf 100617327796375))) (node (node (lf 40133852274697) (lf 5436416071) (lf 3359031) (lf 40133852274697)) (node (lf 1269911) (lf 16443416787) (lf 3506547) (lf 1269911)) (node (lf 26941189349391) (lf 827491) (lf 14362001436) (lf 26941189349391)) (node (lf 8120639529) (lf 139104933028021) (lf 136351925076026) (lf 8120639529))) (node (node (lf 43433863553039) (lf 120410282221707) (lf 3522881) (lf 43433863553039)) (node (lf 1876137) (lf 1777753) (lf 3441021) (lf 1876137)) (node (lf 63225475784723) (lf 66527500754985) (lf 1335374) (lf 63225475784723)) (node (lf 102816283967642) (lf 136905574121688) (lf 868430) (lf 102816283967642))) (node (node (lf 14161436819) (lf 12322848423588720623630) (lf 3490135) (lf 14161436819)) (node (lf 3825541159) (lf 121510733439131) (lf 14362001424) (lf 3825541159)) (node (lf 7852171315) (lf 16980484269) (lf 548910) (lf 7852171315)) (node (lf 138551150149804) (lf 1139544861982818492) (lf 133055537627226) (lf 138551150149804)))) (node (node (node (lf 2617368583) (lf 125358554317000) (lf 3195173) (lf 138555109113976)) (node (lf 32437539397651) (lf 133605361377491) (lf 3391851) (lf 32437539397651)) (node (lf 1417261) (lf 6376087639) (lf 1875992) (lf 1417261)) (node (lf 101167352037526) (lf 2007157) (lf 133053121708086) (lf 101167352037526))) (node (node (lf 1812062219) (lf 14564270279) (lf 3522871) (lf 1812062219)) (node (lf 352291) (lf 9003002018649834406036) (lf 3342709) (lf 352291)) (node (lf 1360112928808026126) (lf 1876195) (lf 835612) (lf 1360112928808026126)) (node (lf 101717040857256) (lf 9298276040562678857908) (lf 14630469699) (lf 101717040857256))) (node (node (lf 44533509398543) (lf 7315497035) (lf 3260741) (lf 44533509398543)) (node (lf 1026919682631073954) (lf 136903762043093) (lf 3408255) (lf 1026919682631073954)) (node (lf 92487031301390908245950482) (lf 16712016041) (lf 14631067738) (lf 92487031301390908245950482)) (node (lf 4094124061) (lf 2072701) (lf 119861129461846) (lf 4094124061))) (node (node (lf 1237015) (lf 44535523155985) (lf 3440987) (lf 1237015)) (node (lf 7046897705) (lf 120960977551514) (lf 835600) (lf 7046897705)) (node (lf 12685058227) (lf 1941681) (lf 827438) (lf 12685058227)) (node (lf 175930450870328) (lf 1056893) (lf 1876074) (lf 175930450870328))))) (node (node (node (node (lf 548875) (lf 680003) (lf 3293443) (lf 16912449637)) (node (lf 14429642899) (lf 50033618231379) (lf 3514795) (lf 14429642899)) (node (lf 12416524425) (lf 68725718605853) (lf 229400) (lf 12416524425)) (node (lf 1499191) (lf 129757943038128) (lf 16643981358) (lf 1499191))) (node (node (lf 11208351879) (lf 56630687948871) (lf 3408175) (lf 11208351879)) (node (lf 14698111123) (lf 1089988771796639890) (lf 3342701) (lf 14698111123)) (node (lf 11879686315) (lf 1810641) (lf 16912449560) (lf 11879686315)) (node (lf 3825655849) (lf 112434676557187076642734132) (lf 117660227125306) (lf 3825655849))) (node (node (lf 11476770955) (lf 14564270217) (lf 3522875) (lf 11476770955)) (node (lf 1466531) (lf 12617996333166656798742) (lf 3506553) (lf 1466531)) (node (lf 3288702993) (lf 56631493189671) (lf 376867) (lf 3288702993)) (node (lf 1414163272303001626) (lf 13872528070710125068344) (lf 16241279043) (lf 1414163272303001626))) (node (node (lf 82814444134824463330082835) (lf 14832771277) (lf 3490127) (lf 82814444134824463330082835)) (node (lf 56628540203047) (lf 16711885001) (lf 196624) (lf 56628540203047)) (node (lf 102816619585683) (lf 1630362445917274154) (lf 16241680498) (lf 102816619585683)) (node (lf 4094074909) (lf 139104664527069) (lf 133055269191766) (lf 4094074909)))) (node (node (node (lf 1335431) (lf 11953940565911115726914) (lf 3482023) (lf 16643981414)) (node (lf 14429905047) (lf 50033618214931) (lf 3457383) (lf 14429905047)) (node (lf 32438747504683) (lf 14832853197) (lf 12214255640) (lf 32438747504683)) (node (lf 1396146674501730326) (lf 1666395641519685682) (lf 12214452278) (lf 1396146674501730326))) (node (node (lf 13356032135) (lf 13423403142) (lf 3522863) (lf 13356032135)) (node (lf 120409073868947) (lf 7852433491) (lf 3391859) (lf 120409073868947)) (node (lf 15906250925) (lf 106994141352965631956762658) (lf 12214255644) (lf 15906250925)) (node (lf 3825639449) (lf 139104664576213) (lf 12483084346) (lf 3825639449))) (node (node (lf 13624369291) (lf 58829979639883) (lf 3440961) (lf 13624369291)) (node (lf 1482915) (lf 118761685926038) (lf 3375485) (lf 1482915)) (node (lf 32439284441139) (lf 1612345298024710182) (lf 12482723875) (lf 32439284441139)) (node (lf 103366643826858) (lf 136905641238713) (lf 827470) (lf 103366643826858))) (node (node (lf 14161207443) (lf 44535523139599) (lf 3408215) (lf 14161207443)) (node (lf 92370185240710) (lf 12765570287955625000986) (lf 12214255632) (lf 92370185240710)) (node (lf 8929043885775664726162) (lf 68726792478765) (lf 16912769148) (lf 8929043885775664726162)) (node (lf 139100906021045) (lf 139104597278908) (lf 15369715802) (lf 139100906021045)))) (node (node (node (lf 89070240874630) (lf 1745101) (lf 3522835) (lf 16912449642)) (node (lf 10330573028832560988180) (lf 133605092925651) (lf 3309929) (lf 10330573028832560988180)) (node (lf 58827026554891) (lf 16980353237) (lf 14362001432) (lf 58827026554891)) (node (lf 828762948696850582) (lf 134156727894194) (lf 15369420854) (lf 828762948696850582))) (node (node (lf 11275411590) (lf 7047028807) (lf 3408183) (lf 11275411590)) (node (lf 1269903) (lf 14832836821) (lf 3539315) (lf 1269903)) (node (lf 1360113478899417126) (lf 860261) (lf 14630469660) (lf 1360113478899417126)) (node (lf 8120639513) (lf 9298276040563618513076) (lf 138550948364346) (lf 8120639513))) (node (node (lf 43433863536651) (lf 13691871370) (lf 3547567) (lf 43433863536651)) (node (lf 1482925) (lf 66526426882073) (lf 3539325) (lf 1482925)) (node (lf 32439284424723) (lf 13282128667113555558440) (lf 14362001443) (lf 32439284424723)) (node (lf 1548349) (lf 136905574121656) (lf 16241279054) (lf 1548349))) (node (node (lf 15944596496403) (lf 12322848423588720590862) (lf 3539287) (lf 15944596496403)) (node (lf 7046766631) (lf 120960977617098) (lf 14630469648) (lf 7046766631)) (node (lf 7852204085) (lf 139104127393965) (lf 639022) (lf 7852204085)) (node (lf 4094107697) (lf 1056863) (lf 136354072559706) (lf 4094107697)))) (node (node (node (lf 4764852231) (lf 1630279) (lf 3260709) (lf 4764852231)) (node (lf 50029725442067) (lf 120410953375891) (lf 3457387) (lf 50029725442067)) (node (lf 4094009387) (lf 6376087631) (lf 835608) (lf 4094009387)) (node (lf 100617260679318) (lf 68727597867123) (lf 136351656640566) (lf 100617260679318))) (node (node (lf 2885804043) (lf 15638012103) (lf 3359035) (lf 2885804043)) (node (lf 417827) (lf 1761367) (lf 3252619) (lf 417827)) (node (lf 1450033) (lf 1908965) (lf 868380) (lf 1450033)) (node (lf 136351858458792) (lf 2039929) (lf 827459) (lf 136351858458792))) (node (node (lf 3422740499) (lf 7315529805) (lf 3293509) (lf 3422740499)) (node (lf 1368103) (lf 14564384969) (lf 3441023) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 1117020815994978472) (lf 835619) (lf 92487031319405306755432466)) (node (lf 8389107771) (lf 68727329366109) (lf 14362124374) (lf 8389107771))) (node (node (lf 47830433718291) (lf 44535523123217) (lf 3473755) (lf 47830433718291)) (node (lf 11879653543) (lf 120410617757850) (lf 868368) (lf 11879653543)) (node (lf 16443154611) (lf 1908945) (lf 1876014) (lf 16443154611)) (node (lf 175930450870320) (lf 1056889) (lf 16241279077) (lf 175930450870320))))) (node (node (node (node (lf 9518817198302440800262) (lf 811075) (lf 3350935) (lf 16913309820)) (node (lf 118209782145171) (lf 63228026200147) (lf 3309923) (lf 118209782145171)) (node (lf 15637881001) (lf 68725718556701) (lf 286744) (lf 15637881001)) (node (lf 31339772796967) (lf 1990771) (lf 16912449582) (lf 31339772796967))) (node (node (lf 13355835527) (lf 47834057990151) (lf 3440943) (lf 13355835527)) (node (lf 12550627467) (lf 1089990970819895442) (lf 3285391) (lf 12550627467)) (node (lf 12684992683) (lf 1777873) (lf 286748) (lf 12684992683)) (node (lf 3825655833) (lf 139104933028083) (lf 119859250413626) (lf 3825655833))) (node (node (lf 11476787339) (lf 8560262142083443769480) (lf 3277117) (lf 11476787339)) (node (lf 1859747) (lf 12617996332616565440534) (lf 3539321) (lf 1859747)) (node (lf 3288670225) (lf 1612345848116297798) (lf 1335342) (lf 3288670225)) (node (lf 1414163272302936090) (lf 13872496542763149099064) (lf 16643981379) (lf 1414163272302936090))) (node (node (lf 12013707411) (lf 15906513101) (lf 3539279) (lf 12013707411)) (node (lf 56628003266567) (lf 1117012018962530504) (lf 229392) (lf 56628003266567)) (node (lf 133603213631667) (lf 1630361895557480490) (lf 16643981347) (lf 133603213631667)) (node (lf 8389107765) (lf 139104664395965) (lf 136353804124246) (lf 8389107765)))) (node (node (node (lf 1204363) (lf 1679561) (lf 3514795) (lf 16912449638)) (node (lf 118209782145159) (lf 63228026183699) (lf 3506535) (lf 118209782145159)) (node (lf 58827026571307) (lf 16980353243) (lf 12482723864) (lf 58827026571307)) (node (lf 1396146124410372118) (lf 1666395090623021106) (lf 117659958689846) (lf 1396146124410372118))) (node (node (lf 7305658333200028598407) (lf 14362927238) (lf 3162419) (lf 7305658333200028598407)) (node (lf 120409073868939) (lf 14564368595) (lf 3424627) (lf 120409073868939)) (node (lf 15906349229) (lf 15302680738) (lf 12482723868) (lf 15906349229)) (node (lf 8120639541) (lf 139104664576181) (lf 12483117114) (lf 8120639541))) (node (node (lf 13624500363) (lf 50033081278475) (lf 3473729) (lf 13624500363)) (node (lf 1417385) (lf 118761685827734) (lf 3391869) (lf 1417385)) (node (lf 63225610018867) (lf 1908841) (lf 548899) (lf 63225610018867)) (node (lf 103366643826842) (lf 136905641107641) (lf 1876046) (lf 103366643826842))) (node (node (lf 12013756563) (lf 52232104534087) (lf 3424599) (lf 12013756563)) (node (lf 1384489) (lf 12765570287955624935450) (lf 12482723856) (lf 1384489)) (node (lf 8929061900174174208146) (lf 13429788191944442740780) (lf 12214255662) (lf 8929061900174174208146)) (node (lf 139100906021037) (lf 139104060407996) (lf 14630568026) (lf 139100906021037)))) (node (node (node (lf 1105927) (lf 1876173) (lf 3424537) (lf 136355683172466)) (node (lf 10330573028832560988168) (lf 133605361361107) (lf 3342697) (lf 10330573028832560988168)) (node (lf 102815948431499) (lf 16980353229) (lf 14630469656) (lf 102815948431499)) (node (lf 101167352135846) (lf 134156727763122) (lf 12214648886) (lf 101167352135846))) (node (node (lf 13422895238) (lf 7047094345) (lf 3424567) (lf 13422895238)) (node (lf 10335993998) (lf 16443449557) (lf 3277173) (lf 10335993998)) (node (lf 1360113478899417102) (lf 893029) (lf 827420) (lf 1360113478899417102)) (node (lf 136901614297269) (lf 9150688575524852891828) (lf 639043) (lf 136901614297269))) (node (node (lf 43433863536647) (lf 1679437) (lf 3178821) (lf 43433863536647)) (node (lf 1876141) (lf 66526426767385) (lf 3359103) (lf 1876141)) (node (lf 63225878470707) (lf 13282196222757233557544) (lf 14362632278) (lf 63225878470707)) (node (lf 4094124085) (lf 136905573990584) (lf 16643981390) (lf 4094124085))) (node (node (lf 29139004497941) (lf 12322848423038629232654) (lf 3359067) (lf 29139004497941)) (node (lf 3825606697) (lf 990912328639266970) (lf 827408) (lf 3825606697)) (node (lf 7852236853) (lf 1135037413527748780) (lf 14362001454) (lf 7852236853)) (node (lf 175925887434800) (lf 25636634718) (lf 138553095848026) (lf 175925887434800)))) (node (node (node (lf 4764917767) (lf 47834058006599) (lf 3309861) (lf 4764917767)) (node (lf 50029725442059) (lf 133605092909203) (lf 3539307) (lf 50029725442059)) (node (lf 7315234859) (lf 6376054863) (lf 868376) (lf 7315234859)) (node (lf 1515577) (lf 66528306159701) (lf 138550679928886) (lf 1515577))) (node (node (lf 5033287691) (lf 14564335817) (lf 3391803) (lf 5033287691)) (node (lf 811043) (lf 12617996333166656897094) (lf 3375481) (lf 811043)) (node (lf 3288719405) (lf 1941733) (lf 16241279004) (lf 3288719405)) (node (lf 1531963) (lf 66528306077785) (lf 1876035) (lf 1531963))) (node (node (lf 3422773267) (lf 14027432139) (lf 3408207) (lf 3422773267)) (node (lf 30239724216359) (lf 16711885015) (lf 3473791) (lf 30239724216359)) (node (lf 102816619602099) (lf 58830516477995) (lf 1335398) (lf 102816619602099)) (node (lf 68723570860085) (lf 14020102025498824900668) (lf 15369683030) (lf 68723570860085))) (node (node (lf 47832447000599) (lf 1712333) (lf 3490139) (lf 47832447000599)) (node (lf 12416524455) (lf 1810525) (lf 16241278992) (lf 12416524455)) (node (lf 12685090997) (lf 1908913) (lf 835630) (lf 12685090997)) (node (lf 175930450837552) (lf 3162371) (lf 16242221170) (lf 175930450837552))))) (node (node (node (node (lf 1138823) (lf 598083) (lf 3416479) (lf 868454)) (node (lf 12282159239) (lf 63227623530515) (lf 3359079) (lf 12282159239)) (node (lf 8560118009301034123400) (lf 68725718491165) (lf 1335320) (lf 8560118009301034123400)) (node (lf 1396146674501828646) (lf 1666395641519816786) (lf 102266795671606) (lf 1396146674501828646))) (node (node (lf 11208417415) (lf 56630151012359) (lf 3457327) (lf 11208417415)) (node (lf 14698111115) (lf 1744981) (lf 3482023) (lf 14698111115)) (node (lf 15906218155) (lf 14765719760) (lf 1335324) (lf 15906218155)) (node (lf 8120639543) (lf 136905641320661) (lf 12483076154) (lf 8120639543))) (node (node (lf 13624270987) (lf 1663051) (lf 3375425) (lf 13624270987)) (node (lf 10773348927599370633250) (lf 119311441748119) (lf 3187075) (lf 10773348927599370633250)) (node (lf 11879678120) (lf 1612345848116297766) (lf 12214255651) (lf 11879678120)) (node (lf 103916399648939) (lf 13872528070709319761976) (lf 14362001486) (lf 103916399648939))) (node (node (lf 10403111059) (lf 15906611405) (lf 3277139) (lf 10403111059)) (node (lf 56628540137479) (lf 1794139) (lf 1335312) (lf 56628540137479)) (node (lf 133602945163411) (lf 1941613) (lf 16644333688) (lf 133602945163411)) (node (lf 8389107741) (lf 139104597410012) (lf 138552827412566) (lf 8389107741)))) (node (node (node (lf 1335435) (lf 1745097) (lf 3547567) (lf 16241279082)) (node (lf 963870385950048390) (lf 102157552558725185994768402) (lf 3211625) (lf 963870385950048390)) (node (lf 32438747488267) (lf 139103053766869) (lf 548888) (lf 32438747488267)) (node (lf 101717107957911) (lf 134706483585203) (lf 119858981978166) (lf 101717107957911))) (node (node (lf 22541666230281) (lf 1646665) (lf 3277107) (lf 22541666230281)) (node (lf 981886983751221386) (lf 14832804051) (lf 3473779) (lf 981886983751221386)) (node (lf 26941189349415) (lf 1876069) (lf 639004) (lf 26941189349415)) (node (lf 3825541145) (lf 139104933028053) (lf 133053390143546) (lf 3825541145))) (node (node (lf 1171471) (lf 58829979607051) (lf 3506497) (lf 1171471)) (node (lf 1482921) (lf 118211594469526) (lf 3416479) (lf 1482921)) (node (lf 63225878454323) (lf 66527500755017) (lf 639011) (lf 63225878454323)) (node (lf 103366643761306) (lf 136904835801273) (lf 835662) (lf 103366643761306))) (node (node (lf 14161240211) (lf 12322848423588720623686) (lf 3473751) (lf 14161240211)) (node (lf 3288670247) (lf 12765570287405265141786) (lf 638992) (lf 3288670247)) (node (lf 3825639475) (lf 16980484301) (lf 12482723886) (lf 3825639475)) (node (lf 103916332548268) (lf 1139544861982818492) (lf 14630600794) (lf 103916332548268)))) (node (node (node (lf 1543626759) (lf 1876181) (lf 3178789) (lf 138554706460786)) (node (lf 1269787) (lf 120410819158163) (lf 3359083) (lf 1269787)) (node (lf 94569476931722) (lf 1135028616763703500) (lf 827416) (lf 94569476931722)) (node (lf 101167352135830) (lf 133605831098546) (lf 12214681654) (lf 101167352135830))) (node (node (lf 1138699) (lf 14027399367) (lf 3473719) (lf 1138699)) (node (lf 319523) (lf 16443482325) (lf 3309941) (lf 319523)) (node (lf 1360113478899384334) (lf 958565) (lf 1875996) (lf 1360113478899384334)) (node (lf 136901614297257) (lf 9298262528114529304756) (lf 14362001475) (lf 136901614297257))) (node (node (lf 9597698182) (lf 5436448843) (lf 3227973) (lf 9597698182)) (node (lf 1876149) (lf 14564384981) (lf 3383707) (lf 1876149)) (node (lf 63225610002451) (lf 16712016073) (lf 14630469667) (lf 63225610002451)) (node (lf 4094124077) (lf 136904768684216) (lf 16912449614) (lf 4094124077))) (node (node (lf 12080816274) (lf 1712209) (lf 3391835) (lf 12080816274)) (node (lf 7046832169) (lf 120960977617050) (lf 1875984) (lf 7046832169)) (node (lf 12416622771) (lf 1941713) (lf 14630469678) (lf 12416622771)) (node (lf 1441222253529727024) (lf 8658067577) (lf 1876070) (lf 1441222253529727024)))) (node (node (node (lf 9597689991) (lf 56630151028807) (lf 3326245) (lf 9597689991)) (node (lf 50031738724379) (lf 133605361344659) (lf 3178861) (lf 50031738724379)) (node (lf 4094042157) (lf 14832836817) (lf 16241279000) (lf 4094042157)) (node (lf 3825655861) (lf 68727597867061) (lf 12482797626) (lf 3825655861))) (node (node (lf 2885902347) (lf 15638077641) (lf 3473723) (lf 2885902347)) (node (lf 1368227) (lf 12617996333166656897046) (lf 3424633) (lf 1368227)) (node (lf 3288719401) (lf 2007269) (lf 16643981340) (lf 3288719401)) (node (lf 33539064487979) (lf 13872528070710125199448) (lf 835651) (lf 33539064487979))) (node (node (lf 5570256915) (lf 14832738507) (lf 3440975) (lf 5570256915)) (node (lf 56628003282983) (lf 136903762043081) (lf 3506559) (lf 56628003282983)) (node (lf 133602945179827) (lf 1630362445917470794) (lf 1335402) (lf 133602945179827)) (node (lf 68723570860077) (lf 14020102025498824769596) (lf 14362132566) (lf 68723570860077))) (node (node (lf 47832446984211) (lf 1712329) (lf 3539291) (lf 47832446984211)) (node (lf 15637749927) (lf 51133398294557) (lf 16643981328) (lf 15637749927)) (node (lf 16443187381) (lf 1712305) (lf 868398) (lf 16443187381)) (node (lf 581699) (lf 3187075) (lf 16643981413) (lf 581699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1230dc2990591 0x86230ec1ff040a 0x135c243461f847a 0x1092310c447090f) (w 0x135c22346238982 0x189e03381cc8c4b 0x732228c40f08a1 0x130425f4629812e)) (q (w 0x1082316c44b0c57 0x137c1fa462f89ae 0x104426a83f48c63 0x10ea31ac4bd0c67) (w 0x120420e443b89ae 0x18de10580c708b6 0x122a31ac6350785 0x18ee1a586398816))) (q (q (w 0x108231ec0fd032d 0x6740cb44218c4a 0x190612e861e8c7f 0x72a321c0e30265) (w 0x103c270464582ca 0x36c0cd464787ea 0x192e08881348c93 0x56420b84c70859)) (q (w 0x22c05a4159818e 0x19360d38186885b 0xee2327c1db03ed 0x74c314465182fe) (w 0x194e0bb81688c53 0x4a32ac43b088d 0x104426546578aaa 0x196625384608823)))) (q (q (q (w 0x10d2231c48308c5 0x133c224465b8812 0x197e0fd865d899a 0x1102330c4d708e9) (w 0x133c21e440d881a 0x1036206847c8cc7 0x4a2acc5590025 0x136c1fa46658ad6)) (q (w 0x191e323843889b7 0x199e18a83130431 0x19a618d831d0bb1 0x4dc335c40b084d) (w 0x7bc1f4444d889a 0x35406b833d067e 0x10c626b84308cdb 0x111a316c62d0785))) (q (q (w 0x19c60c5866f8862 0x19ce19e833f07cd 0x4a236c4c108d9 0x129c26e45498a92) (w 0x4dc213c3f5084e 0x10ae207842a8ceb 0x117a33bc473026e 0x69c2f2467988da)) (q (w 0xc4410c467b8b1a 0x19fe26784cc8cfb 0x10ba234c62508d1 0x56e20d815b0802) (w 0x10062ee855501b1 0x10be302856b01b1 0x10160638405083d 0xe4a20fc3a507a9))))) (q (q (q (q (w 0x1240e54555867e 0x2a405a456b839a 0x2fc061819a8d03 0x29405085588d07) (w 0xe941c946858152 0x1a2626784768d0f 0x9f4193468b88d6 0xd5c33382190d1b)) (q (w 0x1a3e1ea83d7075e 0x11ba348c3fb0bc9 0x10d2349c3490c72 0xa242f644358c46) (w 0x7642a046238c12 0x189426a469583b6 0x79c34bc3f503f6 0x16ac0ec85388d33))) (q (q (w 0x14f40ec85ae8d37 0x14a40f385848d3b 0x15162a280128d3f 0x4a341c6830025) (w 0xcfc1c845518aa2 0x2fc07546a18672 0x137e24184de81d7 0x1a8e19d833f07a5)) (q (w 0x71224bc4d7092d 0x7f2352c1e10222 0x11340fe46a78282 0x12b2354c3f30282) (w 0x135c25444ad8982 0x94a356c4470d57 0x1abe17b82fb04be 0x7e2358c101028d)))) (q (q (q (w 0x1ad61ef86b38cba 0x10ca35bc0e30d51 0x5240e546b9899e 0x104620884a88d77) (w 0x12fc1ef840909a1 0x5dc0be81cc8953 0x134632a81c2897f 0x131c1fe46bd83f2)) (q (w 0x31c0028417098f 0x1b0608681130d7f 0x12f2255c4cf0955 0x44409c46c38d56) (w 0x4d421081fa8d8b 0xfcc0a081db0d8f 0xffc1fe80048d93 0xffe1cd838a87fb))) (q (q (w 0x10f4365c4cf0845 0x6940d385208d9b 0x7e432a81c48d9f 0x1b461f981db0cab) (w 0x1b4e2d881110b05 0xbda36ac1a70ad9 0x1340e846d78152 0x103e20784428db3)) (q (w 0xd2a221c39b07bd 0x102c21b46db81c6 0x1b760d381fc8817 0x1af61f981d90d79) (w 0xe6436fc1d307d5 0x19f6187867c8dc3 0x622371c2b50769 0x126a337c1f90cde)))))) (q (q (q (q (q (w 0x10fe21f86e5894e 0x1b9e1f6818107cd 0xed2205c40b0915 0x122e1f683e70302) (w 0x712374c1550385 0x10fe0888363087e 0x10cc375c4cf0931 0x1bbe15882a28ddb)) (q (w 0x1262378c40f0381 0x38c0c346cb8d96 0x1bd615b83ec8de7 0xd1237bc3990785) (w 0xe6c2eb46f9869a 0xb2c11c822a8df7 0x9b41a546fd859e 0x102424c848906ca))) (q (q (w 0x4e42118425080e 0xbea136c3290222 0x130424444078532 0x122631e80ea8813) (w 0x86224cc30b05f1 0xac167463d8616 0xacc10c46ff804e 0x1c0e01582cc8e03)) (q (w 0xbda382c2390595 0x28c05a470784be 0xb5c16d82188e13 0x1c3617182188e17) (w 0x6ea35cc6b908ed 0x1b0c1c5470f819a 0xeda361c39b0786 0x1c461e883d702fe)))) (q (q (q (w 0xf0a389c3090c79 0x6e238ac39b05a6 0x102c0c547178202 0x5dc0dc440b8692) (w 0x1c6e244819a8e33 0x17aa283c5070025 0x62a38ec5cd0636 0x131c22a4435886a)) (q (w 0x1afa22ac20b000a 0xee2263c14b02a6 0x17ca38fc3e50302 0x4a390c5d50636) (w 0xc6c2a840c98192 0x9fc10c47238ab2 0xf4419f87108e4b 0x163c18d858a8e4f))) (q (q (w 0x144418d85148e53 0x1cb60b2819a8e57 0x19a42e483190b8d 0x177418e85cc8cd3) (w 0x154418e86568e5f 0x1cce0b281d08e63 0x86439ac2b507cd 0x178239bc27d06ee)) (q (w 0x13ba39cc5d1063a 0x15d239dc4f1063a 0x14c239ec573063a 0x1cf239fc5d9013e) (w 0x15ca3a0c73b0282 0x15da3a1c4ef0282 0x14223a2c5750632 0x146a3a3c56d034a))))) (q (q (q (q (w 0x1d1c0d2874981c6 0xcb23a3c189031a 0xa64165432d8672 0x1d3615b83908e97) (w 0xfaa268c4d103f5 0x4141ea474f861a 0x1c14167475187a2 0x56e0ad80c68e0b)) (q (w 0xe5a383c70705f5 0xe6c31a475382ca 0x1d5e34484d88eab 0x11523acc3f505d2) (w 0xb2a124c249049a 0x12c129424d85ba 0x7e23adc2f705e6 0xed23aec3f903ce))) (q (q (w 0x7e23afc17b071e 0xdd2316c3fb0c5a 0x2a40e6437584ce 0xa2c14184548ec3) (w 0x1c36170870c8ec7 0x11ea392c27d0e49 0xd94174849b094e 0x13641fa449b8496)) (q (w 0xe1c24184b08ecb 0x5941c9476788fa 0x191e32381888ed3 0x129c26ec4dd07e9) (w 0x74c0e7446188c2 0xfd426f8470894f 0x1dae267876489bf 0x19741f044cd899a)))) (q (q (q (w 0x1dbe1c083d08edb 0x1d72238c48308e1 0x114c21c477188a2 0x1dce0f085288873) (w 0xa616480290595 0xb223bac1e10385 0xc9a3bbc0290456 0x9c075477985ba)) (q (w 0x1df60ca81970ef7 0x6540cb80cf0ef5 0x99c13283268ef7 0x88c26f82bc84cb) (w 0xea40af83928eff 0x115e22b820a8f03 0x71421ec76b0879 0x1e0e0c081cc8ed7))) (q (q (w 0xf9a3c2c2b107a1 0x1a7c1ef4787874a 0x116e22d820a8f13 0xee23c5c1b30a11) (w 0x1e361c8839702f6 0xd523c7c6d503f1 0x1e461a2834b01e6 0x11f23c9c2dd0eed)) (q (w 0x2b417d447d8906 0x11d631284748907 0x70a312c31307cd 0xc3c1f3443d887a) (w 0x1e5616b8776861f 0x16143cbc3ab0c49 0x5943c7479987ee 0xfd43ab82ea8f1f))))))) (q (q (q (q (q (q (w 0x1e6e33383e68eaf 0x1d5a3cec22304dd 0x6cc316479f812e 0x15bc34f878e8f43) (w 0x111c23b82eb013e 0x135426c84d7099e 0xc5429482fd07ea 0xcb6062832c88ef)) (q (w 0xed20b6c0c302d9 0xcfc1db43b5867e 0x5ae061816a876f 0xeca08bc0c1022d) (w 0x30c0b443b3867e 0x133e19f865082d3 0xd6a1dcc33f0771 0x30c329435b8676))) (q (q (w 0x135e19f86e289ab 0x1c7a26cc33f0ebd 0xccc1a94651856e 0xe8619b83a086a7) (w 0xe8a1aac33306a9 0xcd41b643a3866e 0xa3e101828e86db 0x562195c0bd0655)) (q (w 0x2e436041598176 0x92610082488ca7 0x1d8a360c31f0e6d 0x1a8c34746e38406) (w 0x1a661fc86988d1f 0x18a002c4030009 0x105c06340638826 0x104e20c80c68807)))) (q (q (q (w 0x31a20bc41b018d 0x116410540c7883a 0xfd627083f48417 0x18a20ac4c10829) (w 0x1324209406388a6 0x106625d84908827 0x105a20dc4bb08ad 0x12941054417894a)) (q (w 0x1624080048417 0x4a20ec48108b5 0x32c00940bf817e 0x31606280128197) (w 0x4a060c0c10025 0x157400940c38186 0x115e2b1801288a7 0x4a22cc5270025))) (q (q (w 0x157c009445b8ace 0x4e27380128903 0x362005c00b01b1 0x4406c400f801e) (w 0xcc4102832a8023 0xcae15884d881b3 0x193a248c33f0ca1 0x9fc36044a587f2)) (q (w 0x13061fc85848977 0xfec2c144c98cce 0x1386125879c89b3 0x137432c84e78ae6) (w 0x15dc2ba87450a4f 0xfdc2be82770afe 0xc9c2c285830eee 0xad41d583a7056e))))) (q (q (q (q (w 0x15fa2aec32d0722 0x86414985750a4e 0x1e62293c57d0af6 0xdec1e8455f86ee) (w 0x149c2af85830ac7 0xac43a2832704ee 0x15741578293055a 0x149e2bb857b0432)) (q (w 0x139a2aec68908b9 0x27c3ba44e784ee 0x159e19683908abf 0x149c14a83090eb5) (w 0x30a293c57b0432 0x1af2327c00f0016 0x11dc1934651813e 0xc6c2b9447784fa))) (q (q (w 0x11de14084770d83 0x1d740fc86df0b09 0xfd422886d50a52 0x1cde0ec81f88e3f) (w 0x5942b785290366 0x1b041fa84510e3e 0xe4c23b83210a12 0x159c2bb8527065a)) (q (w 0xbac04f852888ef 0x11dc2c1471f85fa 0x198c2af852888ef 0x1dc423f475f8eca) (w 0x6742b9824b05d2 0xc9c29482fd07aa 0x161414086c104fa 0x15ec13e83270cce)))) (q (q (q (w 0x15b23b1c57f0a4e 0x11c415f807d0e36 0x2403580710c62 0x15d43a282a10a12) (w 0xa043b182d105ba 0x149c10984770ace 0xdbc3cd44778aee 0x15ec1fb87638b0a)) (q (w 0x9f426483268eeb 0x132629384770af6 0x1e3e15080710725 0x1dd42c184c905ba) (w 0x84c19684770722 0xc5434644778a4e 0xcb4109857b0f1a 0x4ec0fd44c98a4e))) (q (q (w 0xefc1a687758706 0xfd43198451097a 0xfb40e985730636 0x1e3418a827d06de) (w 0x149c109832d0af6 0x132416885830732 0x18da264c57708ee 0x1d1a1a7c34f06a2)) (q (w 0x18cc3a282cb00f2 0x157c2b781650ada 0x134c2658439081e 0x5241d285850aee) (w 0x11dc264832d072e 0xd440f383de86a3 0x16141cc82fd0a52 0xd4623b84c9074a)))))) (q (q (q (q (q (w 0xc6c2ba846109c1 0xc9c13b85730eee 0x15fc2bb857d06a2 0x93c1b5835e86a3) (w 0x88420e86e3018e 0x3c40d080e70686 0x191c0c682c30506 0x5942b6807d057e)) (q (w 0x15bc37584710872 0x1d7c3b2863107ea 0xb742ba87450a12 0xe5c0a4835105a2) (w 0xcb42a185710af2 0x15dc29382550afa 0x13241d285850afe 0x1dcc1ef40e788ee))) (q (q (w 0x12408b41a185fa 0xee40e681cb01a6 0x1c6a110c6670922 0x7c2127c00900d6) (w 0x49408b4351824a 0x1bc264c1d1039a 0x18cc223455f801a 0x8862bd82208e8f)) (q (w 0x68426586c10c65 0x199c2c282210ade 0xe642bb82130af6 0x11dc073868d071e) (w 0x18a417542218a4e 0x1d94265868907be 0x161414085770c66 0x11440fd462985fa)))) (q (q (q (w 0x1a7c1ef84d30e86 0x16142bb86290636 0x1d0c0fd462985fa 0x198438f831b0ebf) (w 0x78426984cb08a2 0x14a4314856f0342 0x1a342c282810aee 0xe642938221074a)) (q (w 0x68623b80e7071e 0x67436a82c7032d 0x18cc25e83c305ca 0x84c360858305a2) (w 0xe3c1cc85770a4e 0x8860d0847701ce 0xafc03e824f0ad9 0xa84284863108e2))) (q (q (w 0x88416e85750e8a 0xa041c781a105a2 0x11dc293821301ce 0x6861d284c081cf) (w 0x39e23b80e709b2 0xfb40e987a10a11 0xe642bd85830f1a 0x76c0e142218722)) (q (w 0x1d9433180a90ade 0xe943bc85850e7a 0x97419382d10442 0xbcc04b814904c2) (w 0xcb43838391072e 0xbe20e1c30b0426 0xb94193422184a2 0x18a6185868c88ef))))) (q (q (q (q (w 0xb4439e877f0ae5 0xa0414c85750c52 0x149c073857d0386 0x1d8a0e1c4d901cf) (w 0x70c0d0857b07f2 0x9d2073c52701ce 0xabc3a641a18cf2 0xe4c15883968387)) (q (w 0x18a63a381fc8a4f 0x45a346c06b0541 0x118413846d58ad6 0x1c7e140839488c3) (w 0x2ba3a6c08b0599 0x52431f40af8012 0x1d8e10982e48c7f 0xfb41cc81d30c59))) (q (q (w 0x6cc3ae85288ee7 0x1e6607d81948eff 0x117a3cec25d05e5 0x9223d1c387095a) (w 0x139c2bf4249851a 0xc6c2be87770aea 0x1e2c0fc47a58ae6 0x1a7c1ef84d308a2)) (q (w 0x161407385810736 0x8642c182fd0626 0x11f424644d38af6 0x92c111834505d2) (w 0x15fc2b98329091b 0x1d1c3ae478b8512 0x1e2c3c985748f4f 0x39c2c083d1069a)))) (q (q (q (w 0xc242bb82af05fa 0x86415b82b30afa 0x7e23c5c4d30af6 0x1e4c3a247a98e8e) (w 0xc2415784d30f16 0x9d2269c57b0432 0x197c1ef47458cb2 0x197e1cd830303ce)) (q (w 0xf0a3aac1b30ea9 0xe6c18181e70952 0x1e2e0e987a88953 0x107424947ab87d6) (w 0x1ebe25583868f5b 0x14a23d5c7ab0b09 0x142416981b30952 0x139c33c82bc8953))) (q (q (w 0xc9c2bf857d0446 0xa242b9850905a6 0x15d4140877689cf 0x39c2c084d309ce) (w 0x1ec61ec869e89cf 0xe641c383290afd 0x74c3d8858507d6 0x1d9422384ab03f2)) (q (w 0x14240d9857d0c66 0x39c2c084d309ce 0xd7c372846e89cf 0x92c1118329057a) (w 0x15f42b987b18512 0x16141f383670afe 0x39c2c084d30952 0xb5c2ba82b505a2)))))))) (q (q (q (q (q (q (q (w 0x12a62bd821909ce 0x139e0d987550f55 0x1dda254c4a90b05 0x2a417c47558522) (w 0x1d1e3a3877e8f57 0xb2c01480670a89 0xa4417982f70096 0x1516269875a8097)) (q (w 0xac428482d309cd 0x16042bd82190a8a 0x15d22a2c4d301ce 0x15ec10c85450096) (w 0x12a42bb858309a6 0x16143c5874e8a8b 0xad428481b30e8e 0x86425485770a8a))) (q (q (w 0x15da254c5830af6 0x12c39e45458d82 0xb5c39e404b8a8a 0x15ec10c84a90096) (w 0xe6c2c2404b89a6 0x1b060f387a08953 0x15d422e82890f5d 0xe6415887930f4a)) (q (w 0xdec2be83d10652 0xb840738581064e 0x12c269857b0432 0x1e1222ec57f0aee) (w 0x1dfe3ad874786f6 0x134c22e82e1064e 0x12e2bd82190096 0x1176123809705f1)))) (q (q (q (w 0x93a269c3af07cd 0x19fc3c4424f80e2 0x6041da47858eca 0x1e2e25684788f13) (w 0xb3a3b3c76705d1 0x92c3ac47a1804a 0xf9c3c483ec8eb3 0x86c14082c88f13)) (q (w 0x1ece20284a28f4b 0x1cd63c482b30e69 0xb34164806b0549 0xb0c00b82748f6b) (w 0xa4c1c84017844a 0xeb41c942258756 0x1ee614083908f6f 0xe241c38061051d))) (q (q (w 0xa3e20c84a080c3 0x45a20cc4050929 0x1dea3ddc1d103da 0x5aa3bdc3b9099e) (w 0x1ef60e881cf02f2 0x6223dfc2290431 0x5240b2856d0352 0x1f0e22381fc8f83)) (q (w 0x1f1617c806f0545 0x7e23e3c2230579 0x160c28481b30d3e 0x157a3e4c3f508a2) (w 0x1f2e151855f80e2 0xc9c13f827d0095 0x83c11b87b48f9b 0x83410783168f9f))))) (q (q (q (q (w 0x122e1b7848a8fa3 0x1bc3e9c25305f1 0x1f563ad82a3001a 0x139c0d983990c69) (w 0x160c3e682d10a12 0x129c0fc44e78b02 0x14241b281b30212 0x27c2be856f0652)) (q (w 0x1bac22882ed012e 0x18c43b283f508fa 0x14a417e85830496 0x1f24273830d0aee) (w 0x652253c57f0b02 0x1b840fc44e782ca 0x11440d986e18c6a 0xb443e4858307ea))) (q (q (w 0xe823ebc7cd0a12 0x15fc25a87590506 0x3dc0a18175082e 0x18d41e381fd03f2) (w 0x142427482d30366 0xe141ec85430af2 0x114426d862b05fa 0x15dc253858307ea)) (q (w 0x50e3e487d7061a 0xb2c1cb80790f81 0x15fc19687590502 0x6cc0fc81d90ade) (w 0xc8417e85830a12 0x15d418685770a52 0x114426d865b0286 0x1f2425387d707ea)))) (q (q (q (w 0x5d611482cc8287 0x5b2141c36f07cd 0xe860cd819902ee 0xb6616f82d90431) (w 0x187a253c2b70e21 0x1c42274c2b304c6 0xbca2b7c20f06ae 0x76c0fd461f8f8a)) (q (w 0xec40da83d28f83 0xec40f583ea8f8b 0x73c036816a8f93 0x8fc38847d78396) (w 0x15ec2b74711841e 0x15dc3e6830b0096 0xc343e647d98286 0xe1a3ecc5770fb2))) (q (q (w 0x1be23edc4db095a 0x15f41c182230652 0x102429486990276 0x1be62c2857f09b6) (w 0x1be23eec2810e0d 0xb8430f864104c2 0x15dc2bd870d0616 0x50c3ec82dd0aea)) (q (w 0x74c3ba46f98b02 0x9841f383ed0792 0x111c37c861f0c82 0xb8416e830b0c66) (w 0x15ec2bb87d90e1a 0x6041db46418286 0x1dd60db83d68df3 0x12a3ecc123028d)))))) (q (q (q (q (q (w 0x1de23efc20f0426 0x15d23f0c25d04be 0x1f8e10d82230f6a 0x1f8c1a2834d0e4d) (w 0x15f419484db0812 0x19042bf858105ce 0xc9a3f2c7df0286 0xa3c1b647e784ee)) (q (w 0x8d412d811d0f22 0x9bc1a2835f06ca 0x1d9423184090dd6 0xca43f1863109b6) (w 0x1f7c3f283d90afa 0xeec2bc857f0496 0x160432082e70286 0x9261428248851f))) (q (q (w 0x137c3e3c2890f8d 0x27417f845489bf 0xbbc03d821d0a52 0x11f400b82bf057a) (w 0x1d64318846308e2 0x1424144857f0496 0x1c3416e82550aea 0x1604320828f05a2)) (q (w 0x150c2b885790af6 0xa7c1cb40178286 0xa3e09683ea843b 0x99e133826105e5) (w 0xb6214fc3110f0d 0x7322a1c29904ce 0x150c14f457982ca 0x1ee43ac429f85b2)))) (q (q (q (w 0xfa22a1c57f065a 0xdbc3c3464186e2 0x1e3c1c847b98432 0x16143d385288f1f) (w 0x39c17183d5033a 0x1e12294c143002e 0x14a62c285290732 0x1f323c2c1650ef9)) (q (w 0x14a417e80e705c6 0x1d32294c143002e 0x15da3a6c3d10476 0x8fc193830d0a86) (w 0xb8c29483a507a2 0xbf40a1801701ce 0xe941e8823f064e 0x5c07382e30a52))) (q (q (w 0xac410c40178286 0x8fe1ac80ea8287 0xe1c1c681710745 0x19f426982188a53) (w 0x5660b781588a87 0xb2a0b7c25f0e01 0xcb43c7425f853a 0x1f3619681c28f4f)) (q (w 0x19ba14bc29705ed 0xab415247df82aa 0x12c623884b08fc7 0x1e26109836f0f11) (w 0x18b23f2c289057d 0x1a2c16247e98736 0x10340e247eb85d2 0xb74185861e881b))))) (q (q (q (q (w 0x5c2b947ed8e1a 0x1fbe0a48194802f 0xf423f8c3e307a1 0x5a274c3e709d2) (w 0xe041f347f387f2 0x15ec39283af0626 0x15ec39283af07a2 0xe643d7846a8feb)) (q (w 0x15fc1f387c70652 0x1604144836f0afa 0xb7419080e70aea 0x16142bd82e30e1a) (w 0x5c26c82d10fe6 0x6e23d7c5770ae6 0xa242ba82cb0116 0xca408087670502))) (q (q (w 0xec41f185810706 0xf441258399074a 0x1a3c1ab857d0afe 0xc9c2bd866705fa) (w 0x15cc3f985850f5e 0x15ce00b84d90aee 0x1fcc2c2857b0975 0x1fcc3fa85848f5f)) (q (w 0x13642b987af8f5e 0xf241f34573802e 0x1fd6156875a8fe7 0xa8a3fbc36f0432) (w 0x2a417b81d100e2 0xe0c094811703de 0xfb41f383b10792 0x39c30f826104a2)))) (q (q (q (w 0xb8c38682dd05c2 0xfe42c2830d0af6 0x1cd23fcc0170ae6 0xc342bd80e70fee) (w 0x5c3fc84d88fef 0xb8412e861e8ff3 0x39c3fb870d05ba 0x161418687f9047a)) (q (w 0x15cc00b857b07f2 0xc9c18684c08af7 0x1ebc2bd8573002e 0xeda00bc01709b2) (w 0xbaa260c3d3056a 0x6cc2cd44d9813e 0x1ebe02480c08ae7 0x100a3fbc1e70b39))) (q (q (w 0x31a3fcc13d027e 0x14aa3fdc13d027e 0xe423fbc3150fee 0xa8215ac2b5055a) (w 0x5e41f547fd855a 0x18f6159863c8fff 0x200617c806f05e5 0x1f1a346c2ad0d19)) (q (w 0xaf20d0c2230342 0xfb2401c2ef0d16 0xe4a095c1290256 0x72a402c1610752) (w 0xbda403c1cf00da 0xacc17b467d8cfa 0xd9c13448098432 0x129e25383d09017))))))) (q (q (q (q (q (q (w 0x19ba406c42b0269 0x7c2337c3f3034a 0x2046094880f82f2 0x7f2337c1d90cdd) (w 0x1f8c16648138ce2 0x205e03480c2902b 0xe5c1c8817b02d1 0x206e1b583dc9033)) (q (w 0x1bf2338c67103f1 0xa641cb481d8536 0xe440bd8396903f 0x5a41cb48218532) (w 0x2022411c2991042 0xb3c16587070472 0x20263838808904b 0x19c61f986cf0ce1))) (q (q (w 0x712409c1a51025 0x7640fd48278d9a 0xd8e36583629053 0x141e28980830a0d) (w 0x65a365c3ff0bcd 0x3ac06780fd02da 0x37c35f482b8742 0x1a8c30046bf81ca)) (q (w 0x20be255838a905b 0x61a418c42b0265 0x1084099483382aa 0x90411d82cc8843) (w 0x1d440be81b8906b 0xf9437c483787aa 0x20ac01183a08df3 0x1b2608886c89057)))) (q (q (q (w 0x195a3e0c1410f81 0x73241cc0870102 0xabc17c47bb8f76 0x120e241883b8546) (w 0x20f6003800d011d 0x1fba41fc8390169 0x103c09981c101b6 0x21c40b47ef8856)) (q (w 0x702420c199032a 0xfb20a5c14b03ba 0xe6c2fa41dd86e6 0x55433743738be2) (w 0xe94312878e8cdf 0x210e19485ee8c4b 0x1da2422c3290711 0x88c1394847874a))) (q (q (w 0x109e21381389093 0xf522bdc6f30af5 0x1bce1c987510e32 0xfd238cc0a9039d) (w 0x212e0ed86f18de2 0x17f4007800b08ad 0x213605481d088af 0x213e17882af0549)) (q (w 0xfb41f482b70769 0xe4c29384ce90a3 0x214e0be81ca899f 0xa823ebc1ed0fad) (w 0x1bd41da4855855e 0xa3e14783e6876b 0xeca37ac17710a5 0x92c13743b3876a))))) (q (q (q (q (w 0x1bfc0158814876b 0x215e3a881b890a7 0xba410d874508f5 0x216604586828e8b) (w 0x2d242dc2610e15 0x5ac0e6485d804a 0x2176044885c90bf 0x174a42fc4bf10bd)) (q (w 0xe6c27e46fb8df6 0xe6c2f848618a02 0x21961d283e890c7 0x1c7a433c1eb0395) (w 0xd5c1c1471f8732 0xc6c125846090d3 0x21ae1ad838288c3 0xf4a436c725064d))) (q (q (w 0x21be1d883f102fa 0x8aa438c24b05d9 0x21ce15287b50012 0x10ec09a80390389) (w 0xd8201cc1110c5e 0xbc31b48758222 0x18ec26e402f8062 0x1c40b640318652)) (q (w 0x28c05380be8c6f 0x104620883dc8c77 0xbd6185825105e9 0x21de164823b0eed) (w 0x6640ca806902d9 0x1f94258838c90f3 0x28434144b18512 0x21ee045842d014a)))) (q (q (q (w 0x21f6164823b07ad 0x1ca42c682db0c79 0x19a243fc593063a 0xb1c34648818576) (w 0x1be615b86f88d1b 0xdd2427c06f109d 0x22c41c4375867a 0xc3e1d5830e9073)) (q (w 0x110a327c0110c9d 0xc643f2444387ee 0x138618d84e08fcb 0x1f1a3e7c23d0f9d) (w 0x8442b747c78636 0x20fe216883e8adf 0x1e3243ec2df10f9 0xc6c26f478d8d42))) (q (q (w 0x126e18d849a89bf 0x1ad232fc3f70cbd 0xc6440146b587f2 0x1fae18c87ea9007) (w 0xd3a35fc0b70d7d 0xb843f6434f8666 0x123618e848c8fdb 0x1d623e0c3f90f81)) (q (w 0xc740d047598636 0x212e1fc884a8343 0xe4a3d8c31d0f61 0x1e82441c5270772) (w 0x79c35a47a18042 0xd1a443c5b3110b 0x1c05748898652 0xd22445c0b5015f)))))) (q (q (q (q (q (w 0x1b40b643498446 0x5b400480ea911b 0x175c111860c82db 0x224611582cc911f) (w 0x2232449c06f072d 0x223605a819702f6 0x2c007801108b5 0xe6c2f3445b8c02)) (q (w 0x92c1b248958bc6 0x22660b284ce912f 0x226e0b2832d1105 0x190244ec289070d) (w 0x139a1d9c3710766 0x1812320c78501f6 0x227e30085fd0736 0x2c00780110189))) (q (q (w 0x57432748a18672 0x229600880be9147 0x1112453c2b1076d 0xe6c2cd4445882e) (w 0xa641c848a98b32 0x22b614c80289157 0x5942738027032d 0x3a44518196915f)) (q (w 0x213c1f54027804e 0x8e438048b18656 0x66211cc2cb059e 0xeda380c0230042) (w 0x7421dbc16502ba 0x12ac1c4406780ce 0x1236144848c9167 0x13361fb84cd0885)))) (q (q (q (w 0x132c175871f07bd 0x1c7e318863308fa 0xe2245ac08d0331 0x7ac0e644118822) (w 0x1e0e3c18768916f 0x22e6024804d080d 0x22ee0f386cf0d69 0x14840fd865d0885)) (q (w 0x142425381e70282 0xfcc17e823b09c6 0x1c2c18482190a06 0xc3429185190616) (w 0x144c39582990a3e 0x22ea32ec511063a 0x142c2b785210736 0x147c32e82cd0116))) (q (q (w 0xc2410c85030532 0xc2c385830d0a46 0xc7428985190e56 0x221232ec2fd0a22) (w 0xf441eb8399033a 0x19c407185089177 0x146c28588bb03ce 0xb2c11d80790116)) (q (w 0x1c2c291865d0592 0xc3428985030432 0x1cac18e83090616 0x197617e85190a22) (w 0x141e15d80890a0d 0x19c6008800b0181 0x44007800b0aa1 0x38c2c548bb8b9a))))) (q (q (q (q (w 0xd8c32548bd8b9e 0xc7c1f343638222 0xebc39248bf87a2 0x22fe1c188bf067e) (w 0x38c43a86ed030d 0x1eb2376c1550652 0x3dc1aa82590556 0xd941c683890466)) (q (w 0x1bb409983470696 0x18e433583290222 0x10cc25584370dca 0x10ce0718155030e) (w 0x102a376c0510ba5 0x3c009440b81c6 0x117e32d845e8f5b 0x3c008800b08a5))) (q (q (w 0x4422b48c18bee 0x39406f865288af 0x20c641883f481cb 0x230e2cd80e30c15) (w 0x209204cc0990d7d 0x90430d48258532 0x8f430d48c58476 0x5bc43b461b846e)) (q (w 0xa6417b8407118a 0x7de21081f6880f 0x632462c0270331 0x5cc063418d82a6) (w 0xf42063c33701e2 0x181a078c33f0676 0x9cc13882230496 0x12941fc876c82e7)))) (q (q (q (w 0x18a60d386288edb 0xbb2387c0d30e1d 0x11c341440d881a 0xd4e06e8352918f) (w 0xd92464c6e506c1 0x10ec24b81c508ba 0x232e0d2851288bb 0x23361cb85270541)) (q (w 0x1c32467c2fd064d 0xaac1d148d186de 0xe8e1d283ea8557 0xd52469c1550879) (w 0x23561a3834b0466 0x13c246bc4210949 0x36443a48d98282 0x14201848506d6))) (q (q (w 0x52c0aa815307fa 0x10ec24b80390382 0x235c22380e101ba 0xe608881db094a) (w 0xe206cc8cb11ad 0x236406c80e31196 0x176c2db85e10222 0x179c2ba858d0aa6)) (q (w 0x44437840398b46 0xe24155838c81b3 0x386085813281bb 0x7da085c07102d1) (w 0xfec2f0811111b2 0x764298414b81c6 0x19ec2ef814b02a7 0x168c2c685750bca))))))))) (q (q (q (q (q (q (q (q (w 0x5a6465858c8297 0x1a1a0fbc0e30bbd 0x61a155c149065a 0x111c21882ab03ee) (w 0x168c0a9816903ea 0x52c46c80390b1a 0x7dc41940398aea 0x23640fa84470862)) (q (w 0x232c0a9858d0aea 0x16342d180390bc6 0x52e26781968073 0x5a60da81b70801) (w 0x5620fbc1110381 0x1760e281c100ba 0x1eda0acc3290719 0x1ecc1b642ab82be))) (q (q (w 0x133e12c836c890b 0x235233dc1530d2d 0x652378c405092a 0x1a3a0bcc17902fa) (w 0xdbc1b8870d02d2 0xcb431241698bba 0x1ece02884f08c4b 0x23640ed83f90d8e)) (q (w 0x171c2ba85e10222 0x168a465c5a30bce 0x19ee2f283fb0cf6 0x103c0a9873f0389) (w 0x178c1948365093a 0x1784312824b0222 0xe40b485c70bbe 0x15d42d185d91196)))) (q (q (q (w 0x23642ba46258cf6 0x19ea312c6250e7f 0x12741b2467b8e7e 0x187c1e682470fde) (w 0x178c1d7832910da 0x1e1c1f3811103a6 0x15d42ef85e107da 0xe42d185dd02d2)) (q (w 0x232c312867b061a 0x1ecc0a986c6893b 0xdec1e4832682a7 0x4ec0b488bf07ce) (w 0x1894186867b093a 0x54a0b4c8cb0072 0x15d42e385e10222 0x1d040b485a307e6))) (q (q (w 0x209c325415382d2 0xe6c2a041698222 0x14409a449d8a7a 0x187e0a086dc8b47) (w 0xd460e6835103a1 0x7a20a2c14503f9 0x79c29741e9888a 0x189611186da888b)) (q (w 0xeda260c4c107ad 0x111c353467b856e 0x69427146db8c66 0x15cc28546dd89d6) (w 0x3c33845738d9e 0x1cfe1d2878e8ce3 0x72a33ac0e30ce9 0x17f422b46d58daa))))) (q (q (q (q (w 0x1ece02886c688af 0x17c1fe47ef8282 0x14c13582ed05d2 0x52421e405f80aa) (w 0x172404f852e84d7 0x1fce1b787f2887b 0x7f406d819d0331 0x228c45b4827826e)) (q (w 0x443d648b7801e 0xebc1ea47ad8016 0x1b4e3698610917f 0x1752465c2230695) (w 0x222246bc58b034e 0x10cc2d848d981c6 0x17142ff86110c2a 0x16c4088861091b7))) (q (q (w 0x6060c0839291bb 0x237e2d0864b0ba1 0x44007800b0ab1 0x13dc3d640118bd6) (w 0x172402884f28ab3 0x5e60bc88788f5b 0x179c2f2889507bd 0x23863278686912b)) (q (w 0x664167802b0df9 0x16cc088861291c7 0x193c005871a91cb 0x3c00588a491cf) (w 0x1df40b68878801f 0x29c350882482db 0x1442ea48798532 0x1bb427e48a589fe)))) (q (q (q (w 0x101e19d84068ddb 0x2122063c0b7018d 0xc6c1da4849863a 0x189e0348626876b) (w 0x1c423c1c15d0f05 0x34c1d947118422 0x121619a84848767 0x131a0b9c31902e5)) (q (w 0x33c44d44c78176 0x17e18d805e9137 0x1c42438c31b10e1 0x76c3b6423d847a) (w 0x187e1fd861e8e23 0x18a218cc3190961 0x11c24144b187f6 0x21c04080c08c53))) (q (q (w 0xabc10987d28edb 0x21ea3e9c6af0546 0x22c05980a910a6 0x1e84012881490a7) (w 0x205615883e68f43 0x18de0cb863711c5 0xc9a314c00d0c51 0xbf43f3487b861a)) (q (w 0xc66194831891c7 0x17b2474c09f0a81 0xb0c3f288eb8446 0x14e404f85ec91db) (w 0x23c60b180c291df 0x23ce2ef82d30a35 0xf841ee83030939 0x10421f0c3dd10c6)))))) (q (q (q (q (q (w 0x1df2208c39b0652 0x74c21f449d8f32 0xcb43c18882887f 0x1224396478382ca) (w 0x2943c1448982ca 0x23341f282f88f33 0x744196804d0ed2 0x7b445b4863839a)) (q (w 0x59443148f5839e 0x23d408a88b690c7 0x218e0068862916f 0x73408481d30d8d) (w 0x58c06046c783a2 0x116247ac1cf039a 0x7ea22cc0a50142 0x20e434144218842))) (q (q (w 0xa4c1ca48398146 0x8760b3821c91ef 0x224247cc2230ba5 0x2246152820f055a) (w 0x182247dc28902b1 0x23e63f282c311f2 0x512448c8910df9 0x93c1cb41458362)) (q (w 0x111c37041b182ce 0x3424146e18c66 0x120e38c88f5009a 0x1ffa47ac0c30f75) (w 0x22e443147ff82f6 0x218e0b287330f76 0x20e247ec0470169 0x224a41cc2bb014e)))) (q (q (q (w 0xca444b489380da 0x1e0e431878291ff 0xfaa268c3f309a1 0x1ce2431c28f03de) (w 0x111c21d81c50222 0x16840ec87431052 0x1cf40a9831d0a5e 0x2406054809707e6)) (q (w 0xbc414880f110d9 0x240404682dd0596 0x1de2481c6691203 0x1cb442782a50e8e) (w 0xb2c166802b015e 0x2404481808d05ba 0x18bc46f49018012 0xc740a086a7088e))) (q (q (w 0x54c0ce873d0e76 0x21c05a804f0e02 0x7da481c90107e6 0x111c0cd843b0292) (w 0xfcc21081fb01b6 0x1c3e949058222 0x8c39689078012 0x24040438909816a)) (q (w 0x1f8424c49039206 0x3c414882290432 0x23416e82cb059a 0x19a424cc9011206) (w 0xb34012883e8fc3 0x22043f0808d05ba 0x126600389010932 0x1ce439e87411209))))) (q (q (q (q (w 0xc7429785a103b2 0x24223f0c08702a6 0x1f8604387e10152 0x1a540a5814909a1) (w 0xca422e84468297 0x14fc30a81d91052 0x226445744d187e6 0x210438781ee9103)) (q (w 0x18f41dc826707da 0x1bfc16b82db0e16 0x208445587530d42 0x12640038299115a) (w 0xa443df42678fc2 0xee63858029059a 0x18da410c1e70fd1 0x1a5420846378376))) (q (q (w 0x143428f851d0a46 0x1af429e441187e6 0x1af42a048998b5e 0xfcc44c86c30b66) (w 0x6cc208851a8d7b 0x50426844118d7a 0x182c30886d30b06 0x13f2268c4ff0b62)) (q (w 0x183c30b86ed0d92 0x14413646bd8b5e 0x16cc30985d70a02 0x76c0f3852c84db) (w 0x9b635e826d0fd2 0x16042c2869f0fd1 0x183408886d08d7b 0x1af413685ab0c0e)))) (q (q (q (w 0x10440a48197033a 0x21ac3c4836709a2 0x34c06b81470772 0xc9416882db0c6e) (w 0xa04166809705e2 0x3a437f802b085a 0x241d0882b01b6 0xcb4133808d0932)) (q (w 0x9841c142678fc2 0x6ec17c810504a6 0x1ac425f8321064a 0x217438082cd0e1e) (w 0x1c13380a9016a 0x99e3f0808d0932 0xa4c3df42f18cd2 0xee63858029059a))) (q (q (w 0xbc413380af0859 0x17b418d85ce8823 0x1b0e00487a08c6f 0x1c3c07483ad0015) (w 0x22bc39687691102 0xbc404684990822 0x17bc43a85a4875b 0x4dc1e3831b0682)) (q (w 0x18bc24b862b11be 0xfcc0fe84470896 0xf1e18d84f28683 0x18be0a084978e86) (w 0x4141c183670682 0x83407388e70d62 0x67402786370e42 0x1c04387815f0e5a))))))) (q (q (q (q (q (q (w 0x66c01282cd05a2 0x9f419683ad0046 0x99c24c808d0772 0xc6c1b9415f85e2) (w 0x1ab41ff43738df6 0x13cc2fa85f10d4e 0x1d0c32f43ad87e6 0xc6c2e985d70a5e)) (q (w 0xa414088b1075a 0x1c841f9870b0096 0x1a9c24b404b8292 0xf0c262845103fa) (w 0xdbc16883730d7a 0x9f415283830052 0xb4114804b0426 0x193c08281030202))) (q (q (w 0x1c3c0ce815d0392 0x104442988410336 0x57c3618721085a 0x2400383f30e3a) (w 0xbc404682670932 0xb634a81f68053 0xb02025c8870a59 0x6cc16981fd08d2)) (q (w 0x1a5435a410387e6 0xeac47b404b8096 0x99e333832682bf 0x59e0b3829d072d) (w 0x91214ec83b05f5 0x94417942c18066 0x12e0d9804a84a3 0x1cc214bc0a3052d)))) (q (q (q (w 0xbc6400829d014e 0x175217dc31d0a21 0xf0e2f283ad863a 0x2d417c829b118d) (w 0xa6e04588390dfa 0x1cc402b80810e11 0x182434d87e887ff 0xd0c22e44118c1a)) (q (w 0x20a408884470842 0x14bc2d0810303b2 0x1e42e785d50a22 0x11c0a980b5063a) (w 0x1cc405382f90f06 0xa04156824f0faa 0x19a401483f30eb6 0x40e39e87390e82))) (q (q (w 0x40e081820d0ec5 0x1c341ff80a70441 0x19a401483210206 0x79c31641038e5e) (w 0x14bc1cd86c08443 0x174c2eb85d50a22 0x10821ffc153063a 0xe7c1b586d10132)) (q (w 0x12c0f387110222 0x175429785a10366 0x172c2da85cf0bae 0xdc3cc8153063a) (w 0xa41f9821d0e62 0x1974334830d05fa 0x40c3a0832d064e 0xeb201bc73d0e72))))) (q (q (q (q (w 0x12e1ff815305a6 0x174c2eb84430ba9 0x112433f8895063a 0x2a424181d303f6) (w 0xa41f980370096 0x1974334830d05fa 0xde0818741064e 0xd5c12287750065)) (q (w 0xc2c1848219006e 0x8b43348103064e 0xbea019c0290e5e 0x174a01bc1530096) (w 0x1792025c5cf02b2 0x12c18e85e30d96 0x5240fd84470d56 0xdc24181d103a6))) (q (q (w 0xf441f382f1009a 0xa041588295014e 0xa5c39c875b0e62 0xfcc3a0837b06ee) (w 0x1c94184832504fa 0x19a4014872f0066 0x12e042881c8067 0x4b41c1823b0455)) (q (w 0xc844078811059a 0x1c6438d829b061a 0x10b434180451056 0x1bf441c804b0532) (w 0x12e01980290116 0x11c020880b0681 0xc6c2d24041809e 0x25c0a580998b42)))) (q (q (q (w 0xa0c3178041085a 0x1c8c448876901ce 0xcb438d824f0656 0x18dc014808b0dfa) (w 0x1c7438582db05a2 0x1c84193872b0366 0x10602580330ef2 0x29e2fa831b0bad)) (q (w 0x172429786510b41 0x18bc0ec87b28207 0x15dc27985330222 0x40c18d85ef0b4a) (w 0x8ec1e887210366 0xc8439582cd0456 0x5244488489071e 0x1bf41f9871b049e))) (q (q (w 0x12c01980290116 0xa6c38e40418082 0x22c166870b063e 0x10413f827d0456) (w 0x1d6a014c0290066 0xf1c277403384a2 0x14bc18d85328083 0x40e1f987de8097)) (q (w 0x52e1f986b307b9 0x1de40acc79d0eb5 0x180410c423b8532 0x161a128c2dd05b6) (w 0x1044305429b8d92 0x236c071826c85e3 0xbee35e858284db 0x165c275829b0ad9)))))) (q (q (q (q (q (w 0x15b402880290b3a 0xa6e014858b09d6 0x1b3c178826d0d79 0x1b02136c4d10536) (w 0x166c295850b1152 0x183214dc0290b3a 0xbc630485391042 0x2184280822109c9)) (q (w 0x13fa178c2f10d6e 0xbec178860b0d6e 0x2d4027829b0d9e 0x9b40548707058e) (w 0x9b6168870b0f12 0x35419e814710d5 0x20620a3c26d01a2 0x202405480a3065a))) (q (q (w 0xa40a382990d42 0x29c1b982208147 0xb5c168848b028f 0x1ca4367804b0e42) (w 0x28c38e870b0052 0xa6e071864c84db 0x39c31b82f18292 0xe64218832d0726)) (q (w 0x79c3ae862d088e 0x12c0148729014e 0xdbc3b9828285f7 0x1b3c385826d05f6) (w 0x28c394871d0e42 0x162a051c2d10052 0x14da136c02910fe 0x886302889f0442)))) (q (q (q (w 0xcae18682d10c7a 0xcac14c86a10c79 0xc2c128865d0352 0xc6c2f7432b85ae) (w 0x12c17d81468683 0x6a4168871d0cce 0x9b432e832b0e42 0xd042e840a38146)) (q (w 0x9b601485728353 0x1ad217dc0a3064d 0x14dc45581e7113e 0x86419c833f0c0a) (w 0xbec17e830b0612 0x19cc133432b84da 0xcae051832b061a 0x151431b82f10725))) (q (q (w 0x10c40148729065a 0x1ad4223839906e6 0x69c02581e70eba 0x29c39080290e52) (w 0xcac38e80a304ce 0x1d6a051c2fb05fa 0x11da178c213052a 0x28c39786690e26)) (q (w 0xcae18e85d685f7 0xc9c17d82130fe9 0x28c39786690e26 0xbee16985108147) (w 0x32e06180cb1105 0xd0601485730eb9 0x32a12fc08304bd 0x79c1f040c5818a))))) (q (q (q (q (w 0x221427240cb87e6 0x3121cfc8610a02 0xca437640c584be 0xeb607186b70696) (w 0xc6e2e9831b0be1 0x84410680890771 0x1fbc21e81c48773 0x2620e2c1d90222)) (q (w 0x10ec05a81c5014a 0x204c027844700f2 0x38c35b86a70282 0x1ca41f981a90a8a) (w 0xee4391804b0052 0x10433482db04be 0x1a9c31083ac8133 0x1ca41f981a90a8a))) (q (q (w 0x86c1d6c0410052 0x1cac31b80990f6a 0x83c33482db04da 0x12a42c040998146) (w 0xee602886b684db 0x14ba195c32b0bcd 0x174a1e3c531063a 0x16821eec5e3063a)) (q (w 0x1e321f0c039063a 0xffe1078299065a 0x104629786fb1109 0xe6c13683b90c11) (w 0x1a7c1dc853884db 0xe7c13686b503ce 0x14ac454888484db 0x15cc208826d0052)))) (q (q (q (w 0xee4306426d8052 0x175c014859d0b0a 0xa42b9839f04da 0x21ec19383ff05fa) (w 0x9b6051809905b6 0x160c30588a50d6d 0x9b427f80290b36 0x61a136c0290ae6)) (q (w 0xe7e014858b117a 0x1442c686b70bbd 0xe4c0a4839f063a 0xe7e014832d0e7a) (w 0x15cc35a83b98732 0x10c40f3873b0052 0xf1c1958341088e 0xb441dc862c87ff))) (q (q (w 0x15cc1ff82fd064e 0x79c39d83c30052 0xcac1a084470862 0x233a1dcc26d078e) (w 0xf743f4844305a2 0xd04224867f0772 0xa42b9832b03ce 0xee613683c70786)) (q (w 0x10c431586f7073d 0x1cf435384470896 0x21ec16887d507e6 0xf0c39d83b9061a) (w 0x264107820d04da 0x26601480a30ae6 0x6e40bb832d0725 0x1ad41cc83d50ea2)))))))) (q (q (q (q (q (q (q (w 0x69416e877905fa 0x29c394866903ce 0x264014804b0e56 0x22e438c88188147) (w 0x33406481f1065a 0x21f41e883a90372 0x22b412f879310ee 0x32619080290532)) (q (w 0xf440ce83990d69 0x8640f3835707ae 0x3c406483c70656 0xbf4190830b0612) (w 0x2a435283e08193 0x1b1a0f8c029012e 0xfcc2e3803900a2 0xba136c73b0052))) (q (q (w 0x1f4049809500ea 0xc742da854f0b16 0xc1419a836b04da 0xe641c786b50296) (w 0x1cf439d8029073e 0x112c20a84470862 0xf1c0f3874103f6 0xc742c5402f87e6)) (q (w 0x144a03ac0290b1a 0x2022049c511063a 0x1cbc39e81f1005e 0x1d74223843b05a2) (w 0xf1c03a8093034a 0x1c3417182550e72 0x1de4193872f0656 0xbe04c80a30192)))) (q (q (q (w 0x35c06881b90d45 0x28e1ab8666812b 0x25419080c987a2 0x1e1a0a5c3a50052) (w 0x2540a5832711a2 0xbe01780290132 0xd14157821b0f69 0x6a431b87930652)) (q (w 0x19a4253834d0636 0x1d7422384870e3a 0x12c19080a70fa2 0x19740148729034a) (w 0x86c1d686368297 0x6940a583130f6a 0xc8401487290cd2 0x15bc389414b8cba))) (q (q (w 0xc840a5830d012a 0x52e01780990052 0xc7403e866f0b41 0x7c603a80290072) (w 0x9b605487cb05ed 0x24c1ee82e103e2 0x1de41938669078e 0xbe01780990296)) (q (w 0x86404cc2af0eed 0x98c18f871d0cd2 0x52e017827f005e 0xd4a131c2930eed) (w 0x107435486b70926 0xda416a85b90f5a 0x51c32f83c1066a 0x98c18d83730196))))) (q (q (q (q (w 0x19fc31585450282 0x29c1a084490896 0x9f4385872107e6 0x1c9415380410cd2) (w 0x1cac025802f0e3a 0x10601487290d9e 0x1041bb88150eed 0xbc13e87250e16)) (q (w 0x6a40a5871d0cd2 0x1c943a387928083 0x10416e871d005e 0x20dc1d140418cd2) (w 0x1dbc1f8404b874a 0xa439283af106e 0x9fc02040a7805e 0x79c2814041805e))) (q (q (w 0x1c9414881588197 0xa6401980c4828f 0x1040178323064a 0xbc1928041115a) (w 0x9fc3aa87248067 0x10401780c5864a 0x18419485f68297 0xb5410586ab08ce)) (q (w 0x8841828307088e 0x14dc28c88850682 0x18042fc85fd113e 0xcc0a5832f0b7a) (w 0x10417380290ae6 0x181406240338576 0xce020802f0066 0x51a030c2370591)))) (q (q (q (w 0xbc019830d0ce6 0x186c11e40338082 0x3c4017830d0e26 0x3c439240c585ba) (w 0x8f43c98291028f 0x104062823b005e 0x314053803305ba 0x10401982dd01e2)) (q (w 0xcc39787248067 0x29e0208309005e 0xa74398808f11f9 0xdc0548297120e) (w 0x29c17880330052 0xbc39787250082 0x1b6439840378066 0x7ac483829d02d6))) (q (q (w 0xf1c04981f10152 0x56414b86ef0e9e 0x1c9417883dd006e 0x29c020802f0052) (w 0xbc201bc0330e5e 0xbc13f87250e26 0x29e019872f0082 0x76c053810307b9)) (q (w 0xcac2d0807d034a 0xe418e80750126 0x23f201cc0290066 0xbe412e8253107a) (w 0xcc01780290646 0xe403ac0410152 0x7c402583dc8073 0xbc0148325078e)))))) (q (q (q (q (q (w 0x10401c830d006e 0xa603a80330126 0x21c42fa402f8c66 0x17d2019c6130bae) (w 0x84166403791d2 0xa043ac4021804a 0xb34010822a8073 0x1032020c08b085a)) (q (w 0x12e014809f03c2 0x9ac38f40758496 0x10f40f083f90052 0xbf42eb85c90a5e) (w 0x12c3f784e48127 0x12e0ed824b0222 0x13ec26c84750f81 0x12e014804b0a76))) (q (q (w 0x13cc08881db0fdd 0x1ddc140804b0bde 0x1f4400b809305fa 0x1032025c3f90052) (w 0xdc472824b0d2a 0xbf402586130bea 0xa40de80170126 0x24e125840c8097)) (q (w 0x109a053c0390eed 0x1dd2062c02901c6 0xc84025410386b2 0x52e02880128097) (w 0x7640d981110ca9 0x10f429785110ba2 0x136429d41598baa 0x20620d4c0290eb2)))) (q (q (q (w 0x78612f82cb0116 0xa43b286890351 0x17bc0e284f28353 0x1d940d486630a66) (w 0xbf419681e10502 0xa40de801702b2 0x6a61fd85d482b3 0x1b4c04f81d90125)) (q (w 0x6f41fd853f0c22 0xfec2f940938052 0x78614081e0838b 0x6a40e282fd0125) (w 0x1a41cb415982b2 0x5d20f8c2cb1032 0x63c379408d811a 0x199c41a832d0726))) (q (q (w 0xe941e880f1083e 0x566025815902eb 0x199a0f8c32d03e1 0x886336820b85b6) (w 0x173435080390bf1 0x12c0de82208073 0xa434b404b82b2 0x13ec30f859682b3)) (q (w 0x5c3af87590c22 0xa41fa84510052 0xfe41fd8618837b 0x168405385ac8457) (w 0x1dea053c22b05fa 0x6f411bc76902ca 0xbf43bb832d0502 0x12c3e880a70456))))) (q (q (q (q (w 0x38c3ac8606837b 0x15cc3fb8187117a 0x25c0e6814905fa 0xfd4344843905d6) (w 0xa40e982fd0eca 0xcb414080e7046e 0x12c05381bd0eee 0x26418b822b0fa2)) (q (w 0x1ea204cc3210fa2 0x11142eb40a78052 0x7361578794837b 0x8ee1fa81a70ee1) (w 0x8f639687030911 0x8ec2c742638116 0x1f4419681cd046e 0x12c2d285f50456))) (q (q (w 0xa404c85330be6 0xf540ce875c8133 0x114426583df0732 0x79c174847f0cc2) (w 0x16cc296824b07f2 0xa42d285a10b5a 0xe3c3cf8350846f 0x201414082dd0de6)) (q (w 0x8ee3c98029065a 0x13ca135c1a50a29 0x14cc0f386970282 0xa4073823b0bea) (w 0xd44058823c8477 0x8dc402823b02ca 0xb7419687930502 0x1f4404c82fd0096)))) (q (q (q (w 0x92c02882748477 0xfe42eb86130a02 0xb3423d821b0cb2 0xd4404b80b105d6) (w 0xa0416e86f3071e 0x17d210dc029100a 0x98c10d423d87f2 0x8dc073823b047a)) (q (w 0xa04196804b05fa 0x2643e882dd0f26 0x13e407184ea8133 0xb3414087448437) (w 0x16b211bc0290596 0x9d211dc5a10eb2 0xa412587590f4a 0x16c41fd875884c7))) (q (q (w 0x16b42d282fd02ea 0x16a410581f10502 0x7c602580990b42 0xa400b86db09dd) (w 0xe214bc1a911ae 0xe62f5860107f6 0xa7601486db09f1 0x15aa157c02909b5)) (q (w 0x8a43ac84810922 0xe4c1cb82cd0502 0x19340c5814900f2 0xa7407182af0cb6) (w 0x97e12f832d05fa 0x38c0a0844d0c3d 0x97c3d685ed09e6 0x97c36d84fe84bf))))))) (q (q (q (q (q (q (w 0xe410586670d9e 0xa5c014809905fa 0x7c601481f1002e 0x8dc09b80790869) (w 0x13fc452824b0282 0x1b3c1fd86111186 0xa5c0f881c5046f 0xbf401c820b002e)) (q (w 0x13aa0f8c0290132 0x137432c826300a2 0x163c2cd859707f6 0x5c01c820b03e2) (w 0xa414b809905fa 0x7c601484b08073 0x5d212fc0290ead 0x2284470417585ba))) (q (q (w 0x2640ba803884c7 0x16c41fd823a8073 0x5d419681e082eb 0x169404c82fd0442) (w 0x2343d741758096 0x199c10585790c8a 0x59c3b4833f0922 0x5d401c8099065a)) (q (w 0x15e4024864482cf 0x8843a686668093 0xe402585a9074a 0x211a025c09902ce) (w 0xe40b3804b065a 0x73443940398132 0xaf2025c0390eee 0xa417641678052)))) (q (q (q (w 0x73601482ea82eb 0xb0a0f0c02905d1 0xa416242218052 0xa5e01482be8477) (w 0x9c214ec02905dd 0xa413942718052 0x9be014826e84e7 0x1a6213ac02904e9)) (q (w 0xa432342bd8052 0xb0e0148634857f 0x1d92162c02907e9 0xa431842c98052) (w 0xba601484dc85ab 0x5a175c0290ecd 0xa42bd40178052 0xbbe014884a85db))) (q (q (w 0xc2182c02909b1 0xa43ed40318052 0xc2e01484cc860f 0x20c206cc02901b1) (w 0xa433a43178052 0xc76014876a8637 0x23b2192c02911a5 0xa436d432b8052)) (q (w 0xcd601488f8865f 0x115a014c0290dc1 0x1d441ea83eb02fa 0xdbc1b88219075e) (w 0x1c4c02543418bfa 0xebc1a083e68097 0x1a7404f81688683 0xd7a1a9c53d0b5e))))) (q (q (q (q (w 0xd0c06f8279090a 0x4dc13a827103c6 0x10ac32c86e503ea 0x21c423f847b08a2) (w 0x1bb41a981cf012e 0x115c08c812309fa 0xf8c1c1813b0202 0x92c0ce817f0df2)) (q (w 0x17c429e868f07a2 0xc34190832306ae 0x174c2b082fd0cce 0x185c2c086090c1e) (w 0x1afa06fc5fd07f2 0x6ac0724343821a 0x10ac0fa8135026e 0x9d4145846508a2))) (q (q (w 0x396111824b1006 0x4d409b81ab0685 0x1194228842b03ea 0x39413a809b013a) (w 0x1f2c36b85f10496 0x88c376853d03de 0x178c0e981290a3e 0x21bc1f682d105c2)) (q (w 0xdf41bc83270ef2 0x170c2fd813b06fe 0x1604304860f0ba6 0x26e06f83f90c2e) (w 0x1c9443688d10705 0x83c1708340813b 0x2743f9870c81cb 0x37c04d80e510da)))) (q (q (q (w 0x26e2fe83f90c2e 0x102a06fc6730f71 0x11c411040e5834a 0xd061fc85e68517) (w 0x1f40c4845f04e5 0x17342c980510446 0x13dc2fb85dd0a32 0x1eaa1a1c2770e4a)) (q (w 0x6e4080838304c2 0x13541a180950e1a 0x5240ce83cf02ee 0xfe42ce417785ba) (w 0xd0e1fc852284c3 0x59a1a9c3f90c19 0xfe444743698d26 0x9841a980e306d2))) (q (q (w 0x5dc1e9834d0682 0xb20bbc2dd05a2 0x16cc0b38473081e 0xd041fc8613111e) (w 0x1c407381770ed2 0xcb41c9878f0292 0xb7416885670502 0x1812038c2e301be)) (q (w 0x92c1b1417787f2 0x38c33b822086c7 0x1b340fb436980fa 0x1f740b341f78c96) (w 0x5a42368097006e 0x16cc09a8695084a 0xd421b5c61311ca 0xedc45787fd0c76)))))) (q (q (q (q (w 0x6c41b5875309ce 0x14040a083690b3a 0xcb416883f9111e 0x14021b9c3530682) (w 0xde61fc85d700a2 0x39c386834306e6 0xcfc17180df05ba 0x1c603883cd0752)) (q (w 0xfe42eb40df828e 0x1c406f832681cf 0x1c4170832680e3 0x1c417083a70ac6) (w 0x88c07240718136 0x1c5c1c140df80fa 0x37c1a683d701cb 0x37e1a180e704c2))) (q (q (w 0xfe401980370b65 0xb42d9403388fa 0xcc22083f90c26 0xa8446687530292) (w 0x5c17e80df0362 0x1e3c1d4834106a6 0x99404d80710386 0x26c19681c30432)) (q (w 0x184a016c07102ee 0x1f44016403387f2 0x264038832100e2 0x1c92016c09b00e2) (w 0x1c404d802d0f9a 0xdd41c1402d82ee 0xb0201bc0cd0202 0x22c0438099845a)))) (q (q (q (w 0x1a540a0816881bf 0x51e2d986130a02 0x5a6012801f0489 0x25c05483f9028d) (w 0x2620a3c169016a 0x51c38d80c310f2 0x6e410e80df06f2 0xea41968017006e)) (q (w 0x9fc1ab83d107ae 0x5dc016871305c6 0x1e9a016c0710136 0x51e1d28313061a) (w 0x51c16e80f10191 0x1c401680c9874a 0x84c3bf40718136 0x51e078886d064e))) (q (q (w 0x5ce12581730bc1 0xf5c1ea83570285 0x2412786fc8287 0x114421588268363) (w 0xa61fd8028843b 0x19a116c8af10a5 0x8b40cc406782c6 0x97a116c0890142)) (q (w 0xa2414e424f8512 0x54c3e4840084c3 0x92c1bc81a084cb 0x5c3068613047a) (w 0xb41c281770fda 0x8ac16e834105a2 0x2c181ce 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,1026919682631073927),(7,1026919682631073959),(8,981883686357368922),(9,80273610948624),(11,46),(16,118761685377159),(19,68915671629080378624761991),(20,1139531660124684344),(22,138555176263794),(23,3383424),(24,4722884455657577693222),(25,16912490602),(27,9298203969773158998185),(28,133605495619799),(32,972895730435285146),(36,1094478076094898315),(37,1026942225572618440),(46,52174511276858908223245567086349860904),(47,64640729236572871077548868048787881999),(48,972895731106586825),(49,130869245464505973024653331),(51,842273747041968275),(56,16711164018),(58,309517351981630540618521722909),(70,972895730502393991),(73,9150166075495510827067),(74,16711983286),(76,70125667494973017616089222),(77,136905439060082),(78,76473745614134475298078896),(81,1139547610560626909),(83,8590426168),(87,119859250946183),(95,91819019944070),(96,94018043199622),(97,98416089710726),(98,4722830383870988599310),(99,1819518574713471015),(100,139104933011677),(101,8389107736),(108,4722848401019082522671),(110,921139219441970303187357696050),(111,70125667467947570353209495),(112,11142099159290017587238),(114,8707908152266084237492),(115,16912490574),(117,11275657350),(120,16711983320),(129,136903694672041),(133,950361788171845811),(139,11544125578),(149,139102986313901),(161,9187505488183814619320),(162,1441222257623244817),(163,136903963402456),(165,5387070839944347246607),(169,14362820694),(172,8590426160),(173,2312442300355490579888528234397714),(175,1139544310817661106),(179,1540279456911474758),(180,8560262142083443318919),(181,1089971177462849682),(182,8929061902373466046632),(183,1026942225639629000),(185,100953201554156635634098190),(186,1558296054712582170),(187,16913309825),(188,8929075414271926919334),(192,1094498966950027442),(198,11437247068317056942099),(208,284757342233196325944452268046),(212,16644055118),(216,118209782136979),(222,16912072765),(225,133605831188693),(226,136354072633434),(230,1558296054712647706),(238,1139531665762648237),(240,1558296054712647754),(244,2515266397298923014271456770277404),(248,8120623152),(251,32340979549720044596748302),(261,1139536064883138775),(269,100058712563728),(270,130872972157224901929197582),(272,1540279456911376406),(274,1139544311555875029),(277,16913465473),(278,7932942225992777425031),(283,41210449402176008598009927524904525871),(284,8412710711340798935190),(285,1540278906820018198),(286,138553095888986),(287,136904835391622),(292,2332724719933924086383570313297926),(294,136903627784342),(295,4722884447410435317786),(296,977399330868134008),(303,576511335945879578),(304,12765664862997775466522),(305,76473745663674068514472104),(306,76473745560083579966652502),(307,1139536064547520712),(309,119852807692343),(310,8929215044004330766523),(311,1504246261309063238),(312,1504246261309063182),(313,1504246261309030414),(314,1504245711217672206),(321,139104597278925),(325,1932092624492609558),(327,139104597278893),(331,1540279456911474710),(333,11437526317883374059567),(334,1558295504352788506),(335,76473745663674071132086487),(341,1139544311555612853),(343,3440768),(346,133605831155925),(350,8389001245),(351,576491542320398358),(352,1135026416666026108),(353,576527280542253112),(354,3539072),(356,3408000),(362,3506304),(364,1121521666105204940),(372,3473536),(373,35063091961364546388115530),(374,11437958663447668777010),(375,68723436568618),(376,133605428519125),(378,986403780873633931),(381,66526426882126),(386,12765561280206010277917),(387,576524531696156754),(389,563016481593065532),(391,1139544312226996437),(395,576487143736950822),(396,284758551601751309691830812694),(397,4722830383871055749134),(398,576493741612023834),(402,4722884429816101527578),(405,103371200875429273300230166),(406,227),(407,70372502659089),(410,12618662867560842321942),(416,138552827453526),(420,13208337187767973437478),(423,2454431560583041301546289728946210),(424,1135009922515615898),(425,16912490598),(426,1621361843598065704),(429,136355079848104),(433,267427390608980068933149515790),(436,2089306092919755649107823954173966),(437,41874840221744773150495155978825490446),(438,1639378441399271468),(444,138547122528271),(464,8929061901822569136274),(465,1139547611231649980),(473,1139547061408465069),(474,12322906976431257542726),(510,14351864145614343323654),(512,963869287847886934),(513,14315123789751604543522),(514,15089887040847405711394),(515,1094502817254269082),(516,3449191),(519,3547451),(521,14499591230488700059682),(523,14794739135668052885538),(524,13318999609771288756258),(525,14647165200672710262850),(526,14942313105852063088706),(527,1139547611231617208),(533,3547439),(534,118209782169742),(535,1135006073687965820),(536,3383607),(537,19940752678828459972228400124432670767),(540,3547447),(542,119852002402331),(543,57125729955436995786694682),(550,1445681871819423758),(552,3547457),(553,80273610948710),(554,2028448957264014187361744988487686),(556,102814740168732),(557,1116991675178483832),(560,4722848418062922276878),(561,3514703),(566,3449175),(568,3514711),(570,2842945),(574,3514715),(576,80273610948714),(577,599229175598801197092744413318),(578,37480722140563735033741346),(580,1094477526070378630),(582,2332742055024220950795652145274959),(584,136355885326525),(589,32342381650910976496230442),(590,101167352135857),(594,1441220604195176496),(595,76171514204269013838307544),(597,3416435),(598,3449203),(605,139103523512529),(607,102816753819802),(608,9298280542513306992820),(611,2028404386284037923462673126735878),(612,102816283836554),(615,1639378441399263276),(617,1139547610761887957),(619,1117027414004408500),(623,38689869442725882091987023),(624,100949254004974105169363023),(627,1094477526137757862),(628,76473745668182069678473425),(643,118207634554904),(659,133605831123122),(660,921139219441970303187357958226),(673,76473745632148873740386504),(676,819735405792378934),(680,80273610948686),(682,133606032556210),(684,98967590600720),(686,2842959),(687,14161502355),(689,136905573990609),(695,1135044011537137865),(697,16644489273),(700,1094478076094898330),(721,11142189231282564972561),(782,196819561537603),(783,1441218404903411729),(785,1089990963436904531),(786,108202661326189092844003375),(787,103366643605651),(788,73148092724462484783751307),(789,3449209),(796,3481959),(799,100615380738099),(800,1094477526137757873),(801,11142297321521979711530),(802,1094478076094898346),(804,100617260548135),(805,11142315338119512449038),(806,1396182408629731366),(807,1026919683100868776),(809,2170465435547780508135207559380998),(811,963850593868234838),(812,3481935),(813,3449143),(816,3383643),(818,1134987379708313724),(819,139103523545288),(821,3481903),(822,16980418746),(824,1026919682631098536),(825,16980418780),(828,2810191),(829,9298262516566905512115),(830,9335079442422691332250),(832,120409073827982),(833,824241204979908742),(834,102814740168794),(835,1139547611231699122),(836,3416411),(837,2842967),(838,119861331779735),(839,139104932790456),(840,136353804197974),(842,16911933499),(845,12483084349),(849,16711983288),(851,1441222253261217809),(855,120410617364618),(856,12416589996),(860,2842935),(861,103366643761203),(863,2089335797133173826439968242941962),(866,11142315338119445266446),(871,16643465271),(873,136351925076011),(874,103366643826860),(878,12214280208),(879,139104597278781),(881,2028466291749516060052333485178886),(882,3481963),(883,139104060407989),(884,11585073225236054728730),(885,3416427),(886,133048557756431),(887,1103514963975757970),(888,59485386955573298366970991795922845730),(890,102816753819818),(898,118211594494102),(899,120410617782426),(901,125358889951436),(902,136904500256972),(903,16644513965),(905,125359158419656),(906,930969599781064652067789275161),(909,100617260548230),(914,15302557905),(915,9298280542513307254996),(918,1094477526070509718),(921,1094477526070542490),(922,9335169527061367455961),(923,1441222253462618141),(927,76473745663672971553325268),(931,1121515068766970065),(932,30239724199960),(933,1094495120471548054),(935,139104597270716),(936,136905573990569),(937,1094498968359362743),(938,986407080080089288),(940,4722848418613416312911),(941,120960977617100),(942,175930249510941),(944,120409141239986),(948,1099011914909311159),(950,100616790794378),(951,1121530463540412625),(955,118761685926088),(956,136903963369680),(958,101167352135848),(960,1121529913046130869),(962,1094477526137757864),(963,1139547611231781084),(964,1139547061408727245),(965,3039579),(968,891425031574011810672575840326),(971,139104530301141),(973,1139544861982884040),(977,1508769654561849426),(979,1099011914372661460),(981,120960977551547),(982,119852807610383),(984,284758853980834210783664201807),(987,1139544311555596466),(989,1139513522008572042),(990,8929066404872709161106),(992,1441220604195102737),(993,226507985715248),(994,1139547610493149365),(995,103367400792108542938767439),(997,1089988771796639931),(999,1089990971021205705),(1001,8929210537651897254026),(1002,8929215044004330766540),(1003,76473487157030168680571050),(1004,11879669928),(1009,1089990971155439762),(1010,12618090910408166268950),(1011,14765719633),(1013,27808651550416138681237526),(1015,4722722300228710776849),(1016,9335174027911947329752),(1020,14315123789751940145186),(1021,14905419600110645796898),(1023,139102986346675),(1027,103366643761299),(1030,1950085030084952078),(1031,138551150141612),(1035,98416425255046),(1036,8966135548799832473746),(1037,114852675792886373519163437),(1039,1094498968963571890),(1041,73450582456316567458594962),(1042,8966144560948835467414),(1046,15369437304),(1047,1878064824006098994),(1049,11437499272096421175334),(1054,117659959222411),(1055,824243403734728790),(1057,981847947598389338),(1058,13651113095330943262770),(1059,9335174031210079281335),(1060,12322888959833724805134),(1062,120409074057386),(1063,133055739748507),(1064,9335169527061367193780),(1066,995415378779332754),(1067,9187577545776107536564),(1068,968374534997622918),(1069,1067478470576758987),(1071,73146948904731627220058258),(1073,1139544860908798132),(1074,1139547611231781052),(1075,1139513522210095274),(1076,1121526063547621552),(1078,125359091286228),(1080,12765628834750780792858),(1083,128107601912018),(1086,1121514518809747640),(1089,9298276039463032750258),(1092,13208386729564038815782),(1093,981886983415644295),(1094,74055635513298410416554126),(1095,138546787311687),(1096,8929206034601757261958),(1097,133605830647955),(1099,13355924648408021327914),(1101,9298276039460415529129),(1102,13651113095330339184727),(1104,124806650757288),(1105,8412557571359201657000),(1106,136347495292943),(1107,1135041812513841332),(1109,1099011914909573335),(1111,1094477526137757831),(1113,1878064824006230066),(1114,968375087236694151),(1115,76472970648196653763477643),(1117,98967590600782),(1119,1139547609419653304),(1120,98967590600806),(1121,1116992771199459367),(1122,68915671629080378624622727),(1124,1914089222441812010),(1125,13208332681419566997542),(1126,8966135553199758000274),(1130,108816532174561988472799270),(1132,108203104088588605979025455),(1134,1116994970222714923),(1137,14496276561),(1138,1135009369000632363),(1141,981834202629136455),(1143,119853613015067),(1144,842273747645841542),(1145,117655865180249),(1146,9334894759099545763974),(1149,111829881547431942942285874),(1151,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2532280,get4 s2532280 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2532280 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6841b5826d0479 0x5c28083790282 0xb84168802d070a 0xb8c0b7824701ce) (w 0x1c34160888f0c1a 0x8ac16e834102ee 0x3cc209416f87f2 0xd2c11a8791091e)) (q (w 0xa243d183b481e7 0xc9c1cc823d04ee 0x5dc25383d1028e 0x39c111816f070a) (w 0xcc1a983290682 0x8f20d0c22b005a 0xc9c17e8713091a 0xca40d0834d06f6))) (q (q (w 0x39c2b783530066 0xb41c281770682 0xc9a019c16f0456 0x1ddc025886d0e8e) (w 0xb41c2856f01cf 0x5dc115816f0066 0xce1fd85b0805b 0xf420b7c3fb0c29)) (q (w 0xfec3084177875e 0x8ae1fd845a8343 0x8d604f83fb0a7d 0x6a211ec70d0341) (w 0x26c0b742c18e1a 0xfec386860a8137 0x12ec339802c8683 0xad218fc02d063e)))) (q (q (q (w 0x1f42cd42b5865a 0xd021a1c3fb0a42 0xb4439a83670f62 0xad404d823d0582) (w 0x1d6c0e282d70d22 0xacc10982ad042e 0x1f52109c2e1005a 0xbf40f0423d861a)) (q (w 0x11ac1b386890e6a 0x92c3e387b10512 0xd04348823d038a 0x6a4168802d0e16) (w 0x35411542b38342 0x1e2215ac0d701a2 0xfec2cd42c1862a 0xad416082b286a7))) (q (q (w 0xace04d8213005a 0x1a2c3e3436b8e1a 0x92c14485f703c2 0x17742fc85eb05fa) (w 0x8f41b585cd0ce6 0x26c10982d1005a 0x7d21b5c2b305ba 0x146c2ca8373834a)) (q (w 0x14741b9859686eb 0x52424e83750652 0x114425583870716 0xdce09d847308d6) (w 0x3ec03e81990b15 0xdd603c88bb0a22 0x3ec03e81990b29 0xdd43e388c10a36))))) (q (q (q (q (w 0xa241b9833500f2 0x38c22681f4866b 0x4742424373834a 0x7d409a835f0356) (w 0x12bc228842b0dca 0x12740a483890966 0xca402883730b1a 0x17842a9824b01da)) (q (w 0x99428985df09e2 0xb41ec83350b8e 0x11aa0d5c13b002e 0x17bc19583291166) (w 0x1e438385c90bb2 0x5e40cc87cb0392 0x12740a4864f01f6 0x163a0bcc129042a))) (q (q (w 0x99628a87ad06d2 0x99419ac26d03dd 0x6ac0bc813b002e 0x27412a81d30252) (w 0xe641e682150792 0xc5437383ed0506 0xb741b5802d06de 0xb44109809b0566)) (q (w 0x10cc2d042658446 0x14442c581a504da 0x172c2da85c90ba2 0x9b42ec4375802e) (w 0x9941ba426d82a6 0x6ac13683bb02f2 0xe641e681d30252 0x274168809b04aa)))) (q (q (q (w 0x1b9c1f682830792 0xdac18a821506de 0x84c15982dd005a 0x5e419a85ec82f3) (w 0x74c04e81290356 0xfb41cc83c9079a 0xc541b782830dce 0xb41b5821504aa)) (q (w 0xb7404d821305a2 0xbb42cd409b8566 0xb44315865b078a 0x5e60a084fe813b) (w 0x12f40d5c3c503ea 0x27422582ed0862 0x74c1f3839905a2 0x15cc00b802d07da))) (q (q (w 0x26c1c2807106a6 0x10c0268268813b 0xa7404b84c903a2 0x2740a483970502) (w 0xcb410c834d08fa 0x41427381a90496 0xad410981ef01fe 0x1b9c120835b019a)) (q (w 0xc7c1c280710342 0x10e016809b07da 0x10c22784c30355 0xb440f784e70ae6) (w 0x74c1f383990dce 0x414066834d07da 0x90400b835b01fe 0xb404d838500e2)))))) (q (q (q (q (q (w 0x101c0e481ee8087 0xb9402181c5103e 0xb41f686e70426 0x1c41ad80cd065a) (w 0x10e120809b070a 0x10c04ec3fb0c15 0x10e04d838500e2 0x19040a481f70065)) (q (w 0x33600b813b093a 0x3341a983730a41 0x8ac08083fb114a 0x4ec094809d002e) (w 0xfb40e980430706 0x68418f802d0dce 0x10e04d838500e2 0xb441a0822306d1))) (q (q (w 0x1c2c34883530352 0x26c1c28071056a 0x1c4452852102f2 0x5e2066c09b070a) (w 0x3fe04d838500e2 0x91c12587ab0389 0x196432582750066 0x6a4239846f0856)) (q (w 0xcc1b181c48357 0x59c14087530eb6 0xcb404e82230356 0xb4445280cd01fe) (w 0x1a441b381a10352 0xb4021836f0e16 0x26c1c28071056a 0x10e19083fb002e)))) (q (q (q (w 0x78204dc6790475 0x88c144826f0aba 0x3961f180e4819b 0x24c34783d10762) (w 0xc9c021802d05fa 0x10c3bb87cf10ee 0x1ae40ba40ff85ce 0x38c12582fd0316)) (q (w 0x16b42d5886d034a 0x83c07f85870a1a 0xb433680170eee 0x22c02182cb00f2) (w 0x10c0a980ff8596 0xf9442f41ab870a 0xd4a0e4c87d07a2 0x2c417e81c9046e))) (q (q (w 0x20c107821110da 0xb2c3bb88770116 0xb400b83850086 0x21c447182708393) (w 0x108c214868908c6 0xbf443841f78496 0xdc40f6866107da 0x40c0fa8401088e)) (q (w 0x1bd435f858d03c6 0x424089810d01c6 0x1440fb8135026e 0x1a3c278819d0282) (w 0x1a442ed85e10bbe 0x10c01681ab0392 0xa3414482030502 0x10c07f41ab802e))))) (q (q (q (q (w 0xa040d585310392 0xf4207fc289070a 0x72401941ab90ee 0x3920e4c691046a) (w 0x1a3c392886d0796 0xebc1d8804301e2 0x1a3c42b80e5805a 0x9120fbc043005a)) (q (w 0x9433383230796 0x15c1f683e9003e 0x100441f837103da 0x12fc0fb8103116e) (w 0x10c2ee81530d1e 0x3940d5401f805a 0x7de02182cb0116 0x3fc04b81c9003e))) (q (q (w 0x229200fc2810512 0x10dc32c827507f6 0xd4c2b983430312 0x52404980330ea6) (w 0xcb40d083970496 0x27411182fd002e 0x1e5c43680390d22 0xb9c15a8043005a)) (q (w 0xa0400f807102de 0x1943ff807681ff 0xc4c1d582b9072a 0xaec17387a680cb) (w 0x5bc032886d07c6 0xad401680ff0086 0x196140801f00e2 0x1a4401c8377064d)))) (q (q (q (w 0x1c40b780ff00ca 0x7e02182e7003e 0xbcc193825d0eb5 0x10c01681c5061a) (w 0x1de186814680cb 0x21b419383af0ac5 0x78c07940ff81e2 0x18e40fa8849068a)) (q (w 0x12cc25784510cb2 0x2bc0e581490712 0x1eb41118329016a 0x37c09d81690232) (w 0x5c3ec85d90bda 0x7dc1c180990022 0x3941f283e30206 0xf442f783990762))) (q (q (w 0x3fc333832306ae 0x1dc2ab85e90a66 0xeec078868f033a 0x194038802d0086) (w 0x99a008c281003e 0x7e19e83570702 0xcf400f87f110d9 0x7c0bb802d0086)) (q (w 0x21b200fc02d0086 0x1de0bb83d1067e 0x1762057c24b05d5 0x25c0fb806300f6) (w 0x73c03982a50292 0x169435f88070396 0x192c09b81e30226 0x1eb428a81f5026a))))))) (q (q (q (q (q (q (w 0x2bc2dc85330bd2 0xe1c25984510856 0x1c41c280110652 0xf941cc830d05fa) (w 0x1aec34d4063805a 0x114425681f50716 0x92c0f0847f08f2 0x1c400880630bda)) (q (w 0xf941cc830d05fa 0x1e2c0e64063805a 0x73c0a480970716 0x11d40fa40738396) (w 0x1cc2d681d9060a 0x464031853b0bde 0x4ec08086b10fb2 0x67400b87250706))) (q (q (w 0x5dc038801107ae 0xcfc1cc830d05fa 0x10c00f807707ca 0x18e02183d1005a) (w 0x1e6a03bc3cb0d1d 0x18c03b83570676 0x7e0168043003e 0x1a44242825b0199)) (q (w 0x2c4115823901da 0x7440f681eb109e 0xd9c0a4817107d2 0xe3405c8109021a) (w 0xcc1c3849b06be 0x27404980170652 0xe1416082b507b2 0x12b423d86e5005a)))) (q (q (q (w 0x68412581e108f2 0x71417e8011003e 0xddc1f34063803e 0x18c03dc32700ef) (w 0x1a42031c02d0086 0x9fc15884e10eee 0xc9c436865904ee 0xbac1c382fd095e)) (q (w 0x2740d0824b0652 0x10c0e280630732 0x18e00f82b50022 0xc9c43682b100ed) (w 0x18c173830d00ca 0xb4021801f056a 0x8d4125843e80c7 0xeac0e2836707d6))) (q (q (w 0xb418982f10f2e 0x7c0d0806302de 0xc3404981c480cb 0x5c032886d05fa) (w 0xb4021801f056a 0x26a019c01f0066 0x1a4427083430446 0xeac11281c50ed2)) (q (w 0xc9c436827705e2 0xb402182b50022 0x68404e806302de 0x196019832d003e) (w 0xd0c3a9855f0541 0x92c34882230fd6 0xc3418981c50072 0xcb4019806505fa))))) (q (q (q (q (w 0x5bc01680110342 0x4600f809d00c6 0x2d200fc7f10705 0x2402b871b00da) (w 0x21b2019c081001a 0x10c01685cd09a6 0xebc3b780110352 0x17340d4832710da)) (q (w 0x18e01680430022 0x22ec2d081230fad 0x67408083b10866 0x162c00b868f07a2) (w 0x7c1fd85b50b96 0x174433383570646 0x6a4038838500c6 0x173c01685cd0086))) (q (q (w 0x1cc44540658022 0x171c04c828902d2 0x37c01982a503ee 0x22ec1cc83e50246) (w 0x19408187c507a2 0xc4c17e8071070a 0xc8c00f830d0b92 0x18c2e6866706ae)) (q (w 0xb402180110352 0xb601787c28023 0x732021c0a5116d 0xa2411d40638512) (w 0x1b6008802e80cb 0xb22038c1b30a21 0x1de34480738022 0x24e1c684ab00e5)))) (q (q (q (w 0xafa04cc01105a9 0x10e4162409b8022 0x2be0088306813b 0x9c2066c4710131) (w 0x20bc16440df82e6 0x3b6008815881cb 0xba2079c65905d1 0x4418d40ff8dca)) (q (w 0x16e02d815a8203 0x4da091c18511a9 0x10ac27880510282 0x177c2e380e3058a) (w 0x56e00885750b1a 0xb1204ec09d030d 0x60436a41698022 0x5860b080d3065a))) (q (q (w 0x165c144824b0539 0x1cd20b7c58f0b16 0x3cc27041718416 0x27c0ec831c82e7) (w 0x6060ec80ec82ef 0x626111828b05a9 0x59a0d0c011055d 0xb7402541a98dc6)) (q (w 0x4ec01641c58ef2 0x184c181853a8393 0x3fe07f83648397 0xb20e6c1a70b61) (w 0x4407f41eb8022 0x3620fbc11103eb 0x4418b420b8022 0x2ac2af86ae8427)))))) (q (q (q (q (q (w 0x203416240ab801a 0x173c47d85c68457 0x8d62e485d30ba2 0x229c15182ad07a9) (w 0x1961118064846f 0x77618a81ed03b9 0xd211cc08711e1 0x17ba01ac1070486)) (q (w 0x14ea083c5f1108a 0xc642bb4241908a 0x16042ba857f0afa 0x13e40c484f08487) (w 0x6243118296848b 0x14c40a082bc8313 0x8d412281890bce 0x90c157846d095a))) (q (q (w 0xb44008821905ea 0x29403c814905c2 0x22c1ab8163046e 0x57435184c10472) (w 0xc9a0b1c165031e 0x58c1ea867b06f6 0x63c0ae81650982 0x73c0e980ec82bb)) (q (w 0x8d4028824482c7 0xb14256842b026a 0x71c2418243055e 0xd409d81630212) (w 0xd64081801105a2 0x22c052815d0086 0x1e40b281490d46 0x8e40038191031e)))) (q (q (q (w 0xe2c1448106806b 0x57619585c8820f 0x22fa0b1c2b10549 0x79c272418985c2) (w 0x3f425f8670831f 0xd601a81988323 0x71e03381250c4d 0x74c053c011014d)) (q (w 0x6444508554846f 0x3f40b28733024a 0x71c08b412582fa 0x15e2033c00d00ce) (w 0x5940cb819b024a 0x240338488824b 0x64606987d680cf 0x71e186870b10d9))) (q (q (w 0x13ea01ac0350329 0x6dc01a42398282 0xb5c128424381d2 0x91e1d28390848b) (w 0x1d2128c3110f11 0xfdc38a40758606 0x5161fd814484bb 0xda132c0f1094d)) (q (w 0x440fd4037820a 0x2b60568628820b 0xd1a042c0850361 0x77c40d41b18666) (w 0x5c442d82f883bf 0xa440e34171861a 0xc0417f841c838f 0x9cc47585d884cf))))) (q (q (q (q (w 0x36c01a40df81be 0x9b606a870c84d3 0x39425581070c45 0x14340d985b081cb) (w 0x7360e68586820f 0x146c28580e30139 0xe8c0968786813b 0x14b40f385b2825b)) (q (w 0xa0c38542738d2a 0xf5a145c67310da 0x22c0cb42978e1a 0x22bc244429d833a) (w 0x33606687e48543 0xba2127c011049d 0x28c09542b38022 0x18e415940a381aa))) (q (q (w 0xf5c0ce81ea8257 0x722051c0a30276 0x92c138413b8022 0x9c629b86668393) (w 0x14ba15ac3a50ea1 0x4442e842b983b2 0xafe0a081808577 0xb9e0f6837107d9)) (q (w 0xc4c333872510d1 0xecc1b8826d0146 0x7b40ee80d505ce 0x219438788ae8147) (w 0x12403381270182 0x1260f680a30c8a 0x15ba051c1b30a05 0x3842014127870a)))) (q (q (q (w 0x3860cf81a30ff2 0x43e08780530189 0xd7a03fc07f0319 0x98a0c6c25704b6) (w 0x107c15a80f102fa 0x211c0f740f18746 0x5f6155812d0746 0x7be2d683290b55)) (q (w 0x3ca12bc1110c85 0x1024312425b8022 0x9d406282af06ba 0x3c2131c22301e6) (w 0x89c22a40f1825a 0xa341428897007e 0x21c413a818d0462 0x92c0e487590652))) (q (q (w 0x11f417486e50cb2 0x22742ed403f85aa 0xcdc19885e90bf6 0x39607282c8831b) (w 0x13cc27c88fb09f5 0x1bc03581248393 0x1ae0b28753119a 0x1be051825d0a05)) (q (w 0x14fa030c0610eed 0x1bb411540a38302 0x8ae0f9805c8303 0x46c2d782690265) (w 0x4f40ac858103ae 0x44174866b0b02 0x4fc0d7802c8267 0x566008832e805b)))))))) (q (q (q (q (q (q (q (w 0x16bc088822b0301 0xb4162840f0bf6 0x6942cc81330022 0x160430781b30c2a) (w 0x4da016c51f033a 0x44162842b0dda 0xb401a80db0b02 0x18540d28599033a)) (q (w 0x13f2016c51f0366 0xb62c0802d0282 0x114401686a709f9 0xb60088581058a) (w 0xed2099c0110639 0xb4c014418184b6 0xc3417c41af8366 0x544143838c8457))) (q (q (w 0x127c25083fd0836 0x3dc0a8c36d090a 0x8cc01e801b0242 0x10ac4448139062e) (w 0x12ac1748639058a 0xca407f82590592 0x44403a8502807b 0x1e2203ac51d0a22)) (q (w 0xaa41ef41218cce 0xe240a7834f03b6 0x132c25683bf03be 0xbc1578307097a) (w 0x48429183f70736 0x143c282802d0652 0x148428d82550a32 0x17408880168273)))) (q (q (q (w 0xfdc0ef81a703b6 0x145c16183bf01f2 0x14643858139070a 0xb1420782d105b6) (w 0xfdc01784cb097a 0xb74290851d0a1a 0x145403a8016829f 0x148c0a783991156)) (q (w 0x14742868139065a 0xb7416d85190e16 0x65c2b9407585a2 0x5240ce8397058e) (w 0x74c16880d90586 0xfb428483990022 0x1d4333836f0516 0xb6c168850d0272))) (q (q (w 0x1484196851d0e16 0x1d628c82d705ba 0x6743a982c70541 0xe6400882c30ae6) (w 0xb4433381210516 0x1484196870b05b6 0x1d428c82d705ba 0x48644d878481b3)) (q (w 0xca41c481490539 0x12b40ce8121005a 0x147428d82af0586 0x486290852307ee) (w 0xfdc09085730585 0x1d416885210a46 0x272090c2dd01b2 0xe4c0a485090ae6))))) (q (q (q (q (w 0xe641cd802d0ed2 0x36429183f70242 0xb74290832d00ea 0x2760a084e280eb) (w 0xbc22380cb03f6 0x148c29083f70a12 0x21b41498060805f 0x9fc0734061864e)) (q (w 0xbc03a85190ef2 0x22c01b81b88197 0xa5c01c83a90e96 0xd5c2b7827f07a2) (w 0x1464065804b041a 0xed2017c02f00ea 0xc3401c403781e6 0x1d428c802f00c2))) (q (q (w 0x44028803e8097 0x145c287850509c6 0xbf428d802d0a12 0x12c28e85110a2a) (w 0x146403a886d061a 0x83c3aa40cb805e 0x1dda06cc0750196 0x3ce03a80cb041e)) (q (w 0x5141af811d02a1 0x87c11383010076 0x118422884ad0dca 0xabc17480370eb2) (w 0x92c19480ff058a 0x99c25b85288077 0x1d6401d84ad043e 0x3cc14082af006e)))) (q (q (q (w 0x36428a851d0652 0x9dc27185030022 0xa9c18983270a22 0x143c282851b0196) (w 0x1d401783d90a2e 0x15a017c04b005a 0x1dc43840218042 0x20cc09781c0806f)) (q (w 0x207c016403b82aa 0x145416985f28097 0x1d6110823b0512 0xc1a03bc30d05ed) (w 0x1b941af875907b6 0x32e008824b05d2 0xb206cc14b0aa1 0x440fe40f38532))) (q (q (w 0x4761c2816a81ff 0xb2090c3850549 0x441e0412f874a 0x51614a802c8273) (w 0xb20a5c3850545 0x594016414f871e 0x59600881f882a3 0x135a0b5c3850ddd)) (q (w 0xe1439341b9870a 0x7e63a9802c83bf 0xb20fdc72d0059 0x4416141fd844a) (w 0x70e0e1802c843f 0xb2112c5270059 0xe143ea4227861e 0x8ee14f802c8463)))))) (q (q (q (q (q (w 0x137a12ac3850f9d 0x208c01642598022 0x99e1c283a084bb 0x992134c8470059) (w 0x440184265870a 0x9b6343802c8063 0xeca13bc8830059 0x1da4016427f870a)) (q (w 0xa16432802c8503 0xb2143c3851119 0xe14428428b8f6e 0xa4e40c802c851b) (w 0xb214ac8250059 0x4435342978f02 0xa7600887ee8533 0x5b214fc0110649))) (q (q (w 0xe14056416d870a 0xa8e244802c815b 0x9420afc15f0059 0xe144484251870a) (w 0xa9e449802c854b 0x31201cc0390059 0x4412f40c58022 0xaa61c282c084bf)) (q (w 0x8f2155c3850fa5 0x4410e423d870a 0xabe39f802c843b 0xb2123c2470059) (w 0x4439b40c98192 0x5860b0802c856b 0x13020b9c01102e5 0xe1411a42c1870a)))) (q (q (q (w 0x5c61c28170846b 0x1ef2092c1250059 0xe143f142c3870a 0x19e033802c858b) (w 0x6420b1c38502c5 0x4b40164191870a 0x5de0088176825b 0x43a150c2a10059)) (q (w 0x4401f410f8022 0x98e0088262807f 0x3961c2801101c9 0xb20c6c3850319) (w 0x5f401640f181e2 0x1ae035802c82fb 0xb2008c0110079 0x764053402d80c2))) (q (q (w 0xde1818036807b 0x1522030c1a5014d 0xca446442c990b2 0xcb414b42d38566) (w 0xb5625a80dc852f 0xa4e14982a705ed 0xff210fc1a7043d 0x1fc0b280e100aa)) (q (w 0x230c2d886c5021e 0x159430885d50c16 0x11440c185c50bfe 0xb5e0b484390856) (w 0xb5c10f82d110d9 0x60c00b80d502b6 0x89c196829301e6 0xb9c147839903a6))))) (q (q (q (q (w 0xdc418683ed0306 0xd5c2748382843f 0xa1418881290a86 0x35410f812d025e) (w 0x144080421f86e2 0x3541d7886c844f 0xa4e186828f0792 0xebc14987250705)) (q (w 0xc341f6828f0252 0x29a094c37101aa 0xa6c303428f839a 0x5540e0820b0da6) (w 0x5a421c840f051e 0x7b40e98183002e 0x4a610f812904fe 0x87e06981ed0519))) (q (q (w 0x182a138c27107dd 0x1682146c5b104ae 0xa7a147c52f007a 0x48c06e429383b2) (w 0x105c20284b5092a 0xfa091c19f0346 0x168400b88970262 0x29c0e983ed05fa)) (q (w 0x16b42d2812303d6 0xf642d3859f0a96 0x12b420483710232 0x4a415986e50342) (w 0xa6e09f86f0807f 0x5c07181b101c6 0x684204811903d6 0x48c0c281b0853f)))) (q (q (q (w 0xe2405d814d053e 0xfc0f683e90732 0x10241b8811907b2 0x84a01fc1a1095a) (w 0x38c0c881090472 0xfc19481ef002e 0x8da01fc3bb0306 0xdc413f821f039a)) (q (w 0x6160ac84f88177 0x5c0c281a50a35 0xfe0c180bb007e 0x2ee47782930a71) (w 0x2e42f488430245 0x1ba40e081a7013e 0x4641ec81d9056a 0x5a4207845102aa))) (q (q (w 0x2ec0d084ad0812 0x14ea04fc129007e 0xe6412040b98652 0x48a0c2c37107d2) (w 0x74c05381a70172 0x27c2928535030a 0x68420484ad0176 0x4641ec803f02aa)) (q (w 0x324096403f8252 0x27c36780a6813f 0x56427f409f807e 0xd3409d83828173) (w 0x68431580b90272 0xadc39280170732 0xa1406a83ed07d2 0xfc1b8809f03a6))))))) (q (q (q (q (q (q (w 0x74c01f82850d9e 0xa5201fc371013e 0x97402582a700d2 0x27e1e681b880d3) (w 0x56205cc0790441 0xc3433940bb8366 0xca406585cc8233 0x17ac144842f1182)) (q (w 0x34406b80d50802 0x17e419c833f0502 0x180412281de8197 0xc2c19d8217042a) (w 0x32c29b830303ce 0x35406b80d1085e 0xce419f82810bd6 0x6740d9882c8197))) (q (q (w 0x74c094c519014e 0xcf419f80cb07d2 0x76413886048197 0xcfc10881d303b6) (w 0x5042ac412d867a 0x4e606a80d101ae 0x32c2d4812d0251 0x5c09c81f08197)) (q (w 0x32c04a86010b26 0x10bc09c82bc812b 0x35c06a80d10232 0x25600b80950a6e) (w 0xe2065c19d0329 0x25410c40d18242 0x35e04a866681ab 0x1c9208cc0950e15)))) (q (q (q (w 0x2543864121812a 0x2e04a800a8253 0x8ea096c09505b1 0x25433e4139812a) (w 0x61604a886c8277 0x9a0c8c0951145 0x2544624027812a 0x39e04a80e6832b)) (q (w 0x50a021c0950085 0x2540e24143812a 0x3e04a800e8363 0x71a0b8c09502e1) (w 0x25401641b9812a 0x1a604a8068805b 0x34c0da80270069 0x8040fb8016804f))) (q (q (w 0xd2a04ac59f040a 0x8140ff80e30256 0x21320dac5710b7e 0x2540a881f50212) (w 0x6d42c482050402 0x2542e041c58b82 0x16d43f3826e812b 0x6a40f082d105fa)) (q (w 0x264231847108fa 0x16ec104820103fe 0x80c00180010a9a 0x7142dc85b7040e) (w 0x3c4141812c8003 0x6741504003825e 0x171434682d10052 0xe413681f9064e))))) (q (q (q (q (w 0x5440af832d0242 0x6d42c48001038a 0x4843bc4029812a 0x584112803904ee) (w 0xa404a8151065a 0x7140da85890002 0xa612d82748003 0x410182050125)) (q (w 0xd2c04586488127 0x24c0d081490812 0x16242df820503fe 0xf442e24093836a) (w 0x187416883bd069a 0x11c41cc840902ce 0x7fc04c80af0342 0x16fc0008203040a))) (q (q (w 0xa000c0930b6e 0x90c00540038072 0x2563ff811c8127 0x402a805307f9) (w 0x24e013809280a7 0x60413a805901fd 0x114415986590496 0x232c2ad405982d2)) (q (w 0x219a057c0b7017a 0xa62005c00b0322 0xa2c0dd40b7834a 0x432940bd84da) (w 0x16000800481ff 0x131a096c0010839 0x402f415f8002 0x6000801080bf)))) (q (q (q (w 0x460b484390315 0x27a0b3c06d088d 0x34442a409f82fe 0x5fe0a085a281a3) (w 0x1862095c12b1111 0xb4a0c0c5230366 0x88c01440018002 0x6a619682768053)) (q (w 0x6d616682c5059d 0x4206ac70501a9 0x1e428380e3034a 0x6400d80308023) (w 0x6e0ed80608033 0xad2066c0cd02b9 0xf4295415d8366 0xd8426781f4807b))) (q (q (w 0x128c25c80dd037e 0x12b40ea81d7080a 0x3bc09540dd8342 0x29c0f580dd01ee) (w 0x1942f940dd8652 0x92c01440ef8c16 0x6fe16f81268377 0x3cc09781390355)) (q (w 0x6ae177860c8273 0x16820e2c2fb0ba9 0x1962d585a500ca 0x42e136810b048d) (w 0x1292037c06f0a7d 0x114421c840f0076 0x55c16a403b83b6 0x20ca07fc0ff082e)))))) (q (q (q (q (q (w 0x82c071825703e6 0x4440d581c782aa 0x6e43ad41ab82aa 0x13920dcc30d04a2) (w 0x69c0ac84ed056a 0x73600b806d088e 0x5a421581790519 0x7360e680170c22)) (q (w 0xd520eac14d03d1 0x4fc0ea41d78832 0x29c0f58187023e 0x190a08fc1690872) (w 0xa6a0eac10d027a 0x29c0f5811f03c6 0xeec1ec81ef0246 0x102407185a70a96))) (q (q (w 0x10ac0ea81a1095a 0x16b42d581cd02d2 0xe09c8002823f 0x10e421581c70a39) (w 0x5a091c1a502d2 0x38c27c411f823e 0x111c41980170532 0x47c0b4843900da)) (q (w 0x71e16e868e8273 0x181c29c81d90415 0x55409c80170246 0x1ffc085411f823e) (w 0xcb408f80c904da 0xa6a085c1cd0306 0x111c0b281eb03ca 0x47e0d0840900da)))) (q (q (q (w 0x47c0cf81a30de1 0x16ac2d980e303aa 0x152c2d385ad03de 0x68420481690856) (w 0x48c01d411f8216 0x187c276403b8c0e 0x5c0368447023e 0x6ac01d8612823f)) (q (w 0x5a421c842b023e 0x16a01dc0170216 0x61c0c581e5027e 0x1b4223816503d6) (w 0x143202dc1690872 0x38c0ea805b034a 0x16b42d585b3002e 0x10ac01d854b0b4e))) (q (q (w 0x61a02dc10b02d2 0x154029815f01c2 0x56c03f85d7021e 0xec196818300d2) (w 0x38c30185690872 0x184c12b813f03aa 0x3140b4842b00b6 0x5c08588e50c1a)) (q (w 0x17d40bb85408077 0x16c08588e50076 0x1f04271403b802e 0x16c00b803b0036) (w 0x139200dc06d088e 0x111c0d9815d02b2 0x50409a403b80da 0x1682029c8dd09fe))))) (q (q (q (q (w 0x7143f240558576 0x23cc195405b8b92 0x1d402d822301de 0x1a6186817c80b7) (w 0x99a03ac0fd0179 0x2140da82a50056 0xd242d5402b8116 0xd5c132407f8b42)) (q (w 0x4840c281b1061a 0x1472042c2dd0522 0x2f62d6853b02ba 0x38627d82bf0a75) (w 0x3be27782bf0a5d 0x76415a863f0381 0x444077817f09ca 0x10ac036844701c2))) (q (q (w 0x14a07ec169081e 0x2ec2774053914a 0xae4099410b8a22 0xf202ac055087a) (w 0xf600d85870ae6 0xa72087c2510eb5 0x143427181d30222 0x54c15881af0e9e)) (q (w 0x43c05e81b90462 0x5c0858251061a 0x272085c06d088e 0x9cc05380ed0366) (w 0x28a04ec0170216 0x16c427f80170282 0x1c4147409d813a 0x13b4083829880e3)))) (q (q (q (w 0x16b402881ba8147 0x168427685a50b56 0x4440bf84e2820f 0x3bc070803b8076) (w 0x5c0158153020e 0x2740b4842b007a 0x5a42158052807b 0x33201ec017007a)) (q (w 0x16204ec09908e2 0x16b412c82230122 0x16942d580650a1a 0x16604c847109da) (w 0x13aa032c0dd0a75 0x14ac0ec80ed0282 0x24600b801b0b0e 0xf543be817b02d9))) (q (q (w 0x27c14340cd8206 0x14d40328538813f 0x1b940368447056a 0x1e404e40658566) (w 0x376066819905a2 0xf404580850499 0x2cc04f40858122 0x52c09d82830162)) (q (w 0x51c17082e30252 0x2e204fc03d061a 0x33411180fd05a2 0x67427c84ef09da) (w 0x9cc07680a70282 0xcc0428153013e 0xf404c84710122 0x1542d04033802e))))))))) (q (q (q (q (q (q (q (w 0x1e407e805880ab 0xac0a982d1013a 0x5c01980550122 0x6740328058810b) (w 0x1540578085019a 0xacc31c83bb07b2 0xcc048802b02a6 0x1fa02ac03d002e)) (q (w 0xe641e9834d01fa 0x1e40cb814901ca 0x37416880db013a 0x9cc053819d019a) (w 0xcc015815300aa 0xf400b82b30c72 0xec05e402b8122 0x10ac02980a300e2))) (q (q (w 0x5c0368169088e 0xee0a080ec8067 0x218c19681c3055d 0xac14b8003025e) (w 0x13b2001c0910066 0xee13980170076 0xac048832d00d2 0x13d402e403d8066)) (q (w 0x4f40a0840f0222 0x3b40b480e101ea 0x9cc01e8053814e 0x5c00d832d00d2) (w 0xce01580330122 0x14c01980030075 0x9cc01580170036 0x2a4001c0330006)))) (q (q (q (w 0xae05280028037 0xa019c0a10005 0x744001403b839e 0x14e0a88002807b) (w 0xa02ac1150005 0x7e400140598d0a 0x1960fd800280bb 0xa034c2690005)) (q (w 0x64400140718f76 0x216140800280ff 0xa048c1950005 0xa8c001409d815a) (w 0x28647a8002813f 0xa051c4590005 0x132400140a586a2 0x2b611680028153))) (q (q (w 0xa021c0430005 0x2ac00140af8daa 0x2c60b080028157 0xa059c1dd0005) (w 0x4940014035806a 0x2f616180028173 0xa066c7610005 0x124001406780ce)) (q (w 0x1ae03580028093 0xa06ec84d0005 0x23c40014027804e 0x24e049800281c3) (w 0xa077c6810005 0x23fc2c540038016 0x1542005c5950b1e 0x25c0518059006e))))) (q (q (q (q (w 0xbda01bc0330056 0x167202cc309028a 0x79c08240a3857a 0x165a07ac52b0b3a) (w 0x59c07a400b8016 0x6f4030851081eb 0x98412581ca80c3 0x9ac3ae40fd849e)) (q (w 0x18407e85f50a66 0x5a4228809908fa 0x171c2a9824880c3 0x18c0ba825f045e) (w 0x26423e82fd01ae 0x5340cf818680c7 0x3dc08681d68207 0xc2062c101018a))) (q (q (w 0x3e407f40018002 0x6409881f103d6 0x68420488d9095a 0x38c0818001021a) (w 0x1200cc1690872 0x19340c58157003a 0x4dc3fd80c5034e 0x10e421581030032)) (q (w 0x8cc000811302d2 0xc40d0840911b2 0x78c0b2400181c6 0xdbc1c14005835a) (w 0x35c36f81648033 0xb2c046819d02c6 0x12408c82a50122 0x3ac06782c0803b)))) (q (q (q (w 0x2d2018c035047e 0x45a046c057102e 0x2a405e811d01a6 0x23604680a88123) (w 0xb2422980110549 0x2a604582a48023 0x722062c1170075 0xca400040cf8282)) (q (w 0x145c28e851b0a0a 0x2ac04e82aa8003 0x2ae02280bc813b 0x152406c826308a5) (w 0x2ac04840d38aa2 0x384060803c8157 0x15e02b80b48183 0x612040c00d0102))) (q (q (w 0x9541ab86b1003e 0xb7407381c7041e 0x35e10d818a803f 0x10e4375800b016e) (w 0x15cc0b4807308a2 0x13403c822b003e 0x2f405a810900aa 0xbc00b80a10156)) (q (w 0x29c0c785008017 0x1560ce801f82b2 0x6c43bb827d0286 0x2c00b82dd024e) (w 0x2862b9801e80e7 0x2e005801700e6 0x2c04780ab0169 0x3404180568017)))))) (q (q (q (q (q (w 0x2c006808c80af 0x11c11580a88017 0x10b402b808b0d06 0xb740df8040801b) (w 0x8740d981788083 0x340208169003e 0xbc045842d009e 0x106060800a801b)) (q (w 0x3ec09080190251 0xd40c4868f06b2 0xab403d4019836e 0x1dc186823d02d6) (w 0x13c405d8512809f 0x33c07640578bca 0xf40e9814900e7 0x1e405a80450076))) (q (q (w 0xaa4027805700b6 0x2640d08471095a 0xf600b80430032 0xc600b80550061) (w 0x50427181b309fd 0x12f4037801f057a 0x7c021c18100da 0xf40188057008b)) (q (w 0x5c005800d0082 0x242005c00b0102 0x360058009000e 0x24c01a804900a9) (w 0xc604380b50046 0x5c4387880f0189 0x840da88b50336 0x8c0128009000e)))) (q (q (q (w 0x1ca004c087016a 0x45c0a4803b03a6 0x684256804900e2 0x2404e8057008a) (w 0x3404380b50062 0x1e00b800b000e 0x2624080370cc9 0x120400880d30cad)) (q (w 0xb3411480e68017 0x35a006c08905ba 0x405b81a500fa 0x2c006815b02de) (w 0x5a421c845107b2 0x6c019809908fa 0x5c00380970056 0x2dc017815a8003))) (q (q (w 0x1b740a080f500c2 0x5a42288001003e 0x1c00b801b012e 0x4c06581588003) (w 0x1fc049800b817e 0xcc01580190092 0x360008017000e 0x34019802b0011)) (q (w 0x4ac2ef4009800e 0x4ac2f640118bc2 0x8d400880fd0bde 0xb0406d8149069a) (w 0x67401a80ad032e 0x68400f847d095a 0x25c01380870132 0x400680090036))))) (q (q (q (q (w 0x252000c017000e 0x21c401f80af05fa 0x13bc27984eb03a6 0x11f40ac80a709f6) (w 0xcc04b85730132 0x1c00080170036 0x5c061800a8013 0x2e00380330056)) (q (w 0x13fc2798063035d 0x12b40c6809709c6 0x36003801b0342 0x18c096839d0be5) (w 0xfac063827b04f2 0xe6409b80df0236 0x8d4072805102fe 0x6740e981930292))) (q (q (w 0x340a08159020a 0x12b400e8057031a 0x68423184510856 0x3a4154809902d2) (w 0x2c00a80870006 0x25c0048049022e 0x5c00d80330056 0x15a001c0070002)) (q (w 0x7c0ce80ad0086 0xc050800b0142 0x600380170002 0xe28881a50b15) (w 0x19404f80e9001d 0x46416381a90166 0x344090802d0ef2 0x2c402e804b044a)))) (q (q (q (w 0x40298067065a 0xa0c09480f0800f 0x26000812f0192 0x2e00d80f300ed) (w 0x6c06e876d0171 0x352006c00100a6 0x5240a7809b00f2 0xfb41f580af06de)) (q (w 0x3e000803f03fa 0x1b7428d8141044d 0x2400f8003034a 0x240514003802e) (w 0xc29584eb0282 0x11c0774003802e 0xb941068253107a 0x2c186822b030a))) (q (q (w 0x7c000801b00b2 0x2600b80030ae6 0x29c27581d3001d 0x2400b803902b2) (w 0x419680030ae6 0x61c03e87488017 0xfc05781490136 0x3e0b48439002e)) (q (w 0x5cc17e805f0ff1 0x92c0d780050052 0x166c295858f0b2a 0x16442c585970a16) (w 0x11f40e9800f0a8e 0x2640f580a7088e 0x5c005815b00da 0x7c00185730012))))))) (q (q (w 0xe0018573002e 0x1940cb832d00e9 0x400180530116 0x13424882f8800b) (w 0x6c00680dd019a 0xcb4042806b00d2 0x40018053000a 0x1ac00d80a4800b)) (q (w 0x1c002832d0162 0x800300a6 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u103 := (R u127 (R u120 (R u119 Z2840 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2532280 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u34 (R u1 Z1666 1) 34),Z3324,Z4150⟩,⟨(R u79 Z550 79),Z2064,Z3756,(R u79 Z550 79)⟩,⟨(R u82 Z1007 82),Z2338,(R Z3917 u72 72),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R u120 Z2897 120),(R Z4031 u87 87),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1754,Z3536,(R u65 Z125 65)⟩,⟨(R u79 Z656 79),(R Z2112 u97 97),Z3813,(R u79 Z656 79)⟩,⟨(R u18 Z1089 18),(R u112 (R u80 Z2474 80) 112),(R Z3938 u76 76),(R u18 Z1089 18)⟩,⟨Z1397,Z2990,(R Z4053 u103 103),Z1397⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1839 98),Z3595,(R u65 Z221 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2194 u59 59),Z3861,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1190 32),Z2598,(R Z3960 u78 78),(R u32 Z1190 32)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z3093 u59 59),(R Z4093 u117 117),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1937 98),Z3684,(R u1 Z426 1)⟩,⟨Z934,(R u112 Z2261 112),Z3886,Z934⟩,⟨Z1268,(R (R Z2722 u55 55) u61 61),Z4011,Z1268⟩,⟨Z1510,(R Z3201 u61 61),(R Z4119 u117 117),Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u34 Z1715 34),Z3333,(R Z4155 u115 115)⟩,⟨(R u79 Z556 79),Z2076,Z3787,(R u79 Z556 79)⟩,⟨Z1023,(R u112 Z2356 112),(R (R Z3922 u76 76) u87 87),Z1023⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2934 u59 59) u61 61),Z4036,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),Z1781,Z3542,(R u65 Z129 65)⟩,⟨(R u79 Z660 79),(R u34 Z2122 34),Z3833,(R u79 Z660 79)⟩,⟨(R u82 Z1113 82),Z2499,(R (R Z3943 u78 78) u87 87),(R u82 Z1113 82)⟩,⟨Z1404,Z2995,Z4058,Z1404⟩⟩,⟨⟨(R u65 Z237 65),Z1854,Z3615,(R u65 Z237 65)⟩,⟨(R u82 Z901 82),(R (R Z2217 u111 111) u123 123),Z3868,(R u82 Z901 82)⟩,⟨Z1235,(R (R Z2619 u55 55) u59 59),Z3984,Z1235⟩,⟨Z1479,Z3111,(R Z4104 u103 103),Z1479⟩⟩,⟨⟨(R u65 Z446 65),Z1955,Z3716,(R u65 Z446 65)⟩,⟨Z951,(R Z2297 u61 61),(R (R Z3900 u72 72) u87 87),Z951⟩,⟨Z1282,Z2761,Z4015,Z1282⟩,⟨Z1525,(R (R Z3225 u125 125) u128 128),Z4125,Z1525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1737 98),Z3341,(R Z4160 u117 117)⟩,⟨Z575,Z2091,Z3795,Z575⟩,⟨Z1038,Z2363,(R (R Z3928 u76 76) u103 103),Z1038⟩,⟨Z1381,(R (R Z2959 u123 123) u125 125),Z4042,Z1381⟩⟩,⟨⟨Z159,(R u34 Z1800 34),Z3572,Z159⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z2151 98),Z3840,(R u80 (R u79 Z751 79) 80)⟩,⟨Z1132,(R u34 (R u18 Z2551 18) 34),(R Z3950 u78 78),Z1132⟩,⟨(R u32 Z1412 32),Z3004,Z4063,(R u32 Z1412 32)⟩⟩,⟨⟨Z310,Z1887,Z3619,Z310⟩,⟨(R u82 Z909 82),Z2223,Z3876,(R u82 Z909 82)⟩,⟨Z1245,Z2656,(R Z3994 u103 103),Z1245⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R (R Z4109 u103 103) u117 117),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1982 u55 55),Z3722,(R u65 Z452 65)⟩,⟨(R u18 Z972 18),Z2309,(R Z3907 u72 72),(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),(R u120 Z2794 120),(R Z4020 u87 87),(R u18 Z1297 18)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z3229 u128 128),Z4130,(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3489,Z4167⟩,⟨Z624,Z2102,Z3803,Z624⟩,⟨Z1076,(R u63 Z2394 63),(R Z3933 u76 76),Z1076⟩,⟨(R (R Z1392 u95 95) u123 123),Z2965,Z4047,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1827 98),Z3579,(R u1 Z205 1)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2166,Z3849,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),(R (R Z3955 u78 78) u115 115),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3017,Z4083,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z363,(R u34 Z1911 34),Z3637,Z363⟩,⟨(R u82 (R Z916 u66 66) 82),Z2252,Z3882,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1259,(R u120 Z2691 120),Z3998,Z1259⟩,⟨(R u32 Z1503 32),Z3177,Z4114,(R u32 Z1503 32)⟩⟩,⟨⟨Z512,Z2015,Z3737,Z512⟩,⟨(R u18 Z985 18),(R (R Z2326 u111 111) u125 125),(R (R Z3912 u72 72) u115 115),(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),(R u120 (R u119 Z2889 119) 120),(R Z4026 u87 87),(R u82 Z1319 82)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u63 (R u32 Z3268 32) 63),(R Z4144 u117 117),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u34 (R u1 Z1668 1) 34),Z3325,Z4151⟩,⟨(R u79 Z551 79),Z2065,Z3763,(R u79 Z551 79)⟩,⟨(R u82 Z1010 82),Z2339,(R (R Z3918 u76 76) u78 78),(R u82 Z1010 82)⟩,⟨Z1341,(R (R u120 Z2911 120) u128 128),(R Z4032 u87 87),Z1341⟩⟩,⟨⟨(R u65 Z126 65),Z1763,Z3538,(R u65 Z126 65)⟩,⟨(R u79 Z657 79),(R Z2114 u97 97),Z3817,(R u79 Z657 79)⟩,⟨(R u82 Z1103 82),(R u112 (R u80 Z2476 80) 112),(R Z3939 u76 76),(R u82 Z1103 82)⟩,⟨(R u32 Z1399 32),Z2991,Z4054,(R u32 Z1399 32)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1840 98),Z3596,(R u65 Z226 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2195 u59 59),Z3863,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1196 32),Z2610,(R Z3981 u87 87),(R u32 Z1196 32)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3094 u59 59),Z4097,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z429,(R u98 Z1942 98),Z3686,Z429⟩,⟨Z935,(R u112 Z2266 112),(R (R Z3895 u72 72) u76 76),Z935⟩,⟨Z1273,(R (R Z2724 u55 55) u61 61),Z4012,Z1273⟩,⟨(R u32 Z1512 32),Z3220,Z4121,(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 (R Z1729 u2 2) 34),Z3335,(R Z4156 u115 115)⟩,⟨(R u79 Z557 79),Z2077,Z3789,(R u79 Z557 79)⟩,⟨Z1025,(R u112 Z2357 112),(R Z3923 u76 76),Z1025⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2935 u59 59) u61 61),(R Z4038 u103 103),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1795 u97 97) u103 103) u115 115),Z3543,(R u65 Z130 65)⟩,⟨Z663,(R u34 Z2125 34),Z3835,Z663⟩,⟨(R u82 Z1115 82),Z2512,(R Z3944 u78 78),(R u82 Z1115 82)⟩,⟨(R u32 Z1406 32),Z2997,(R Z4059 u115 115),(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z238 65),Z1866,Z3616,(R u65 Z238 65)⟩,⟨(R u82 Z903 82),(R (R Z2219 u111 111) u123 123),Z3873,(R u82 Z903 82)⟩,⟨Z1236,(R (R Z2620 u55 55) u59 59),Z3985,Z1236⟩,⟨(R (R Z1495 u95 95) u125 125),Z3112,(R Z4106 u103 103),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),Z1962,Z3718,(R u65 Z447 65)⟩,⟨(R (R Z966 u87 87) u115 115),(R Z2299 u61 61),(R Z3901 u72 72),(R (R Z966 u87 87) u115 115)⟩,⟨Z1285,Z2762,Z4016,Z1285⟩,⟨Z1533,(R (R Z3226 u125 125) u128 128),Z4126,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1739 98),Z3410,(R Z4161 u117 117)⟩,⟨(R Z588 u16 16),Z2093,Z3799,(R Z588 u16 16)⟩,⟨Z1039,(R u112 Z2367 112),(R Z3929 u76 76),Z1039⟩,⟨(R Z1388 u95 95),(R (R Z2960 u123 123) u125 125),Z4043,(R Z1388 u95 95)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u34 Z1802 34),Z3574,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z2154 98),Z3841,(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R Z3951 u78 78),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 Z1413 32),Z3013,Z4064,(R u32 Z1413 32)⟩⟩,⟨⟨Z316,(R (R (R Z1901 u97 97) u103 103) u117 117),Z3620,Z316⟩,⟨(R u82 Z910 82),Z2233,Z3879,(R u82 Z910 82)⟩,⟨Z1247,(R Z2670 u56 56),Z3995,Z1247⟩,⟨Z1500,(R (R Z3119 u123 123) u128 128),(R Z4111 u103 103),Z1500⟩⟩,⟨⟨Z460,(R Z1983 u55 55),Z3724,Z460⟩,⟨(R u18 Z974 18),(R (R Z2323 u111 111) u125 125),(R Z3908 u72 72),(R u18 Z974 18)⟩,⟨(R u18 Z1303 18),Z2799,(R (R Z4022 u87 87) u103 103),(R u18 Z1303 18)⟩,⟨(R u32 Z1617 32),(R u63 Z3235 63),Z4131,(R u32 Z1617 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1746,Z3493,(R u1 Z101 1)⟩,⟨Z625,Z2103,Z3806,Z625⟩,⟨(R u18 Z1081 18),(R u63 Z2396 63),(R (R Z3934 u76 76) u115 115),(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2966,Z4048,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1828 98),Z3589,(R u1 Z206 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2170,Z3854,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R u98 (R u82 Z2583 82) 98),(R (R Z3956 u78 78) u117 117),Z1182⟩,⟨(R (R Z1446 u76 76) u96 96),Z3071,Z4087,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1917 34),Z3639,(R u1 Z420 1)⟩,⟨Z917,(R u112 Z2254 112),Z3883,Z917⟩,⟨Z1260,(R Z2697 u115 115),(R Z4005 u115 115),Z1260⟩,⟨(R u32 Z1504 32),Z3194,Z4116,(R u32 Z1504 32)⟩⟩,⟨⟨Z516,Z2018,Z3738,Z516⟩,⟨(R u82 Z997 82),(R (R Z2328 u111 111) u125 125),(R (R Z3913 u72 72) u117 117),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R u120 (R u119 Z2891 119) 120),(R Z4027 u87 87),(R u82 Z1323 82)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u63 (R u32 Z3271 32) 63),Z4147,(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u34 (R u1 Z1669 1) 34),Z3328,Z4152⟩,⟨Z554,Z2070,Z3773,Z554⟩,⟨(R u82 Z1011 82),Z2348,(R Z3920 u76 76),(R u82 Z1011 82)⟩,⟨Z1343,Z2912,(R Z4033 u87 87),Z1343⟩⟩,⟨⟨(R u65 Z127 65),Z1764,Z3539,(R u65 Z127 65)⟩,⟨(R u79 Z658 79),(R Z2115 u97 97),Z3823,(R u79 Z658 79)⟩,⟨(R u82 Z1107 82),(R u112 (R u80 Z2479 80) 112),(R Z3941 u78 78),(R u82 Z1107 82)⟩,⟨(R u32 Z1400 32),Z2992,Z4055,(R u32 Z1400 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1850,Z3602,(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2196 u59 59),Z3864,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1199 32),(R (R Z2615 u55 55) u59 59),(R Z3982 u87 87),(R u32 Z1199 32)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z3095 u59 59),Z4099,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1943 98),Z3688,(R u65 Z440 65)⟩,⟨Z936,(R Z2273 u76 76),(R (R Z3896 u72 72) u78 78),Z936⟩,⟨Z1274,(R (R Z2726 u55 55) u61 61),Z4013,Z1274⟩,⟨(R u32 Z1513 32),Z3222,Z4122,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1735 98),Z3337,(R Z4157 u115 115)⟩,⟨Z558,Z2083,Z3791,Z558⟩,⟨Z1027,(R u112 Z2358 112),(R Z3924 u76 76),Z1027⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2938 u59 59) u61 61),Z4039,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z139,(R (R (R Z1798 u97 97) u103 103) u115 115),Z3553,Z139⟩,⟨Z664,(R u98 Z2145 98),Z3837,Z664⟩,⟨(R u82 Z1120 82),(R (R (R Z2537 u97 97) u115 115) u117 117),(R Z3945 u78 78),(R u82 Z1120 82)⟩,⟨(R u32 Z1407 32),Z2998,(R Z4060 u117 117),(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z239 65),Z1867,Z3617,(R u65 Z239 65)⟩,⟨(R u82 Z906 82),(R (R Z2221 u111 111) u123 123),Z3874,(R u82 Z906 82)⟩,⟨Z1239,Z2647,Z3989,Z1239⟩,⟨(R (R Z1496 u95 95) u125 125),Z3113,(R Z4107 u103 103),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),Z1969,Z3719,(R u65 Z449 65)⟩,⟨Z970,(R Z2300 u61 61),(R Z3902 u72 72),Z970⟩,⟨Z1286,(R Z2779 u56 56),(R Z4017 u87 87),Z1286⟩,⟨Z1535,(R (R Z3227 u125 125) u128 128),(R Z4127 u115 115),Z1535⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1740 98),Z3434,Z4165⟩,⟨(R Z590 u16 16),Z2096,Z3800,(R Z590 u16 16)⟩,⟨Z1057,(R u112 Z2369 112),(R Z3930 u76 76),Z1057⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R Z4044 u115 115),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R u34 Z1811 34),Z3575,(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2157 98),Z3847,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),(R Z3953 u78 78),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1424,Z3015,(R Z4079 u103 103),Z1424⟩⟩,⟨⟨Z319,Z1905,Z3632,Z319⟩,⟨(R u82 Z912 82),Z2243,Z3880,(R u82 Z912 82)⟩,⟨Z1248,(R Z2673 u56 56),Z3996,Z1248⟩,⟨(R u32 Z1501 32),(R (R Z3120 u123 123) u128 128),(R Z4112 u103 103),(R u32 Z1501 32)⟩⟩,⟨⟨Z471,(R Z1984 u55 55),Z3733,Z471⟩,⟨(R u18 Z981 18),(R Z2324 u111 111),(R Z3910 u72 72),(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),(R Z2804 u117 117),(R Z4023 u87 87),(R u18 Z1306 18)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4132,(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1751,Z3495,(R u1 Z103 1)⟩,⟨Z627,Z2106,Z3809,Z627⟩,⟨(R u18 Z1083 18),(R u63 Z2399 63),(R (R Z3935 u76 76) u117 117),(R u18 Z1083 18)⟩,⟨Z1394,Z2968,Z4049,Z1394⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1836 98),Z3591,(R u1 Z207 1)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2191 u59 59),Z3858,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1184 32),(R u98 (R u82 Z2586 82) 98),(R Z3958 u78 78),(R u32 Z1184 32)⟩,⟨Z1447,Z3085,Z4088,Z1447⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1932 98),Z3682,(R u1 Z423 1)⟩,⟨Z922,(R u112 Z2255 112),Z3884,Z922⟩,⟨Z1262,Z2719,(R Z4006 u115 115),Z1262⟩,⟨Z1507,(R Z3199 u61 61),Z4117,Z1507⟩⟩,⟨⟨Z522,(R u120 (R u112 Z2051 112) 120),Z3739,Z522⟩,⟨(R u82 Z998 82),Z2329,(R Z3915 u72 72),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R u120 (R u119 Z2892 119) 120),(R (R Z4028 u87 87) u115 115),(R u82 Z1325 82)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z3317,Z4148,(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 Z1714 34),Z3331,(R (R Z4153 u115 115) u117 117)⟩,⟨(R u79 Z555 79),Z2074,Z3784,(R u79 Z555 79)⟩,⟨Z1021,Z2349,(R Z3921 u76 76),Z1021⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2933 u59 59) u61 61),Z4034,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),Z1765,Z3540,(R u65 Z128 65)⟩,⟨(R u79 Z659 79),Z2117,Z3830,(R u79 Z659 79)⟩,⟨(R u82 Z1109 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3942 u78 78),(R u82 Z1109 82)⟩,⟨(R u32 Z1401 32),Z2994,Z4057,(R u32 Z1401 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1852,Z3614,(R u65 Z233 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2200,Z3866,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z2616 u55 55) u59 59),Z3983,(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z1478,(R Z3096 u59 59),(R Z4103 u103 103),Z1478⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),Z3703,(R u65 Z443 65)⟩,⟨Z937,Z2276,(R Z3899 u72 72),Z937⟩,⟨Z1277,Z2753,Z4014,Z1277⟩,⟨(R u32 Z1516 32),(R (R Z3224 u125 125) u128 128),Z4123,(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1736 98),Z3339,(R Z4159 u117 117)⟩,⟨(R Z562 u76 76),Z2086,Z3794,(R Z562 u76 76)⟩,⟨Z1037,Z2361,(R Z3926 u76 76),Z1037⟩,⟨Z1370,Z2948,Z4040,Z1370⟩⟩,⟨⟨Z158,Z1799,Z3559,Z158⟩,⟨(R Z669 u78 78),(R u98 Z2148 98),Z3839,(R Z669 u78 78)⟩,⟨Z1130,Z2541,(R (R Z3949 u78 78) u103 103),Z1130⟩,⟨(R u32 Z1411 32),Z3003,Z4062,(R u32 Z1411 32)⟩⟩,⟨⟨Z300,Z1872,Z3618,Z300⟩,⟨(R u82 Z907 82),(R (R Z2222 u111 111) u123 123),Z3875,(R u82 Z907 82)⟩,⟨Z1242,Z2655,(R Z3993 u103 103),Z1242⟩,⟨(R (R Z1497 u95 95) u125 125),Z3117,(R (R Z4108 u103 103) u115 115),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1979 u55 55),Z3721,(R u65 Z450 65)⟩,⟨(R u18 Z971 18),(R Z2302 u61 61),(R (R Z3906 u72 72) u103 103),(R u18 Z971 18)⟩,⟨(R u18 Z1290 18),(R u120 Z2793 120),(R Z4018 u87 87),(R u18 Z1290 18)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z3228 u125 125),(R Z4128 u117 117),(R (R Z1547 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1742 98),Z3488,Z4166⟩,⟨Z618,Z2097,Z3801,Z618⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z2380 u78 78),(R Z3932 u76 76),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R Z4045 u117 117),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z194,(R u98 Z1826 98),Z3577,Z194⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2160 98),Z3848,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),(R Z3954 u78 78),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1429,Z3016,Z4081,Z1429⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R u34 Z1906 34),Z3635,(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R u82 Z914 82),(R u112 Z2250 112),Z3881,(R u82 Z914 82)⟩,⟨Z1251,(R u120 Z2690 120),Z3997,Z1251⟩,⟨(R u32 Z1502 32),(R (R Z3122 u123 123) u128 128),(R Z4113 u103 103),(R u32 Z1502 32)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z2011,Z3735,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u18 Z983 18),(R (R Z2325 u111 111) u125 125),(R Z3911 u72 72),(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),(R u120 (R u119 Z2888 119) 120),(R Z4024 u87 87),(R u82 Z1316 82)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R u63 Z3265 63),(R Z4142 u115 115),(R u32 (R Z1628 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1752,Z3496,(R u65 Z115 65)⟩,⟨Z628,Z2109,Z3810,Z628⟩,⟨(R u18 Z1087 18),(R u112 Z2472 112),(R Z3937 u76 76),(R u18 Z1087 18)⟩,⟨(R u32 Z1395 32),Z2978,Z4051,(R u32 Z1395 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1837 98),Z3594,(R u1 Z211 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2193 u59 59),Z3860,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1187 32),(R u98 (R u82 Z2587 82) 98),(R Z3959 u78 78),(R u32 Z1187 32)⟩,⟨Z1452,(R Z3092 u59 59),(R Z4091 u115 115),Z1452⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1936 98),Z3683,(R u1 Z424 1)⟩,⟨Z924,Z2257,Z3885,Z924⟩,⟨Z1265,(R (R Z2721 u55 55) u61 61),(R Z4008 u117 117),Z1265⟩,⟨Z1509,(R Z3200 u61 61),(R Z4118 u115 115),Z1509⟩⟩,⟨⟨Z528,(R u120 (R u112 Z2054 112) 120),Z3741,Z528⟩,⟨(R u82 Z1000 82),Z2336,(R Z3916 u72 72),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u120 (R u119 Z2895 119) 120),(R (R Z4029 u87 87) u117 117),(R u82 Z1329 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3318,Z4149,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
