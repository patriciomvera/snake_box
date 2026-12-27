import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2499726 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 835674) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 132505178595473) (lf 3408159)) (node (lf 5301723143) (lf 1482805) (lf 53332555816989) (lf 3424599)) (node (lf 1946378251) (lf 139100906021037) (lf 62129454243913) (lf 9663963152)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 203416228479026) (lf 16107462768))) (node (node (node (lf 13355786375) (lf 16912449637) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 6107586579) (lf 3457327)) (node (lf 97316511015053) (lf 31339772698647) (lf 1135030266232471708) (lf 3490145)) (node (lf 33537051025421) (lf 1441222253529661472) (lf 1062978719843958954) (lf 95667712540696)) (node (lf 56628003266567) (lf 7315529805) (lf 134155989614776) (lf 12482723894))) (node (node (lf 900812294652502150) (lf 3288719377) (lf 47834326425623) (lf 3391803)) (node (lf 12013756563) (lf 101716906541208) (lf 106390194929471084095471648) (lf 3539307)) (node (lf 1288081172622163990) (lf 56630151028807) (lf 132507057873069) (lf 102265050841116)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 139104597278908) (lf 12483076154))) (node (node (lf 13624500363) (lf 1080961229026328744) (lf 15101272265) (lf 3342661)) (node (lf 5838921751) (lf 102816283967642) (lf 827491) (lf 3252619)) (node (lf 6509830169) (lf 7047028807) (lf 13577380161131920359472) (lf 12482723875)) (node (lf 102816082665643) (lf 53331750412305) (lf 3293443) (lf 15369617486)))) (node (node (node (node (lf 1204363) (lf 15033213024) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 132506252353737) (lf 3522847)) (node (lf 96216999387275) (lf 4094107701) (lf 68725987057749) (lf 3211609)) (node (lf 3959644179) (lf 851282596235411612) (lf 16175145161) (lf 102264245534736)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 13724936101521842143284) (lf 102266258800686))) (node (node (node (lf 11208417415) (lf 16912449638) (lf 11208417415) (lf 11208417415)) (lf 1360112928808026126) (lf 5973385299) (lf 3162419)) (node (lf 6493974569610265067656) (lf 1396146674501828630) (lf 6510338135) (lf 3424615)) (node (lf 103914386186389) (lf 680003) (lf 1941613) (lf 10201251864)) (node (lf 95668787273890) (lf 15906480331) (lf 68727329235005) (lf 737334))) (node (node (lf 2885804043) (lf 3288670225) (lf 12617996332616565440534) (lf 3522875)) (node (lf 117110136316053) (lf 33539064422427) (lf 123709890896033) (lf 3342701)) (node (lf 1318945) (lf 56630151012359) (lf 139104396091565) (lf 10469720092)) (node (lf 8560118009301034123400) (lf 114363102478534) (lf 25636634718) (lf 131953878499386))) (node (node (lf 918820095555379338) (lf 1466419) (lf 1008925627771322520) (lf 3244363)) (node (lf 84122774184073) (lf 4094124061) (lf 1876195) (lf 3375485)) (node (lf 123705863938193) (lf 14564270279) (lf 132506789224625) (lf 704547)) (node (lf 102816082649227) (lf 62128917192777) (lf 3449251) (lf 138552290541646)))) (node (node (node (node (lf 1105927) (lf 131956428636256) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 8265082710607389065360) (lf 3260709)) (node (lf 113811198713999) (lf 16443154611) (lf 139103322218709) (lf 3440987)) (node (lf 6107389979) (lf 4094042145) (lf 1925227) (lf 123154966773776)) (node (lf 1876149) (lf 129206509461643) (lf 1135041811574325428) (lf 11677679662))) (node (node (lf 9740205152083657170950) (lf 792729753094504590) (lf 7852466261) (lf 3408183)) (node (lf 7674638256168252850312) (lf 3825655861) (lf 6376087631) (lf 3211625)) (node (lf 6936696433977169445004) (lf 1745097) (lf 68726792478797) (lf 10201382936)) (node (lf 3825541159) (lf 14832738445) (lf 14020102025498824769596) (lf 835638))) (node (node (lf 5033517067) (lf 97318524526737) (lf 53332287348809) (lf 3408193)) (node (lf 3691192343) (lf 1414163272302936090) (lf 123709823778976) (lf 3391859)) (node (lf 270361) (lf 113812943986823) (lf 9298226494919463764140) (lf 10469818396)) (node (lf 58827831877675) (lf 114363102445710) (lf 8657969249) (lf 15033172035))) (node (node (lf 43431850270727) (lf 3557187603) (lf 12765570287955625001034) (lf 3457359)) (node (lf 6789122479188201341064) (lf 8389107765) (lf 57731273482311) (lf 3383707)) (node (lf 319523) (lf 15638077641) (lf 132506722107568) (lf 15033172003)) (node (lf 8633913991695816810658) (lf 123709085573325) (lf 3383707) (lf 1876054)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 5704933395) (lf 3309863)) (node (lf 927820697673220230) (lf 16443220149) (lf 139103322218653) (lf 3342685)) (node (lf 102814874558611) (lf 8657510433) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 56628003282983) (lf 5436448843) (lf 1908921) (lf 11677777966))) (node (node (lf 92919001391241) (lf 96218677297294) (lf 16443482325) (lf 3522871)) (node (lf 3422740499) (lf 3825541145) (lf 778319) (lf 3391851)) (node (lf 8117414157133615890572) (lf 1876181) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 7046897705) (lf 44535523106831) (lf 139104664395965) (lf 113262180548666))) (node (node (lf 11476787339) (lf 132503030849681) (lf 12691760790363645214744) (lf 3178821)) (node (lf 5838659603) (lf 103366643826858) (lf 7181492323) (lf 3178869)) (node (lf 794657) (lf 13826056326) (lf 62129722499121) (lf 11677319203)) (node (lf 58827831861259) (lf 62127843434573) (lf 3187075) (lf 13825130574))) (node (node (lf 3154239499) (lf 3959840787) (lf 1810525) (lf 3244369)) (node (lf 7969822190145161576584) (lf 95509714816837451367415836) (lf 1612345848116297766) (lf 3506559)) (node (lf 1368227) (lf 8560262142083443769480) (lf 6644457523) (lf 1335398)) (node (lf 1417261) (lf 132505178595529) (lf 3244315) (lf 16912449622))))) (node (node (node (node (node (lf 1138823) (lf 15704342618) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 132506252353741) (lf 3440927)) (node (lf 43433863536647) (lf 3825639475) (lf 68725718605909) (lf 3473751)) (node (lf 3959660571) (lf 139100906021021) (lf 62129454243881) (lf 10939924496)) (node (lf 1384611) (lf 50033081278475) (lf 2007157) (lf 16912449571))) (node (node (node (lf 10134610055) (lf 16913309820) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417126) (lf 102157552558725185994768402) (lf 3506479)) (node (lf 114908697059469) (lf 30239992635415) (lf 1135030266232406172) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 1441222253261226016) (lf 129758144315562) (lf 10200989720)) (node (lf 56628540137479) (lf 7315628109) (lf 2072701) (lf 548918))) (node (node (lf 1138699) (lf 7583703087) (lf 12617996333166656897094) (lf 3440955)) (node (lf 86321931657363) (lf 1531963) (lf 106390194929471083827036192) (lf 3178861)) (node (lf 1288081172622163982) (lf 56630687899719) (lf 139104127639757) (lf 10469531676)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 139104060407996) (lf 15369453626))) (node (node (lf 86321394720907) (lf 1080961229026328720) (lf 123709622395033) (lf 3211591)) (node (lf 47832446984199) (lf 1548349) (lf 860261) (lf 3449251)) (node (lf 6509830161) (lf 5973352521) (lf 132507057856721) (lf 12483584058)) (node (lf 129204361732267) (lf 62127843434513) (lf 3326211) (lf 13825261646)))) (node (node (node (node (lf 1335435) (lf 15369764960) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 123709085524113) (lf 3178789)) (node (lf 113809185431691) (lf 7852204085) (lf 68725987057741) (lf 3293529)) (node (lf 6107127827) (lf 4094107697) (lf 16175145129) (lf 113259361976336)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 16980549845) (lf 11677491246))) (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 97318524510375) (lf 6241820755) (lf 3277107)) (node (lf 7674566190327676371080) (lf 1396146674501730326) (lf 6510338127) (lf 3457383)) (node (lf 121506572230805) (lf 811075) (lf 68727060930667) (lf 10201284632)) (node (lf 92370185240710) (lf 14832771277) (lf 68726792364093) (lf 15033172022))) (node (node (lf 5033287691) (lf 7583703081) (lf 1777753) (lf 3277117)) (node (lf 1237015) (lf 32439015923739) (lf 123709622460577) (lf 3285391)) (node (lf 2214830105) (lf 56630687883271) (lf 132507057627309) (lf 123155772080156)) (node (lf 1400875) (lf 936862535504150670) (lf 8658067569) (lf 138550948364346))) (node (node (lf 918828892453707914) (lf 32439284441139) (lf 51133398278171) (lf 3342667)) (node (lf 101715094462613) (lf 8389107771) (lf 1908965) (lf 3391869)) (node (lf 123705863905425) (lf 15638012103) (lf 132506990739664) (lf 1335382)) (node (lf 129205167055019) (lf 62128917192721) (lf 3482023) (lf 737366)))) (node (node (node (node (lf 1543626759) (lf 138553498501216) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 50033618231379) (lf 3309861)) (node (lf 113811198697611) (lf 12685090997) (lf 123709890928797) (lf 3473755)) (node (lf 50031738707987) (lf 8657543201) (lf 59930565173323) (lf 15369109520)) (node (lf 1026919682631073954) (lf 113263389532298) (lf 2007273) (lf 123156980039726))) (node (node (lf 84122371432583) (lf 96768768688294) (lf 7852499029) (lf 3424567)) (node (lf 7674638256168252833928) (lf 3825655849) (lf 778331) (lf 3260777)) (node (lf 8117288054694580748428) (lf 1876169) (lf 68726792478765) (lf 128653061865496)) (node (lf 7046766631) (lf 15906480269) (lf 14020102025498287898684) (lf 15704342582))) (node (node (lf 9597722763) (lf 132503030849709) (lf 53332287348761) (lf 3506497)) (node (lf 5838675991) (lf 1414162721943142426) (lf 123709555343520) (lf 3424627)) (node (lf 6509830169) (lf 13826064583) (lf 9298240007367613317292) (lf 128653330300956)) (node (lf 32438747488267) (lf 113813011087502) (lf 1056881) (lf 1876035))) (node (node (lf 3154255887) (lf 32439284424723) (lf 12765570287955625000986) (lf 3490127)) (node (lf 7969714099905612644488) (lf 4094009373) (lf 57731273482279) (lf 3408255)) (node (lf 352291) (lf 15638143177) (lf 1085497268139327664) (lf 15033720928)) (node (lf 8633859947400709554314) (lf 132505178595533) (lf 3293449) (lf 835670)))) (node (node (node (node (lf 4764917767) (lf 15705350250) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 6107619411) (lf 3162411)) (node (lf 44533509398543) (lf 9002857885867424759956) (lf 139103053717661) (lf 3318163)) (node (lf 102814874558603) (lf 1441184869865881632) (lf 130307900137643) (lf 138548129792016)) (node (lf 56628540153895) (lf 6241755211) (lf 16443580633) (lf 128654538260526))) (node (node (lf 110511187435657) (lf 1450033) (lf 14832803989) (lf 3211577)) (node (lf 5570224147) (lf 11511025036863824265240) (lf 1843297) (lf 3441003)) (node (lf 2214813719) (lf 125358554317000) (lf 110016824881924623227781164) (lf 10940022812)) (node (lf 11879653543) (lf 43435743043599) (lf 139104127525053) (lf 12482953274))) (node (node (lf 13624270987) (lf 132503030833297) (lf 15101272277) (lf 3195205)) (node (lf 47832446984211) (lf 103366643826842) (lf 106993846205060452603936802) (lf 3277173)) (node (lf 2214830105) (lf 1646665) (lf 13577380161132188991568) (lf 11678277678)) (node (lf 90067113590792198824411146) (lf 53331750412361) (lf 3195139) (lf 13825163342))) (node (node (lf 5301723147) (lf 92484965266054652776169490) (lf 53332555817045) (lf 3293523)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 1612345848116068390) (lf 3539327)) (node (lf 1400995) (lf 1663051) (lf 203417436569682) (lf 15704342563)) (node (lf 3288703019) (lf 114912858284177) (lf 3293467) (lf 15033172058))))) (node (node (node (node (node (lf 1204359) (lf 16107044954) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 123709085556881) (lf 3473695)) (node (lf 5301985295) (lf 4094074931) (lf 68725718605901) (lf 3490135)) (node (lf 6107144219) (lf 139100905971869) (lf 13282128667113555558440) (lf 95667175669776)) (node (lf 1417379) (lf 58829174300683) (lf 8389566549) (lf 16912769148))) (node (node (node (lf 11208351879) (lf 15704342630) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417102) (lf 1728658) (lf 3522863)) (node (lf 97317584773263) (lf 11437233557518980268054) (lf 1135028616360984732) (lf 3539297)) (node (lf 121506840682651) (lf 581699) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 68727329366109) (lf 13825065014))) (node (node (lf 1006739467) (lf 3288702993) (lf 12617996333166656897046) (lf 3473723)) (node (lf 99516339658901) (lf 33539064487979) (lf 123709890961617) (lf 3244397)) (node (lf 1288081172622131214) (lf 56630687948871) (lf 139104127639725) (lf 113260167282716)) (node (lf 15637815465) (lf 114912858300559) (lf 1139544861982818492) (lf 12483084346))) (node (node (lf 95118293082253) (lf 1080961229026295952) (lf 15101272217) (lf 3342663)) (node (lf 10134634630) (lf 4094124085) (lf 893029) (lf 3187075)) (node (lf 88521223381137) (lf 7047094345) (lf 132507057856689) (lf 13825064995)) (node (lf 102815948431499) (lf 62128917192781) (lf 3350935) (lf 128656685744206)))) (node (node (node (node (lf 1335443) (lf 15033221216) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 132505178546321) (lf 3195173)) (node (lf 96216999387271) (lf 12416622771) (lf 68725987057693) (lf 3359067)) (node (lf 3959644171) (lf 4094107681) (lf 15638012073) (lf 9664380944)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 16980549813) (lf 113261375242286))) (node (node (node (lf 13356032135) (lf 138554169589866) (lf 13356032135) (lf 13356032135)) (lf 97318524510351) (lf 7852433491) (lf 3309875)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 794719) (lf 3506535)) (node (lf 103914386186381) (lf 11953940565911115726914) (lf 62129722712141) (lf 123155503644696)) (node (lf 1384489) (lf 15906513101) (lf 14020102025498824900700) (lf 827446))) (node (node (lf 2885902347) (lf 7583703057) (lf 53332287348821) (lf 3350935)) (node (lf 1677910035) (lf 1414163272303001642) (lf 123709823844560) (lf 3375473)) (node (lf 270365) (lf 98530627489893313900199942) (lf 139104127393965) (lf 10469810204)) (node (lf 32438747504683) (lf 936862535504150670) (lf 8658067553) (lf 704579))) (node (node (lf 1171471) (lf 3691421747) (lf 51133398212635) (lf 3408207)) (node (lf 119307817394327) (lf 68723570860061) (lf 1941733) (lf 3416479)) (node (lf 88521156264080) (lf 13490512009) (lf 132506990739632) (lf 737315)) (node (lf 129205167022219) (lf 101553901350691461298487368) (lf 3514795) (lf 15033172054)))) (node (node (node (node (lf 2617368583) (lf 835685) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 5839167571) (lf 3326245)) (node (lf 113811198697607) (lf 16443187381) (lf 139103322218701) (lf 3490139)) (node (lf 50031738707979) (lf 3825606689) (lf 1630362445917470794) (lf 9664512016)) (node (lf 1368103) (lf 128656552321162) (lf 2007257) (lf 11677769774))) (node (node (lf 92919001325703) (lf 96768768688270) (lf 14832836821) (lf 3473719)) (node (lf 1204243) (lf 3825655833) (lf 6376054863) (lf 3309929)) (node (lf 8117414157133615939732) (lf 1745101) (lf 62129722466349) (lf 131951596797976)) (node (lf 3825606697) (lf 1695823) (lf 139104664527069) (lf 16107044918))) (node (node (lf 13624254603) (lf 97318524493969) (lf 53332287332377) (lf 3522881)) (node (lf 47832447000599) (lf 103916399583387) (lf 1013430876934635680) (lf 3473779)) (node (lf 270353) (lf 113263121064070) (lf 1974385) (lf 131951865233436)) (node (lf 58827831894059) (lf 1712209) (lf 1056865) (lf 835651))) (node (node (lf 5301739535) (lf 3959873587) (lf 12765570287955624935450) (lf 3539279)) (node (lf 7969822190145161576596) (lf 8389107757) (lf 57731273252903) (lf 3441023)) (node (lf 417827) (lf 14564270217) (lf 7852548147) (lf 1876003)) (node (lf 8633913990596238000266) (lf 114912858316945) (lf 3244303) (lf 15704342614)))) (node (node (node (node (lf 9597689991) (lf 16107044965) (lf 9597689991) (lf 9597689991)) (lf 26941189349391) (lf 50033618214931) (lf 3244331)) (node (lf 82209907429036952849055752) (lf 31339772796967) (lf 139103053652125) (lf 3375457)) (node (lf 85772310036618) (lf 1441222253529727024) (lf 129758144512202) (lf 85772107743256)) (node (lf 30239724199943) (lf 7315497035) (lf 16443580601) (lf 131953073193006))) (node (node (lf 756688309946753158) (lf 3288719405) (lf 9003002018649834406036) (lf 3309881)) (node (lf 3422773267) (lf 12416622745) (lf 53332555800657) (lf 3457387)) (node (lf 1812127759) (lf 1630279) (lf 139104396091627) (lf 95667980976156)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 139104597410012) (lf 12482986042))) (node (node (lf 11476885643) (lf 132503030800529) (lf 123709622493337) (lf 3227973)) (node (lf 3691175943) (lf 103366643761306) (lf 15302680738) (lf 3309941)) (node (lf 6509830173) (lf 5436416071) (lf 13577380161132188991536) (lf 442403)) (node (lf 90068884478223274941366282) (lf 62127843434569) (lf 3227907) (lf 123159127523406))) (node (node (lf 43433863536651) (lf 102816485367955) (lf 53332555817037) (lf 3359063)) (node (lf 1269787) (lf 139100906021045) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 1466531) (lf 50033081294923) (lf 203417436569650) (lf 15704809578)) (node (lf 4094009387) (lf 132506252353743) (lf 3490077) (lf 827482))))) (node (node (node (node (node (lf 1335431) (lf 16912449626) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 132505178579089) (lf 3490079)) (node (lf 81605370723237347941498886) (lf 7852171315) (lf 68725718605853) (lf 3539287)) (node (lf 50031738724379) (lf 139100905906333) (lf 13282160193960214593576) (lf 9664118800)) (node (lf 1417385) (lf 58829979607051) (lf 8389566517) (lf 11677384750))) (node (node (node (lf 13355835527) (lf 16107044966) (lf 13355835527) (lf 13355835527)) (lf 1360113478899384334) (lf 1744981) (lf 3211569)) (node (lf 114910844559503) (lf 1396146674501828646) (lf 6510338139) (lf 3162467)) (node (lf 86322065875085) (lf 614467) (lf 129207784521898) (lf 113259898847256)) (node (lf 96218610196615) (lf 14832738507) (lf 68727329366077) (lf 704566))) (node (node (lf 1812062219) (lf 7583703085) (lf 12617996333166656798742) (lf 3506491)) (node (lf 117108525703317) (lf 33539064487963) (lf 123709890961569) (lf 3309933)) (node (lf 1288081172219478030) (lf 47834057990151) (lf 139104396091597) (lf 10469687324)) (node (lf 15637749897) (lf 113813078204559) (lf 1056863) (lf 128655343566906))) (node (node (lf 112710479126669) (lf 1080961228892078224) (lf 14564270233) (lf 3162443)) (node (lf 1253401) (lf 4094124077) (lf 958565) (lf 3219847)) (node (lf 123705863938201) (lf 14027399367) (lf 132507057660081) (lf 13825761358)) (node (lf 129205167038635) (lf 53331750395921) (lf 3416479) (lf 131955220676686)))) (node (node (node (node (lf 89070240874630) (lf 128657893703776) (lf 89070240874630) (lf 89070240874630)) (lf 12685025453) (lf 132506252353681) (lf 3227941)) (node (lf 113809185431687) (lf 12685058227) (lf 105181121517887267174711324) (lf 3391835)) (node (lf 6107127819) (lf 8657543225) (lf 1080992018976014504) (lf 9664413712)) (node (lf 1876141) (lf 129206509478091) (lf 16443416757) (lf 11677646894))) (node (node (node (lf 7305658333200028598407) (lf 138554572243056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218744414351) (lf 6241853525) (lf 3359031)) (node (lf 7674638256168252850316) (lf 1515577) (lf 6376087639) (lf 3178857)) (node (lf 121506572230797) (lf 1679561) (lf 62129722712109) (lf 15369175064)) (node (lf 3288670247) (lf 15906611405) (lf 14020102025498824900668) (lf 1876022))) (node (node (lf 5033385995) (lf 91882494582086001678942224) (lf 48934106603545) (lf 3375425)) (node (lf 47830433718291) (lf 1414163272303001626) (lf 123709823844512) (lf 3482023)) (node (lf 2214797329) (lf 98531217785703672605851654) (lf 8855504637150434525356) (lf 15369207836)) (node (lf 58827026571307) (lf 114363102478478) (lf 1056893) (lf 737347))) (node (node (lf 1140973579) (lf 3959857203) (lf 50033349713947) (lf 3440975)) (node (lf 119307280490633) (lf 4094074909) (lf 2007269) (lf 3359103)) (node (lf 123156108116112) (lf 14564335817) (lf 132506990543024) (lf 1335386)) (node (lf 6862972516324592599178) (lf 101553901283135817486237712) (lf 3547567) (lf 827478)))) (node (node (node (node (lf 4764852231) (lf 1876070) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 6107603027) (lf 3162407)) (node (lf 783705509597364358) (lf 12685058197) (lf 123709890863261) (lf 3539291)) (node (lf 85232590957988797898440714) (lf 8657510449) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 30239724216359) (lf 1679437) (lf 1908953) (lf 15369355310))) (node (node (lf 110511187370119) (lf 96768768655502) (lf 16443449557) (lf 3506487)) (node (lf 1812127763) (lf 3825639449) (lf 778327) (lf 3342697)) (node (lf 8117414157133615939724) (lf 1876173) (lf 110016382146554406048989228) (lf 138548666662936)) (node (lf 7046832169) (lf 44535523139599) (lf 139104664527037) (lf 16912449590))) (node (node (lf 10403045515) (lf 132503030849705) (lf 53332287234073) (lf 3547567)) (node (lf 3691175955) (lf 846779546229620890) (lf 1859683) (lf 3506547)) (node (lf 6509830161) (lf 13423403142) (lf 62129722695729) (lf 138548935098396)) (node (lf 58827026554891) (lf 53331750412365) (lf 3162371) (lf 16107044931))) (node (node (lf 43433863553039) (lf 3691405331) (lf 12765570287405265141786) (lf 3211601)) (node (lf 7969822186296669536392) (lf 8389107741) (lf 1612345848116297798) (lf 3473791)) (node (lf 811043) (lf 15638012041) (lf 7852417075) (lf 835619)) (node (lf 8633913991695749628042) (lf 123709085573321) (lf 3375377) (lf 16107044950)))) (node (node (node (node (lf 11208302727) (lf 16108003440) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 5839151123) (lf 3309867)) (node (lf 79724190736521) (lf 31339772796951) (lf 1008927826794610844) (lf 3408225)) (node (lf 1286173) (lf 1441222253529727008) (lf 129758144512170) (lf 10939990040)) (node (lf 56628540203047) (lf 6241787981) (lf 16443449529) (lf 138550143057966))) (node (node (lf 900812294115631238) (lf 3288719401) (lf 48934106587159) (lf 3359035)) (node (lf 5570256915) (lf 12416524441) (lf 106390194929471084095537184) (lf 3506539)) (node (lf 6375563287) (lf 47834058006599) (lf 132507057873101) (lf 10469425180)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 139104597409980) (lf 123157785346106))) (node (node (lf 13624369291) (lf 797232803100295312) (lf 14564368537) (lf 3293509)) (node (lf 5838659591) (lf 846779546229620890) (lf 1876069) (lf 3342709)) (node (lf 2214797329) (lf 5973286983) (lf 13577380161132188794928) (lf 1335350)) (node (lf 90068884532266470469812234) (lf 62128917192783) (lf 3260675) (lf 13825253454))) (node (node (lf 3154239495) (lf 98968060313746) (lf 68725987057755) (lf 3408215)) (node (lf 1946378259) (lf 103916399599773) (lf 1908841) (lf 85771570872336)) (node (lf 1859747) (lf 58829979623499) (lf 203417436438578) (lf 16107044899)) (node (lf 7315234859) (lf 123709085573265) (lf 3359007) (lf 1876058))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20c612682430e09 0x20ce1ef84ab0779 0xf3a41ac36f0675 0x17fa41bc3d306ce) (w 0x20e632785ff8de2 0xc8241dc6f10c9d 0x4440a0483d9072 0x21061fa83ce907f)) (q (w 0x17bc32a48438122 0x211608887be8cab 0x564423c4ad0985 0x212e2ff869c9093) (w 0x1bbc2e4484d828a 0x1bc4377484f8be2 0x214e2e488518d3a 0x1bc431f48558986))) (q (q (w 0x1aae2f586aa8c7f 0xe9441a485789fa 0x1b3242dc3d110b3 0xcea42ec6ef0de2) (w 0x18221fdc3f507f6 0x1b84362485f8bde 0x14e619685390cba 0x88a430c1eb0471)) (q (w 0x90c1914863833e 0x219e37c85c890cb 0x18242e485ef0df5 0x21a617487548c13) (w 0x564435c1110285 0x216e42d83d290db 0x21be25684b30ff5 0x1c42438c1d50449)))) (q (q (q (w 0xf42439c15902aa 0x1b94314487587fe 0x21de175831c8c53 0xd9c1aa83f30675) (w 0x54c068814486ab 0x82c10685be90f3 0x21f631f864e90f7 0x147243fc53d0ad5)) (q (w 0xff426948818a7a 0x221618182da9107 0x1a82443c76b001d 0x222632986a18d46) (w 0x134a338c6cf0ce1 0x1754396488b8812 0x19ce3518672911b 0x1302447c5e90c65))) (q (q (w 0x1bc434648919096 0x191a44ac69d1127 0x1bb432048978bda 0x1a5244cc6010c83) (w 0x17543df4897912e 0x17542e788129137 0x1fea44fc167113b 0x1dbc00748a18baa)) (q (w 0x228e44986e88edf 0x3a3b9c773001d 0x179433047638ec6 0xcea452c615065a) (w 0x134c24a849107ee 0x1bd42e448a7899e 0x12541f884d08deb 0x229c231845d0676))))) (q (q (q (q (w 0x1254248833a9153 0x22b644483209157 0x22be25884b50fd5 0xcea458c5eb0c41) (w 0x12dc3ec48b387e2 0x1bc431748af915e 0x22d6155864f0c5f 0x22de27684ef0b79)) (q (w 0x180c340c6e30d01 0x19f245dc4471173 0x223c30146f18de2 0x1d7e3af800e917b) (w 0x172431086cf0ded 0x1892460c227117f 0x1a0433746258bde 0x2316378869c9187))) (q (q (w 0x181a463c6ed0dd5 0x20ec33e45ed8bda 0x1fc43b581928c0f 0x1dae32c832c8cfb) (w 0x232627684ef0b7d 0x1e1641187850325 0x17960c085e50c29 0x179e2f386d10afd)) (q (w 0x18c230ac1eb0a45 0x9d416748cb8c82 0x233e20488aa919b 0x19fc468c6ed0d1d) (w 0xf04338860491a7 0x235e355868291ab 0x51246cc8b50635 0x51246dc78d11aa)))) (q (q (q (w 0x17ae31085eb0c0a 0x13441e483a70675 0x22ee45d81448c43 0x19ba310c3f10c41) (w 0x12cc3f548dd8dc6 0x106c40048df896e 0xbac174875691c3 0xc8441d86ee91c7)) (q (w 0x20ee17b86ef8b92 0x23963e282e90ea1 0x239e39e82f70f3d 0x3a3adc75b001d) (w 0x136440747678ece 0x1d2c08287fa91d3 0x24c0f4823491d7 0x17ae2f5822691db))) (q (q (w 0x1d421aac3550ae1 0x1a8c37c48ef8206 0x23c630481448df3 0x23ce1b783730ae1) (w 0x1b4a47ac2410645 0x190e32188f78dc6 0xf441e983a50729 0x23ee0e0825e91f3)) (q (w 0x23f63d4819f1001 0xb6a47fc4ed0aa1 0xb3a480c28d0526 0x1b942eb490390fa) (w 0x604000860b120b 0x24260e781d7120f 0xfa368c6ed0da1 0x175c000403f86ea)))))) (q (q (q (q (q (w 0xd9c1ab43758bb2 0xaa22ebc3d3079e 0x21f416845d984ea 0x6a60bc81a890fb) (w 0x1922485c3f90675 0x67c27e45ef8bde 0x5fc27484dc8c93 0x17402f8526921b)) (q (w 0x16402d8526921f 0x244e29e851e9223 0x16f248ac5830af9 0xb411b49178b06) (w 0x246e0f582349233 0x16f2465c8cb054d 0x1b3c35e491d8a7a 0x170c14c85bc923f))) (q (q (w 0x82c10782349243 0x24960dd82349247 0x18c435cc6ed0d71 0x24a62b3854e924f) (w 0x170a495c4d90fe5 0x24be171892d8a52 0x145436986e30d75 0x17bc16646d38af6)) (q (w 0x17a431982a69263 0x18ce37286668bd3 0x1702333c3fd0999 0x90438c49338b16) (w 0x86412189358f3a 0x24d64188934926f 0x157a49cc52b0b65 0x1b8c354493b8a56)))) (q (q (q (w 0x24f621a833a8dc7 0xcea49fc4610675 0x61c131494186d2 0xfdc459426384ca) (w 0x22ce458822484cb 0x3a4a1c3fd0791 0x1ba42d9471f8e3e 0x241432c45f18be2)) (q (w 0x241a32cc32d0002 0x3a135c26b04e6 0x102419d41838306 0x25161b8833a920b) (w 0x16f2452c8a50301 0x12bc3c84947886e 0xad439049498f1e 0x22b425f494b8f0e))) (q (q (w 0x128419a84a2915b 0x128e1f584c28943 0x1e1c4a6c0730e0d 0x12dc0698140929f) (w 0x254e376860092a3 0x1bca4aac853097d 0x1724238895791a2 0x129c2e6847f12b3)) (q (w 0xdf41c1865892b7 0xe0e44c82d086fb 0x226615488bd0289 0x25762e782f7063d) (w 0x16022a8c3af0aa1 0x1a32165c5190596 0x14522f8c4710be2 0x2314261468d8a56))))) (q (q (q (q (w 0x254c34748c5888e 0x44423a883f0d1f 0x1074209865892a7 0x118c22e833a8827) (w 0x24fe22d893e92bf 0x11d2482c4031209 0x15424b0c381020a 0x258e2b8856b0422)) (q (w 0x11c435e86cf0d25 0xa6416c46938a32 0x212c26146bd8522 0x212e08181408d9f) (w 0x8e24b2c47f08e9 0x15c1e74925924a 0x225425f496780be 0x1934335496988e6))) (q (q (w 0x25ae000838b0bc6 0x25b61c785430a39 0x25be28083e90ab5 0x50445ec8bd0551) (w 0x111445c814492e3 0x1b3e367814092e7 0x1be62e486f90d09 0x1cf24bac6f30b91)) (q (w 0x12043cf89778606 0x11fc4aa497988fe 0x1bac37686f292f7 0xcb2375c5ad0b92) (w 0x1a8c34246618cc2 0x1d407088da8d0b 0x5240b583d50e0a 0x1bb63c684cf099a)))) (q (q (q (w 0xb4c379c5ef0df5 0x195c31c48db8b92 0x172415486fb0c73 0x25f60b089548caf) (w 0x25fe1e780270791 0x157a4c0c3c906ae 0x3840a0498387be 0x217642e85c8930b)) (q (w 0x260232ec65d0659 0xcec1328987871e 0x111c06987209313 0x11d24c5c44b08ca) (w 0x197c196498d8222 0x263e25985c88cbf 0x141a29cc2050a71 0x264627b84fd0366))) (q (q (w 0x44408289770f11 0x1a56351869492ef 0xaa2379c6f30b91 0x1841c9499381c2) (w 0xb3a4cac51f0a3a 0x237435446f38de6 0x263c42884c08d53 0x255c239485188fe)) (q (w 0xd141de48dd8b92 0x20ce1a2883292af 0xc8a4c7c0750285 0x23540a14997856a) (w 0x13bc2c848d580ea 0x9fe0be827e8b23 0x7c20f7c17b03dd 0x5ec0fa41f182f6))))))) (q (q (q (q (q (q (w 0x7ce0bd81f283eb 0x7da0d5c1790355 0x13b42a741f782f6 0x143e275850e8a9f) (w 0x13722a9c4ed0aa5 0x5cc0ee44dd82fe 0x21262ea884883bb 0xe2a1c6c3270719)) (q (w 0xc9c1c4438b864e 0x77e0b981de8713 0x141a282c4e30a09 0x139c2c4450789c6) (w 0x9ee0ba827a8b13 0x14da29dc4e50a75 0xca4211453789ca 0x76e0b981da8847))) (q (q (w 0xd3a0d2c1710349 0xc941a6434f864a 0x136e0bb84da869b 0x24a243cc4ad10f1) (w 0x12cc41f492989da 0x25962538964907f 0x21b2251c5d10945 0xc9c4b5486d895a)) (q (w 0x24260b9890892d7 0xdf2254c4a91189 0x1754456437d864e 0x2316253897a915b) (w 0x1b3a209c3290825 0x129c4b446cf895a 0x235625c88d4894f 0x20ea310c32f0c41)))) (q (q (q (w 0x12b4428483b8b9e 0x25a625b898a90a3 0x22f0c5e10001 0x176c00045e38bc6) (w 0x17762ee80008bb7 0x602000c5df0001 0x18340c045df8c16 0x183630781808c17)) (q (w 0x602307c6110301 0x196c19641818c26 0x184637d85c8865b 0x17f22e4c6f70b91) (w 0x1b9435345fd8d46 0x185e37286168c27 0x176a30dc6e50c35 0x1b9c30545db8dce))) (q (q (w 0xcb6373832c8c17 0x18322eec6e10bb9 0x1b8432e460d8dc2 0x197636586b28cb7) (w 0x183a000c6cb0001 0x1a6c2f9460f8d96 0x17ee34d85fa8be7 0x1a2a33dc69b0cf5)) (q (w 0x1a6c2f0468b8d36 0x197e34d865e8bc3 0x3a2f1c64d0bc5 0x5fc007417982f2) (w 0x5ee0bd800e82ff 0x3a0bec17d001d 0x1de40074185830a 0x1a6e3c0800e8c9b))))) (q (q (q (q (w 0x3a351c73b001d 0x1c0c00746a78efa 0x1e0038192801f 0x64a005c00b0325) (w 0xcac26d400d801a 0xeb4494419389c2 0x1ace2e7887689b7 0x254a365c4b71309)) (q (w 0x173446246e18966 0x188619b86208dcb 0x13da373c5cd10a1 0xcf41e446f791ae) (w 0x112409e83c28df7 0x2344340867108ee 0x1c0e4ba86f50b92 0x19b239dc38112ad))) (q (q (w 0x1904167477991a2 0x2c003817c8efb 0x1e06174831e82fb 0x7ca428c3af0add) (w 0x213c327405d80ba 0x217642e855e90ef 0x1b2a3bec77d0c01 0x16c1ca48c5820a)) (q (w 0x23fa46bc3d10792 0x24a62b585710422 0x254e2e082130a9d 0xf541ff88310abd) (w 0x37c06c85e292af 0xbd42f2497b828a 0x262e4738320930b 0x41c2d988a308e9)))) (q (q (q (w 0x2582176c2ed090e 0x21dc19148a3890e 0x266e0b484d09333 0x7ca4cec497080a) (w 0x252c4cc499f80b2 0x268611d83209297 0x2c00680070eb5 0x269603681429347)) (q (w 0x262a42ec52b10b9 0x17b40a0498b82ce 0x23dc33749a790ce 0xd241e049a98af6) (w 0x10841be407180e2 0x1de63bc84709357 0x1e3c20d810511b9 0x124c39e8479135b))) (q (q (w 0x25243cb833b0f22 0x1ab634a86ac935f 0xe041a284f708e2 0x21de43b831e9363) (w 0x16b24d9c52b0dd5 0x231c238857b0a26 0xc1ab83d08a27 0x26de1ca89b580b6)) (q (w 0x15dc2d849b99302 0x25c613a89709377 0x255a4dec3030b81 0x193c3668321125e) (w 0x24be1ff8831109e 0x5e24abc0d50889 0x1a1422249bf804a 0x1ad24e0c0d310ce)))))) (q (q (q (q (q (w 0x178c35b49c38cbe 0x271e4d784ce938b 0x1a0a4e4c53d1329 0x13642218515123e) (w 0x272e20d8381068a 0x1e5c19d845b138d 0x273606988f0938f 0x1c8434080d50891)) (q (w 0xd14376841b0dea 0x1e343cc87870f1e 0x1e5c19d845b135e 0x19941a746ed8f22) (w 0x254c2de434f8bc6 0x252a4e7c58b12a7 0x193c418892f1316 0x13343ce83ff109e))) (q (q (w 0x116c4d786ed0cce 0x271c0a487970676 0x20c617586ee8ddb 0x11ca376c9490dd9) (w 0x170a497c105090e 0x9a416d494b8532 0x13fc2b5498b81fa 0x25661c08958935f)) (q (w 0x268a4e3c3a70a39 0x25e42e149a38f2e 0x136428a497988f2 0x14a429e879b0702) (w 0x126c24e833a93a3 0x274e0ac84c08937 0x251a4eac5e50d91 0xb2c23b4947886a)))) (q (q (q (w 0x27660b0831e93af 0x274e43386a113a5 0x16b42d882070a6d 0xdac1b3856a93b7) (w 0x15bc1b8856c93bb 0xe7c1cd83bc93bf 0x278e14f827a93c3 0xf041de804b0719)) (q (w 0x15841d18538871b 0x179435b45398ab6 0x197c36389da8ab7 0x26be4d784f693b7) (w 0xb8416e828f04fd 0x2246448814093cb 0xdce1b7837310fd 0xb724f3c64f0645))) (q (q (w 0x241426849e98236 0x27b61a2844293d7 0x149c28e81e70aa5 0x14f4486899493df) (w 0xf8c126856093e3 0x27ce2f286de8ac3 0x7724fac2af063d 0x13024fbc60d0c3a)) (q (w 0x151c2de485390a6 0x107c06c844893f3 0x27f6284833a93f7 0x27fe233845f0675) (w 0x280621a83ab1069 0x268a501c53f0ad5 0xbac18f4a058382 0x28261758320940f))))) (q (q (q (q (w 0x282e2c682fd0b81 0xb6416e80c104fd 0x2042f1866a941b 0x27ec1e0838d00f6) (w 0x186c0ed438d868a 0x23dc2bd466b8bbe 0x13fc27d4a0f8dea 0xa6614c85909423)) (q (w 0x284e2a283070b85 0x1bb250ac20904bd 0x112250bc331066a 0x219c3428a1981c2) (w 0x106c3cc8787068a 0x149250dc78f0f22 0x241443f452586f6 0x76421085e2943b))) (q (q (w 0x25e4330878913ae 0x1e2c3ca847d08f6 0x145429485190eb2 0x287e1a2878e93af) (w 0x1cf24d5c4171355 0x284e23c84811426 0x280a4f6c41b13d9 0x1be44f64a03920a)) (q (w 0x1c8420d89c09443 0x15ca4e0c4650f1e 0x3440a0457384b6 0x15c42a08a049447) (w 0xdec37d4a058ad6 0x1bc4449844308e2 0x111409d84728de3 0x289634286950df7)))) (q (q (q (w 0x289e1e483691301 0x106c4338a2512a9 0x112c3c9878f144b 0x8340f74a298f22) (w 0x22960d788a49457 0x189a516c11108e5 0x1d6a127c24f0c16 0xe2a313c08f0116)) (q (w 0x11221c5c76b0c66 0x18ce1e4833d0276 0x16223adc90d0a39 0x28be2bd8581050e) (w 0x255a518c58b0675 0x273c19d495788a6 0x13041f2838a939f 0xdec2398633009e))) (q (q (w 0x1134027838a8c67 0x1bc4238847308a2 0x18cc23846f19126 0x2344228844d0d3a) (w 0x25d4512884f0d02 0x1e2c3ca879d0dea 0x18ce20d8a1b0f1a 0x16b415785830b41)) (q (w 0x19544638a338646 0x11c251ac6a50d3e 0x1bc644986f10732 0x1bc432786e91465) (w 0xd5411d8a350982 0x25fc19885090a52 0x1e5c4c0851d0792 0x286c3c6878b0f2a)))))))) (q (q (q (q (q (q (q (w 0xc821aac5110f1e 0x15bc4ed823b0b4e 0x1bc62aa85290742 0xd5c015802101ed) (w 0xb7407e89a48043 0xbac3c482e30a36 0xa6c13e862681ef 0x15bc0f389a304be)) (q (w 0x841e880f70a3e 0x1424285833b018e 0x1e5c26e85990b26 0xbac3c482e3071e) (w 0x168415e8a0481ef 0x16b447380f70b06 0x114422686f10be2 0x255c25f84c10e42))) (q (q (w 0x217c340869f0dd2 0x1a4446888930caa 0xd541bd84710d2e 0x286c3c6878b0f2a) (w 0x106c3c3879709ba 0x1e7c3c785110c66 0x7bc17e89a281ef 0x142c1c8887b0b7e)) (q (w 0x21fc28e851f0b26 0x18cc0ac80f70a7a 0x1e5c26e8a1b0f1a 0x274a07bc5110f1e) (w 0x112207bc0f707aa 0x1dac1ba834b01c6 0x11c413b837f070e 0x2344228844d0b02)))) (q (q (q (w 0x25d4512868111ee 0x3dc3cd84d90dea 0x1d643c587950836 0x1e443c787870f32) (w 0xf3a07bc7931452 0x92c2f2429b80b2 0x3f40a14355848e 0x18ce070814489bb)) (q (w 0x24f2348c33d09ed 0xdac1e446f1874e 0x21061c788408f13 0x242a473c3a90ad5) (w 0xcbc4c3490b87e6 0xdcc4a3833a927b 0x38441f49578a7a 0x239e4738928930f))) (q (q (w 0x1602315c62b04f5 0xd9427b49a384d2 0x7660ec8518934b 0x3dc3cf847f0f21) (w 0x21e43c349d38f26 0x30c0b2813490f3 0x21e40a1872112ee 0xe440f7487980da)) (q (w 0x284c4bc851d0a3e 0x137443c49778a7a 0x1b5a26ec06d0c4e 0x43c2f146278d0a) (w 0xf341bd8477016e 0x6c19e866109ba 0x110c1ea83e90e0a 0x1a5426184a3088a))))) (q (q (q (q (w 0x219c34e85ed0d0a 0x24344bb879d109e 0x1e343ac878b0f2a 0x11f44e984791436) (w 0x3dc240873d08f6 0x1e443c7841b0f26 0x275c1c385e2879b 0x6c1a180b90cc2)) (q (w 0x1b4422284430b02 0x25d434286950d72 0x1e6c3cc84d910ce 0x1d643c58795079a) (w 0x3dc23d847d13a6 0x1e443c7841b0f26 0x13c450c87868687 0x1a143688539145e))) (q (q (w 0x213c43389750d9a 0x1e3428889770f3a 0x274c20d85a31436 0x1e2c3ca865f0dba) (w 0x3dc3c9847d08f6 0x1b4451743cd8f32 0xf343cd84d912ea 0x197c36e8799121a)) (q (w 0x106c1a184bd08a2 0x1e4423e847b0f1e 0x3dc3c9878b0f2a 0x111207bc9d30b46) (w 0x56407b43438836 0x106c22140f78f26 0x234420d8470879b 0x1e3c06981450c02)))) (q (q (q (w 0x1b41bd8151097b 0x1c843c883d10792 0x1bb44af847906d2 0x994269899d09a2) (w 0x1e5c50d878d142e 0x25a2261c0f702d2 0xf4419e878f0df2 0x1e3407b8a1704ca)) (q (w 0x25ca26ec7971436 0x1e3c278c0d30836 0x1e4426e806d0896 0x5240b384dd8e42) (w 0x285c13284cd09a2 0x1e5c50d878d01ee 0x1e4423c84bc8a73 0xf44036895f0e42))) (q (q (w 0x134c1b483c906f6 0x99429c84970dda 0x286c3c680f7142e 0x257c390814f0f2e) (w 0x1e3450b826509a6 0x130c38287971436 0x53e07b8539092e 0x12f623888d30891)) (q (w 0x1e3c06984c38836 0xf3c1e8837b067a 0x286c3c68a1704ca 0x1bb639080f70f2e) (w 0x1bb403689cd0f1d 0x53c0a481670e42 0x3dc29c84790f22 0x1e3c37c83cc829f)))))) (q (q (q (q (q (w 0x112c2528621067a 0x285c13284d309a2 0x1e5c50d878d01ee 0x137229cc14f0f22) (w 0x14e40a480f708ca 0x14e644b82d089bb 0x1bb61d3832f1301 0x99426e84cd094a)) (q (w 0x286c3c68797142e 0x3da0a7c14f01ee 0x13763c8844b1382 0xcbc1b4837311ad) (w 0x11e44d6879086d3 0x137426684990e7a 0x1e343cb8a1704ca 0x3de0a780f71436))) (q (q (w 0x1e4a0a7c58d0b41 0x173c3cf43738baa 0x118445544dd81ee 0x16f237cc4d309a2) (w 0x24fc2cd84c70a86 0x1cf62ca85bc8e0b 0x1d661c087790e75 0x3dc3bcc5d30f39)) (q (w 0x27b426c86f68f17 0x1c143cc879b068a 0x151c3c7856b09fe 0x1bde3cb844b127e) (w 0x106c39080d30979 0x23ec50f878f02d6 0x16d41c085a10f32 0x15ac2b8879b0a92)))) (q (q (q (w 0x11e4455850910fe 0x1e5c37c86f7099a 0x3dc1b9878d0f22 0x16f237bc78b09ba) (w 0x19cc35f47058ac6 0x1e3c4e8879b0e76 0x162c3cc85bd123a 0x241424883d50f1a)) (q (w 0x13743c586f70f2e 0xdce07b83730f22 0x12f237bc5ef05a1 0x18e415544bd86f6) (w 0xcec1d7856a8f17 0x1e562ea80f68f1b 0x151c2b5859b0b79 0xfc42e9879d0f33))) (q (q (w 0x1e5c230893f1156 0x1e543c9837301ee 0x34c25e479b89ba 0x29420d8721079e) (w 0x16843c788fb02d6 0x235c2a485b5067a 0x142443f856b0ae2 0x229c3c885d30f3a)) (q (w 0x1e5c455847906e6 0x3dc3cd84cd092a 0x12f63ca879309ba 0x3dc25e83fd0ef1) (w 0x3de3ca879306e6 0x1b721b9c3f1127d 0x41c23944bd8bc2 0x177c30d81de89bb))))) (q (q (q (q (w 0x1edc181873e8e43 0xb823bcc47f0902 0x4342f1479183d6 0xa2c2d847938212) (w 0x177a3cac2f1063e 0x17823cbc23d047e 0xcea3cdc10b021e 0x13343cec4970926)) (q (w 0xb9415b831e8f3f 0x8f411f818090f3 0x210e1c7884291f7 0xa3e16e828f05c1) (w 0x1ebc006800b0ebd 0x96411a475f800e 0x25ce0f582dc92d3 0x25de49281ab0471))) (q (q (w 0x8e24b5c04b12d5 0x34c45d4979805a 0x116c501893e9177 0x12fc44a8470935b) (w 0x147c1d48392912b 0x1ebc3af49c18a4e 0x27361ff84d08ebf 0xf3c1e883a71281)) (q (w 0x27464ce895e9283 0x26024e9c5d510cd 0x6fc0d549d786d6 0xb7406082d893b7) (w 0x2816107856e9407 0x284e08284b30285 0x13e24d7c6ab135d 0x9fa50bc6bb0dc6)))) (q (q (q (w 0x183433442918522 0x19a60ca8a168c1b 0xc8250bc68d1025 0x22d41914a1990fa) (w 0x287e0fe89069437 0x8e24f2c1e913c9 0x286a512c17b02f2 0x9d41534a1b856a)) (q (w 0x28ce0ea82229453 0x90440884010e21 0x232c1674a358486 0x149c515851c9197) (w 0x6840cc89069457 0x28de13a857e8333 0x13e2290c90d0a41 0x18941114a3989fe))) (q (q (w 0x28f612189969477 0x28fe19584e1120d 0x13ac276856b103d 0xa9c10d82cc9483) (w 0xa662dc82989487 0x9922dcc19f1019 0x1342522c4d30926 0x19dc1f64a478de2)) (q (w 0x136428b43ed865a 0xdce1b986f89493 0xd5a525c4d91005 0x13642be4a4d86d6) (w 0x2946284856a949f 0x294e28f83a90a4d 0x295604280730e15 0x23c252bc3450781))))))) (q (q (q (q (q (q (w 0x16e43d54a59810a 0x296e07084448b73 0x29763e481030ea9 0x226252fc5410a3d) (w 0x174c417489981c2 0x134c09284a494c3 0xf7c1df4125899a 0x209c1a283c294c7)) (q (w 0x24c43084a658fce 0x187a533c2eb1263 0x1d8a534c1db0bc2 0x29ae3e1800b000e) (w 0x1dbe00580070edd 0x1c0bd81790465 0x15c4df41798016 0x29aa4dfc2350466))) (q (q (w 0x9fc16d4a6b801a 0xb5e13f82d694db 0x5e24dfca03137d 0x26fc16e4179801a) (w 0x15c41d688fe937f 0xa4c16c4a6f8ada 0x7040de823294e3 0x29d61808a0c94e7)) (q (w 0xb7253bc5450a3d 0x29c253cc1e11246 0xfac3f34a71851a 0x24142b843e187c2) (w 0x1efc240874094f7 0x29fe29e856c94fb 0xef2540c49114f5 0xe041df4a838702)))) (q (q (q (w 0x2a1e1a287a4950b 0x153a544c4d90f61 0x7ac4e0454f875e 0x2a2e0f585269383) (w 0x129619783310949 0x153e2df854f0b81 0x102c19d4a8d852a 0x22ac24f4405880a)) (q (w 0x127e21c849b0756 0x1302547c1c10ad9 0x2e44f14a9187be 0x252c48e49e38506) (w 0x127c2e1494b8a7a 0x1b411a449f8b7e 0x163417e85be9527 0x29c402e8900952b))) (q (q (w 0x21bc2ea897c80bb 0xc0c0b6497d8976 0x2a5e2d085c1057e 0x162c54cc9050999) (w 0x2a761c084749537 0x145a54fc40d0675 0x2441e74aa183aa 0xad44cc4aa387fe)) (q (w 0x17224ccc1610baa 0x20b242bc4d910ae 0x114c3994aa58702 0x1641194733901e) (w 0x257c4454aa7846e 0x103c52a4aa9865e 0x189c2c04aab87fa 0x8da313c41b0686))))) (q (q (q (q (w 0x20da556c1c5037e 0x29ba41bc32f072a 0x52c5114aaf8a16 0x111c1a288e09447) (w 0xf7c3d24ab1888a 0x31407d4ab38f6a 0x2ade04287a4956b 0x2ae64ff82bd1569)) (q (w 0xa6226dc21109b5 0x13b42a842998872 0x2aee01681aa8aa3 0x2632504c5cf1411) (w 0x172c49d498d8966 0x5f6006817c9277 0x24e255ec3f914a1 0x12dc52d49398b96))) (q (q (w 0xd0e257834294b7 0x1cea4b0c4b112c1 0x12cc497473b8962 0x263e25c898e925f) (w 0x21aa451c4b11145 0x12c44f6486b8966 0x27ee25b89fa93db 0x18ca1b4c36f06d1)) (q (w 0x12b44e94633896e 0x28fe0bb8a3e93a7 0x2762548c5d11521 0xcd431049d98baa) (w 0xc9e193838a8c43 0x25021c5c4b11441 0x5cc5344941886a 0x29a60c38aae9443)))) (q (q (q (w 0x1e52557c1911571 0x12cc27847958b9e 0x6660b8819889e3 0x25ea45dc4b71175) (w 0x12d44d8497b896e 0x1c0e25c87029363 0x25ba1c6c4b90719 0x12bc1e6496f8ba2)) (q (w 0x298e2558a62879b 0x2792548c4ab1521 0x174c51e49e58012 0x25662588958947b) (w 0x1d6255cc32f13e1 0x173c4184759896a 0x299e2e78a669063 0x272a261c4af0985))) (q (q (w 0x17d404349cb896a 0x1f0c53540878bba 0x29ae12c8a7a8beb 0x276a55fc4d909f1) (w 0x8340fa4ac1805a 0x13ea561c233154e 0x65411b4ac5868a 0x13b42b64ac780da)) (q (w 0xd144144ac989d6 0x20dc1ab4acb8fd2 0x2b3603085d686af 0x147c28e806103dd) (w 0x14162ad8504959f 0x154e28f8a530aa5 0x175a2adc00d1449 0x1fb2512c0030722)))))) (q (q (q (q (q (w 0x1462568c7fb0686 0x1408e4ad38702 0x1061bb804095ab 0x1472035c3b300d5) (w 0x170a1bbc56f078a 0x106c2bd4ad78a92 0x1a6034821695b3 0x1c005800d02fd)) (q (w 0x7f4335417f89d2 0x2b760b9805115b7 0xf4a325c60f0c95 0x47248cc0951232) (w 0x17e50182dd00be 0x143e28783710f11 0x26fa265c4cb144d 0x3fc2f1478983d6))) (q (q (w 0x23411c40ff8202 0x2a360c68a8c8203 0x147a56fca711419 0x26c2570c5530422) (w 0x131c2d04ae38836 0xbf416d42998532 0x2c006871e898f 0x1c7e39780070e5e)) (q (w 0x3400580070d4d 0x1c0bd46a79036 0x1c3b34ae5801a 0x1d9e3f0800d0016) (w 0x2b9e3f1819f0f49 0x2b8a574c1030e91 0x27fc2d04ae389b2 0x1f741c087fa95d7)))) (q (q (q (w 0x2ba60888ae895db 0x67c5508927054d 0x270a493c27509b2 0x6dc283839d085a) (w 0x14642c0857d06c2 0x249c11184f909fa 0x1aac45884d903aa 0x18c43688635123e)) (q (w 0x18c60cf8275054e 0x1eac391845309e1 0x18d643788990f52 0x1ca2034c1f700d1) (w 0x1d620fbc0e101a2 0x7543d947598836 0x1c3b949c38f42 0xf023b9c00b001a))) (q (q (w 0x4143a04aa18972 0x1c8c06987a695df 0x2a143d24af183ee 0x2c0074a858f66) (w 0x1dce4058772801f 0x2c00680070c99 0x67c514464d902e 0x25264a480f695e7)) (q (w 0x184257ac5ed10d5 0x10042b84a3b9476 0x2a44042884c95ef 0x2be607082aa909b) (w 0x89c1118049143d 0x2bf60818a2295f7 0x88a53bc1e714ed 0x90c1904aff8396))))) (q (q (q (q (w 0xad40a8831e9603 0x2c1613982ac9607 0xa2c0c04b07816e 0x2272584c4e70362) (w 0x2143ee4b0b8b1a 0x2c3e0a8872c961b 0x2b42588c0790bc1 0x106c51b4b138d0a)) (q (w 0x22bc08186f2946f 0xd141c08824962b 0x20921e0c3c1077e 0x89c43887b3033e) (w 0x2ac0e18260962f 0xafc3b34b19815e 0x14e423a4b1b857a 0x1e9c57889708a73))) (q (q (w 0x2c76244865e92e3 0x26fa4c2c2f11309 0x1240ef4b1f8426 0x122c24486609643) (w 0x88c59082269647 0x2c762458b1c9643 0xb6a592c2430f1d 0x640d2427d84fa)) (q (w 0x46608c8886964f 0x145a594c1110fd5 0x4341ba4b2b923e 0x1bde37b8610965b) (w 0x2cbe12b82530cf9 0x21de256815910ed 0x2cc629f838f0a45 0xb3a599c0650cf9)))) (q (q (q (w 0x134a09fc5d9027e 0x2ca43794b3587fe 0xbac2e78b3791be 0x1c3259cc7a704ea) (w 0x274459a4b3b849a 0x133c249840493a3 0x26744af8b3d89a6 0x2d063868747167f)) (q (w 0x195c327813b063d 0x4fa09dc84f0de6 0x4fe13a862f0c7e 0x2d0259ccb390f75) (w 0x1ca40a48155029a 0x2d0e3f88b03063e 0x5540a68b410fd9 0x2d063f8814902b2))) (q (q (w 0x2d16379829f134d 0x2d060a88b410e51 0x8da59bc275166d 0x6541184b4780da) (w 0x2d2e24387ea9693 0x257a5a6c0dd06e9 0xc1c33e4b4f87e2 0x277c24d4b51860a)) (q (w 0x1f625a9c5490b86 0x30c0724b55931e 0x3c400f803e96af 0xfe149829701ea) (w 0x2b0a07ac02513b5 0x14f453d867d037e 0x12642e187f116a6 0x2b0e01d80b0837f))))))))) (q (q (q (q (q (q (q (q (w 0x1bba5a9c2650999 0x8ec43787ed0baa 0x59c23284ce96b3 0x16225accb5916b7) (w 0x185c2ef4b5d885a 0x37402483748c2f 0x20fc43588db01ae 0xacc2ef87eb0222)) (q (w 0x18442f686550646 0x21bc3f685d513a6 0x9d43b487ef0f9a 0xb94173823b0f4e) (w 0x59c4544b5b96b6 0x2d7e3f8886f115e 0x15b25accb5b16b1 0x2d6e5a885b70a16))) (q (q (w 0xdd40d180dd0559 0xb340fd85df0fe6 0x18e41588109021a 0x1bbc09d86f30c82) (w 0x1fbc3e689750c22 0x2d860d682750ed2 0x2d8e15f850b0b41 0x174c3f687f708ca)) (q (w 0x17025b0cb610baa 0x1e9a5a8cb6116a2 0x2d6c0df4b37966e 0x1fb43fb858d0b16) (w 0x2d4459b85d50ba6 0x2ce43fc8b5916be 0x21aa59bc7bb0f4e 0x236c2f681cb1526)))) (q (q (q (w 0x9d43f5811110ce 0x162c0df4a938f4e 0x174c3f687f70b1a 0x1fe42e08a930baa) (w 0x2cdc17187bb1672 0x1fe43dd8b5f16b2 0x2cec3fb41bf9672 0x1194454866702d6)) (q (w 0x25d458a832110de 0x18fc32786410fe2 0x1e9c13a8103059e 0x103c26a4a9385d2) (w 0x1f644c7870d02d6 0x1fb43fb84650cce 0x17b454985d50ba6 0xba408182cf0c8e))) (q (q (w 0x2ce43fc81bf0e8e 0x6fe3dd87a704ea 0x2a4e3d382750f75 0x1faa4b8cb2912e1) (w 0x176431b85ed107e 0x6fc3948af1056a 0x19620dfc7a70f76 0x12c31bc4290732)) (q (w 0x12fc26080d701ba 0x20fc435898d08e6 0x191c2f686950d42 0x1fb408885d5059e) (w 0x126c24c87eb06b6 0x1fc43f787cd16be 0x240a58ac4790ed2 0x53c33e49038206))))) (q (q (q (q (w 0x119412982570a12 0xabc3f687f71156 0xc8418d85d50ba6 0xdd20a7c7f10476) (w 0x50c06b80dd008a 0x80c2ef81031096 0x191c2fe85ed0246 0xc7c15982b1059e)) (q (w 0x1da43f787cd0642 0x11608184790f4e 0x1244091c50914f5 0x1fb43fb82039156) (w 0x53c02285d50ba6 0x1fc458a87471206 0x18da022c8df0f4e 0x130406b80dd0092))) (q (q (w 0xb4c4c68473097e 0x224c35081410286 0x193c32985ff0c7e 0x225c4c6414f8222) (w 0xdd4024804b05a6 0x5040a180d701ba 0x105c22c45fd8222 0x234434e8473097e)) (q (w 0x1a2c2fe86010bfe 0x1f3415985df0302 0x39c3d387690fde 0x39e2ea811106b6) (w 0x1fdc0b2840d1585 0x177c124824b0e1a 0x1f340a185fd00da 0x8ec08887690fde)))) (q (q (q (w 0x9241c083ee8bfb 0x6041aa867703ba 0x197c330832d0c3e 0x130402884290732) (w 0xb4c4c68473097e 0x17fc32088d10d3a 0x39c19185fd0c02 0x1fb408885d5029e)) (q (w 0x126c24c87eb06b6 0xb9c17482e50e8e 0x1fc43f787cd008a 0x11e410c87a70ed2) (w 0x10a4452404591be 0x11cc15284bf05ce 0x2c0c43c83230732 0x2244468888f0d3a))) (q (q (w 0x180430185ff029e 0x44441f86e10baa 0x12643f5835b0fda 0x1fc43f787cd0936) (w 0x39e15a84790ed2 0xba4081877d15f9 0x1ca457880e70e8e 0x2a4c0df88df008a)) (q (w 0x2ce43fc87a70f76 0x116c26740459682 0xfac2af40e793d6 0x134422e8404829f) (w 0x9d437941bf899e 0x10161218830854b 0x195418f8b291689 0xbac2e787a70c22)))))) (q (q (q (q (q (w 0x237c3dd87f91682 0x18de19e8a108bfb 0x13e427e83610a0d 0x9cc58386f28cef) (w 0xcea139c6110c72 0x1a2e2b788f3075e 0x177c3bec1091659 0x229606b8b4c90f3)) (q (w 0x24c2479c47f0b61 0x24fc269490383aa 0x124c24b82651263 0x134c24b893e9423) (w 0x44c3f5449789a2 0x13fc53f87f694f7 0x89c27d823b0486 0x6042f080130036))) (q (q (w 0xab43fa81d3039a 0xac413a8903059a 0x18e43718af30566 0x1bd413986410c4a) (w 0x1fbc3e689750c22 0x1fb42ea886f0ed2 0x1e3c3dd87a7033e 0xc72139c5fd008a)) (q (w 0x162c4854a938436 0x15f45ae85809587 0x184c36f819315e7 0xac457ec5df0bca) (w 0x2a4c1534b038566 0x18e416681cd1606 0x184432086d10caa 0x1fbc13a890312ea)))) (q (q (q (w 0x1e3c3d387bb0ed2 0x21bc2fe85a3008a 0x9ce13987ed0baa 0x1fac2188433094d) (w 0x178405d857f0b12 0x1b7c0e982c90026 0x6042f28223044e 0xab4159830d0616)) (q (w 0x189431c82751452 0x67c4ba86110da2 0x168c3b487ef0f9a 0xb9c3f685d510de) (w 0x28cc5814a9385ca 0x9d417382a70616 0x2c0e08a87ea9467 0x236c5818a7b0bc1))) (q (q (w 0x1b7c579819303aa 0x6042ef85e50c26 0x18e4519819d032e 0x25d430886d10c4a) (w 0x1fbc3e68a9304ea 0x175443785a30ed2 0x9cc17282e70fda 0x1143c787a70f76)) (q (w 0x1fc58842738bfa 0x28ce0e6822290df 0x177a53dc53d0add 0x103c4cd4a93914a) (w 0x1a2e21a868a9337 0x18264578609028d 0x244c2df84d71229 0x72c0ea87f50a7a))))) (q (q (q (q (w 0xb4e32086d105a6 0x2a4a26bc3fd0ae1 0x236c30481d3039a 0x22bc3b487ef0f9a) (w 0x2d0a304c7d9010a 0x9d409d813f0c9e 0x4440cb86088277 0x184431c87eb1452)) (q (w 0x1fc40b38b5f1152 0x237c32b413f84ea 0x4fc457caf10caf 0x4ec17482e50e8e) (w 0x1fca09dc7a704ea 0x9d459488cb033e 0x1ca40a88970827f 0x50c55584d49197))) (q (q (w 0x1d1c300849902ce 0xb8c174831305a6 0x232c2328b29027e 0x4ec2e385d30fee) (w 0x1bca09dc7a704ea 0x1d1c174813f91be 0x1fc430488a902ce 0xb4e59487a704ea)) (q (w 0x88c43781cd0301 0x5040a182a101ae 0x191432388b10bda 0xc641878317119a) (w 0x1ca459482d30b8e 0x4ec15982b1056a 0x1eec3b487ef0f9a 0x17f4022878f0f4e)))) (q (q (q (w 0x22ac267404584e6 0x9ce2ea88768277 0x19f2169c3811319 0x1a2422c430f8a16) (w 0x8442914313865a 0x152c4fe43178412 0x2a7a18cc56f0ae2 0x116618c832d880e)) (q (w 0x135612e825b0cf9 0x16fa291c0730e19 0x16022a5c2950526 0x7d411945c789b2) (w 0x12043f545fd954e 0x19164ea853a8c13 0x1bba323c39d0a75 0xdec1e546898486))) (q (q (w 0x1eee35b86768de7 0x5a424b48778bca 0xda44db48cb87fe 0x25c649f84ce922b) (w 0x125a0dfc16b037d 0x18ca4eac493120a 0x78453749fd80ea 0x2a7e03789069527)) (q (w 0xc9a4f4c1e913d1 0x262c1544327809e 0x17742fc81169317 0x2c0e04a82368bf3) (w 0x2c1e3af850b0f69 0x2c4619283290891 0x65410f823701ed 0xf2a07bc23b00da))))))) (q (q (q (q (q (q (w 0x9241914b15867a 0x22f43654b298566 0x192c17c48bd81c2 0x192e1a2864885f3) (w 0x177a060c0c10521 0x2042fc42918562 0x7ac0804b2d80f6 0x11441ed84a88203)) (q (w 0x1b431944a9867e 0x2ce603f879a966f 0x1004285825d0ae1 0x2d0e033833a9677) (w 0x5125a2c76d0bf1 0x2c5724b4d810a 0x180c340834295cb 0x1a5421f847296a3))) (q (q (w 0x34005811c887f 0xc0417e877296b3 0x23060cf88c096b7 0x2554433843f134d) (w 0x1a142358444887f 0x2d764338955134e 0x260a5afc3df10a9 0x11fc38749838486)) (q (w 0x4144024b618e36 0x22244324b658eaa 0x2b9417048899522 0x1340ef4b6782fa) (w 0x2dae2ea87ec96d3 0x269a21fc111087d 0x190c51b4b6d8222 0x18ec15d4643919a)))) (q (q (q (w 0x2b5e1838ad68c77 0x1bdc2f6821d10d5 0x44417588671062 0xb26164822496df) (w 0x2dc63f580e10f51 0x2aa5b9c10b0cb1 0xfd64ff83f500ce 0x214c468839908e9)) (q (w 0xb725bac47d12ea 0x46c08c41e583ca 0x46e1ea80aa8233 0x3a56ac00315a9) (w 0x1eda007c007001a 0x4443d04b778dca 0xc9e1cc832696f3 0x8a245fc8bf0451))) (q (q (w 0x2dba5bdc17302e2 0xa2c2d74b6f8b9e 0x2df603180aa8517 0x11ca344c5d30d11) (w 0x2b124d5c4751356 0x106c4ad4ac5833e 0x2e061a284fc96ff 0x2e0e3f2852b0fcd)) (q (w 0x19f25c2ca010265 0x343514b8785f6 0x17d2351c00b000e 0x1a6a5c4c307060a) (w 0x1a6e0058007001a 0x2a2521c2751485 0x4542f04b8b8422 0x105432c41138226))))) (q (q (q (q (w 0x1bee20d86fa882b 0x2e36087838708ed 0x2e3e0e2820915c9 0x20aa5c8c19f157d) (w 0x1f2a5c9c7c903aa 0x2143dc4b9590d6 0x2e6603b870c972f 0x2d725cdc0e10bb1)) (q (w 0x1dba5aec45301a6 0x207c34d476f801a 0x1dbe3ff876e8d37 0x284a007c713001d) (w 0x2e763ab87e9010a 0x2a725c1cb830fd1 0x2b3a5cfc1430d1e 0x24445124acf8a7a))) (q (q (w 0x2e565ca8806944b 0x201a5d0c50b0391 0x1c225d1c7cb0222 0x504039870f0222) (w 0x10e42c84ba5828a 0xfa422a8660974f 0x7b42934ba987ca 0x29f653e87bc9757)) (q (w 0x1d045d6c1050f79 0x2ec61f5893a975f 0x2ece425883f0e91 0x102351c74f0d45) (w 0x8540354041838e 0x71e0b88b0880d7 0x295a10ac3031711 0xa4c54644b5896a)))) (q (q (q (w 0x2a0e2588a8294af 0x2e322b0c5d30ac1 0x174c43244b38966 0xfe0c4803e90cb) (w 0x19aa282c4e30a09 0x5cc56d466b82e6 0x12de25b8898951b 0x48a44cc16513a1)) (q (w 0x59459f41238662 0x27463e78b448663 0x2242322c4e50c89 0x12bc1e044ad895a) (w 0x12ae255884c8783 0xc62135c17504d5 0x63c22c4319831e 0x21362ea888888b3))) (q (q (w 0x1bea25cc4b914b1 0xccc55446fb895e 0x22462e688f29113 0x260a479c4b11539) (w 0x12bc31349838ba6 0x189e2e5885c895f 0x1162345cac90d15 0x12c44d5445984b6)) (q (w 0x8361068ae48963 0x203a42ec41b0f79 0x1b4428949ab8a56 0x41c3ab451391a2) (w 0x133c22e89ea94b3 0x27ae1f184b488bb 0x154a54ecb110f99 0x43154aa98426)))))) (q (q (q (q (q (w 0x18ae08189508003 0x1fa456580751175 0x2b6e3fc871b0e6e 0xf3a584c0510cd5) (w 0x14862908b11845a 0x128a59fc103059d 0x784572415782ae 0x2e261ea8b14968b)) (q (w 0xc7a4fac2e313e9 0x5dc2c0428b8516 0x18414d4b8d82ea 0x171e20d85c68537) (w 0x2ed6489820b159d 0x1bf25dbc3c50725 0x2b4a0b0c16302c2 0x2444b44bb989b2))) (q (q (w 0x2eee20083d092d3 0x2eea20ac41f0829 0xdb44da4bbd867a 0x22c2eb83d10156) (w 0x544393436d8802 0x8e40e08b44977f 0xf41bc4b45846e 0x2f060f5825e807b)) (q (w 0x2f0e27584ed0ad5 0x2f025e2c2f71271 0x147c2b581c50412 0x2f143fc4bc18ade) (w 0x2f163a387f50fee 0xcea0f4c1e912ed 0xb042d04bc7903e 0x6440c584ef09d6)))) (q (q (q (w 0x213e46f884e8583 0x1bfa52cca59100d 0x28b25e4c155029a 0x1d438d4a2d91be) (w 0x20fc3478a2c9797 0x2f3e0ac87dc979b 0x1c2a5e8c159101d 0x1d220b1c7dd02c6)) (q (w 0x54438e4bd3829a 0x1cb40af87108e3b 0x67c45f415f82c2 0x5643fd416191be) (w 0xc5c1d58850917f 0x53438e4317874e 0x21464d588108e3b 0x26ae3ed83df1009))) (q (q (w 0x134a5eac3810d19 0x1d2a5ebc40b02d6 0x277a5ecc159029a 0x90c18e4bdb8a7a) (w 0x2f7e0a6875697bb 0x1d125f0c5cf100d 0x67c383492f925e 0x237c5cf4be38e2a)) (q (w 0x21464288812973f 0x26fa530c5cf14c1 0x2f9618f823b05c6 0x1ed257fc23b15fd) (w 0x19625f3c827033e 0x2f941914be986fe 0x237646f88dc97cb 0x2f225f5c50b0ad5))))) (q (q (q (q (w 0x2fb60a484d3081e 0x5120a0c8df0281 0x237c221414591be 0x12fe46f84be8887) (w 0x51a0a1c8df0285 0x237c23a414791be 0x11ce46f847288eb 0x1302238c8df08e1)) (q (w 0x237c22344c191be 0x112646f8448888f 0x11da222c8df0889 0x237c1df447791be) (w 0xef646f83bc877f 0x23c21e1c8df0785 0x237c2f548f191be 0x20ee46f883a8bd7))) (q (q (w 0x25522f8c8df0be1 0x237c456495591be 0x128e46f84a2915b 0x1842425c8df1095) (w 0x237c37a461191be 0x25d646f89748deb 0x1722433c8df10cd 0x237c46d45c991be)) (q (w 0x269e46f89a691b7 0x1c2176c8df05d9 0x237c4f0407191be 0x1a4e46f869293c3) (w 0x20c2532c8df14c9 0x237c42a483191be 0x299e46f8a6690ab 0x215a26ec8df09b9)))) (q (q (q (w 0x237c507485791be 0x266646f8998941f 0x288a429c8df10a5 0x237c5424a2391be) (w 0x1bae46f86ea950b 0x240a29cc8df0a71 0x237c313490391be 0x101646f84048c4f)) (q (w 0x28ea377c8df0ddd 0x237c21f4a3b91be 0x230646f88c0887f 0x2dd207bc8df01ed) (w 0x237c37b4b7591be 0x2dbe46f8b6e8def 0x1a225aec8df16b9 0x237c152468991be))) (q (q (w 0x26ce46f89b2854b 0x2eca558c8df1561 0x237c5d24bb391be 0x2a7646f8a9c974b) (w 0x2d7a289c8df0a25 0x237c5b64b5f91be 0x2d3646f8b4c96db 0x22520abc8df02ad)) (q (w 0x1e6449f489591be 0x17ae0cf85ea91bf 0x1fe25f7c685088d 0x173c3db4bf18b9e) (w 0x2fd62e7873697e7 0x24125fbc5cf1051 0x173c4114bf989d2 0x1fa403b871a9047)))))))) (q (q (q (q (q (q (q (w 0x173c3f44bfb8b9e 0x2ffe0708bf297fb 0x20b2600c2371291 0x41c29c4c038b9e) (w 0x301e45c8448980b 0xde201ec3590079 0x6aa00ec027003a 0x8da013c235004a)) (q (w 0x2660d58aa70132 0xd6620185631329 0x225e168889709b9 0x302630088d108e5) (w 0x8d24d6c9ad0b41 0x24ba07ac23301ea 0x1f643f487db0836 0xe041e087f4925f))) (q (q (w 0x50441f8aee9817 0x1e9c2f587f295df 0x2d665ac8b668bd7 0x27aa5b3c1e10cf9) (w 0x78410b49eb80ea 0x115422b8660981b 0x303e34584d288ab 0x1b3426083a30abd)) (q (w 0x2a821d1c3e50d3a 0x11f42604aa1810a 0x40c0a14c1187ae 0x2c8c02785e29827) (w 0x4e260ac4c1077e 0xcec07683b3075e 0x2fc32c40ed88d2 0x6c411140bf8856)))) (q (q (q (w 0x640d88a1e8767 0x89c11280b7009a 0x217c31281450286 0x261414546598512) (w 0x2812145cb230bca 0x6e42824a058a92 0xc8c32c83208a0b 0xb9418e4a1f8caa)) (q (w 0x74c2f081810562 0x8940cb819d039a 0xc7632a8625044e 0x3a4063832d0155) (w 0x2c8e42f861081d3 0x22c5be4c17828e 0x2df646389748117 0x19c09980ef0165))) (q (q (w 0x306632a861081df 0x2eda60dc1d511b5 0x6bc4c24bb7874a 0x27b260ec323063e) (w 0x2372461c4b51186 0x301c0a34c1f8836 0x22f613a88bc9843 0x1702611c41b08ed)) (q (w 0x95c4a44c258526 0x114505867c984f 0x1a3e34784769853 0x1ed24d8c4d91361) (w 0x2d444a84c2b918a 0x119439b815101a6 0x112c56d47378896 0x1b445d4adb88ca))))) (q (q (q (q (w 0x250c5a8c3cf067a 0x216c35586909287 0xd0c26c806d0d06 0x2f8427f882909e2) (w 0x250c1c7882d11ce 0x26740a480d315b6 0x2fc422d844b092e 0x24fc201846517ea)) (q (w 0x216e44e8a611046 0x2fc45f081050e6d 0x173c44e885b0eae 0x7045d389ac8e6f) (w 0x8b450a485b8312 0x250e1e78527014a 0x217c5f98149166d 0x250c1bd84710d2e))) (q (q (w 0x216c5f0841b08f2 0x199c48684d712c6 0x1cdc44183fd1046 0x130a50ac89d14c2) (w 0x28541e8833d01c2 0x216c5f0894306f6 0x220c26b896317e6 0x199c486847907fa)) (q (w 0x227453087371046 0xcf45ff84c29287 0x26041bd847917c2 0xff45f889430a12) (w 0x298439b889d0cce 0x1b43198bf2942b 0x220c0a48a1507a2 0xdec238869710be)))) (q (q (q (w 0x106c23c83fd1302 0x2fc44a1850917c2 0x1cdc530889d0cce 0xe4e1d383929287) (w 0x2fca50ac5cf0f95 0x137434b85ef119a 0x173c471875714b2 0x2e7226ecbe10836)) (q (w 0x1cdc26981490b9e 0x1a1c42f889d1286 0x25245f980e10892 0x11e426e8a151382) (w 0x2ff45fb8345121a 0x106c39b84cd1286 0x1d5e44e8bf117c2 0xdec5d584dd1429))) (q (q (w 0x2fcc5f080e10986 0xd1448684790eae 0x1cdc44e84cd17ee 0x13765f8894317fa) (w 0x6ac00f8abb06f1 0x2f344308a14803f 0x2bc420d825f003e 0x48c5f0854110b6)) (q (w 0x5a444f850914a2 0x5245f884dd0f3a 0x208c266847909a6 0x7e5308737113a) (w 0x2f8420d89b11805 0x2ff45f8896309fe 0x13345fb84791286 0x298439b889d1046)))))) (q (q (q (q (q (w 0x7442d803c8eaf 0x5a444f85090246 0x1d5c00f84dd0f3a 0x298441184d3099a) (w 0x764a18737113a 0x19bc3408bff0891 0x2fdc1a284b5003f 0xf544a18bfd17e2)) (q (w 0x2f8201ec01d00da 0xf65f8803d0836 0x28dc15785831359 0x19fc31c86d10bb2) (w 0xd6420d84490d0e 0x744a1882317c2 0x2fcc0708a61121a 0x12d21accbf1113a))) (q (q (w 0x1a0c4a4867117f6 0x106c2b384491236 0x250c5fe8be1132a 0x74201840f07aa) (w 0x29844868bf7007a 0x2fc444e8bf301c2 0x2fda01ec359142a 0x2fc401e8359868a)) (q (w 0x156a01ec94317fa 0x2a0a003c00b000e 0x2fc45f0841b003e 0x741ea894317fa) (w 0x2fc41ac803d1806 0x5b200ec94317fa 0xf6052801f857a 0xf40068253012d)))) (q (q (q (w 0x17543b94097814a 0x204226ec20f06b3 0x28d22adc5d50ba6 0x18c43d547378baa) (w 0x20243e8880d101e 0x281412f47578baa 0x62c0c783589047 0xc041ac485b8322)) (q (w 0x227600e8a950b7e 0x7ca44fc90d1225 0x82414d83951622 0x26c62e98bc69287) (w 0x12544a183fd07ee 0x2b9250ac01d0922 0x162c2d081c10a96 0x8242b485671216))) (q (q (w 0x28dc3768942946f 0x7450a855b10b6 0x15ac2c989f88ddb 0x13344a1855b0a8e) (w 0x216c51b4a59803a 0x26c251bc01d07fa 0x2ab40e085a10b16 0x99c1fb83f1045a)) (q (w 0x296451b855b04c6 0x296600e82090dda 0x26c419c8491139d 0x742ad83f707e2) (w 0xba4083889694c3 0x225e2ea874b0836 0x2ab600e858b10f5 0x7d400180931599))))) (q (q (q (q (w 0x142c44e41f183e2 0x3f4239489d8ada 0x9a430082db11a2 0x21cc5788635028a) (w 0x228420d823700da 0xc566463596d6 0xd620f9c1f3133e 0x8bc31a82bd057e)) (q (w 0x23b41ca89190bae 0x158c2d082af03e6 0x2ab40f8889d0b76 0x242c2c583f308f2) (w 0x7452c8ac907fa 0x1754406422f94c2 0x152410585c48c6b 0xd0c5248732933f))) (q (q (w 0x180430186b90d02 0x21cc578806d028a 0x168448c82bf0bae 0x5e42948563072a) (w 0x7cc505889d11da 0x8bc31a899f03e2 0x2dac450890b0b16 0x29841fe83f31592)) (q (w 0x8be52c81cb003a 0x151c28483951301 0x1cce2b785710536 0x34476c2bf02d9) (w 0x134c2d08a5710f6 0x742ad84cd0932 0xccc14d897f02f6 0x106c610400d9302)))) (q (q (q (w 0x201452e87b501c2 0x1fdc20d880494af 0x644e24a618ba6 0x1a1427e89910892) (w 0x1b5436b83870d56 0x209c26c857b0d26 0x1f5c40e88051056 0x29842e987f70efe)) (q (w 0xd6c05a800d0b06 0x25fc4c08a4d02f6 0xa6c46b8395067a 0x133424a84790396) (w 0x296411787330ab6 0x3845e6400d803a 0x174c40287c90f6a 0x52423c81eb008a))) (q (q (w 0x188c2f688c48033 0x1ed40bdc19f0446 0x1fdc4028755104e 0x644a489370ba6) (w 0x134c24c814914c2 0x340e5801d099a 0x24d40bd40198ab6 0x16820bdc1491292)) (q (w 0xc240c482930a1e 0x1ed4413817b03d6 0x1fdc00e887b0396 0x22f20bdc5d30eaa) (w 0x8be3e48111056a 0x1ed40b383030e6a 0x174c3fb880502f6 0x16f428d88a70292))))))) (q (q (q (q (q (q (w 0x162c00684910b82 0xfc44d88339003a 0x6600c855b07ee 0x2af4485893d0675) (w 0x2f0451b889c82f7 0x14741bd8c051136 0xb8c3a588a1121a 0x16fc23c849b1156)) (q (w 0x72c0bd858b123a 0x6429e85d5157a 0x2f0a006c00d003a 0x640068ac9146e) (w 0x2f0c1fe885a801b 0x152c26e849e8033 0x136c2b485a10382 0x1754407429b803a))) (q (q (w 0x25240ea88968613 0x11e418488a101ea 0x136e00c801d0936 0x13762ea88bd0f55) (w 0x15b45b584db0b79 0x742c5889d1136 0xcec2c5829b001a 0x641fc801d07e6)) (q (w 0x35445a44db87fa 0x1eac396831b033e 0x25242ea815f146a 0xa4c1ac8a73057e) (w 0x15242b185a1055e 0x2dac00682e309b6 0xfcc19d86350b16 0xff400e801907f2)))) (q (q (q (w 0x1d5c56f889a89b7 0x158c24f451b855e 0x9c11946238b42 0x146c4a48a73004f) (w 0xa6c26d86230aaa 0xfcc19d858b001a 0x741fe801907f2 0xa6e006801d113e)) (q (w 0x136e28581c10ae1 0x15c42a385091371 0xd62349ca7b0ade 0x1b5600e8a050526) (w 0x1a4c2b2859d0b7d 0x21cc08884dc8b3b 0xd6414682d91136 0x1b542ce856b0a92))) (q (q (w 0x740068b6b1142 0x137614d84db055e 0x1d7c3b18275096d 0xf404b8b59165e) (w 0xd444bb806d0126 0x152429e825f11ae 0x12544558149157a 0x137433388830932)) (q (w 0x6400682af09b6 0xf600e829b0d26 0xc240ea8a490c69 0x17543d540979136) (w 0x1894111819f096f 0x25240ea80970d82 0xd64184863504ae 0x16dc50684cd1136))))) (q (q (q (q (w 0x15942d0858d0b6a 0x8ec29485490a7a 0x28141ac4097803a 0x137600e85c31242) (w 0x244c1ca83a7099a 0x2604486850b136a 0xf404b8abd0ad6 0x3400e829b0d26)) (q (w 0x14c02a83ce807b 0xa642da821700d2 0x235c455836b0b42 0x133424c849509a6) (w 0x341318a75031e 0x14e00e803d0ab6 0x11403685d314ad 0xcf41a88a7512ee))) (q (q (w 0x3402988d71156 0x156c2668499092a 0x14e00e818f007a 0x1514034c90d0a3d) (w 0x14e00e800d00a6 0x190a04bc5d30d35 0x1ed43e4810705d2 0x168414c8583141a)) (q (w 0x20145e387550a1a 0x14c04b85d30fee 0x125424884d3001a 0x156c266801d0932) (w 0x217c4624053807a 0x1d543da84710d2e 0xdec2e987f7100a 0x6242c685a10a1e)))) (q (q (q (w 0x126423c8a6100a6 0x134c0a4801d099a 0x134a029c03d0ab6 0x74029849911da) (w 0x85e01e855b099a 0x134c10b801f012d 0x133400e80530932 0x22f200fc03d0ab6)) (q (w 0x29d43da87c9020e 0x6341578149003a 0x174c3fb88050eaa 0x134c24c8053003e) (w 0x156c006801d099a 0x9d43e4401f807a 0x149c1bd8c2280a7 0x1804468890d12a6))) (q (q (w 0x1d543da8b65118a 0x524248858b001a 0x26c419c801d114e 0x156c00f83f707e2) (w 0xf42e988050fee 0x1ed4181822e801b 0x1cd42e9801d0b82 0x1fdc402800d02ce)) (q (w 0x524248858b0ba6 0x26c419c801d114e 0x156c00f83f707e2 0x136c2d0400d807a) (w 0x2bc40a2401f8a16 0xaf42d0403d90e6 0x156a10bcb0b012f 0x136c36a422f88c2)))))) (q (q (q (q (q (w 0x741b4822e84c7 0xff44c04299801a 0xce614c89808537 0xc6a1fbc01b0979) (w 0x35415a84450c0e 0x57c39b87ab0e5a 0x106c006844b0baa 0x57e17188a116d6)) (q (w 0x2bc401e88b90889 0x252448c85d700da 0x17044a3856702be 0xfcc4ff8a010896) (w 0x106c19c890b086e 0x6414d88a116d6 0xf600e800d0532 0x156c0afc3f11361))) (q (q (w 0x5245a883c88537 0x12f603684f08673 0x174c3fb83390e69 0xa6c4d883370df2) (w 0xf42ad845b08ca 0xa64006844b003a 0x142c41185c4807b 0x151c349856b0b36)) (q (w 0xa6e006801d07e6 0x255c4d8845b0ab5 0xa64006801d071e 0x1e641ca4337807a) (w 0x12f438f4339936a 0x112c0b68305000e 0x94c12b8c290292 0x3401e86f10d26)))) (q (q (q (w 0x5b225ec01d0532 0x171425e876f060a 0x15ac12982570b36 0x1bc423286930536) (w 0xea400e86f90532 0xa6e01e800d127e 0x1f242c183030b7d 0x217c368883f0af6)) (q (w 0x34c1a186870cfe 0x20ac20d84d902da 0x1fdc40288270e6a 0x1be41d481490536) (w 0x112c00e8337127e 0x3423285d3007a 0x57a14dc5d31482 0x3422d829b07fa))) (q (q (w 0x33c1fb415f8532 0x23dc1a183cd145e 0x251a067c41b0d02 0x33c35d85150a52) (w 0xe54396804309b2 0x21641f9842708be 0xdec225801d0b46 0x18d44508b6b0ab6)) (q (w 0x3401e87710fa2 0x175442d8337101e 0x1bc419b833902be 0x740af855b10b6) (w 0x3601e8299001a 0x1d5201ec5d30f91 0x174c40240438ba6 0x57e2e98734819f))))) (q (q (q (q (w 0x1fda14cc105019d 0x2984222429b8ba6 0x34c4a886030d02 0x10c0af829b0532) (w 0x5240b4816b11be 0x3426684d10896 0x289a14cc01d116e 0x14f419bc547122a)) (q (w 0x156c59d801d09ba 0x1a4a19cc299001a 0x98c19c85a10aca 0x15241ac8b0b0b82) (w 0xa642ad8b3b09ba 0x156a131c01d001a 0xa66006840107fe 0x1594376851b0b41))) (q (q (w 0x25242aa853d0b76 0x96c1ac8b0b04b2 0x2cec00e82990d26 0x244a19cc55b001a) (w 0xe9c486839503de 0x2af454a8981136a 0x96c12c83590672 0xa64131801d0d26)) (q (w 0x7be006855b1676 0x742a383690675 0x98c0f7843510b6 0x15aa19cc55b0532) (w 0x156c0f783390b2e 0x2941e841ef8532 0x18c219cc56f13ba 0x1ea440187bd056a)))) (q (q (q (w 0x1f3c3fe872b1002 0x11e40228af10986 0x252419e8bd70aaa 0xf3c1bd849114d6) (w 0x235c1b584d7014a 0x222c19c84950a7a 0x7bc00c88ab06d2 0x74006829904c6)) (q (w 0x285405283cf00be 0x16ec46b836b09ae 0xda444583390a7a 0x125400680191156) (w 0xa6413181ef0932 0x29842394019803a 0x2544052c60111a2 0x57c06784790536))) (q (q (w 0x1be45eb8149020a 0x10c0678333045e 0x125424c80191362 0x7413181ef0922) (w 0x235a006c299001a 0x217c577401986d6 0x17543ee41ef8f7a 0x26bc3414263801a)) (q (w 0xd144e589ed0a52 0x1b0c29d429989b2 0x28bc21986d28673 0x145435d88f708d6) (w 0x112c14c8b6a86d3 0xc2445082630ab6 0xe9c3ad42998c6a 0xa644ab853d0f32)))))))))) (q (q (q (q (w 0xa6642d855b003a 0x6cc35881cf0c15 0x13f44c8851702e2 0x6ce355891f09ee) (w 0x1dc1b5c5d50e21 0x96c1ac43f784c6 0x18d446188a08867 0x112c5b583d504c6)) (q (w 0x272c31a445f8532 0x2dac131844b0a52 0x101c4ab88a10612 0x7442d855b0532) (w 0x216c14c832d128e 0xfdc25ec55b003a 0x24841ac43f788be 0x156c00e825304ae))) (q (q (w 0xefc35484f888bf 0x1436119806d032a 0x8d2287c99f1246 0x19a4553450d8a1a) (w 0x14340e581f515a6 0x136445083810a1e 0x166c48e889d0612 0x117c2e1856d09fe)) (q (w 0x12f420883ad0c6a 0x28041b783f71292 0x216c131829907aa 0x7d6006801d0ab6) (w 0x24140fa429988b6 0xeb645b801c86df 0x13141d6829906dd 0x24fc0fa429983ea)))) (q (q (q (w 0x11c446989ec86df 0x11e41c0841b102e 0x22dc3f8881b0ffe 0x3400e836f0fc2) (w 0x12543cc436f8896 0x7d414c801d06de 0x166c455891c86df 0x741b7887f09d6)) (q (w 0xa660fa84610532 0x28821b7c5d3104d 0xb2c0ff8015017a 0x13f402384af0a32) (w 0x299426c83451396 0x1aac33887d7104e 0x11dc3688683123e 0x106c222867f11a2))) (w 0x112c00685d30702 0x34c14c829b0432 0x7d4232815f0536 0x2cb8532))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,8412526041763293757582),(5,1026919682631073931),(6,1695873),(7,810742502202146832),(12,8634125679572349976777),(14,2064513),(15,1099010814726766761),(16,7969894269181756645524),(19,96768768688296),(30,131953878638650),(31,57128423450335020332531856),(32,128103306305670),(33,131951865372700),(34,1523798),(41,1080966172666945587),(46,8633918501343362138284),(47,914334090999971996),(52,15839617194),(53,130302598029450),(56,12322888955985366491143),(67,1582191371073917348503010435743750),(69,62871780292669494613074056),(75,1099005866924220569),(76,7600851288121295372422),(82,10589512033144526299162),(95,16617236416925606785221221818539524102),(96,16443138203),(103,16107184218),(115,1085492869623152800),(116,40047618158598491807209221849269518476),(118,39383004319180494963516711464588206228),(119,36558171682014199202284711022618157201),(122,128104917229738),(123,3288653839),(127,15089733908563463725062),(128,8670811983992216232071),(137,122407096840672632358789126),(140,842259452384034902),(141,5903611203607747166289),(145,1085492869622997168),(146,76170628643448889009602715),(157,9335079445721628868768),(159,576493741612089370),(160,157232310468630),(161,157232310468622),(162,157232310435854),(163,157231907782670),(167,111225898279994891748900881),(171,1585329197751664657),(175,131951596937240),(176,4722830383870988599310),(177,1008919575892967457),(188,8412526042313250930856),(189,8892393622247982137551),(190,1026919683100868776),(191,124806650757288),(192,14905419600110310195234),(193,92918531571846),(194,95117554827398),(201,194620672491619),(204,2089335797133173826439968242941962),(210,10847144907794660253702),(212,11678318759),(213,11275657350),(217,578498635148301564206274608381775193735215),(223,1026944424863801489),(227,1819518574713471015),(236,13355924648406880313355),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(242,846779545893945483),(244,842269347116310662),(247,15975718123128962154518),(248,1053956124741828779),(249,1053956123936522411),(250,15034163329),(251,10200997911),(257,9335137994166656278704),(262,1067478468093370536),(266,1139514620849135674),(267,8560298175277166698625),(279,131955959603329),(295,2271877479334687806636249575604240),(305,15033442382),(306,1026944424327389391),(309,2028404386284037923462673126735878),(313,6510051384),(317,11289668611578937106450),(318,846779546430816403),(319,12081062034),(325,284378990019264941660099769285159261259874253878345760),(327,102816485294234),(328,117269494108169190139822114),(332,16175014017),(333,16107184214),(338,576493741612130330),(352,15369699480),(356,91276150149420264703877134),(357,8006675128850416623695),(361,12765628834750780792891),(363,6936818043812565958802),(374,38690238400125353480118301),(380,2515266397298923014271456770277404),(388,128657893892202),(391,1085495615381930070),(393,247614909629780805311978291224),(395,1085496717645291693),(396,1085484072388919469),(398,589390329183402363656569190938310137233422),(403,262473514573408822846990909467),(406,1085492868750647441),(408,1026944420635943057),(411,76473450488750592415629519),(412,14315231909132372639788),(417,1540281106246066198),(422,12027664488512367419398),(423,2068998919981883390543564107759622),(426,15089945614031377539106),(427,8634008581029873401990),(428,1008905284121591937),(436,7545363414333109346247210902831131),(437,123154967044112),(438,72845418304483587899089030),(439,16107184230),(441,9335079445721696034976),(442,14351864145614343323654),(443,72846488553454369823391887),(446,2028466290842674116885172300431366),(449,1292566082363932698),(452,12175256455500821782538),(453,4722830403664949731407),(454,465561775366858299094801085315851366187042),(457,121509860958346),(465,124524082295749764014538784),(473,11142090152090762821673),(478,1504246261309063238),(479,1504246261309063182),(480,100953939423923432374001678),(481,1504245711217672206),(486,1540281106246066246),(496,1080977166776803345),(502,2271877492634163252127011237855298),(506,4624926718177445542009190229328008),(509,1026937277300465809),(514,563012079788089376),(521,2028466291749516060052333485178886),(522,2028456387020017684960776139390982),(529,12470404365078758055954),(537,72846045583871680636395649),(543,38689205310399632579715104),(545,1540279456911474758),(546,1540279456911474710),(547,1540279456911376406),(548,1540278906820018198),(554,123314123386405014953541657),(556,132505379643537),(558,8892357587952867737753),(568,1558296054712647754),(569,1558296054712647706),(570,1558296054712582170),(571,1558295504352788506),(587,1026944424058552477),(589,1139536064882999453),(591,9335115476167445512380),(592,138553499295900),(593,12987016787981636993041),(594,138553297805468),(595,316941969902793790644325449754),(596,38689205287875036433350678),(597,34155733486838173420224534),(598,38689205310393581574504470),(600,7017961338679986557122570189225990),(601,1558304301049856011),(602,12322888959833724805134),(603,15033442358),(604,576504186167099414),(607,12987084341976316444704),(608,12987084341976316379168),(609,3394610784962370650134),(611,1139513522210095258),(613,1013429227063165089),(618,1085466478122246230),(619,1085495068646301872),(621,132505111306409),(622,72846488503911475454476417),(632,3357703786013250494478),(642,31738066224965565326655522),(643,1621357445551554600),(649,1032480683002443312213669929042),(656,71335294263840300300902575),(657,79170608947215),(658,1062978719843696715),(667,13429734148749316948012),(668,27808651491857247890653210),(669,13429788193594314162220),(677,139104060121269),(679,9335151511563211866284),(680,1135037413930541228),(681,9298240006267967209642),(685,16107962497),(688,1657386792259280913),(697,8892393620597372199057),(708,1675407238955171892),(712,138554908508340),(732,123151745146919),(739,13651072556336153288754),(740,3473536),(748,1396148323836420118),(749,14499438098204019736582),(750,14647012050793696149510),(751,14315123789751604543522),(752,14942159955973048975366),(753,15089733908562725388294),(754,15089887040847405711394),(755,229255959691314),(756,1896046233139953702),(757,3173056179300827578382),(758,3514655),(759,3547451),(760,316950432973831408656149200956),(761,3318025),(762,837768498281513018),(764,1825580289944514897476308764278790),(765,3318043),(766,8633913992795529773222),(767,3383583),(772,53332555776029),(773,14499591230488700059682),(774,12212194965348715659298),(775,14794739135668052885538),(776,3539072),(777,3187043),(778,1062978718233223343),(779,10884029392041627942946),(781,3186987),(784,1013423729370775712),(785,5132053817309237202804256580010168),(786,3547439),(787,563012083009585200),(788,3186995),(789,10551929455767185498137),(791,3383607),(793,1288077325875019790),(794,15033442406),(795,1612416773058781222),(796,3547447),(797,14462504088657352523800),(799,3383611),(800,3416379),(802,307042983687456028022492430370),(803,13429788193594314154028),(804,13208332681418425950255),(805,108202661326189092844003375),(806,98967590600806),(810,3547457),(811,576491542320398358),(812,71946493676245460195525294270208802830),(813,14647165200672710262850),(814,3285353),(815,14942313105852063088706),(816,15052993570294320398402),(819,1085491220020134095),(821,247605539200129040543652315146),(824,3481935),(825,3514703),(827,108816532138533191453835302),(829,3318099),(830,98967590600790),(832,3449175),(834,3514711),(836,62126433886240),(837,1085489020795486384),(838,13356005721448725102666),(839,1292583126337929242),(840,1612398074985767010),(841,1139543210836222128),(842,3514715),(845,1080962878159519856),(848,3514721),(849,810742502202245148),(851,1053941280395296874),(853,3481959),(854,2941275),(857,1441220604195176496),(860,3416427),(862,134702725243050),(869,1288077325875019802),(871,38689205292379183065022486),(872,3416435),(880,3394610777814538125334),(881,3449191),(882,563003285842886688),(883,563003285842821152),(885,576529479565672540),(887,70372771102752),(889,936862535235256395),(890,3440768),(891,576493741612023834),(892,1139536065151500448),(893,104584701383993040348831777),(897,38688983926947801589170246),(898,9335151512112900833489),(910,10470228001),(912,2150183023526277184971203076702218),(925,100949254004974105169363023),(926,139104060408025),(940,32342566118351713927299151),(943,98967590600758),(947,927840490828922958),(949,14315123807345938333762),(951,98967590600794),(953,1008905284121591904),(956,6973711486325084610614),(958,14351864159359312551942),(960,11806492700365767835677),(962,1135006073687965820),(964,1058449279075877039),(965,1950089428668301334),(966,72846340947973834312122568),(968,1058448728716075162),(969,15089733922307694616582),(970,14020966716625668972576),(971,14315123789751940145186),(973,14942272563556993163270),(974,1026944424931295389),(975,8412728726288929980573),(989,123323641973908741550309414),(1048,68723436552224),(1049,100949475365906288218857546),(1050,1026940026280878284),(1051,1053956125748215946),(1052,2629919),(1053,68722698223645),(1054,1292603465826435104),(1055,1288079525166710806),(1056,1058459725644046478),(1057,1058459725644292241),(1058,1008908577555570715),(1059,12987084341976047943712),(1060,193520556769360),(1061,1288061931168702486),(1062,34155733486838174024327200),(1063,3383424),(1064,9298240005718076661856),(1065,576514084792041504),(1066,576514084523606048),(1067,576519583088295974),(1069,15369764993),(1070,102260420534330),(1071,3547423),(1072,1058448728514674830),(1073,11142297321521979711530),(1074,1441214006924009504),(1075,3506304),(1076,1080949679992578107),(1077,1288079525166710798),(1078,1288082825849298958),(1079,14942159963120948363279),(1080,11142315338119512449038),(1081,15033565217),(1082,1013423728900579470),(1083,59485224696296469153607600217912557602),(1084,2028404386283927211470834052063238),(1086,1445688469694529562),(1087,1139543212648366288),(1088,1139543212648317130),(1090,1139513522008596634),(1091,80273610948694),(1092,1085491218744606873),(1093,1085491219751575712),(1094,123155503915032),(1095,3449143),(1096,14020088509750865256508),(1097,3383643),(1098,316941969902793790644325793824),(1100,8412728721337704718481),(1101,123157785616442),(1104,15033442394),(1105,12765709907790410670109),(1106,14351864157160289263626),(1107,9335079445721628926112),(1108,9335079445721024561305),(1109,1139536065151606984),(1110,3579082729847909646368),(1111,684617515863040050),(1112,3481903),(1113,1914056233065988110),(1115,16980418780),(1117,3247018808625516978190),(1119,15033122849),(1120,4722830383871055749134),(1122,10551947485560401297437),(1123,3416445),(1124,16980418748),(1125,1026944423991419025),(1126,1414163272303042586),(1127,9335137994166656278737),(1128,3416411),(1130,2951834874649145196561),(1131,1053956675907190982),(1132,18135953577280063425216534),(1133,576493191252230170),(1134,576511335945879578),(1136,6845816915),(1137,138548934582331),(1138,102265051201597),(1139,9298244509318241714379),(1140,1053965465020031072),(1141,123155772080155),(1143,85768752554011),(1144,70370891841550),(1145,12765628834750780792858),(1146,11806492698715896414225),(1147,3449203),(1148,1053956125546889354),(1149,14905419600110645796898),(1150,6040182823),(1151,1135037413930401964),(1152,102816753819802),(1153,4722848401019082522671),(1154,1085492869623087313),(1155,2028404384168011861222355525255174),(1156,2170465435547780508135207559380998),(1157,1085492868750647503),(1158,227),(1159,129207784136843),(1160,129207784038539),(1161,1139543212648317098),(1163,139104060407925),(1165,1058448728581857422),(1166,1139544862318485724),(1167,3481963),(1170,96218677321870),(1171,32644945196729962531840047),(1172,9298244509318241714380),(1173,7181459542),(1174,139102986403949),(1175,1558384023360995406),(1176,1026944424058912928),(1177,139102986608828),(1178,131953073455153),(1179,131951059410991),(1180,14020088508102268911676),(1181,13577366650333239574576),(1183,125359426838732),(1184,8412710712440176369806),(1185,8634013089031708352683),(1186,1049464071731683532),(1188,1425454),(1189,1139543212648267957),(1190,79168461463567),(1191,95667175735311),(1194,576514084792107040),(1195,9335137998015148269772),(1196,4722848418613416312911),(1197,563003285842837578),(1198,1441220603993653277),(1199,1026944424662892697),(1200,12765628834750780792861),(1201,76171219020335037466517712),(1202,12765709902292852490266),(1203,114363102093451),(1204,1085481321395208337),(1205,262466865186225991416331493382),(1206,1139539913509298381),(1207,13577312604388663763017),(1208,1026944424864219296),(1209,1058449279075868826),(1210,3408000),(1211,96218677100678),(1212,896312544523829383),(1213,1012721393541574235948188811274),(1214,53332488683545),(1216,114363102478536),(1217,13577312604388260962351),(1218,15089999657227509891106),(1219,10551947485560669921312),(1220,8670996659067816632520),(1221,93698687838109396166205462),(1222,1558296054712582203),(1223,1288072926284955665),(1224,891425031278863905493223014470),(1225,1396163716999209010),(1226,1062978719843991756),(1227,11806492698166207709209),(1228,53330005327897),(1229,1085491220019650705),(1230,123708816728209),(1232,1441249196128043040),(1233,203421664428114),(1234,13208332681419164295238),(1235,70370891874326),(1236,184175983083602),(1237,1080977166776877137),(1238,73753367385609378744508600),(1240,1080980472493310081),(1241,4722929496602325114972),(1242,936862535571275915),(1243,8634013089031708565704),(1245,114852675792873177769017395),(1246,1139544860908806301),(1247,846779546095444138),(1248,8670987641421523443850),(1249,1053944571010342955),(1251,1062978719844114637),(1252,9335137998015013961932),(1254,1013430876330262673),(1255,76473413581748347780825288),(1256,27202970889757340920266758),(1257,3506273),(1258,8892357587952934846621),(1259,1049453076279804103),(1260,1441205211099496473),(1261,15637733510),(1262,132506990485703),(1263,132506990485680),(1264,1504253408134668358),(1265,1378133375638200343),(1266,102816082509963),(1267,1855553418979311648),(1268,846779546028187787),(1269,12322934004626561294353),(1271,76171182131347189529133243),(1272,1139543212648153292),(1273,13761721467540317995042),(1274,1441255797023572000),(1275,2150183021712667094620374800023562),(1276,1139544862318362829),(1277,188022327394323),(1278,10551929466763845304337),(1279,125358889861273),(1280,125359158403281),(1281,103366643761299),(1282,1139543210836074669),(1283,11806492736649853075488),(1284,1441220604195110944),(1285,139102986395829),(1286,103366643843242),(1287,70376529608786),(1288,8412728729037641613469),(1289,1288079523354746894),(1291,896344759033901351275193958474),(1292,38687840102695747849551898),(1293,38687655585709916623675414),(1294,76473450479742294387597524),(1295,8782600301256811027701615930114062),(1296,163425616307353245215308726278),(1297,1288059731944095769),(1298,129207784562827),(1299,119310971953354),(1300,1396148323836420134),(1301,8670987639222433071242),(1302,1558296054712647739),(1303,13726043990878331764818),(1304,1139545411201630408),(1305,11142099159290017587238),(1306,8265082711149895884847),(1308,1612416766616289318),(1309,576487143736950822),(1310,11806425144171730042905),(1311,29922832695026112912244742),(1313,777520038636113978410867761199),(1314,68917073748281311054004381),(1315,68917073730262514229903520),(1317,128649773473882),(1319,1666395640982986802),(1320,132506990543049),(1321,129207784546474),(1322,113259361722383),(1325,1540279456911474743),(1326,1080966175620202523),(1327,1085496717980573866),(1329,12322934001327489499150),(1331,68723436568618),(1332,1135039612953428137),(1333,72846340947976033335107729),(1334,846779546363707538),(1335,9298244509318241452204),(1336,102816753819818),(1337,101716571013289),(1338,1139513522142945450),(1339,1139539913509134509),(1340,842269349196808334),(1341,1139543212648169648),(1342,1008908581582118970),(1343,1139543212648366256),(1344,76473450466229296280871088),(1345,12322906976431257542726),(1346,100953939941839588544659470),(1347,927798153926205494),(1348,7181459510),(1349,1058470170803527855),(1350,247606446115881703097323814922),(1351,1085497268139139241),(1352,12987016787981905813536),(1353,623994626214584604382704558251),(1354,139104060137653),(1355,5132053814588858960754064875593872),(1356,8892357587952868196564),(1357,76473598080714282603610328),(1358,22951780374),(1359,16616688715104353167133536463360221190),(1360,1504246261309030447),(1361,1013423729169260689),(1362,9298212923638247186507),(1364,76171182140359338062487722),(1365,1085491219280551951),(1367,7527086821577518686344),(1368,1540279456911450134),(1369,1080977166776803382),(1370,65288783476248604570755208),(1371,113253321924623),(1372,1139543212648153289),(1373,13356040359),(1374,132506990534857),(1375,1612347497450889254),(1376,15637995687),(1377,9335156015712192569551),(1378,108202698242195238399959087),(1379,96768767614991),(1380,16175112368),(1381,1135020364117237831),(1383,76473450479738993033724076),(1384,1540354224306192406),(1385,13355924648408021327914),(1386,10470252679),(1387,1139543211641249949),(1388,1666395640378908759),(1390,247610677466957843638193053736),(1392,9298240006267967250602),(1393,32342603061380007271784527),(1394,1026919682631098536),(1395,113254932537383),(1396,10469466139),(1397,9003056068441828425881),(1398,1008919573410086987),(1399,10552375365460568571926),(1400,1245207),(1401,13726043990878331502642),(1402,1932094271880691726),(1403,1085495067438088337),(1404,1396163716999208998),(1405,3367548648892260790728930442054176270729756678),(1406,61479310086317331555417466732972146722),(1407,1360184405720948774),(1408,11806492730052850343968),(1409,932341891634348167),(1410,11437247068317056942099),(1411,1049437680767467574),(1412,247610677356250354299502420008),(1413,134705208270977),(1414,1008919572671488015),(1415,123155503644705),(1417,1932167391887425558),(1418,936862535503691847),(1419,11142887295272188502030),(1420,594274089419844137426158207116),(1421,927843239607869518),(1422,122408351372412926619615298),(1423,8744598960837414461610),(1424,747805852612901954708832616486),(1425,2351232),(1426,95665095622705),(1427,10847144907794660253719),(1428,11806492698165737947153),(1429,1914089222441812010),(1430,1825612478804273427330400673480719),(1431,1085466478122491990),(1432,1085496716705767594),(1433,6641584557594231545942),(1434,1013428677307007121),(1436,122407096840666035289022479),(1437,132505044066449),(1438,8412728726285708402833),(1439,1414163272303001629),(1440,704545),(1441,8412670170694258139277),(1442,68915671633582329186009230),(1443,96768768655375),(1444,792729753094307879),(1445,68725718564893),(1446,1288072927291637782),(1447,8412728726838752960665),(1449,8412728728488490205391),(1450,10552465398966249537553),(1451,707149264271351942),(1452,8412557569709464420508),(1453,9335061411529963667552),(1454,4722803382067117948953),(1455,4722875442959758254112),(1456,1134986277444886544),(1457,1099010814726447257),(1458,131951865233435),(1459,6899893027719043416150),(1460,10994736881380184383515),(1461,15033442390),(1462,576510784042172438),(1463,562999985160183840),(1464,737303),(1465,16617195854582279560451134473835200518),(1466,4722803382066446860314),(1467,9297595912347154038816),(1468,102260688732187),(1469,166029410197518),(1470,3121280),(1471,563003285842878538),(1472,13208332681419566997542),(1473,9298240005716868702286),(1474,564566249851307184059699069068),(1475,6973711527561804357718),(1476,932356183070220359),(1477,71635238106271946609098888),(1478,24830951459),(1479,1049464069583937707),(1480,13208350699117684908079),(1481,8855491099955487432747),(1482,10552672619530864033806),(1483,927843781712404495),(1484,648565630643331087),(1485,1396163717200543799),(1487,32342160285471891928596494),(1488,8892159402627806052488),(1489,138550948364315),(1490,10552375358860546015254),(1492,1010193227901060130431339872281),(1494,102258473934875),(1495,102265050841115),(1496,111225787599529899735777297),(1497,1288115259294613526),(1498,76473450479738993235148974),(1499,114912589373578),(1500,13355924651156800397354),(1501,1085481322938507406),(1502,1085481319381712967),(1503,113259898847265),(1505,16175112400),(1506,114857251103395485110206550),(1508,10470162465),(1509,1134986279256711183),(1510,3394610782212584636438),(1511,123159127375905),(1512,128657893703713),(1513,10469720097),(1514,109412398870107956041179215),(1515,1013428676904296593),(1516,15033663521),(1517,1139543212648112304),(1518,11806492730052850417711),(1519,138548935098401),(1521,79167991635984),(1522,96720965439677303217389600),(1523,131948911910951),(1524,145657470238016244339653328211612732047366),(1525,132506990543017),(1526,1085491219751206945),(1527,1932092624492609558),(1532,1085492319867273425),(1536,96768164479022),(1539,1292580927314640918),(1540,1292583676697788442),(1541,100953939423919584016162830),(1542,71333560175304735186067596),(1543,8892344074954157195424),(1544,106390194929469433955590176),(1545,1288061931168702478),(1546,17678365996683880259305353872605144617234569127132264407351302),(1547,70370489188366),(1548,2629760),(1549,4722848400468722704410),(1550,8296297848208914210847673874137120),(1551,576511335945920538),(1553,1558295504688332826),(1554,1139544860908789941),(1555,132503030800430),(1556,1139531663547891798),(1557,86447051044054558459559965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499726,get4 s2499726 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499726 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1404281511175 0x112c165894906de 0xa64232815f0536 0x57e14c80cf03ea) (w 0xb2e00685d30fcd 0x174c41585430e79 0x8bc22d89b1092a 0xb2c0af801d03ea)) (q (w 0x5a4267415f8532 0x106c22441f58932 0x1cec26c89a8845f 0x21844a442998836) (w 0x67c01e806d1056 0x176425a8a83032a 0x1a0c31c86710556 0xad406a84490d0e))) (q (q (w 0xdbc1a285d30f6a 0x235201ec29b0836 0x6fc0b3871916ca 0xa6c1a2803d0e6a) (w 0xf542e9881f06de 0x57c2678149099a 0x30aa01ec0cf0ab6 0xa6c5b2814d014a)) (q (w 0x10c06785d308f2 0x742ad803d0932 0x10e445813a807b 0x241454c85b50ad5) (w 0x2b92052c58b0b26 0xb6c2d081c1051a 0x16ec284812305ba 0x1372067c5491156)))) (q (q (q (w 0x27241d283a717d6 0x4ee006801d0a3a 0x1f341a4804706e9 0xf5439d8a83077e) (w 0xda423c86d9099a 0x11dc2388175017a 0x23dc33986950b02 0x136428a86bb0d7e)) (q (w 0x1ab423b428d8702 0x2ae4455429b89ee 0xa3446287b086d3 0x294453585290dfe) (w 0x57c2d188ab0a12 0x2f0c00e84990922 0x106c238869710be 0x52423c8381007a))) (q (q (w 0x1424535428d8992 0x2f0c146870f1156 0xf404280751292 0xa36264801d0922) (w 0x1a0423b813d0891 0x1cec336866f11a2 0x1c541b7c381068a 0x103c03a870f0836)) (q (w 0x57c14684cd07aa 0x28c448e428d807a 0x103c03a87130e2e 0xeb626684030812) (w 0x80a1fbc3690e2d 0x25245e183f704b2 0xeb4264808500ea 0x57c006801d051a))))) (q (q (q (q (w 0x1c4c0214203807a 0x80c269840f00ea 0x80e01e815f003a 0x18d44f887590611) (w 0x3400e83d50756 0xa3623c803d1142 0x18d427f8ae30611 0x11e4146857114f6)) (q (w 0xf412c88a1003a 0x106c26c829a851b 0xe04505889b0222 0x1524184834506b2) (w 0x29ec31a84ff0a16 0xf400e85710ade 0xc2420d836e8537 0xcb42c5891d0c6a))) (q (q (w 0x964146829b07aa 0x21403a894906d6 0x74101885b1142 0xa365b58203807a) (w 0x103c03a87131155 0x1d4386429b8812 0xdac535894886d7 0x2f0c45580850a12)) (q (w 0xdaa14dc29b0922 0xa3414d84cd081e 0xf40af801d0406 0xa3628485708407) (w 0x2d5a14dc1511119 0x72407d80f90052 0x142c12e82bf0072 0x247433883c084bb)))) (q (q (q (w 0x18cc1ea858b0c0a 0x1fcc3d884cd1532 0x62c10186351002 0xdae01e801d02be) (w 0x41426781670e7d 0x50c5b88af1096e 0x57c10181450c66 0x22841c0830886df)) (q (w 0xf0c1ea84cd10fe 0xdbc3028671096a 0x80c0af801d068a 0x2a5a1b7c03d0a16) (w 0x1334267858b081e 0x745b580451532 0xf4285818b02be 0xeac1b7836a8757))) (q (q (w 0x302c54088a086d7 0x5143028671077e 0x15c453f8af107aa 0x62c10181c1057e) (w 0x7401e836b0a16 0x15ac1ea829886df 0x2dac31a813b0612 0x160c05285b51142)) (q (w 0x24340c5836f0b42 0x57c01e836b0a16 0x97414d413b803a 0xf40af887317b2) (w 0x524021813b0292 0x57c00e818b0276 0x12645f6413b807a 0xf40af801d099e)))))) (q (q (q (q (q (w 0x10cc2b8425d8292 0x126c284840d042e 0x4ec01e815f003a 0xa6c5ec887310b6) (w 0xc142e0421784ba 0x85c56b83591616 0xf400e825d17b2 0xd1460342178276)) (q (w 0x2dac31980e10836 0x228410b8203096e 0x2a6c2de425d8c6a 0x22ac4828a508533) (w 0x9740c785490922 0x152414c801d007a 0x57c00e818f0537 0x1682184c03d04ba))) (q (q (w 0x158c353858d184a 0x22dc14c43598a7a 0x206a1acc4cd06b2 0xdae5fc8905132a) (w 0xdbe275887f1035 0xdac1b78a510675 0xdae1ac84950922 0x2344239841b0fe9)) (q (w 0x1d4c0828a130c02 0x11e424c836b0a7a 0x33c3a0435986b2 0x2e7c07e81050222) (w 0x2a6423c84990b6a 0x18cc3af40cf89da 0x1704614885f0526 0x158c1df85a10cea)))) (q (q (q (w 0x162c24884cd07aa 0x97418483590702 0xf4101813b042e 0x33c00e800d02be) (w 0x85c12e830906b2 0x57c01e82030276 0x245a067c01d001a 0x1b44238857b08f2)) (q (w 0xd141e1866d11a2 0xdae20d838109b2 0xdbe088868f10d5 0xeae3268a950f89) (w 0xeac1b7841b0fe5 0xc2400683590702 0x33c101813b042e 0x740af803d04ba))) (q (q (w 0xdac161804486df 0xc241ac80cf06de 0x974006813b042e 0x740af8203007a) (w 0x13341ea83be8757 0x2e7c30284790ce2 0x30a21d6c3810286 0xd64067836f06d6)) (q (w 0x3409d82170612 0x57c101803d04ba 0x2a543a0436b803a 0x12641b5436f8d46) (w 0xeac1d6810506de 0x741848359019e 0x4ec101815f001a 0x33e01e825d042e))))) (q (q (q (q (w 0xa4c184c7050b41 0xd662c684cd0b82 0x29ac30281b31291 0x5b40a28529068a) (w 0xaf4578854b0fd6 0x142440185a109b2 0x1264455836906b6 0x163440083590922)) (q (w 0x80c2aa800d0502 0x1ffc02187fd042e 0x57c01e825d019e 0xa6c3b741b3803a) (w 0x97406787ff0366 0x57c00e803d0276 0x743f08298807b 0xb2c006826302be))) (q (q (w 0x2b9c46c40cf807a 0x27ca09dc7a50482 0xaa4517824504da 0x18e447b841b0636) (w 0x1b0435d87db0caa 0x252453981cb0a2e 0x1e9439380d50276 0x1f640d682af1636)) (q (w 0x15242b187670b42 0xb8c26c80cf0a52 0x24742e087e30fca 0x103c213858b0e16) (w 0x168c2668a9906b2 0x10c0a487650fbe 0xb2c131800d0fc2 0x33e00e815f007a)))) (q (q (q (w 0x16d42d08b1b02d9 0x126412c825314a2 0x22ac28484c90ae2 0x1f840af8043019e) (w 0xb2c0068263003a 0x1743dc413b807a 0xabc0e089270ece 0x29442d085290a92)) (q (w 0x1f9428487e1014a 0x15c43d2813b1292 0xda445585090992 0x57c1318043019e) (w 0x1f8c00e82cb0fc2 0x279a006c00d007a 0x1cc0a1401d909e 0x1f1446087a0807b))) (q (q (w 0x1b4478405d962e 0x4ee26187bc819f 0x4ec57483831765 0xcf40108af10e3a) (w 0x1145da822d07a2 0x10ec0e58ae5152a 0x28141ca833b1226 0xe9c23c849b05c6)) (q (w 0x16f42df837b136a 0x164c2cc85651302 0x24345e185090a16 0x52400e40218d26) (w 0x15411c825f06da 0x341ca83c70006 0x34478413b8476 0x5644538b0e82bf))))))) (q (q (q (q (q (q (w 0x4ec1e741b38292 0x2bc40d9815f00da 0x62455d85491786 0x250c15e82af11ae) (w 0x1a4c43f856b0a8e 0x4ee2c680210b42 0xb844a48b231749 0x259c4bb827f1676)) (q (w 0xe5400180090016 0x6cc0678203879e 0x15245e1800d15e2 0x15ac2a386931286) (w 0x6ce09d802110fe 0x19f43b780e1045d 0x283402e42178ebe 0x7c12b85b71292))) (q (q (w 0x172434088b1042e 0x152411d806d0dea 0x235c19e86931286 0x253c02e42178a8e) (w 0x172410188b101c2 0x252407c80450292 0x2cec26d81c305c2 0x259c4bb80e504fe)) (q (w 0xe5400180090016 0x2f0c0068217079e 0x151c4a185490476 0x15ac09d81b30d26) (w 0xc7a005c02110fe 0xf5442940219832 0x341fe840110e6 0x2ba415287aa80bb)))) (q (q (q (w 0x1dcc5ad87bf060e 0xff400682e300ba 0x1e043a5405d8016 0x4ee429800d0f7e) (w 0xfe40c78549093d 0x6cc42987728367 0xff443983d5001a 0x126c49941b38802)) (q (w 0x6ca0e1c3f91216 0x4ea02ec00b00ba 0x4ee157800d1832 0x28340f980cf046d) (w 0xf5400681c30276 0x61c20083fd10e6 0x2bc40e08a7f037a 0x162c28585a1057e))) (q (q (w 0x8209dc18b1216 0x7ce17181b3801a 0x162c2d082af0276 0x1740c5850b1216) (w 0x2c20083fd10e6 0x25244298a3480bb 0x30640f8832101ea 0x4ee2b483fd07aa)) (q (w 0x1fea0f8c8eb134d 0x1ef2101c7bf0dc2 0x2ba40f7421795de 0x80c26084ad0d4a) (w 0x276c014803f15e2 0xddc5da837b046e 0x15a42b1813b0a3a 0xbf42d0816f121a))))) (q (q (q (q (w 0x341718293060a 0x10041fe887307aa 0x85a01fc18d0b1a 0x3f4480813b9766) (w 0x1304352885f095a 0xaf457881f107aa 0x163401f81c30c46 0xfe4006805d0322)) (q (w 0x2c20083fd10e6 0x1762778ac2807f 0xff4157887303e5 0x1742e083090802) (w 0xfe005803f08f2 0x1762858a8f0b41 0x26520b7c53d093d 0x170a0f7c51d074a))) (q (q (w 0x152448983170416 0x7ce20d87da83e3 0x9d42c082038fb2 0xfc3d286f511ee) (w 0xfc1014217801a 0xc7c0ad87268407 0x142c2d082af1636 0xc0418187670e8a)) (q (w 0x56e2e08a0b05c6 0x16ec180805d0ecd 0x307c07e82db098e 0x9a43ed815b08f2) (w 0x23dc2c182030b02 0x34427864f0dea 0xfc3ec82170f72 0x1740f98a0e80bb)))) (q (q (q (w 0x136401f800d0fb2 0x247202ec03f0fc6 0x14f428e80610726 0xfc02e87e51226) (w 0x8ec0b186ee82b7 0x2fac53f8a1d065a 0xb8c10587670a16 0x16342c583930b86)) (q (w 0x244c28e806102b6 0x1f9429e800d0fc2 0x176486803f00ba 0x18606881511435) (w 0x219a0adc6850891 0x5343a24163801a 0x80e121801c83e7 0x2dca10bc5e712e9))) (q (q (w 0x121424184770966 0x25641a3833f11a2 0x8b61c0870312ea 0x8e627384e1141d) (w 0x9760b981770a31 0x1c0c11c83250459 0x25d435c825d0836 0xeec224422d8702)) (q (w 0x1bba0a3c477028e 0x19c42e44239801a 0x15ba131c3bf04bb 0xcc05842998802) (w 0x46413e429b811a 0x1e7422e427d910e 0xafc07842cb9112 0x8c42858934860b)))))) (q (q (q (q (q (w 0xabc11d81c90152 0x17fc327831f0642 0x32c01480230282 0x3433e8035060a) (w 0xbec09482d5025a 0x3f45a082e305fe 0x11fc25f41298232 0x8c62f68162825b)) (q (w 0x2d0406582fb8282 0x11943f6430581fa 0x345a0844b025a 0xafc07c43178d3a) (w 0x1fac2ff83170637 0xc140228119006a 0x1c341f88b54867f 0x1fc4198895f09a2))) (q (q (w 0x8142d943479682 0x1e540c082f50642 0x12c32a88c70bc2 0x11fc4b286a50d3e) (w 0x224c1a387ed025a 0x3e4095844b062e 0x50406b82bf01e2 0x1fbc006833f0286)) (q (w 0x3f45a087cd0ed2 0xd40d687a70022 0x1143f583050232 0x1fdc26a80b2867f) (w 0x17042ca80f8868f 0xc1415f80f10256 0x1fe40948119006a 0x19f201ac045067e)))) (q (q (q (w 0xc1606281271716 0x8442a688350165 0x1fc406281270cfa 0x3c423380ec867f) (w 0x1fc421b859f067e 0x170424e89fe81db 0x46401987f101da 0x6bc2bb82a681db)) (q (w 0xbd415785df0646 0x16cc18280f1114a 0x32c02585ad0f2a 0x11d432a88c700da) (w 0x1a9434f81430282 0x129c2ff862f1126 0x1fe423f8317025a 0x1da43f7844b01da))) (q (q (w 0x1fac07e8b410f9a 0xcc01a87a70252 0xcc43f680450232 0x3b6294800d0fe2) (w 0x1b4065830501e5 0x3f45a081430282 0x8fc14d8948867f 0x261415983230476)) (q (w 0xf541b183990cc2 0x16cc09684c10852 0xa6e23f847508e6 0x2c4093802301e5) (w 0x1fda1acc0330166 0xcb40468369964a 0xcc3f880c7060a 0x4e414a8b3286d7))))) (q (q (q (q (w 0x11e42e0836b01f6 0x8ec1ac83d50982 0x4e600680331682 0x3e407d80230609) (w 0x1fe409c8323055e 0x231c327869d0536 0xcfc30085ff11a2 0x1da43f7852901da)) (q (w 0x1fac07e8b410f9a 0xcc01a87a70252 0xcc43f680450232 0x12b2076c00d0fe2) (w 0x4e606580230236 0x50c260806d0235 0x193c32985ff0d42 0x4e407c82af0646))) (q (q (w 0x4ac2e187f908fe 0x1fac07e8b41024e 0x50208dc1190066 0xabc06583231072) (w 0x2d0408d80fb01e6 0x46e08c803301fa 0x194c3fc86a10259 0xabc2cf83230b7e)) (q (w 0x4e6225800d1682 0x2ac3fc812f0b85 0x1b3c2ff83d5062e 0x2d0406580230282) (w 0xcc09487eb01fa 0xcc43f680450232 0x112c076800d0fe2 0x229415985de852b)))) (q (q (q (w 0x195402583230537 0xbc40a1814112ca 0x22b42ff88930d4a 0x1fe423f8317025a) (w 0x4ac33e85c303f2 0x4e414a80f1018a 0x1da43f7811b0896 0x1fac07e8b410f9a)) (q (w 0xcc01a87a70252 0xcc43f680450232 0x46e076800d0fe2 0x2cc606832d06d1) (w 0x31c06281270cfa 0x8ec08c80330fe2 0x4ae03389fe824f 0x17fc0a1806d0152))) (q (q (w 0x167c2df87f9062e 0x3f45a0829501e2 0x1fc408c80330fd6 0x3b408d81270476) (w 0x3c60228129006a 0x4bc23f85c30ff1 0x8c1ea80a9095a 0x3c407983590196)) (q (w 0x3b408d823b024e 0x1fac07e8b41001a 0x46401980350252 0x1fc419887ed008a) (w 0x3b617f8b86806b 0xd2078c7f10661 0x28c5c2411982ca 0x46e15f80fa8147)))))))) (q (q (q (q (q (q (q (w 0x46c06180e50635 0x2d0a093c1650072 0x8c18d412986f2 0x8e01c8165024e) (w 0x1fdc26a80ef13fd 0x12fc1ea83df08f2 0x1fbc50f86a5108e 0x2d043f887cd0ed2)) (q (w 0x62407887ed02ca 0x3be2258119001a 0x90c3fb82bf1741 0x1e3c3ec80ef0476) (w 0xe4046808f004a 0x101c059402580da 0x1fc44ff812780ce 0x4be011803902ca))) (q (q (w 0x4e601187f10255 0x19540448b010f1d 0x30c35282e30306 0x28040518849026e) (w 0x1fdc09c80b307aa 0x5945a087f1025e 0x3401c80f10fda 0x8c012844b0232)) (q (w 0x60c06181328113 0x1f6425f808b08f2 0x1e3c50f80ef0d4a 0x8ec12a80a1014e) (w 0x8c22580250112 0x1f343b487ef00da 0x3c43f681651682 0x8e08c800d0072)))) (q (q (q (w 0x211c1ea812b0155 0x1fb40b28b410fe2 0x8c006803901e2 0x2141fa87d8804b) (w 0x1fbc01286a5143e 0x2d043f887cd0ed2 0x8c006803902ca 0x9612a878f0476)) (q (w 0x2d0458082e314d9 0x2aa044c00d008a 0x1a8442383d50252 0x39401580890ca6) (w 0x3ec07c80c70186 0x7040e2878f004a 0x5945a087f104aa 0xe40c480f10fda))) (q (q (w 0x960118119001a 0xabc07d80c30111 0x722045cb4110ca 0xd9c0d3802f01d6) (w 0x30c19d818306e2 0x22c4a4811b018e 0x1a9432a81890fe2 0x19c4ff83d51092)) (q (w 0x9405880a900c6 0x3c43f681650fe2 0x9601181190072 0x2522045c7f113fd) (w 0x6f40658b4d168a 0x217c04580fb01e6 0x212406387d90d4a 0x2c41ea832d0802))))) (q (q (q (q (w 0x943fb84d5024e 0x1fb40b28b410fe2 0x11401c818901e2 0x59408d40258046) (w 0x22e012844b0072 0x60c19d8367005d 0x6f4054806300ce 0xe40b280eb0382)) (q (w 0x2512050c0c3018e 0x28e05481c900ce 0x1f6432785ff1699 0x9543c783fb0112) (w 0x32c07280290146 0xcb43fb80a101f2 0x6240b28b410fe2 0x112c01181190072))) (q (q (w 0x22c06180c7004a 0xcec01583788053 0x18c03380f90306 0x2c405581c1038a) (w 0x22c06380c30052 0x1fc401180250896 0x2552011c03902ca 0x4d455a84790896)) (q (w 0x1140768b411202 0x1fb416d827f018a 0x3b40b2800d01e2 0xcc00280450046) (w 0x2d9a012c165006a 0x944f482dd04fa 0x8c0768165006a 0xabc4264025808a)))) (q (q (q (w 0x30c0f288868053 0x8c07680650262 0xae0b28035008a 0x314098806304f9) (w 0x3b40b280350cfa 0xae01580450046 0x19401ccaaf0cf9 0x3b409a81310762)) (q (w 0x59401a80450046 0x1f62031c02b0066 0x11e41fd87f70956 0x19409b80ab01d2) (w 0x18c06380c50cfa 0x1fb45a087f10196 0x1e3c022802301da 0x5940788025006a))) (q (q (w 0x1f62031c02b0066 0xfec07c87f70052 0x2ac23c8a01065a 0x31433e8065026e) (w 0x5945a087f1018e 0x3cc1d889fe8053 0x18c01481350262 0x1fb43f8802b0066)) (q (w 0x1e3c022802301da 0x5940788025006a 0x19404f8038804b 0x59409a81310762) (w 0x94022802301da 0xf541ef83468053 0x2cc19687f68057 0x1a9450f823b0486)))))) (q (q (q (q (q (w 0x1e3c3ec802b0982 0x1fbc019808d011e 0x2d043f887cd0ed2 0x16416b402b80da) (w 0x11e4006802b110e 0x31433e8065026e 0x46401480c70186 0x1fb401180ed004a)) (q (w 0x8e022816501e2 0x247c2e440258e52 0x1a3458485168053 0xd612180608057) (w 0x7417982ef0535 0x4141218689134e 0xd439480230e8e 0x2d043e687690fde))) (q (q (w 0x148c2e887a7033e 0x130201cc78f00f2 0xe43f540599752 0x5ac23284d28073) (w 0xd43ec872907fe 0x1fb40068523010a 0x1e3c3d3819f0072 0x3412188c0806b)) (q (w 0xd601a878f0f4e 0x1fb401cc167092d 0x1d1c15a802480c3 0x2d0441d801d004b) (w 0xd43f940638f4e 0x1964cc8728806b 0x2f5a033c3eb0981 0x2260df88ab08c6)))) (q (q (q (w 0x2302045c5d30405 0x7ac5f2408d8a46 0x27e006884e811f 0x9a050c90d0aa5) (w 0x6340c38a0d041e 0xd42aa81eb0142 0x24ac51c40a1808a 0x182051c5a10fe6)) (q (w 0x6041ea8365163a 0xbd42af855d0e8e 0x26cc2d7830b05ee 0x1bd437180a30b06) (w 0x1fbc05087f50a56 0x343f887cd0ed2 0x1ca415882b3055e 0x1ba436687a7056a))) (q (q (w 0x1faa030c7f9013e 0x112c23287ed025a 0x345a087f900c2 0x1a743d382b50e52) (w 0x18243a34061813e 0x12fc251870d0046 0x2d0422584650fda 0x1fac08288dc8143)) (q (w 0xfa41f283130852 0x1fb430484c1097e 0x345a087cd0fde 0x27c34e87a7056a) (w 0x2a7c50940a38e8e 0x37406b885f05e6 0x9344d386110dde 0x229c0b5870d020a))))) (q (q (q (q (w 0x2d043e687690fde 0x48404e40a78fe2 0x1c428084b10062 0x6043f984790be6) (w 0x14a410382e30b86 0x1584126855f0dde 0x23442e4867107c6 0x1da43f787eb12ea)) (q (w 0x162c13240319682 0x1faa038c4cd0b82 0x1c3401887d9014e 0x1fc43a380a30112) (w 0x1b342fb82b10566 0x27c34e80610142 0x343d382b50e52 0x27624c84ce8063))) (q (q (w 0x53c3f640a382ce 0xc8417c82070146 0x47c011870d049a 0x1842d180a10062) (w 0x27c327869d0d9a 0xad415982b10e52 0x1e9c5a087690fde 0xc600680450586)) (q (w 0xbe437a82850bd1 0xc7c19182010496 0x1fbc08f884f0c9e 0x168c1618b410ed2) (w 0xfa420b865e80c3 0x12045ba84c108e6 0x1fb2050c97511a2 0x2bc43f580a10112)))) (q (q (q (w 0xaac13482db01fa 0x1c3437a888f054e 0xbbc125824d0302 0xc7c19182e30402) (w 0x1da43f7864f0d3a 0x1d1c3f88b410f9a 0x1e9c006803100c2 0x186006884f008a)) (q (w 0x1c34155802315e1 0x257412686390e8e 0x213c327801d0c22 0x3401880610ff2) (w 0x2f12018c7a71682 0x2243fc80619696 0x2f12050c7470fe2 0x28e3a387f9091a))) (q (q (w 0x168c3f984d915e5 0x8c05087ed0146 0xd54394870d0dbe 0xad4158829d049a) (w 0x1fbc171831f0642 0x15543d38b410ed2 0x1ba432785110062 0x29e00686f511ee)) (q (w 0x153c3f98583149d 0x183a054c511030e 0x160c36d854f03f2 0x2ae2d1857d15e6) (w 0x11e400e85590981 0x14a405485c3053a 0x72c0f085170cfa 0x15543d38b41141a))))))) (q (q (q (q (q (q (w 0x172448f8031006a 0x3402286f511ee 0x6342c6854e8153 0x2cc49580a88167) (w 0x25f2054c5550a22 0x115c423405980b2 0x1a7405440c587d2 0xa1445740a9814e)) (q (w 0x9345d840c785f2 0x164062828a81cb 0x266460e824b048e 0x1c340118729056a) (w 0x1fe4051852b01ca 0x1f343b487ef0152 0xc42aa87a71682 0x1a743278511001a))) (q (q (w 0x45a02cc6e90d9a 0x5405e879b008e 0x2bc40a282a9134e 0x257417881810bf6) (w 0x1fbc39482b5063e 0x1e9c5a087cd0ed2 0x17b401880450586 0x34308863910ce)) (q (w 0x1d1a051c2470496 0x1fe42aa802300c2 0x1ca4051899680c3 0x343d38b4100c2) (w 0x1fe4374864f0a22 0x1ca401c874680c3 0x24ec15a82f707aa 0x1c3412683230642)))) (q (q (q (w 0x1e9c5a087f900c2 0x1b34327800d0fe2 0x2aa01cc0590fda 0xc8c158829d1256) (w 0x1da43f7824d1652 0xc42aa87a71682 0x1bd447b864f0a22 0x18601c80a7001a)) (q (w 0xad439480230141 0x222050c5550f4e 0x262c51140a38fe2 0x1ca402287a715e2) (w 0x91c05180c70146 0x28400e831f0496 0xe42d180610e1a 0x18e405380590fda))) (q (q (w 0x1fbc43386110bda 0xb0c3d38b410ed2 0x193c288800d008a 0xe6006884f0dd2) (w 0x2d0402cc2e30471 0x1140f582330476 0xe43fa8031032a 0x4041334061806a)) (q (w 0x15c4438189031a 0x15544b98a03141a 0x1140f5823310c2 0xe43fa8031032a) (w 0x16fa018c061006a 0x244a01ac2fd0d7a 0xc3c2b6403983d6 0x78428b8529152a))))) (q (q (q (q (w 0x2bac39440578396 0xad42a385b700c3 0x3d45f28a730ada 0x2d0402b89bf004e) (w 0x193c02287f10f4e 0x342e4891f109e 0x18202bc0310fee 0xabc15a85470aca)) (q (w 0x2cbc191858d152a 0x213c32780570476 0x2d0402287f309b2 0x343fa87f10f4e) (w 0x11401c80310fee 0x29ba01cc0310fee 0xb2a02bc56d163e 0x27fc032406182ce))) (q (q (w 0x15944d685a10fda 0x294c28f8a710d7a 0x196597823b0fe2 0x1adc050c29d0ced) (w 0x23dc15989850afa 0x1bd400e86ef0d56 0x1fbc3fa84d90b92 0x28e3f98b410ed2)) (q (w 0x8ec05181eb00c9 0x98c3ec40a78fee 0x149c1ea83c506f6 0x8d4534857100da) (w 0xc43fb802701ea 0x3dc15181448153 0x1aac47b84f90afa 0x172437a84ff10be)))) (q (q (q (w 0x29bc05184d90c22 0x2a40f581e10fea 0x1e9c5a0800d014e 0x1fe401887f7008a) (w 0x1fb2051c7f30072 0xd0442987d907fa 0x15bc2f2866107aa 0x14a429985a50a62)) (q (w 0x13dc27c85170336 0x172427f86ab123e 0x7843fa8a6f09b2 0x11405481cb03d6) (w 0x2d043e687690fde 0x1fcc01887f70f4e 0x1fe400685850b0e 0x247c2d38516814f))) (q (q (w 0x1fd426c85c90dde 0x1fcc5a081cb03d6 0x145456e85168153 0x1bbc48f82b30b4e) (w 0x1fd426c85c9003a 0x29c11d80a900ca 0x1fcc0518587001a 0x2d043f780390ff2)) (q (w 0x1fdc02282c30f4e 0xe648682190062 0x14f42df858d0cf9 0x19f417e80310fee) (w 0xbdc0124065808a 0x1e9c5a083210646 0x11544c289d8804b 0x1d1c0118729056a)))))) (q (q (q (q (q (w 0x1da43f7848b091a 0xc22051c7a70f9a 0x1fe42c585c113ea 0x2d0411f80a3014f) (w 0x1fb43f8832d0f1e 0x11e401887f7081e 0x18c05340a38896 0xcb4427864f0146)) (q (w 0x112c42984790fe2 0x1fdc20787ed10aa 0xe41ea8b410062 0x72c0b087f28147) (w 0x1fac1c087f50a4e 0xdec3ec870d00ee 0x28c3868077077e 0x1e9c3ec88670ce6))) (q (q (w 0xf5448680390f1e 0x1d1c18181c28147 0x1fc423f84810ff2 0x214c3f583fd0fda) (w 0x1fb41ea8b41008a 0xc43fb80a307fa 0x79c0e280648147 0x1144898a7b10fe)) (q (w 0x19648680310fee 0xba053cb990449 0xad406587290066 0x9dc44382a7055a) (w 0x8f43868a3f016a 0x1f40418077047e 0xa0411184f900da 0x67c0b083530352)))) (q (q (q (w 0x142c3f985090cfa 0xc43fb87a709fe 0x1aac30886390c4a 0xe43c787d90b92) (w 0x29e03180a6805f 0x79c01785710476 0x1fdc02281cb03da 0x189403287f90062)) (q (w 0x1f6401c878f0c22 0x29c3c740a98146 0x128421e40a78072 0x27fc0b580c90b1e) (w 0x10433e833b0046 0x2b4057850b0a12 0x244888055084a 0x15c4386802f0006))) (q (q (w 0x1fc4053823b0482 0x184431280650ff2 0x28c3ec80390f1e 0x149c01887f714be) (w 0x8e48680a914a6 0x16cc2ba830b054d 0xefc32f839f0dd6 0x213c374821d11f6)) (q (w 0x219c33986110c72 0x18c5cc88c0805f 0x13e42138341005e 0x67c19d828109f6) (w 0x142c3f985090cfa 0x1f343b487ef09fe 0xc43fb87f10f4e 0xe43c785c90d56))))) (q (q (q (q (w 0x1dc50f402f8ff2 0x15c411d80630e1a 0x1fbc011802f0083 0x1fe45a087cd0ed2) (w 0xe43c7861100ca 0x1fdc52f80a30fb2 0x149c1bd8a530062 0x2434054851f0a52)) (q (w 0xebc2b28aea8047 0xbe505858d152a 0x1c3403b88c10fe5 0xad4394802f09aa) (w 0x2d0411d801d055e 0x1fca017c7f70fe2 0x15c402ac4ff1722 0x1fdc3d38045005e))) (q (q (w 0x1aac3fa80a30062 0x1e3c3ec80230b92 0x1543d3402f8072 0xe42e486ab0f1e) (w 0x184401787f90082 0x1fbc3ec80230fea 0x1fdc5a087cd0ed2 0x28c01c878f0062)) (q (w 0x1644513801e8047 0xe4031825f0312 0x8ec2b582110046 0x28c01887f70ae2) (w 0x24a447383350ff2 0x144405180310fee 0x2c4ff8728803f 0x7c2a3801d056a)))) (q (q (q (w 0x8c3f887a71682 0x1fdc2b8823b0ad6 0x17aa005c0a30062 0x186c59085230542) (w 0xbd417882b30bbe 0x1fbc377801d00c6 0xb0c3d38b410ed2 0x1142b8823b0f1e)) (q (w 0xc43fb887f0ff2 0x2c3fa86110c4a 0x1bd2005c0390146 0x7e3fa8b910dc6) (w 0x8e53d8aff1225 0x193c3d380250119 0x50a012c78f109e 0x502017c16116d2))) (q (q (w 0x1fc437879b01ae 0x23ec3cb861b005e 0x15bc2a0867d0502 0x142c012823b047a) (w 0x2d043e687690fde 0x217c28880450586 0x189401187f90fd6 0x2c27f801f0c22)) (q (w 0x28c3f987a7033e 0x1fdc01c878f121a 0x15a005c00d0062 0xe0423b401f9526) (w 0x1ea43d287b30836 0x965be85b28047 0x26da00cc32f0031 0x241a017c981074e))))))))) (q (q (q (q (q (q (q (q (w 0xb44024801303a2 0x219c2f689a70286 0x1982018c9750c82 0x1cea01cc44d08a2) (w 0xf64330404184ba 0xd0c3d4405587ba 0x18e1c1814280af 0x214a032cb230285)) (q (w 0x1bba046c5cd091a 0xba411c40a3849a 0x2a65f78866814f 0xbac01240ab868a) (w 0x2b629e8614804b 0x1d52057c14d0f01 0x8ec00e40c5829a 0x3260068974818f))) (q (q (w 0xffc04889411669 0x1462065c3ff09a2 0x5343a940298052 0xf345b8844681cb) (w 0x6140c1826081d3 0xffc2318a4681d7 0x1d3432c40ed966a 0x189411381710e86)) (q (w 0xbdc509880681df 0x217c377801d01de 0x2d02077c00d0c22 0x1a140778bd30df6) (w 0x344ba886711a2 0x226411d88a908f2 0x1b40df8b350896 0xffc1e780cb1292)))) (q (q (q (w 0x4443e440cb81da 0x38415640ef900a 0x3ce00685c881e3 0x240a07bc519123e) (w 0x12c1ba40f9801a 0x45e13a88da8203 0x219a08cc2430445 0x255c02e411b8b96)) (q (w 0x49e29f817a8243 0xacc17388790285 0x1bbc42f80dd0562 0x3430888f1003a) (w 0xb3c17285de8253 0xa42095c13d114a 0x4ac4d386570efa 0x3430885ef04d6))) (q (q (w 0xacc03d80810257 0xc84191812905ce 0x4a6006884f0c9e 0x4b653d81c510fd) (w 0x7ac11a81bb10c1 0x4c622585a0825f 0x2baa02dc05b176d 0xaf454a858d0a86)) (q (w 0x4d6500868a8267 0x189a09bc25302f9 0x171c3ec413987be 0x53e3ed87e50fc6) (w 0x20320b2c159161d 0x90c49d417b91d2 0x26740b4897082fb 0xd1411741838f3a))))) (q (q (q (q (w 0x6261b988a6830b 0x1d4a0d3ca4f1005 0x106c0d341a9949e 0x2ac43ed41bb8afe) (w 0x202a0dec6850686 0x7ac28f41c182b2 0x71657a88668387 0x72620d847f1799)) (q (w 0x7963d28265092d 0x23e2101c3650a09 0x15dc448402d805a 0x231c167820f945a) (w 0x444300864111a2 0x2012108c47f10d6 0x88e41588270b8e 0x15c2112c18d14e9))) (q (q (w 0x13b4106422f8a16 0x8ce1218b92841b 0x48a0f3c1e714bd 0x52c31541238666) (w 0x8d62e78a068297 0x19a12ac5d31601 0xdc400c40678ba2 0x97e2e883a28033)) (q (w 0x4d2065c16b0195 0x2f0c4b141359592 0x98e464849e84c3 0x4ca132c17313ed) (w 0x54c5ae41338322 0x2fe19480be82a7 0x792135c3290829 0x173460a41e58f5e)))) (q (q (q (w 0x9fe006832084fb 0x2d7a012c5cf0049 0x20f40a1428b8ba2 0x18ca148c0730482) (w 0x2d1a14ac5f9008e 0x138c27c429b8476 0xafe5748bac857b 0x85c36881bb11c1)) (q (w 0x15bc5c7856a8377 0x7be529853f03de 0x1cfa0f1c1e3004d 0x2a9440342cb820a) (w 0x7be0f789c885a3 0x1f2a179c0850fcd 0xbfe471874105ee 0x110a09bc257026d))) (q (q (w 0x8342934305868a 0x3408b43098a3a 0xc3e07087b0822f 0xc5e21a8a010f19) (w 0xc3a117c257045d 0x11142218a5b150e 0x1e5410285de84af 0xc8418f81b50b66)) (q (w 0x1340fd82648637 0x60a190c2cf059a 0x2a8a0c1c4970816 0x119459a40ed81da) (w 0x12640a6874e865b 0x1264044871c867f 0x32219fcbc9067e 0xd1e1c0847111a2)))))) (q (q (q (q (q (w 0x283a1a9c00d183d 0xe041df4355801a 0x12643a788aa86b3 0xd9e5748bae86cb) (w 0x1d121b4cc090281 0x263c383436b85d2 0x219c07085ed0f4a 0x75437b436d934e)) (q (w 0x1ec040841286df 0xdce15a872a86e3 0x1ea21bbc1550e0d 0x88c3fb43a396f2) (w 0xe96121855e8447 0xacc3cb8a330bbd 0x1f40b043ab8562 0x36c58243ad83a6))) (q (q (w 0x116c2308988875f 0xe641d085148763 0x6e40d884f88743 0x49e19a81268783) (w 0xf1e174887d015d 0x1f121e6c5cd0dd5 0x1eca1eec7c709b2 0x75443143e39512)) (q (w 0xfd6006861087e3 0xf0a1fbc6b70a0d 0x187c0ef43c38ce6 0x14f44e389c887f3) (w 0xffe0aa871887f7 0x55437e871300c1 0x13fc348440382a2 0x106c0888476880f)))) (q (q (q (w 0x9040398a1e8813 0x203c0bd8a168483 0x2b643f7440b9022 0x104627384e10ffa) (w 0x2c4a0ddc1bb12e9 0x2f22209c86710aa 0x1842201c8730806 0x2dbc40044158482)) (q (w 0xd4401b8378884f 0xc04981e8806f 0x214c2ac80248007 0x2aa428f40259062) (w 0x13445a784ce8127 0x1eb43d1803083d3 0xa0c0b980b9053e 0x1bdc09f89a70492))) (q (q (w 0x173c17588310042 0x5dc569877a8493 0x2b843c4435182e6 0x1342049c1eb0126) (w 0x32c09a4379981e 0x32e0b581bf166a 0x42c4d380bb08ed 0x25920b5c8670d2a)) (q (w 0xb1c15441bf86f6 0x184431c80d1134e 0x10ce0f586bc8853 0x8920b7cbdb02dd) (w 0x3640a3422583c2 0x2b041e84147883a 0x5bc53d4237846e 0x8de11b857082df))))) (q (q (q (q (w 0x195a20ec88b0f39 0x344d38021058e 0x10d62b280f48043 0x196c13884190b01) (w 0x191436186c506ea 0x8140db85570a76 0x28ec1b0804b002e 0x18443128abf0452)) (q (w 0x25d436885c90d56 0x9c626c8029073a 0x268214ac2950281 0x14a434b856f0caa) (w 0x121c176810708ea 0x97454142ed85d6 0x9340aa883084bb 0x10de26c8bd48833))) (q (q (w 0x10ee23d847d0ed5 0x1e92221c1590e59 0x2b4222bc70700ea 0x1bca22dc72d01aa) (w 0xff41e7445d867a 0x15bc4ef826288bf 0x1186070800a84c7 0x33a233c9d70791)) (q (w 0x269412e40cf801a 0x288430e83490cb6 0x1b8c1c0802903b6 0x1bba014c00d0dea) (w 0x343e48869018a 0x237437489ba84bb 0x11ce006884f027e 0x196006808500c9)))) (q (q (q (w 0x12e223ec00d17b9 0x2644a44481801a 0x8e36580228133 0x121e0aa81510df9) (w 0xb3a246c4190f79 0x51a24ac11105d6 0xac419041478216 0xc8a190c1b504ea)) (q (w 0x342af4323801a 0x127e006855c892f 0x1302250c00d0b5d 0x342d844a3801a) (w 0xc7e006831e894f 0x2552255c00d0be1 0x3432b44ad801a 0x12de0068702895f))) (q (q (w 0xe2a25cc00d0de9 0x3442a438b801a 0x12fe0068856897b 0x1baa260c00d10a5) (w 0x3409f44c3801a 0x13160068a3a827f 0x23d221fc00d087d 0x3446044d1801a)) (q (w 0x136e0068b7489ab 0x2ca226ec00d0ded 0x3425444fb801a 0x54e00681528953) (w 0x144a152c00d0549 0x345b64501801a 0x141e00688948a0b 0x30420b0c00d02c1))))))) (q (q (q (q (q (q (w 0x3450f450b801a 0x76006801c8a1b 0x2ba18ec00d0639 0x3401840af801a) (w 0x143e00687808063 0x8b2055c00d0155 0x34047422d801a 0x1060068040811f)) (q (w 0x2a2289c00d182d 0x3410b40a9801a 0xa460068290842f 0x28a1b6c00d06d9) (w 0x3460d40a3801a 0x71600681c48a37 0xeb218dc00d0635 0x3406343ad801a))) (q (q (w 0x10560068414818f 0x921b7c00d06dd 0x340dd4025801a 0x90600682408377) (w 0x104a1d2c00d0749 0x341e34413801a 0x10a60068428878f 0x28620b5c00d02d5)) (q (w 0x341384523801a 0x3600682ec84e3 0x6ca176c8690f91 0xf54251453b856a) (w 0x151e13a84ae8a83 0x152e07984d91655 0x3c22a6c7e30fca 0x12fc3e240f184ea)))) (q (q (q (w 0x80c24f45538f8e 0x1a140b14203892e 0x1f145c887a08ab7 0x29f4256455d8f8e) (w 0x1b6c579455f8f7e 0x1efc14587b88ac3 0x9d428d45638f92 0x58c34280568acb)) (q (w 0x112c232800b15e2 0x159e2ad834280af 0x170c25985430f65 0x11e421d877906ea) (w 0x1b94256835d0f6e 0x1eb44ff81591092 0x112c3d787a30eba 0x27c34e80570f56))) (q (q (w 0x1a1407481630d2a 0x159c0b180df01b2 0x1ea4225800b0836 0x15b60ac87aa8ad7) (w 0x1cfa2bac1510e45 0xcc42b64577829a 0xdde1bb85770f5e 0x15d22b6c67101e5)) (q (w 0x964146437786ee 0x15d60b48b3c851b 0x15d2067caf1019d 0x6ca2bac7af00ae) (w 0x1e841bb87b705d6 0x7944f5800a8aef 0x15d426787070926 0x133a0f2c7b500ae))))) (q (q (q (q (w 0x19cc0f2457f948a 0x7963d887b50236 0x1ecc1f1852b0055 0x9fc3d082f50126) (w 0xc8c15c82b70f0e 0x1c1c20a824d0832 0x7940b381690e46 0x27c079864f123e)) (q (w 0x1e8c3ae87ad0f6e 0xae3da890d06ee 0x1b34171892d092d 0xf54126809f0472) (w 0x12640fa84cd0e0e 0x15c1bb87b50056 0x115c578815e8057 0x1e820f2c3770cce))) (q (q (w 0x2a140e281f59516 0xae61bb83b500ea 0xae43d280cf08bd 0x33e0b1867306ee) (w 0xae6238841b0015 0xae220cc7a906f6 0x1eca15cc1630d2a 0x115c1c081c503ea)) (q (w 0x13c20fac3770f4a 0xfb4005806d089e 0xe640fa83b508be 0x1e1c20c80cf0572) (w 0x1eb40b184150d2a 0x12ec1bb87a30eba 0x1c8c3838555121a 0x11e43ce87a906b6)))) (q (q (q (w 0x15c3d7816703ca 0x133a067c02b0aea 0x1ebc01580cf083a 0x1524528402b80ae) (w 0x252403b84d4819f 0x15ca03bc23b04a6 0x233c37c41e5881a 0x7920fac14901ce)) (q (w 0x126c56b41e58a12 0x7962a4818f03ca 0x63c0fa8bd910e6 0x152424c85c283eb) (w 0x33c24d42b9860e 0x1c42067cad7031e 0x203c0f2835900ea 0x3cc26086710ff6))) (q (q (w 0xed423c890d07f6 0x7d406783d500ba 0x116a067cad70572 0x2c25c84ad0d02) (w 0x1274067844b13fe 0x63c15c8ad708f2 0xba415240cf83ea 0xae60cf84c483cb)) (q (w 0x1b6c35b80a115e5 0xac4159860f0bca 0x6cc17182628143 0x1f043b080a1018e) (w 0x15240fc85a30aaa 0x12e447b86e303ea 0xd6611f8876860f 0x784013435b833e)))))) (q (q (q (q (q (w 0xaf41ad41e1830e 0x31c0f08949033e 0x1b8c0fc8555003a 0xa7415e435b8972) (w 0x5d4136835b0142 0xc042df85830afa 0x7e42d18555060e 0x23dc37181f50a92)) (q (w 0xed409042bd8972 0x7c60c781f11392 0xc1e2cd8abd062d 0x15240c7805d0fca) (w 0x116403b871686b7 0x162c1ad854904c6 0xf7418085c30b7e 0x7c42a482bd09b2))) (q (q (w 0x25844004077921a 0x17418387e284c7 0x170c2df847904c6 0x1f1441287510602) (w 0x32446881f100ee 0x24340678549031e 0x23bc0f2875080ef 0x244c52580a083cb)) (q (w 0x41c0b981cb0ffa 0xba428788cd059a 0x7d40fc85a30aaa 0x17bc32a8275121a) (w 0x12e447b86e307ea 0x41e067807703ca 0x6a2131c4d90ea5 0x15242df858303e2)))) (q (q (q (w 0x244c13180a08353 0x6a4171820b0366 0x79408387390e9a 0x9d425c86e311ee) (w 0x168c2aa890d00ee 0x1de06781f503f2 0x33e1548b27054d 0x41e3d081c50f51)) (q (w 0x1ea20d4c33f17b1 0x27fc391800b02a6 0x54e02b87ab0f5e 0xcd4197805708d1) (w 0x308a0f2c56b02a6 0x6c06c876b0202 0x71423d811106ba 0x23443d480e90ace))) (q (q (w 0x12e406484bd0d02 0x1eb4225800b095a 0x1eac1bb87a30eba 0x1e840a9839700ae) (w 0x45408b405783ca 0x4565bb87aa8203 0x58a0a9c45106f9 0x16a410b415b82b6)) (q (w 0x9d420d82a506a6 0x24e446380c883cb 0x59c4ae874e83e3 0xd7c5f441f58292) (w 0x11c4280804f0862 0x106c1a985670892 0x25240e1881b0ffe 0x9dc0cf81a30f86))))) (q (q (q (q (w 0x13a425782ab0bb2 0x1f4c3ba84ed09be 0x1a041fa86390f0a 0x64406488d10972) (w 0x38423c818f0316 0x193416081f5099e 0x168415787af0016 0x19543c284ef09d6)) (q (w 0x63c0c5819107ea 0x1ffc082835283eb 0x7d445b836508f2 0x1ffa0fac00b0666) (w 0x119439780d50ace 0x2c3d781f50896 0x72c088853881ab 0x644184851f06f6))) (q (q (w 0x16fc171818b09d2 0x22dc23c84ed09de 0x21a0fac7ff0f86 0x4c05d83870136) (w 0x20fc516898d10da 0xed40e082390982 0x35440587d30eea 0x23441fa885f05c6)) (q (w 0x1ffc0fa881b0192 0x13bc2df84790f86 0x26e10c88b709da 0x234404d82d30fc1) (w 0x1ffc0fa881b0192 0x26e45b84790f86 0x26c4a4811106dd 0x1f0c3ff81f51036)))) (q (q (q (w 0x13b427785bf05c6 0x12b415781308137 0x11e417184eb0366 0xc0c3a7815d116e) (w 0x202c27684ef0b7e 0x152a04dc09b01aa 0x2dfc3ff41318a56 0x202c274830906f6)) (q (w 0x64404d878501aa 0x1ffa0aec18f0316 0x1e1406a880b0dce 0x62c0c8818f0136) (w 0xf7c4c087e083eb 0x206c26c868d06f6 0x202c199881f02ba 0x19f4326878501aa))) (q (q (w 0x64404d80c90d72 0x2f0c1ea818f0316 0x70204dc1f507aa 0x125a04dc09b01aa) (w 0x22206ac3eb049a 0x22c3e440898136 0x1c445b084a282bb 0x63e04d879e8317)) (q (w 0x22aa0c8c09b0675 0x26c48241c18136 0x82e04d893e83eb 0x1be210bc09b139d) (w 0x26c4ff42638136 0xaf604d890a8553 0x28420bcc09b02f1 0x26c19842c18136)))))))) (q (q (q (q (q (q (w 0xc0604d879c85a7 0x2d62003c09b000d 0x26c02143078136 0x29604d80a48087) (w 0x2502030c09b00c1 0x26c03843098136 0x48604d812080e3 0x622198c09b1195)) (q (w 0x26c18b41898136 0xcce04d83b0862f 0x4da0c1c09b0305 0x26c07641378136) (w 0x49e04d812681db 0x2d4a0f7c09b03dd 0x26c065433b8136 0x7a604d81e88197))) (q (q (w 0x24c2073c09b01cd 0x26c0b7433f8136 0xd6e04d89d482df 0x7204dc09b0afd) (w 0xc8450442a18542 0x721b2c2eb046a 0x1aac079436f82aa 0xec60fe87208733)) (q (w 0x13f42c082a31539 0x12e434086e311ee 0x1f54194832b064a 0xca61748b3e864b) (w 0x217c191829b0289 0xc943d1429b8caa 0x1ec0878142864b 0xdbe126836e8657)))) (q (q (q (w 0x6ae430812f0355 0x4bc53c828f000d 0x61c0f1412f83d6 0x78e1c18140830f) (w 0x14321c1c0bf0889 0x89c0b882a10f5a 0x22c41fa8481010a 0xdd21f6c32501e6)) (q (w 0x1f6192808300fa 0xc940a28b390281 0x42c00b834e8107 0xbec0ad8451008e) (w 0xc9420d856702be 0xfee1fd894a869f 0xc620f6c1ed1225 0x1a140c2431984a6))) (q (q (w 0x5dc5c08776881b 0x8b4414417782e2 0x7be1fd81ee8833 0x1b2c03680fd025d) (w 0x15b455043fb8c66 0x17b410e8c12883b 0x1f240b1825d09ba 0x97606282ed0eaa)) (q (w 0xbb605483b90979 0xab40e381a30bc1 0x71e19280e11326 0xc021dcc4d91055) (w 0x59c04d81e908c6 0x7a619e86208137 0xfba227c15916dd 0x229433c832b00de))))) (q (q (q (q (w 0xc9423d843b0cb6 0x115e192890887df 0x178222dc3250bb9 0xc942f1445f864a) (w 0x11a6192897a88c7 0x198224dc3250ed5 0xc941ba449d864a 0x137e19285da86eb)) (q (w 0x1e6a1c6c3250719 0xc943c944e9864a 0x13b61928a2089d7 0x3fa0ccc3250331) (w 0xc9457d40ff864a 0x13c6192886e89df 0x1df2280c3251149 0xc94596450f864a))) (q (q (w 0x44e19281128a73 0x1152286c3250a19 0xc9413e4455864a 0xc76192831c84fb) (w 0x4aa018c3250061 0xc94094412b864a 0xc4e19283128253 0x15201cc3250071)) (q (w 0xc940434055864a 0x10561928414810f 0x2120c3250481 0xc941384001864a) (w 0xa56192829484e3 0x10ea014c3250051 0x1e2c1fa4325864a 0x10ee3da894917ce)))) (q (q (q (w 0xafa2a4c2e30635 0xd6c073411f823e 0xb26164827e857f 0x17b432a86250286) (w 0x13721adc16307ea 0x8ec11c44dd8206 0x2f24076871c8ad7 0xab2076c14917b2)) (q (w 0xdd424d456d84ee 0x15d60ac88128ae7 0x2b4c28a81ff09d9 0xe6455f41ff8702) (w 0xd741cf80be8733 0xbb6176815e817f 0x131436684f3093d 0x106c0ad44ed813e))) (q (q (w 0xd144fd853889e7 0x297412e4539830a 0x7661c281d884bb 0xb3a2bfc5010bbd) (w 0x1cd2167c2cd009a 0x5640a8881105a6 0xbea062c0c507fe 0x282169c13f053e)) (q (w 0x136417386ab11ee 0x8e407984b9003a 0x1dfc40e882b1062 0x996024826487ff) (w 0x8c42c8c6cb0089 0xdd42ef423181de 0x176418682cc8b33 0x12e41fa888f0bde)))))) (q (q (q (q (q (w 0x9c42a5459b84ea 0x11be23789a284e3 0x12dc228844d06f9 0xd141c5841b028e) (w 0x58c34a86850bda 0xd141e18162828f 0x14e02987b486fb 0xf5c1df839b0981)) (q (w 0x12c21c5c1630ce6 0x50c1f781430102 0xdd419243c385f6 0xef41df801706be) (w 0xfbe195810b08da 0xf5c1ed83df0785 0xf0e0b186950bda 0x198a258c50d07e9))) (q (q (w 0x56440644df89be 0x167e0ac87be8b3b 0x1d022d2cae90549 0xc342a345a7829a) (w 0x25a44a44547854a 0x16b604889488b53 0xaaa12cc2591291 0x11fc23945af856a)) (q (w 0x10a40ae447385d6 0x12c2214c2b50a76 0xa7416644b18486 0x1f42ef83ab039a) (w 0xacc158830d063a 0x13aa03ec625062a 0xc9c4ad431d8102 0x16c608582fa864f)))) (q (q (q (w 0x16ce00a8017097d 0x16d6026804f01ed 0x25221d9c1b50765 0xfec4a445b794f2) (w 0x4be09789488b7b 0xac3d482cb05f5 0x17062da81428597 0x5c023839f0705)) (q (w 0x57c256868506ba 0x1fec0b180a905f6 0x159c3b687fd0826 0x1f7c3b280be86bb) (w 0x5c17684ad097a 0x111417d815f008e 0x1f7422381630d0a 0x2fe0b180ab0d0a))) (q (q (w 0x2fc3f182ed1019 0xbb600b8086817f 0xdf21c1c22f1291 0x9ac03d8143009e) (w 0x19c44f083db060a 0x12f406f885f0d02 0xfd425c80f3095a 0x1862182c3450156)) (q (w 0x21720d2c1a508be 0xe7e2be857b04ea 0xc82209c8450ff5 0x11162ec83218616) (w 0x23e1fd8839011d 0xf7c1a289e10719 0x27f438a438d9522 0x111409443fb8f62))))) (w 0xc94033444781c2 0x1e92033c375010e 0x1eb4070875d060a 0x30581c2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,113812004266123),(3,810744151738220686),(5,86),(6,596749967690269139897831129117),(7,810742502202146832),(12,128658498511049),(14,3758489632),(15,76171219020335034714685615),(16,265743168031686678),(17,104582635988231153816698906),(18,4612194978517769216032),(19,96768768688296),(20,9774940824157369249809953751065154881345405730826),(21,15100780598),(22,8634008563437687357575),(23,1053963822799904968),(24,17780452833154253255857309269333590034),(26,1139540460647653546),(27,70125667467950870095929479),(28,15052993577442018517068),(30,1288055334098911249),(31,139104395919567),(32,3948067152569081397327),(33,1139543211977146528),(34,1523798),(41,131953878499379),(42,15053052125886106181711),(43,1777718),(44,12683968544),(45,14027415695),(46,139104395919438),(47,914334090999971996),(48,132506251927705),(49,2213875024315052933134),(50,43433863675930),(51,263407994056807601638647848295972595780321822222925830),(52,15839617194),(53,130302598029450),(56,9335065932173967745212),(59,139104395567159),(62,589421233734336549391709442841101262397458),(65,122414291183444772698456086),(67,193132550029904561722414415878),(68,139103321661585),(69,62126165450784),(70,563003285104230429),(71,71031291772820798690484256),(73,9298240006267967332527),(75,1099005866924220569),(76,7600851284271393980462),(77,123708950945945),(78,1139534415279685789),(79,413),(80,503677388511096421466243567391547475722274),(81,62126433763345),(82,1139545412074217688),(83,32438814507037),(84,48384350666774),(85,463919145969901590),(86,9335137998013403193519),(87,175925820325917),(89,1139542662825083061),(95,8265069134929467801622),(96,16443138203),(98,16107044897),(99,11878727712),(100,416),(101,1085491219147202705),(103,767611684168065468537604784168),(106,1657386792527863825),(114,128653330300961),(115,132506252443808),(116,188022394642502),(117,8855234388181939994758),(118,113811198804001),(119,131953878499355),(120,1396163717200535590),(121,424),(122,128104917229738),(123,58830449360938),(124,481918149437308975),(127,1841990941238583302),(128,409860005375066123),(131,102258205523982),(137,14942272559708702466054),(138,9298167869499830091808),(139,32439284351002),(140,1360149213027319846),(141,28723617905),(143,12482486299),(144,1139543212648136782),(145,132506252288176),(146,76170628643448889009602715),(147,132506923425997),(148,30226060341671993282936864),(149,16616546745664767841152858178443100166),(150,1139543212648169641),(151,1058448727105191982),(152,563012083009773610),(153,9335110974765364846745),(154,132505983983792),(155,1085466478256726191),(156,4612194984015663063088),(157,1288131758478589974),(159,32989308665882),(160,157232310468630),(161,157232310468622),(162,157232310435854),(163,255045874817356928058388660230),(165,1288077326143430681),(167,1666460518812598322),(169,136129065503743931046839593349617379590150),(171,1585329197751664657),(173,47834259308566),(174,8855274856800871374880),(175,2147663886),(176,463901001343385614),(177,428),(178,15033630753),(181,50032745381907),(183,1139543212648005808),(187,196818420490275),(188,810744701695393960),(189,128657893646432),(190,13577366650333239574575),(191,124806650757288),(192,14905419600110310195234),(193,123705796829329),(194,12618036867212570648598),(195,129204428857517),(196,139103322103968),(197,106394770293986003725320208),(199,1013428677374443677),(200,14228750536),(201,194620672491619),(204,255045873156951779398740230154),(210,252553672137058329290067755014),(211,13651644520636460253234),(212,139103053250593),(213,1058448728514478214),(217,4026990624),(221,128650645790770),(222,1932157495745896470),(223,12766061198457352970266),(224,139103322218696),(225,1062978719843836079),(226,50031738748942),(227,51509958133631061579194132508990128138),(228,37782510941182860168790038),(236,13355924648407215857675),(237,10994520702001000833034),(238,10994736874783114616842),(239,10994736881380184383498),(240,102816149790893),(241,2213875024315052933142),(242,4612095893826194300954),(243,1085496717980688557),(244,1013423729370464327),(246,9335137998015013806219),(247,1139543212648317134),(248,563012083009683516),(249,113260167282721),(250,132506252378321),(251,10200997911),(255,60149737269758787654810196241998233606),(257,7464206541237453734074509424951330),(261,15101272268),(262,130304208887976),(263,7708172341677331189938844569395251),(264,37782510941168016761815054),(266,1139514620849135674),(267,9335133493865228107976),(273,1666463819226808370),(274,139100771705005),(278,563008783401017423),(279,132505111224489),(280,1080966172666945568),(281,8855491099951259574315),(282,1441220604195176480),(283,8892267506061763010702),(284,4026925088),(288,15975330753636013965329),(292,4612167936025257263121),(295,2271877479334687806636249575604240),(298,1441214007192444960),(299,1540344328164663378),(300,132503030603822),(302,1080966175620202543),(303,15200626076826045120544),(304,9298244509318241820880),(305,139103322112160),(306,262473513392659557448776220687),(309,247614305056154502556540813318),(312,2515283741154743727621145616498722),(313,6510051384),(317,11289668611578937106450),(318,263428181326936634102202956220395304184451595774312454),(319,175925887369248),(325,508960090113040416),(326,1085481872895893649),(327,102816485294234),(328,270241818313179153),(330,389297983337219435691907692155416264982534),(332,1085497266461343889),(333,15975668589030485000214),(336,247724370401951767),(338,32989308706842),(340,14564294809),(348,463901001410535466),(350,132505379938511),(351,132506251952285),(352,1013431426086076573),(356,792372901218956279758641651726),(357,123698682265622),(359,1414163272303001611),(360,1135035757279961163),(361,2213875032562933694490),(363,6936818043812565958802),(374,193140106259071069617402273802),(377,1080977167783157775),(380,2515266397298923014271456770277404),(381,2147696662),(383,138550948626493),(384,123709890822301),(386,62263480176330134870294551),(387,842272097908883612),(388,995414828620832910),(391,6845816855),(393,30226429398166602210934808),(395,1085495068377948360),(396,1085484072388911277),(397,7870515857365382719099762496520224),(398,15089792469102850433039),(399,175925887434784),(400,777458384895053158769477689390),(401,175925618933792),(402,14315123814493904920648),(403,170158797759894530105953503904390208618523),(404,172627285393437),(405,1288079526508888075),(406,1013423726350508177),(408,123708950945937),(409,129207717535951),(411,76473450488750592415629519),(412,14315231909132372639788),(413,1013430876934668495),(415,123709018439840),(417,1540281106246066198),(419,481935743771099215),(422,12027664488512367419398),(423,252569087823042508302863040534),(424,1630431714076123171),(425,50583642497050),(426,7785431122),(427,8634008581029873401990),(428,487302960712060675306353483506986502111266),(429,265738769448304654),(430,1008854700881346582),(434,6491148537296048777568947217481760),(435,12483526683),(436,3394610782210772647958),(437,927827290380279867),(438,927820693914255386),(439,7583760401),(440,2028466291749516073565333940879375),(441,83568923975735),(442,1751918947952836614),(443,442401),(444,1085491219214500000),(446,463918595677175822),(449,132505111175214),(452,12175256455500821782538),(453,436892599731879950),(454,3925396716716898515508176392370346170102595616),(457,121509860958346),(460,58830852251686),(463,13651428347854010900535),(464,1630361895557537869),(465,12482691099),(466,1657386792527724591),(469,7870322672225898957079418149060642),(470,3800385095994014294027),(471,11437373171306787553299),(472,2150183024433192946639856491315210),(473,1360118426701742121),(476,1080992560946405475),(478,1504246261309063238),(479,1504246261309063182),(480,1612345298024603689),(481,2028481148238839530755419644624922),(483,265743167159246874),(486,563013732344275036),(494,128655343509562),(496,1080977166776803345),(497,15704285238),(502,43433930907680),(503,3724613747799689189566023328769629919654445083),(504,91277847448039477437923375),(506,432),(507,1837530227665338408),(508,14905446625006609326090),(509,10552186184589137010720),(511,594281945149964563470143062048),(513,16174415905),(514,563012079788089376),(515,1612416773058781282),(516,1558295504688332859),(517,109417084915129658387464266),(518,15827770336038032629782),(520,3031141),(521,123157785346075),(522,450385803542265873),(524,9297640954390943293519),(526,43985767284783),(529,12470404365078758055954),(531,563006032474136608),(532,8855274855150999830553),(537,1103511113872875695),(538,1085497817961980074),(539,109412398870107956376723535),(541,1080959575597187094),(543,3579082731498989117472),(545,123155503128600),(546,6369444170411205283234907274199062),(547,427446162587718407892059098375723529027616),(548,1540278906820018198),(551,563003285842649135),(554,15052993577442018426905),(555,264949393471234821048244518918),(556,132505379643537),(557,1787947744971800582),(558,936862531476611143),(559,1823976541990764550),(560,450583),(561,1841990940500246534),(563,128107064975562),(564,123623216985037856403734538),(567,13651396812760544796699),(568,1558296054712647754),(569,563003285842649114),(570,1558296054712582170),(571,1558295504352788506),(574,1441214007192518703),(576,43433863675926),(579,10201727009),(582,837738257751687185),(586,1414199008578461746),(587,1657386792527724592),(589,1747451636638908488),(590,1837523629186318408),(591,1657386792527921200),(592,1711436585663037500),(593,1585320401323032608),(594,138553297805468),(595,1711436585662906428),(596,3579060206902842753046),(597,37782916774058281973399612),(598,53332488683552),(599,30790016974870),(600,4169414546461900931086),(601,1558304301049856011),(602,12322888959833724805134),(603,3357699279667998572614),(604,420),(606,53332220182560),(607,58830784872486),(608,53332488618016),(609,68727262249052),(610,26391433527334),(611,1139513522210095258),(613,1013429227063165089),(616,1441182670238515217),(618,463901001410535438),(619,1085495068646301872),(621,436899196801646618),(622,32989308600349),(623,1472695771055865862),(628,1824007879146037254),(629,1842004685469474822),(630,34156139364758386114945066),(631,411077715827796721407849408258558233034758),(632,1823983689890152463),(633,50033618108438),(637,1441182120080048145),(640,1751930493898776586),(642,50031738748950),(643,29319845736440270149992480),(645,12986944727088460570656),(646,130869909538296972991266830),(647,1751932692922064902),(649,1745010702),(653,481917599077490714),(656,71335294263840300300902575),(657,2213875027614258954266),(658,1062978719843696715),(667,13429734148749316948012),(668,56826586123419774949260425485128744975),(669,32989040082969),(672,1585381974309830688),(675,265742616799428630),(676,7870515857367744014935588197384224),(677,59380809392170),(678,1053955569750753322),(679,9335151511563211866284),(680,1135037413930541228),(681,1053944572084174886),(685,343),(686,13208922701350404833327),(687,8264979100320383057952),(688,14759061659006066393138),(689,72543814246066556087255072),(690,481917599413035034),(693,11878760480),(694,1396146123604934675),(697,247613398103517339262421909510),(698,138553498501153),(699,138550947807286),(703,247604632505755320172889169930),(708,1675407238955171892),(712,1288131751700594714),(716,247603725516224686323537100806),(717,265742617403465750),(718,15033221153),(719,123157785034785),(722,85765933981751),(723,102265050841121),(724,1085481321059459118),(726,113809185431598),(727,1396146123604959254),(728,50029926727699),(729,58830784421895),(730,58830448975883),(731,842268248410013742),(732,123151745146919),(734,86446866914381592246206496),(736,10552019549200209526795),(739,13651072556336153288754),(748,1396148323836420118),(751,14315123789751604543522),(754,15089887040847405711394),(758,3514655),(759,3547451),(762,837768498281513018),(766,8633913992795529773222),(773,14499591230488700059682),(774,12212194965348715659298),(775,14794739135668052885538),(777,3187043),(779,10884029392041627942946),(781,3186987),(786,3547439),(787,563012083009585200),(788,3186995),(793,1288077325875019790),(795,1612416773058781222),(796,3547447),(797,14462504088657352523800),(799,3383611),(800,3416379),(802,307042983687456028022492430370),(803,13429788193594314154028),(804,13208332681418425950255),(805,108202661326189092844003375),(806,98967590600806),(810,3547457),(814,3285353),(819,1085491220020134095),(821,247605539200129040543652315146),(825,3514703),(827,108816532138533191453835302),(829,3318099),(832,3449175),(834,3514711),(836,62126433886240),(838,13356005721448725102666),(842,3514715),(845,1080962878159519856),(848,3514721),(851,1053941280395296874),(853,3481959),(857,1441220604195176496),(860,3416427),(862,134702725243050),(869,1288077325875019802),(872,3416435),(881,3449191),(882,563003285842886688),(883,563003285842821152),(910,10470228001),(943,98967590600758),(962,1135006073687965820),(968,1058448728716075162),(970,14020966716625668972576),(971,14315123789751940145186),(989,123323641973908741550309414),(1048,68723436552224),(1049,100949475365906288218857546),(1051,1053956125748215946),(1053,68722698223645),(1056,1058459725644046478),(1057,1058459725644292241),(1061,1288061931168702486),(1064,9298240005718076661856),(1071,3547423),(1073,11142297321521979711530),(1074,1441214006924009504),(1080,11142315338119512449038),(1081,15033565217),(1082,1013423728900579470),(1083,59485224696296469153607600217912557602),(1088,1139543212648317130),(1090,1139513522008596634),(1095,3449143),(1097,3383643),(1105,12765709907790410670109),(1112,3481903),(1113,1914056233065988110),(1119,15033122849),(1122,10551947485560401297437),(1123,3416445),(1128,3416411),(1138,102265051201597),(1139,9298244509318241714379),(1141,123155772080155),(1145,12765628834750780792858),(1147,3449203),(1148,1053956125546889354),(1149,14905419600110645796898),(1150,6040182823),(1151,1135037413930401964),(1158,227),(1159,129207784136843),(1161,1139543212648317098),(1165,1058448728581857422),(1167,3481963),(1170,96218677321870),(1175,1558384023360995406),(1179,131951059410991),(1180,14020088508102268911676),(1188,1425454),(1190,79168461463567),(1197,563003285842837578),(1205,262466865186225991416331493382),(1206,1139539913509298381),(1207,13577312604388663763017),(1209,1058449279075868826),(1211,96218677100678),(1212,896312544523829383),(1216,114363102478536),(1217,13577312604388260962351),(1218,15089999657227509891106),(1219,10551947485560669921312),(1223,1288072926284955665),(1224,891425031278863905493223014470),(1225,1396163716999209010),(1228,53330005327897),(1229,1085491220019650705),(1230,123708816728209),(1237,1080977166776877137),(1246,1139544860908806301),(1248,8670987641421523443850),(1249,1053944571010342955),(1254,1013430876330262673),(1256,27202970889757340920266758),(1257,3506273),(1262,132506990485703),(1264,1504253408134668358),(1265,1378133375638200343),(1266,102816082509963),(1271,76171182131347189529133243),(1276,1139544862318362829),(1277,188022327394323),(1281,103366643761299),(1284,1441220604195110944),(1285,139102986395829),(1286,103366643843242),(1298,129207784562827),(1300,1396148323836420134),(1301,8670987639222433071242),(1302,1558296054712647739),(1303,13726043990878331764818),(1310,11806425144171730042905),(1311,29922832695026112912244742),(1313,777520038636113978410867761199),(1320,132506990543049),(1321,129207784546474),(1322,113259361722383),(1325,1540279456911474743),(1329,12322934001327489499150),(1331,68723436568618),(1332,1135039612953428137),(1335,9298244509318241452204),(1339,1139539913509134509),(1350,247606446115881703097323814922),(1352,12987016787981905813536),(1354,139104060137653),(1361,1013423729169260689),(1365,1085491219280551951),(1367,7527086821577518686344),(1369,1080977166776803382),(1371,113253321924623),(1378,108202698242195238399959087),(1379,96768767614991),(1381,1135020364117237831),(1383,76473450479738993033724076),(1384,1540354224306192406),(1386,10470252679),(1395,113254932537383),(1396,10469466139),(1398,1008919573410086987),(1399,10552375365460568571926),(1400,1245207),(1401,13726043990878331502642),(1403,1085495067438088337),(1404,1396163716999208998),(1406,61479310086317331555417466732972146722),(1409,932341891634348167),(1411,1049437680767467574),(1414,1008919572671488015),(1418,936862535503691847),(1420,594274089419844137426158207116),(1424,747805852612901954708832616486),(1432,1085496716705767594),(1437,132505044066449),(1440,704545),(1444,792729753094307879),(1457,1099010814726447257),(1458,131951865233435),(1464,737303),(1469,166029410197518),(1473,9298240005716868702286),(1476,932356183070220359),(1478,24830951459),(1480,13208350699117684908079),(1482,10552672619530864033806),(1483,927843781712404495),(1485,1396163717200543799),(1489,138550948364315),(1498,76473450479738993235148974),(1500,13355924651156800397354),(1501,1085481322938507406),(1502,1085481319381712967),(1503,113259898847265),(1508,10470162465),(1509,1134986279256711183),(1511,123159127375905),(1512,128657893703713),(1513,10469720097),(1516,15033663521),(1519,138548935098401),(1521,79167991635984),(1523,131948911910951),(1536,96768164479022),(1545,1288061931168702478),(1553,1558295504688332826),(1555,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499726 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3a0f0c25303c1 0x94e3bb8801061e 0xa2e3f1828b104d 0x6ee2c182690375) (w 0x13dc1ba84e30935 0xe1425a84d90102 0xf7c1c689e113f6 0x5dc54883451066)) (q (w 0x97e12f826a869f 0x32436880530445 0x9ae1ba86ae8447 0x2fe05f83050515) (w 0xa2e403848d0e1d 0x190404f864f06c9 0x261c3e543058192 0x6121b2c8070f6e))) (q (q (w 0x1014182438581c2 0x1236015873e871b 0x33a0c3c251030d 0x8cc11340cf8c2e) (w 0x2240fb42338452 0x2f3c03081f284a3 0x104c2a344b5977e 0x12640b489cc8acf)) (q (w 0x172e07085468b93 0x173627184e5093d 0xf5e1eb848b0945 0x187a245ca5506b5) (w 0x7760ee84a388be 0x92c03d80810255 0x173e094815f048e 0xb322e8c0890dfd)))) (q (q (q (w 0xb4c05745d383a2 0x27c327810305d2 0x175606e814485a7 0x175e0b881190efd) (w 0xc760af831d05f5 0xc7406e80d708c5 0x176e04284b0863b 0x1d843e48b970961)) (q (w 0x143c3cb45dd8f82 0xb260a182c916f6 0x178602380bd010d 0x52404d89cd090d) (w 0x137617484dc8bc7 0x177a2f3cb491291 0x17a6088850f0ffa 0x102406c839b12d5))) (q (q (w 0x126a1a9c01306a6 0xe6e0b58375082e 0x1252204c50f0bbd 0x18fc44988c7041e) (w 0x83e175864f0ca2 0x1ff4402838d0f51 0x7442998516871b 0x145c32380f68bd7)) (q (w 0x1b2436f8af3058a 0x23dc17282e70bca 0x81428b45f18972 0x6bc1cc41d183a2) (w 0x6cc00e85f1036e 0x12c22f420589b2 0xbec0a180f70026 0x2bcc13c82c7058a))))) (q (q (q (q (w 0xb9c2f281810dbe 0x23dc0b185ed05ca 0x18439842c78972 0x99460945178ea2) (w 0x9960b185ed09ba 0x17463aa824d0ba1 0x124009827903b9 0xca40b9821d03f6)) (q (w 0x17b426e884b1826 0x9e61fa85ef02c6 0x4fc05c826f0061 0xdec1e9403185f6) (w 0xf7c1f78a908653 0x17ce28b880c87df 0x4aa2fbc0e10041 0x4a403d824b048e))) (q (q (w 0x1cc40448714848f 0x94438c45f9901a 0x1282128c7b51022 0x1f2a2fdc4e709ca) (w 0x17fe38487250112 0x18163128b7b0a19 0x123a303c0e106b9 0x10bc09e86990716)) (q (w 0x12f426085cf063a 0x434088876d0ffa 0xc8a08fc11f0746 0xbac152431d8496) (w 0x3bc41787c90f6a 0x1ef437387ca8647 0xc76159831c8717 0x3a217c0810ba9)))) (q (q (q (w 0x112007c22f0632 0x1ee43d0842f028e 0x1f043b087c50f7a 0xb220a3c1630bda) (w 0x10bc11a80850562 0x1f6c3d48807060a 0x17b404f864f0ffa 0x8be1fa862502c6)) (q (w 0x44423983650089 0x14440f78147045e 0x8be0b185ed121a 0x1e842b183ef0b21) (w 0x1d843de87b90f92 0x17b404f869d0f82 0x50a164c1630ce6 0x20142178247023e))) (q (q (w 0x1ff44d587db0f52 0x58c2f6838d0eda 0x2e340a987a4823f 0x308c05f844d01b2) (w 0x114208841b01c2 0x14140e281110026 0x23dc11782c9023e 0x14440b184b90d2a)) (q (w 0x4440118044823f 0x51c0b186950bda 0x11420f81c682a7 0x7640e881a70b02) (w 0x200c094827509b2 0x1db43fe87db0f52 0x223c0a381531002 0x32435c84b911ee)))))) (q (q (q (q (q (w 0x384022411f823e 0x1efc3fd87ab0a0a 0x8240b7411f823e 0x4a65da8913159e) (w 0x136410281d10141 0x2064182882c828f 0x69e533882882a7 0x71630584550c75)) (q (w 0xffa0e8c3ab1451 0x5c40d24147828e 0x60c38441a58362 0x4240d282ac8363) (w 0x1eda0d2c2750bb2 0x7263d587a90392 0x7661e9897912ed 0x16042be842d0845))) (q (q (w 0x1240fe81dc8413 0xa9408b80d702e6 0x8be0a181dd8026 0x91e2408ae70559) (w 0x2462008091046d 0x223c0af8ac70559 0x137c1a642378972 0xb2607080dd01ae)) (q (w 0x115a18cc13104e1 0xab403f827704da 0xd9625c888f02be 0x9b418c834b08ad) (w 0xab42a9850304ee 0x1d843e0819f0aba 0x223c3e387a10f8a 0xfe218cc4b90dc6)))) (q (q (q (w 0x135402681fb08be 0x35c06e813d02c2 0x50c0278a62871b 0x6143dc404f80f6) (w 0x156c03dc7c50f7a 0x1cfc081806487a7 0x239c1e443f98f4a 0x1f1432484ff067a)) (q (w 0x1ea21e4c3dd0aba 0x14921ffc7b70dce 0x49c19f44238a52 0x7ac4a4412787fa) (w 0x25604a894883d7 0x2522115c22b1291 0x210c4a44455924a 0x123e10c8a2a88e7))) (q (q (w 0x2522260c9e51291 0x5e44a444df9382 0x1496551894882f3 0x25222adc2191631) (w 0x86409445218a42 0x3d607a89488253 0x2522003c0071291 0x1e444a4456392e6)) (q (w 0x70e0e189488b23 0x2522013c0271291 0x2b44a4401f803e 0x3ae10c80ea815b) (w 0x25222eac91b1291 0x10cc4a44137826e 0xe00189488867 0x2522049c0931291))))) (q (q (q (q (w 0x8944a445d99606 0x10d621a8948844b 0x25220f0c1e11291 0x17f44a4428d851a) (w 0xa6e14d89488bfb 0x10ea0d5c1ab1291 0x3b44a442198432 0x23e047894881db)) (q (w 0x2522048c0911291 0x7644a44237846e 0x61e0c3894883b3 0x1f2007c00f1291) (w 0x6a4267407d875e 0x178204ec149013a 0x1b2c31989930346 0x217c3e287c906de))) (q (q (w 0x2e6c0b883f50c72 0xed41fa863915f2 0x56c00b80668353 0x1ef4228810b0836) (w 0x18cc070804706ba 0x1f043df87c90d96 0x217c04f869d0ec2 0x19e00583b507ea)) (q (w 0x3bc01c853501a9 0x104c208835d0bd2 0x5c400a84eb010e 0x38407880470212) (w 0x2c1da86cb0c66 0xacc158806701ab 0x324368800b0352 0x18e442f809f0d9a)))) (q (q (q (w 0x159a077c11f07ea 0x167c5a0815901c2 0x1fc27740ef81de 0x1ef4319816b033e) (w 0x217c31287610f8a 0x38c277410987ea 0x218c15683af02e6 0x94c4064413833e)) (q (w 0xb1616284128877 0x90c34481190212 0x67c1fa86390c4a 0x2be415982b10462) (w 0x123c1bd843b033e 0x24340058a250822 0x12e447b83f50c72 0xec2084c3b501de))) (q (q (w 0x1f1426a88630092 0x1ddc57e42318ec2 0x8c413a82e70826 0x1a2418e808b0512) (w 0x189404f864f0486 0x12e447b83f50c72 0x139c270857c8763 0x205456287de8827)) (q (w 0x168c00583b109c6 0xdd221dc4b90dc6 0x13ae1d7848f81c6 0xab41d583ad0016) (w 0x2f9c3f380531452 0x1dfc40e88270f92 0xfd431c86250876 0x14e07785110212))))))) (q (q (q (q (q (q (w 0x7f40ef80b90945 0xaac024801302e6 0x13544318a29054e 0x65c57e4109833e) (w 0x9d41738a2905ca 0x11f408487c50eee 0x30c07543ad8486 0xdc03580b101f6)) (q (w 0x21cc0c8855b0076 0xf5427f85a10b16 0x14a42a283a5093e 0x218c03681cb0a3e) (w 0xaa4121814909aa 0x73457e403792da 0x1ddc13a803b859a 0xac422180370f8a))) (q (q (w 0xabc15a830d0566 0x193c2d18511075a 0x18e4312809f0d9a 0x23dc20883f50bde) (w 0x24340298a250972 0xde02980c501de 0x1ae121810908f9 0x1ee44c184231065)) (q (w 0x123c2ef40b18f7e 0xebc0e68413055a 0xacc15880b104ea 0x1240b981cb00d6) (w 0x14440cf84d510c6 0xea035c243121a 0xeb418682b30562 0x1f143bb881504ea)))) (q (q (q (w 0x2d042d1851100d6 0x1f9c03e8a288077 0x20743e4806b97ce 0x1b34327803b0efe) (w 0x17bc31c8625013e 0x23dc0b1867307ea 0x14c5a080ef0972 0x38409d4037806e)) (q (w 0x6a415a872502ce 0x2c0c483f510be 0x261c3a4403b806e 0xb8c17480710932) (w 0x104c0d483210472 0xfd42f7885f04ea 0xec10584b911ee 0xdc288896d0016))) (q (q (w 0x3841e9403b921a 0xee005803b00a7 0x1b2c00a81710811 0xb9c038c63301e2) (w 0x17dc15883210472 0xfd42f7863910be 0x12e447b82750826 0xec03ec5f70566)) (q (w 0x27201dc5110016 0xdec28e85430416 0x1f143dc8345077a 0x98c1ea81891682) (w 0x267438e40b18292 0x274232820b090e 0xee01b803b013b 0x1f0421484150bfd))))) (q (q (q (q (w 0xec400540c38ec2 0x104c2d1851101d7 0x94207dc4b911ee 0x1dfc5f382ad082a) (w 0x30c13a841301f6 0x18e401b84bb0b46 0xec25c88f707ea 0xc7415882308187)) (q (w 0x1f240ae82430d12 0x189404f864f0f82 0x2c401b40fb87ea 0x30c48681630ce6) (w 0xab400983748163 0x177c0cf84d5075e 0xb340b981cd15fa 0xc3415982b1059e))) (q (q (w 0x104c5a08243075a 0x1dfc035410984ea 0x9d420981890212 0x30c0a48b410162) (w 0x193c01b85a30a22 0x17bc31c8625013e 0xec25c88f707ea 0xee033811e806f)) (q (w 0x3742ef850f045d 0x74010820105ca 0x104c1fa885f04e6 0x8613a84b911ee) (w 0xc7401082b101a9 0x1e0c409882f023e 0x18e447b8413060a 0x12e432786cd10be)))) (q (q (q (w 0xdc288809f07ea 0x4aa01dc03b04ea 0x1e0c5ca807900fe 0x954202831d05ce) (w 0xfd442f809f0c9e 0x23dc20980370646 0x144407d82750972 0x3aa01dc03b00cf)) (q (w 0x12e447b8413080a 0x4440f2406b84ea 0x167c2ba8b41117e 0xee01d80370163) (w 0xdba061c1690305 0x26c3848725056a 0x38457780d58662 0x17b401d87bd0016))) (q (q (w 0xdc3e587c90236 0x3ec029800a81f7 0x2e8c0ee82fa80a7 0x23dc2098305172a) (w 0x9d41fa84b910be 0x14c01b80fb8a22 0x169c0aa81b080a7 0x2e8c2e5411b8292)) (q (w 0xb042f1413b9682 0x44414541678292 0xbac15285a50306 0xdc062811b0276) (w 0x14c01bc1490076 0xb3c1ba403b80ce 0xeac15683af01c6 0xde01b803a80a7)))))) (q (q (q (q (q (w 0x6740c0811311f9 0xed44b681208077 0xad4068829a80cf 0x1b2c226832681a3) (w 0x1b941b1800b0836 0x1ef403387cb0716 0xdc28887c10f7e 0x24341fa885f076a)) (q (w 0x243403380fa8313 0x14040e840fb806e 0x201c282819f00f2 0x6a63c18829172a) (w 0xb3c0b9857f0559 0x67c11e823f0562 0x20c411a82eb14ce 0x104c07d81a9084e))) (q (q (w 0x27c327818904ea 0x17bc31c885f0c4a 0x19c25c88f707ea 0x4020c4c037121a) (w 0xebc071837503a6 0x28a415683ab0016 0x1e0c4148807033e 0x104c1fa86390c4a)) (q (w 0x40625c88f704ea 0x218c14482b30589 0x18e43128239003a 0x14842b741a987ea) (w 0x6c629f83f3071e 0x147c1bd85290955 0x96404841cd8a4e 0xce0198aae8123)))) (q (q (q (w 0x62448680670161 0xad40634189806e 0x18418087250246 0x38420d836906ce) (w 0x31e00584790f7a 0xff419f814901f6 0x6240d8820b0cce 0x16bc39240fb806e)) (q (w 0x1c2431c80cb03ee 0x1f140cf841507ea 0xab2091c7610f82 0x86c2fd83ab0a02) (w 0xbac521817303a6 0x1ba431286390bde 0x27c1fa883114ce 0x62409182750202))) (q (q (w 0x3ec486803700ce 0x3ec0a4812681f7 0x47c07dc0370312 0x3ec01b81ef0162) (w 0xc143f440b1921a 0x9d425c88f70826 0xeac27582ac8247 0x1f1432587b8824f)) (q (w 0x2c070807a8313 0x1ee0b1868501f6 0xfd42f78639088d 0x12e447b82750826) (w 0xc1409187830016 0x1ec13a841303de 0x3ec28884b911ee 0x49a091c037121a))))) (q (q (q (q (w 0x8d416781730436 0x404175883114ce 0x1ec13a84130016 0x189431c85ef11ee) (w 0x27c1fa84b90c9e 0xdc48681230252 0x1ec17f85a48203 0xdc07d890d03de)) (q (w 0x2c40808149057e 0x5c40674037806e 0x28a417382e5035e 0xfd431c81b3003a) (w 0x9d425c88f70826 0x17bc52186b280f7 0x2c617586550c72 0x33e071819d0559))) (q (q (w 0xe7a07dc243093d 0x3b2080c4b911ee 0x17ac57940ed82ce 0xac436c812b09b2) (w 0x264c287810d034a 0x217c07086330d96 0x32435c83f50c72 0x12e447b82750826)) (q (w 0x13a436e85888247 0x9b452d84310b66 0x106c08086330d96 0x217c2d1800b0b8e) (w 0x23dc0b1868507ea 0xf743e287610972 0x4063de80370f8e 0x5c40e3810d0a8d)))) (q (q (q (w 0xfd431c80e101e2 0x17ac093c2751682 0x107c2be80c90d72 0x12e447b84d90b02) (w 0x209a094cb4104ea 0x1ae4371877f028e 0x23dc13a84130192 0x1b2c005412b8972)) (q (w 0x2a320a3c3f510be 0x1f400541af85e2 0x7461dc882680fb 0xb4c398809b0ea1) (w 0x2a04dc07b056a 0x16cc09141d380e2 0x48e1fa885f0c66 0xd9a0eec5c70015))) (q (q (w 0x3bc3e4814701aa 0x156402c85c481ab 0x12447983bf08f2 0x10842c180290b6a) (w 0x19cc2c0857d085a 0x12e447b81630d2a 0x14b429785291772 0x32435c83810a2a)) (q (w 0xefc21580548053 0x16d402488f308ee 0xa4136866b0bca 0x2ee41c085150a5e) (w 0x1a5433980d50f72 0x1d8406486b902c6 0x1f1c1ee87c50f82 0x193c3e4831d0f7a)))))))) (q (q (q (q (q (q (q (w 0x1c22014c037013e 0x1ee429281af0146 0x1a3421b837b00a2 0xc7401487cb0262) (w 0xf743e387c90f7a 0x27c32787c10f8a 0x3bc01b80c90d72 0x2a02ac07d0053)) (q (w 0x27c327831d0246 0x1540ee876d0256 0x12e447b85a30136 0xa413a80ef006e) (w 0xb4c198874880ab 0x26c0ee88050516 0x9d40a984b911ee 0xa401b805501de))) (q (q (w 0x3840bb85ce80ab 0x104c371800b029e 0x15425c88f704ea 0xdc1118029006e) (w 0x171c15185528053 0x1ef41e987b9068a 0x15601b87c50f8e 0x166014809d01dd)) (q (w 0x1f6014811b01dd 0x3940aa81830e2d 0x4a4400409b8292 0x2d0409d809b045a) (w 0x1640768275029e 0x1f425c88f701de 0x1582014c0370052 0x16cc22b860f04ee)))) (q (q (q (w 0xac4119811903fa 0x5740cf850304aa 0xf742ae87c70f92 0x193c3b087c10f8a) (w 0x1b8c1fa8625013e 0xa401b84b911ee 0x104c075882a80b3 0xa402c88f704ea)) (q (w 0x28a203ec0370972 0x3e40cf83f10616 0xec08c40d584ea 0xb9c06a8827063a) (w 0x159407c85d705ca 0x9d4209807d03aa 0x189404f864f00b2 0x12e447b83f50c72))) (q (q (w 0xd5201dc5a30052 0x115c2c08059850e 0x38c06d81190882 0xc640cf86490a06) (w 0xf742ae87c70f92 0xfd431287c10f8a 0xdc25c88f70dc6 0x424415407d8052)) (q (w 0x18e4312809f0c9e 0x12e447b83f50bde 0x1f42d18029006e 0x166a06dc03b1682) (w 0x36c0ea80d5061e 0x189401d8b4100fa 0xee01483f50c72 0xf5403683cb0f71))))) (q (q (q (q (w 0x8cc19e837b0776 0x67c324868d02fa 0xf743e387c90f96 0x189404f86cd0f8a) (w 0x1ae425c86e307ea 0xec01480370192 0xdc035882a80fb 0x69a035c07d0052)) (q (w 0x36e13a81d501aa 0xbac0cf80531681 0x20b4412806b0162 0x9d420980db0ef6) (w 0x23dc014803b00fa 0x12e431286390bde 0x692014c03707ea 0x18cc365810d002a))) (q (q (w 0x1c6a01dc0f101c2 0x5245ef81550306 0x1ae0b985d680a7 0x1f629582f50405) (w 0x3960ca823b0bf9 0x1712075c4991335 0x17d410a858d066e 0x12b41ea84790706)) (q (w 0xdc01f844b097a 0x1efc08f802900ee 0x42613682f881df 0x47c01f844b0abd) (w 0x422077c0ef0052 0x741538201047e 0x4261fa86390366 0x4360e7823d10c5)))) (q (q (q (w 0x7408482ef06b1 0x15541ee80a10366 0x1f043b085a30052 0x12e447b86e3033e) (w 0x1f141fa8625021a 0x3be07780370f8e 0x66c1028021101d 0x18e4514807b02e2)) (q (w 0x104c06486b907ea 0x8625c88f704ea 0xc8411c82e703a5 0xfd42f7863910be) (w 0x12e447b82750826 0x3bc01082b30562 0xdc01485550b46 0x48e2e980a08237))) (q (q (w 0xfd42f784d9058e 0x23dc13a84130dc6 0x2a094c2b30972 0xfd431c885f0076) (w 0x197433b412b81de 0x4a457981710db6 0xacc08d812b09b2 0x155401b80210562)) (q (w 0x12e447b86e30b46 0x46e07782750052 0xdc51480e50039 0xa41fa863900ee) (w 0x13642f8812281cb 0x1ae437183f50bde 0x23dc13a84130192 0x2002091c2b30972)))))) (q (q (q (q (q (w 0x23ec08b81138226 0x67c0ce82e50436 0x28a40d9801d02e2 0x9d420983f50c72) (w 0x3bc08d84b911ee 0xdd418582ce822f 0x2c07183af0352 0x354156877b0756)) (q (w 0x17bc31c8625033e 0x23dc13a841307ea 0x5408940d58972 0xc2c0c08871098a) (w 0x75428d80f905ce 0xacc06a88250eee 0x9d420981170562 0x23dc1fa8625006e))) (q (q (w 0x5608d80ef0972 0x2392071c0e50201 0x67c0d9871501d6 0xa451480e309a2) (w 0x18e404f864f002a 0x8e2071c10107ea 0x5c409182e7088a 0x3c4070803b00e2)) (q (w 0xfd42f7863910be 0x12e447b82750826 0x155400582b30562 0x168c08080e30052) (w 0x145c17480f88077 0xad401d80d5104a 0xdc080827501c6 0x167c00ac0150052)))) (q (q (q (w 0xfd431c89928077 0xec13a80151682 0x5cc091859c80e3 0x9d4038830d059a) (w 0x15541fa85ef0076 0xdc5e885a30052 0x5600a809d002a 0xee197831713f1)) (q (w 0xfd442f806f0b81 0x140413b84ae80e3 0x1adc33b81a308be 0xbd44c281810bbe) (w 0x27c327831f05e2 0x20ea071c4b90dc6 0x16cc14a81c7048a 0x171c0708633083e))) (q (q (w 0x217c2be85810016 0x12e447b83f50c72 0x16cc13540e580e2 0xa7c14e81450cee) (w 0x1c407180e504ee 0x47c048870909f6 0x217c04f864f0aaa 0xa425c86e307ea)) (q (w 0xf743e387c10ec2 0x543e587c5006e 0x16ac2a0856e81d7 0x9c0e5854b0a52) (w 0xc7c00e823b14d2 0x3be04f869d0c9e 0x27c32782350041 0x1e0c09188288043))))) (q (q (q (q (w 0x3e6534802681e3 0x20c4533823b0396 0x54c01080f181e2 0x5407582750aaa) (w 0x812010c0370052 0x193c11a807b0f06 0x104c06486b9013e 0x3c425c88f704ea)) (q (w 0x74178835880f7 0x1b8c04f864f063e 0xacc43b40eb8972 0x43407582b101e3) (w 0xf743e287cb033e 0x15543b087c10f8e 0x1b8c1fa86250052 0x40601b80150972))) (q (q (w 0x20b441280d50161 0x8406ac10101b6 0x541fa86250c72 0x4062cf8021806e) (w 0x15f42c0841f024d 0x15d42ce84d90bd6 0x23dc0108bd11682 0x5406486b90972)) (q (w 0x860808275006e 0x1c2427d807101c5 0xc7c17f82bf02d2 0x27c32780290aaa) (w 0xdc3e387c10ec2 0x199a080c0150f96 0xad43928465018e 0xdc1ee87c50202)))) (q (q (q (w 0x1ef2063c0290042 0x1d0406387b91146 0x40415a872500c2 0x58c34a80290042) (w 0x1f1401b83dd0f8e 0x1ea063c0150f96 0x9d40a980290aaa 0x1ee01b8015018e)) (q (w 0x1ec07680551681 0x15601084b911ee 0x100c24a818317a5 0x17bc010802900a6) (w 0x1ec0a4801507ea 0x35202ac05504ea 0x541fa86390c4a 0xf2203dc055006e))) (q (q (w 0x841ee818907fa 0x5425c86e30052 0x1ec5a08055006e 0xb3c1d783748043) (w 0x2c4175819f0756 0x36c3bd882d104a 0x8413a8413019e 0x23dc02a807b1682)) (q (w 0x12e431286390bde 0x5601b801507ea 0x86207825906f1 0x1edc3d4847f0049) (w 0x543d087b50f56 0x50c1a9800a804b 0x1a541d187a905f6 0x1d743d589d30bda))))))) (q (q (q (q (q (q (w 0x14441da80150f42 0x28bc23186de8053 0x106c06c847b0966 0x141425c88f7087e) (w 0x41c3d485b30f4e 0x1eac3ae87a10b46 0x58c34a83e30f66 0xa600a80290f62)) (q (w 0x92018c3c10061 0x9600a83770052 0x1e8417482790471 0xa0c1324029802a) (w 0x4fc0d981fb0496 0x40c17484dd0472 0xa62888028806f 0x54012802b0e7e))) (q (q (w 0x13da02ac02501da 0xdec19e85150aae 0x1c1c29285ad10ea 0x29c37186b9049a) (w 0x1ec426c84b90192 0x1ed43d9802b0e7e 0x15401280150f42 0x1ee1ab88f880ab)) (q (w 0x9601280ed00a9 0xdd444986e90635 0x37c0378a2d041e 0x84420d847f01b2) (w 0x1d7402287a90392 0xbac04887070f5a 0xed40d881210f6e 0x543d587a1004a)))) (q (q (q (w 0x341bd898080ab 0x1edc3d087a9094a 0x1cfc26683b50242 0x940d8820b07fa) (w 0x3600a80550056 0x14c41c4826f0c19 0x17ac2a58519059a 0x1540e5802680ab)) (q (w 0x6d411d811114d2 0x1ae450482eb0492 0x193c3db85770bde 0x1741fa80c900e2) (w 0x1e8402b83e3013e 0x1ec43d987ad0eba 0xed40488707002a 0xddc0068015004a))) (q (q (w 0xf5422e400d802a 0x5041a98044804b 0x23442f687a90746 0xed4064816306b6) (w 0x90c1bb875d0f42 0x144400680150f6a 0xb1c31283b2804f 0xf8c1fa86890116)) (q (w 0x1ecc1bb87ad0eba 0x344e187b50f42 0x1e840138405002a 0x3400a87b506ee) (w 0x1edc22787a8804f 0x341da805700ba 0xa202ac0150f42 0x1eac015873f06ee))))) (q (q (q (q (w 0x1662014c01500aa 0x1fc03c80cd056e 0x78c1e3823d047e 0xa44e1852300c6) (w 0xa4438380cb0e46 0xac39f82e90206 0xddc01380550f56 0x543d0875d0f5a)) (q (w 0x1b74579400d801a 0x1fc03c84f10002 0xa6144807c804f 0x47a02ac8e7079d) (w 0x13640184063801a 0x40c05782e90d56 0x1cfc079864f006e 0x1eb401587b1013e))) (q (q (w 0x18c00a87a10eba 0x1772018c0150f6a 0x24dc2454037801a 0x1be0188037001a) (w 0x974032836b0d11 0x18c03780c315d2 0xddc018800d006e 0x263c1274031802a)) (q (w 0x217c0fd81b50506 0x13740d98239027e 0x1cfc08182e907ea 0x1e843ae87ad0f4a) (w 0xc42aa800d002a 0xde031803100c2 0x3400a83f90f41 0xdc031803100c2)))) (q (q (q (w 0x1cfc0a58722801b 0x217c00a87a10056 0x18c006804507ea 0x3400a8376801b) (w 0x1cac0c28730801b 0x6f40b140158e4e 0x20b456584be8063 0xb0c00640379052)) (q (w 0x2034428854a808b 0xbf40064061901e 0x1be0f5800c80c7 0x3203ec2d90019) (w 0xb7c00640a785ba 0x2c616d800c815f 0x32063c3030019 0x1140ef40cb85c2))) (q (q (w 0x33e022827a819b 0x3206ac04503b5 0x1af400640db85aa 0x40e505800c8203) (w 0x32083ca030019 0x1304006411193de 0x45e16b800c8227 0x278a08dc4df0019)) (q (w 0x16dc006411f808a 0x48e54a800c8243 0x19aa02fc05f0019 0x1145464127808a) (w 0x4ae0228b208253 0x274209dc4c70019 0xc1c006413f808a 0x52e2b1800c828b)))))) (q (q (q (q (q (w 0x320a7c5910019 0x70c0064035806a 0x7e00f800c82a7 0x32056c0ad0019) (w 0x29dc006415d941a 0x5c62ea800c82d3 0x320c1c1e70019 0x26f400641338266)) (q (w 0x66e219800c8313 0x2001c0030019 0x24c0064001808a 0x68e112800c8127) (w 0x320d2c28f0019 0x6ac00641a783c2 0x4be097800c8353 0x320d5c1ed0019))) (q (q (w 0x1140ff41b18b7a 0x6f6442800c836b 0x14e2006c08f0019 0x1141c6408f808a) (w 0x6be02281ae8387 0x392084c0450211 0x11401340e5808a 0x11622a8006804f)) (q (w 0x28e3da80a30e0d 0x2e405d83e30b01 0x48402240b981ae 0x1b42f340bb834a) (w 0x217c0708633055a 0xb42ec41218c72 0x4c43db402d812a 0x2acc1ff40958f62)))) (q (q (q (w 0x1ea45dc87a4838f 0x2ee43f341c98f62 0x46a0e9c827100a 0x7f413f41d5921e) (w 0x57c07080a283b7 0x4bc171806d0b5a 0x2dc2051c06f014e 0x58c17d86951846)) (q (w 0x28c07e81dd8016 0x2434037852706f6 0x97c40240a38016 0x8ec0ad841b0eda) (w 0x23e4008802d067a 0x1b4023845100f6 0x27c070863306ba 0x23dc20883f510be))) (q (q (w 0x6f439f402d8972 0x1ea42e3810504d2 0x2c001802d0f66 0x20efc4b911ee) (w 0xf8c20d85c700b2 0x36406f875d0f66 0x1b2c0a1804b16e2 0x2c0ef81dd0282)) (q (w 0x12e447b83f510be 0x28c00583b504a6 0x136c01c81568003 0x1d743da808708c6) (w 0x12c5b880d901be 0x7740a086cb0286 0x1a741fa885f0016 0x12e447b8411013e))))) (q (q (q (q (w 0xed400080fd00b3 0x754089811a8003 0x11bc07b4087921a 0x1f943a284d9037a) (w 0x1f8c0e584b911ee 0x28e3a280c7014e 0x1f6c402834f1001 0x209c1c287b481bf)) (q (w 0x4145c680a307de 0x114422680df0836 0x2c20880bf0046 0x1a1434a86ab11ee) (w 0x12e442f869d0ce6 0xfd404f816301e6 0x2a05fc001010e 0xfd442f80fd0046))) (q (q (w 0x404381630d2a 0x23409f4001817e 0x1c3c05b80dd07d6 0x1b42d6814302be) (w 0x72c028837b03b2 0x201c26c81310d1a 0x1ea440288011006 0x3cc48f83f510be)) (q (w 0x2642028c90d0126 0x23628082c90d5e 0x33c1bf86290935 0x15ec228844d050e) (w 0x1edc08a85c70d1a 0x42c3da87b307c6 0x164129841b005a 0xed4028800b0822)))) (q (q (q (w 0x23dc079891f0006 0x448680930972 0x1460b581b4805b 0xb4426c804f085e) (w 0x201c414882d0fd2 0x217c4868093105e 0x247c0b1867307ea 0x186c06a405981e6)) (q (w 0x12244b781fb0936 0x13c098852b0272 0x200440183d71522 0x217c3ed87fd100a) (w 0x27c366869d07ea 0x1532027c1630ce6 0x74c41540bf9706 0xbb2067c0bf07be))) (q (q (w 0x43c2388449076e 0x106c07086330216 0x33c0b9800b0046 0x13c373847f07c2) (w 0x1a1434a891f00b2 0x58c07981c710be 0xb4486809307ea 0xcc02240018002)) (q (w 0x1bc2d684730352 0x564000402d830e 0xfd442f81b08003 0xce00087ab0016) (w 0x3f447582690379 0x1eac00586cb0b8e 0x11b40a1404f8ff6 0x7640d7806d1272))))))))) (q (q (q (q (q (q (q (q (w 0x102c0e5837b070e 0x203c404881100c2 0x1fec406804f1026 0x27c374885f101e) (w 0x12e447b80f3123e 0xfd432a8811063a 0x16600087ab0066 0x10bc0b5817b0369)) (q (w 0x1f74030caed0656 0x3cc42f891f00b2 0x1eac019880f07ea 0x21ca019c0010ff6) (w 0x5240b28bd9005a 0x13ca016c0870066 0xc2d688f9067a 0xf641b840599682))) (q (q (w 0x2ac1be84b706c6 0x1f7457683450082 0xb4407887300b2 0x1fec0198b4101c2) (w 0x204440688090ee2 0x4b2000c0010f56 0xd40bf804500b6 0x1bc489853d015a)) (q (w 0x1284171815c805b 0xaa42d085830202 0x201c00682af06e6 0x231c03780690a52) (w 0xdd2006c1b10c02 0x11fc19288290696 0x11c4085810f08a2 0x308c1a18b8d0892)))) (q (q (q (w 0x1a04208800d0836 0x180430188d10da2 0x149c1bd80e10362 0x25a006c06f121a) (w 0x114c0ae87230336 0x11fc0e6850705c6 0x1ea402b87b70836 0x2434293837b0016)) (q (w 0x2c21a800d00de 0xb40378b3100d2 0x15ca006c001034e 0x1214241835f0696) (w 0x2b44224810b021e 0x23443408c2308e2 0x6c420d86010c06 0x149c005837b01c2))) (q (q (w 0x1dc43fd8813121a 0x343d5880d1012 0x40d3802d00de 0x342d48872801b) (w 0x36043806f0002 0x2a016c2450471 0x17422580570c0e 0x49a019c001076a)) (q (w 0x1b447c40358a66 0xa7c25f815f067a 0x136407780e5053a 0x200440188070e1e) (w 0x10600180910eda 0x191453482810f09 0x9cc00e82070476 0xb2022c7830aaa))))) (q (q (q (q (w 0xdfc02280a1040e 0x1aac2aa854b01ee 0x1e0c25c88f701e6 0x13ec41684d91042) (w 0x4a2016c3f50caa 0x8ec11c801d0562 0x1c401681cb01f2 0x20b438d84d909f6)) (q (w 0x19540d388211052 0xea4233402d87ea 0x69c537856f11fe 0x139c27283cc808b) (w 0x106c20b831280b3 0xdec1ca895b072e 0x1a6319800a80b7 0x16402d83cf00da))) (q (q (w 0xd8c022823b1332 0x1b9423f86e707aa 0x217c0488003005a 0x34019804107ea) (w 0x26140e2402d8002 0x11411d823905ea 0xf9c1e0879507aa 0x3bc372847f0dce)) (q (w 0x1ea41f187b70e0e 0x1d743d687b10f66 0x195437486ab005a 0x2441fa809f01e6) (w 0xb6000800d0066 0x57c35a801709d1 0xa7c33b84fd05f6 0x1c407180e5053a)))) (q (q (q (w 0x195435584fb02f6 0x203c38883f501e6 0x20243b887fb1026 0xcc01687ab101a) (w 0x400680910aaa 0x5e000809110e6 0x23c4c880ff0d6d 0x10bc1a284d90952)) (q (w 0x20044018b710c66 0x1a143d487db0eda 0x23dc20880f30d56 0x217c00580230972) (w 0xb60b1869507ea 0xe4231808108d1 0x28c2858257171a 0x106c085810f020a))) (q (q (w 0x1a1404f869d005a 0x3f425c88f70822 0xfd442f800b0046 0x203a019c1630d2a) (w 0x1554019880d009e 0x12e447b83f510be 0xb62aa802c8067 0x16d408585b308c5)) (q (w 0x1f6401186330072 0x136437286e70742 0x1d943ef87e90fca 0x1a541fa885f0fc6) (w 0xb4079891f02c6 0xb4426c80508047 0x3cc48f8829105a 0xe61fa885f0656)))))) (q (q (q (q (q (w 0xbd426183470a6d 0x127418d8585082e 0x13a423183750d8e 0x1641ed83c30216) (w 0x10bc01c847f0dce 0x8c1a8832b0a16 0xfd442f86550aaa 0x247c04f86e90d3a)) (q (w 0xd2011c02d01e6 0x11fc1e085150f2a 0x72407783810656 0x1ecc1f187a50f6e) (w 0xb401187ad0f62 0x1ba41fa885f0caa 0x3cc48f86ab013e 0x18440740238066))) (q (q (w 0x8c3d587fb0fba 0xfd4079885f123e 0x600680170002 0x2f3c0b180e10819) (w 0x2d041bb859d117e 0xf42000c0170002 0x1364006c055080e 0x8e07a84d6802f)) (q (w 0x200440381311005 0xbdc13f402d900a 0xce015873f0f6e 0x18cc5b881050919) (w 0x17b4005815f0286 0x228c3d2403582c6 0xac3d9873f0f6e 0x2543da40398f52)))) (q (q (q (w 0x7243d940418f66 0x2b542e48266808b 0x13e0d4845502e2 0x47406084990311) (w 0x1ea028c10700fa 0x1b2c036802b15aa 0x2c00180fd0286 0x2bc404480388057)) (q (w 0x17b41b682fb0d96 0x15600581630d2a 0x166224833d11f1 0x860a480210805) (w 0x133202dc06d0069 0x52c030c3c50b76 0x1840284071825e 0x82c2a28071009e))) (q (q (w 0x54c04380930722 0x4037852714a6 0xcd419d404f921a 0x70407482170896) (w 0x2c47c8837067a 0x58c342800100b6 0x162028c003009e 0x106c01a80e100da)) (q (w 0x58c342802d0082 0x2ea001c00b0006 0x14400181cb00b6 0x153a001c04f0002) (w 0x1c3a028c0b10376 0x17441268089118a 0x14ec11c8b65002a 0x38402882e3018e))))) (q (q (q (q (w 0x72c022800b00aa 0x1a142f680c90d72 0x68c001804f02c6 0x48416540458002) (w 0x15401a823b027a 0x9a4171800b0472 0x402280cb014e 0x116001804f07ea)) (q (w 0x2fc0c284191049 0x15ac090402d805a 0x32c053826905c6 0x38401681cb07ea) (w 0x58c34288d10072 0x400180450016 0xaa001c04f0192 0x3f402a81630bda))) (q (q (w 0xe000804f0006 0x82c2cb85950075 0x103c5b1816c8057 0x40c2668189000e) (w 0x3c04b816c805b 0x1244264828d0a12 0x1d401684990382 0x10c052803500da)) (q (w 0x69c000802b00ba 0x69409b400f8006 0x8e037814f0046 0x66017801904c1) (w 0x199c265859711cd 0x3c1fe801901ce 0x51200cc0030002 0x10e42d0805f0526)))) (q (q (q (w 0x49421a86670926 0x294c0a983330046 0xe0c00c806f0a4e 0x69c486800107fa) (w 0x10f200cc00f0006 0x9a421280b1052e 0x5e411b8593000a 0x69c00f8a690132)) (q (w 0x234401c840f03ea 0xd402a813d0192 0xc0078019010e 0x25c00a40058002) (w 0x8ac00380d10b1e 0xda003cc270ad2 0x11e405883750a92 0x5d41348277032a))) (q (q (w 0x8dc60080050022 0x2ec0038a690132 0xe4023813d00da 0x23440d38055006a) (w 0x19540b18685118e 0x3c208800b07ea 0x6404380c90da2 0x4001840f03ea)) (q (w 0x5dc41d808e800b 0x9644978bcb07f6 0x29442b7818f0476 0x69c00284cd0aa2) (w 0x1a142f680c911a2 0x112c07986ab02c6 0xd402a813d0062 0xc007800b010e))))))) (q (q (q (q (q (q (w 0x15407e80190002 0xe0008019010e 0x7c2002c00101da 0x26c02986270622) (w 0x134c1ea809d018a 0x840a484cf08f2 0x40018005010e 0xc40f480a8800b)) (q (w 0x112c232820b15e2 0x2d040a48001000a 0x4c17d40018006 0xe0b185ed0286) (w 0x160af81c30285 0x218c2fc82530015 0x13ba003c0010486 0x72c1108117016a))) (q (q (w 0x28f418e8007001f 0x22c14482e30c9e 0x1fc20a83ed0d12 0x22c403583f50a1a) (w 0x1b3412185cd01e6 0x9a003c001013e 0x3ec27684f513f6 0x464121809f0d9a)) (q (w 0x20a008c0f31162 0x81c0c0819901b2 0x3cc45881190022 0x1e4344808b0512) (w 0x90c2e683f50a1a 0x6b4007809f0d9a 0x5a43d4875f0016 0x143403f80070f62)))) (q (q (q (w 0x17b41fa85a3121a 0x32436881630d0a 0xb8c07988b100d6 0x1734344808b0512) (w 0x404f86cd0486 0x2e42d887a88023 0x143400383e3004e 0x32436883f50b46)) (q (w 0xa2407988b100d6 0x90c2e686890116 0x44000809f0d9a 0x462778238800f) (w 0x20c2d882b111f6 0x2c0d680e115f2 0x1fc0b488050d36 0x17b4458888f000a))) (q (q (w 0x24340b180f30972 0x209c3da881d0efe 0x1444003800117ce 0x37417784568027) (w 0x8640d9823f0172 0x4340508109003a 0x1b4445886ab04e2 0x20ac06480f3097e)) (q (w 0x209c5f3801303a2 0x1c3bf881d0f6a 0x602003c0010b46 0xbd4009c80109d2) (w 0x218c150882905f6 0x193c18e8689098a 0x12c403f808b0562 0x27c36682430b9a))))) (q (q (q (q (w 0x5607988b100d6 0xac4258807f001e 0x1ac18e85cd05c6 0x193c12186890116) (w 0x3cc458809f0d9a 0xdec1cd8470801f 0x1b9c23f83e907ca 0x21043d587a90222)) (q (w 0x1fc03c8ab70066 0x12c4121870700da 0x1d743d687b7082a 0x58c34a890d001e) (w 0x332007c09f0c9e 0xa441440198c36 0x2d408b401f904a 0x67c43184ef0396))) (q (q (w 0xb8c158807f003e 0x1ac18e85cd0a1a 0xfd412186890116 0x22c404f86cd0c9e) (w 0x9455b402181e6 0x1a3411084bf00da 0x1043d984b102fa 0x1eb43d887b707c6)) (q (w 0x32435c80210eba 0x3e007809f0d9a 0x8613682b1054d 0x23ec11c82f50255) (w 0x5ac22d84f10c3a 0x2104402811106f6 0x1b4179807f00f2 0x1c644178511000a)))) (q (q (q (w 0x22c440e877f082a 0x3c4075402381e6 0x960e8882b021a 0x1aac44780210046) (w 0x3cc25c85ed1162 0x209c4178be702c6 0x3c3bf881d0f6a 0x1e000890d000e)) (q (w 0x1d42007c1cb0195 0x67c5f185b90186 0x9a400740278002 0x55401382ad0232) (w 0x2d040708159029a 0x223c07988b106ee 0x9e06280010972 0x138c22b4007800e))) (q (q (w 0x2e406e823f0732 0x17b40af84d5000a 0x223c01088f702c6 0x1812010c1730972) (w 0x7ba014c2210436 0x2cec3f2402b80ce 0x1c02016c7170d4e 0x9c429487650532)) (q (w 0x2e4425f854b09c6 0x214039823b005a 0xbe0cf816110c6 0x2e4408684e30141) (w 0x874016801d09b2 0x5cc010808500e6 0x22c42aa819f005e 0x12e447b80f30d56)))))) (q (q (q (q (q (w 0x1f8c2308480805b 0x193412087151676 0x1dc0168777102a 0xce2016c3f50b46) (w 0x3dc0d0839d06ea 0x3cc45882290a96 0x19dc1a4826a805f 0x8f4017821b097e)) (q (w 0xfb405b85b5047e 0x1740328481010a 0x1ec402b83e30f66 0x168c2aa802d0eba) (w 0x401580f30d56 0x12015c007121a 0x22c40b185ed16f6 0x13a43d4400581e6))) (q (q (w 0x134066402d8342 0x10040c5402f8452 0x75c23187ba8063 0x58405c80dd036e) (w 0x12e447b815f09aa 0x3cc355819f09f2 0x14cc0258598806b 0x5842a580f70b66)) (q (w 0x67c23082ac806f 0xe600084b9111e 0xd841a681b915f1 0x67c32484f90cee) (w 0xf5455580308077 0x10e0ad800a8063 0x1b4000803107a1 0xacc3cb80108063)))) (q (q (q (w 0x1ad4332803b09c2 0x1554278846306ea 0x214458807900fe 0x9b413b8511000a) (w 0x1aac23082ab0072 0x67c25c888f01e6 0x4601c81750002 0x1160b185ed00d1)) (q (w 0x1cc3f18b3b0e29 0x19340228047810a 0x1c0c180010022 0x136401a4011921a) (w 0x3cc4588b7b000a 0x1c5c5de8042806b 0x199401d84d90af2 0x9dc27884630d6a))) (q (q (w 0x1554230803902ea 0x12e444780f30d56 0x1e4042807f00da 0xda025c00100e6) (w 0x2f414183c108ae 0x23417d82ab055a 0x13645c884bf06c2 0x1f943f487df0eca)) (q (w 0x1fc04280790096 0x1aac2aa819f006a 0x425c888f01e6 0x17b431987f2806f) (w 0xe52025c03702c6 0x84c10681170012 0x11641e7856f066a 0x1c54326840104b6))))) (q (q (q (q (w 0x21403980470fc6 0x401b804b00da 0x26003802b0022 0x1eac1a0801b04f9) (w 0x15c41ea840f083a 0x50c05b86050476 0x19cc2f683f502be 0x105438381630d42)) (q (w 0x1e9455b875d0f5a 0x2c1c20a87071676 0x1d742aa81830ebe 0x11ac3d440118f5a) (w 0x15f41aa8285094e 0x1eb40fc81990b0e 0x12e447b809f0dd2 0x29a411d850c806f))) (q (q (w 0x11e3d6875d0ebe 0xd840db846307ed 0x12fc1cc82270036 0x12c01b80468097) (w 0x57c0a180b90b6a 0xfd43db875d0aaa 0x3cc45881630bda 0xf8c3d884b911ee)) (q (w 0x100400b40378f66 0x5e0368ab7129a 0x1aac00887b3006e 0x243d887b701e6) (w 0x1c48680010056 0x3e00781608013 0xcf42018bbb0969 0x199401d85790086)))) (q (q (q (w 0x1e427884630d6a 0x3c036807f010a 0xab40ba826904ee 0x3cc25c86ab111e) (w 0x3842aa8001033e 0x1c0048b4106ee 0x5340a885f2801f 0x1c007801182b2)) (q (w 0x72c0d240078012 0xe4134813a8013 0x1cc427f8132801f 0x3c4138a3d01f6) (w 0x193c00381230a52 0x3e000809f0d9a 0x58c2f6819f0045 0x6940e58015104e))) (q (q (w 0x1c140890d001e 0x642ef400f8002 0x168427f849e802b 0xabc091858d0a52) (w 0x4640b581988033 0x44417a81cb06f6 0x1ea400c87b7034a 0x1e455b894d1082)) (q (w 0x1a24258886500da 0x1ec402b87b50486 0x2434007875d0f5a 0x1b3432780070502) (w 0x407988b1013e 0x8e03180b2801f 0x140c2ed82c906c9 0xd8427181d702e6)))))))) (q (q (q (q (q (w 0x12fc07986ab1722 0x1e400a402b833e 0x842e681fd0056 0x219403582b30232) (w 0x1b3432782430d12 0x67c07988b1013e 0x2074012882e802b 0x67c01180150efe)) (q (w 0x3cc35588b10502 0xb8c059801e802b 0x209c121868910ca 0x1b3432780150eee) (w 0x2c5425f4015813e 0x1a3401483d506f6 0x2cc3db804102fa 0x12c4171806d156e))) (q (q (w 0x1ed41f187b30d12 0x543ae87ad0f62 0xfd4366891f001e 0x1c000809f01e6) (w 0x5645980f2801f 0xa8417a80130281 0x8e42f6819d032e 0xa040008163098a)) (q (w 0x20a440a8777000e 0xa8c27482088027 0x57c319814301ae 0x17b433d819d043e) (w 0x7e25c88f702c6 0x1e427885010ad9 0x22c4447801f0452 0x184c0c980f30972)))) (q (q (q (w 0x400988fb0f2e 0x1ddc28880070502 0x4e0038009102a 0x4c00fc53d0245) (w 0x9fa009c00f000e 0xe413480af05c6 0x27c32782b90396 0x18dc01840218002)) (q (w 0x28fc324402395ee 0xc401c833d04ee 0x1e403f80070502 0x14039823d047e) (w 0x1a8407986ab0a22 0x3c009802102c6 0x9dc12340258002 0x23ec3cb84f10a02))) (q (q (w 0x8401287650fbe 0x12e444780070502 0x4c0028079010a 0x15b2002c0010a22) (w 0x2415c402181ae 0x72c11d82b88013 0x14031891302de 0x1c48680010026)) (q (w 0x187c0954005801e 0x11d40b584e90332 0x1ea41e7847f06f6 0x1e455b82f50802) (w 0x1eac383806d00fe 0xcc20a86050472 0x1eb43ae85110502 0x193c0b1869507ea))))) (w 0x407988b1013e 0x138f6e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,2147696647),(2,129202951479328),(3,1474714),(4,6678414965654012952623),(5,86),(6,7261726632733512488302100442046562),(7,16107388960),(8,16174071841),(9,623994626251248362761451077664),(10,26391433527310),(11,7261726632733512033381357566943247),(12,111230510429924214004195376),(14,3758489632),(15,139104396075189),(16,170427993604115),(17,3992312549985176664191154401523564847785181199),(19,16107388961),(20,15975330753636618002464),(22,122407539508480609125416987),(23,747805852612852412913304166414),(25,11807051237978892795936),(26,70726292982029319003176974),(29,490066097931795849841096793929384332746758),(30,1288055334098911249),(31,139104395919567),(32,1135039063196614698),(34,3691249678),(37,411079710602907510131079188931932682567690),(43,1777718),(46,139104395919438),(50,43433863675930),(69,62126165450784),(79,413),(92,203425354801171),(97,15100780689),(100,416),(102,1342130966025822218),(109,12684976283),(121,424),(129,16980345013),(136,9298240006267967471818),(143,168229104672791),(154,132505983983792),(161,157232310468622),(163,3691249690),(173,47834259308566),(175,2147663886),(177,428),(179,123708950945825),(180,139103993348269),(183,1139543212648005808),(192,14905419600110310195234),(200,14228750536),(204,255045873156951779398740230154),(213,1139543212648317067),(223,12766061198457352970266),(237,1441178272057876512),(238,4966318106),(249,113260167282721),(284,4026925088),(312,2515283741154743727621145616498722),(348,463901001410535466),(350,132505379938511),(381,2147696662),(388,995414828620832910),(404,113812742193227),(406,1013423726350508177),(443,442401),(457,121509860958346),(497,15704285238),(506,432),(522,450385803542265873),(557,1787947744971800582),(559,1823976541990764550),(561,1841990940500246534),(571,1558295504352788506),(587,1657386792527724592),(600,4169414546461900931086),(604,420),(607,58830784872486),(618,463901001410535438),(632,1823983689890152463),(649,1745010702),(703,247604632505755320172889169930),(730,58830448975883),(758,3514655),(781,3186987),(834,3514711),(836,62126433886240),(838,13356005721448725102666),(842,3514715),(848,3514721),(853,3481959),(860,3416427),(881,3449191),(910,10470228001),(943,98967590600758),(971,14315123789751940145186),(1056,1058459725644046478),(1071,3547423),(1074,1441214006924009504),(1088,1139543212648317130),(1095,3449143),(1112,3481903),(1119,15033122849),(1147,3449203),(1149,14905419600110645796898),(1158,227),(1161,1139543212648317098),(1167,3481963),(1190,79168461463567),(1262,132506990485703),(1277,188022327394323),(1311,29922832695026112912244742),(1322,113259361722383),(1335,9298244509318241452204),(1371,113253321924623),(1401,13726043990878331502642),(1404,1396163716999208998),(1414,1008919572671488015),(1440,704545),(1476,932356183070220359),(1508,10470162465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2499726 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1ec43ae802d0001 0x17b42888143005e 0x407988b102c6 0x2adc10f8022804b) (w 0x8f4383861b004a 0x8ec20a88fb0f2e 0x3c00382810026 0x58c35087ad0eba)) (q (w 0x143d880f30d56 0x3c003801f0002 0x75c0cb857e800b 0x54113815f039e) (w 0x1fca009c0f31162 0xbd40c084f113f6 0xcf400e82390566 0x1f8c38a840107a2))) (q (q (w 0x4c036808500e6 0x58c34282810002 0x7641488150eee 0x11410f802109e1) (w 0xa0400e801f91f6 0x12e4447800f000e 0x209440a87770002 0xc2402e401d800a)) (q (w 0x1f8c38a84010206 0x4c036808500e6 0x7c40a87770502 0x1ddc40a8825003a) (w 0x223c00780070502 0x4e00080050972 0xec26c81db0199 0x118c30e86650d6e)))) (q (q (q (w 0x8403f808508b6 0x1240b9819f0aaa 0x27c32782b909aa 0x12e444780f30d56) (w 0x3c0008013003b 0x13e427f8a6e803f 0x1e411f823d147e 0x634010803500fe)) (q (w 0x3cc35585550502 0x8ec0cf84b9111e 0x140078007003e 0x17200fc0010026) (w 0x40c01a8085026a 0x7411d85550002 0x3c0038013003e 0x662009c001000a))) (q (q (w 0x57c0eb81cf0172 0x3cc4588015044e 0x5a00ec4b911ee 0x5e3d980f30d56) (w 0xa04025823d0331 0x16d43d6875d0aaa 0x57c0a1801d0172 0x58c2f68281002e)) (q (w 0x12e447b80f31162 0x1ecc1f187b10f5a 0x146401484be802f 0xf3c1e8837b067a) (w 0x1b455b894d0802 0x247c1fa8281003a 0xf8c3d887ad01e6 0x6c27e401d8f66))))) (q (q (q (q (w 0x2e42da845f0332 0x58c2f6815f0286 0x12e447b80f30d56 0x87413884fc8037) (w 0x8f447d801b043e 0x1ecc00b85a3003a 0x1d743d687b107c6 0x1407986ab0026)) (q (w 0x1c1408001001e 0x40048010800b 0x1e003800506ee 0x12e4447831515f1) (w 0x2d040008011033e 0x1e003800506ee 0x1600380270009 0x1e00280fd028d))) (q (q (w 0x1b41e7837b03b9 0x1c1c2f684010286 0x19420a81630f4a 0x4003875d0f5a) (w 0x442004c00501fa 0x21043d587a9037e 0x1b455b894d0066 0x1edc3da84b10486)) (q (w 0x193c003875d0f5a 0x240b1809f0d2a 0x1407e890d0002 0xf4403680148013) (w 0x8ec0c882bd13ba 0x5bc1d383930872 0x72c06d85c30b7e 0x244c29e81ab1102)))) (q (q (q (w 0xaea007c90d0002 0x364069845f0c7a 0x643af81ad0016 0x90c04586890512) (w 0x1b340a1816900f2 0x27c17d80030bda 0x1d7407e890d02c6 0x3c3da800100ae)) (q (w 0xe00380050012 0x1a2408f828915e5 0x23dc04f864f10ca 0xfc3da40098972) (w 0x1e9402b83e30012 0x13c436e862d00ca 0x12e447b82fb0172 0x217c00280fd0286))) (q (q (w 0x1d74001800107ea 0x13f2004c5a3000e 0x87424b837b1712 0x104295868d0442) (w 0x1b8c04f86cd0f6a 0xf8c06486b90972 0x1edc03687b30f62 0x2c200800c8017)) (q (w 0x1c1c3d2806d0012 0x1ec401e80650286 0x217c371800707c6 0xc07e83f50972) (w 0x7ca001c001000a 0x29540428b0d0186 0xddc07081590a26 0x3f400080031682)))))) (q (w 0x1b41944001800a 0x58c34a851308ee 0x1c741968bc8800f 0xc000814902ce) (w 0x56c19e80068013 0xddc00280e101fa 0x2d0445f841b0002 0x90006)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h32 h55 h57 h59 h60 h61 h79 h95 h96 h97 h109 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2499726 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4127 u109 109) u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2047,Z3462⟩,⟨(R u15 Z318 15),Z1288,Z2333,Z3719⟩,⟨(R u15 Z620 15),Z1535,Z2653,Z3898⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4010⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,(R u57 Z2083 57),Z3540⟩,⟨Z382,Z1349,(R Z2378 u109 109),Z3762⟩,⟨Z679,(R u32 (R Z1630 u31 31) 32),(R Z2749 u119 119),Z3922⟩,⟨Z936,(R u34 Z1917 34),(R (R u124 Z3123 124) u128 128),(R Z4034 u91 91)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1190 32),Z2185,Z3591⟩,⟨(R u65 Z449 65),(R (R Z1441 u91 91) u96 96),Z2459,Z3809⟩,⟨(R (R u15 Z747 15) u31 31),Z1752,Z2783,Z3945⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),(R (R Z3226 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z239 65),(R Z1230 u96 96),(R u124 Z2266 124),Z3641⟩,⟨(R u15 Z531 15),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u32 Z796 32),(R u34 Z1802 34),(R Z2884 u55 55),Z3985⟩,⟨Z1051,Z2020,Z3325,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4133,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2054,Z3467⟩,⟨Z329,(R u18 Z1299 18),Z2341,Z3726⟩,⟨(R u15 Z630 15),(R Z1547 u96 96),(R u124 Z2690 124),Z3902⟩,⟨(R u82 Z907 82),Z1874,(R Z2991 u60 60),Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4157 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3553⟩,⟨Z400,(R (R Z1364 u31 31) u59 59),(R u63 Z2388 63),Z3787⟩,⟨Z703,(R u34 (R u1 Z1668 1) 34),Z2753,(R Z3929 u107 107)⟩,⟨(R (R Z965 u91 91) u115 115),(R u98 Z1937 98),Z3196,(R (R Z4040 u91 91) u109 109)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1199 32),(R Z2196 u59 59),Z3596⟩,⟨Z501,Z1455,Z2476,Z3817⟩,⟨Z777,Z1765,Z2794,(R Z3951 u109 109)⟩,⟨Z1021,(R (R Z2005 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4061⟩⟩,⟨⟨(R Z295 u66 66),Z1235,(R Z2271 u107 107),Z3665⟩,⟨Z593,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z818,(R u98 Z1827 98),Z2904,(R Z3995 u107 107)⟩,⟨Z1063,Z2028,Z3333,Z4113⟩⟩⟩,⟨⟨⟨⟨Z88,Z4137,Z88,Z88⟩,(R u82 Z1115 82),Z2059,Z3493⟩,⟨Z336,(R u82 Z1323 82),Z2367,Z3737⟩,⟨(R u15 Z634 15),(R u32 Z1620 32),Z2700,Z3909⟩,⟨(R u82 Z914 82),Z1894,(R Z3016 u121 121),(R Z4024 u109 109)⟩⟩,⟨⟨(R Z165 u2 2),(R Z1176 u95 95),(R u34 Z2131 34),Z3574⟩,⟨Z404,(R u32 Z1395 32),(R u63 Z2396 63),Z3794⟩,⟨Z718,(R u98 Z1736 98),Z2761,(R Z3934 u115 115)⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),(R Z3200 u61 61),(R (R Z4044 u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z1211,Z2228,Z3615⟩,⟨(R u15 Z518 15),(R (R Z1471 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3835⟩,⟨(R u32 (R u15 Z783 15) 32),Z1779,Z2804,(R Z3955 u115 115)⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),(R u63 Z3272 63),Z4085⟩⟩,⟨⟨Z307,(R u57 Z1245 57),(R Z2297 u61 61),Z3684⟩,⟨Z612,(R u32 Z1513 32),Z2597,Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3999⟩,⟨Z1071,Z2039,Z3341,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u57 Z2074 57),Z3505⟩,⟨(R Z348 u79 79),(R u82 Z1332 82),Z2371,Z3749⟩,⟨Z650,(R u32 Z1625 32),(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨Z924,(R u34 Z1906 34),(R u124 (R u123 Z3106 123) 124),(R Z4028 u115 115)⟩⟩,⟨⟨Z184,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3579⟩,⟨(R u1 Z420 1),(R u32 Z1411 32),(R u63 (R u15 Z2402 15) 63),Z3803⟩,⟨Z723,(R u98 Z1742 98),Z2778,Z3941⟩,⟨(R u18 Z985 18),Z1965,Z3222,Z4053⟩⟩,⟨⟨(R u65 Z232 65),Z1218,(R Z2247 u60 60),Z3632⟩,⟨(R u15 Z525 15),(R (R Z1495 u95 95) u125 125),(R u57 Z2499 57),Z3842⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R (R Z1798 u97 97) u107 107) u115 115),Z2875,Z3981⟩,⟨Z1043,Z2014,Z3318,(R Z4103 u107 107)⟩⟩,⟨⟨(R u15 Z314 15),(R u57 Z1254 57),Z2329,Z3691⟩,⟨Z616,Z1525,(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,(R u57 Z2932 57),(R Z4006 u115 115)⟩,⟨Z1076,Z2043,Z3445,(R Z4123 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4128 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),Z2051,Z3463⟩,⟨Z319,(R u18 Z1290 18),Z2335,Z3721⟩,⟨(R u15 Z621 15),Z1536,Z2654,Z3899⟩,⟨(R u82 Z901 82),Z1867,Z2965,Z4015⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u31 31) u55 55),Z2086,Z3542⟩,⟨Z383,Z1355,(R Z2379 u109 109),Z3763⟩,⟨Z695,(R u32 (R Z1631 u31 31) 32),(R (R Z2750 u119 119) u125 125),(R Z3923 u91 91)⟩,⟨Z937,(R u34 Z1922 34),Z3177,(R Z4036 u91 91)⟩⟩,⟨⟨Z194,(R u32 Z1191 32),(R Z2191 u59 59),Z3593⟩,⟨Z486,Z1447,Z2460,Z3810⟩,⟨(R (R u15 Z748 15) u31 31),Z1754,Z2787,Z3947⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),(R (R Z3227 u125 125) u128 128),Z4058⟩⟩,⟨⟨Z275,(R Z1232 u96 96),Z2267,Z3644⟩,⟨Z532,Z1500,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R u32 Z797 32),(R u34 Z1810 34),Z2897,Z3986⟩,⟨Z1053,Z2021,Z3327,(R Z4108 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),Z2055,Z3488⟩,⟨Z330,(R u18 Z1303 18),Z2343,Z3730⟩,⟨(R u15 Z631 15),(R u32 Z1617 32),(R u124 Z2691 124),Z3906⟩,⟨(R u82 Z909 82),Z1875,(R u124 Z3003 124),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1156,(R u34 Z2122 34),Z3559⟩,⟨Z401,(R (R Z1366 u31 31) u59 59),(R u63 Z2390 63),Z3789⟩,⟨Z704,(R u34 (R u1 Z1669 1) 34),Z2755,(R Z3930 u109 109)⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1942 98),Z3197,(R Z4041 u91 91)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1200 32),Z2223,Z3602⟩,⟨Z512,Z1464,Z2479,Z3823⟩,⟨(R u15 Z778 15),Z1766,Z2795,Z3952⟩,⟨Z1023,(R Z2006 u111 111),(R u63 Z3266 63),Z4064⟩⟩,⟨⟨(R Z298 u66 66),Z1236,Z2283,Z3670⟩,⟨Z594,(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z821,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),(R Z3996 u107 107)⟩,⟨Z1064,Z2031,Z3335,(R (R Z4114 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4140,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),Z2065,Z3495⟩,⟨Z342,(R u82 Z1325 82),Z2368,Z3738⟩,⟨Z637,(R u32 Z1622 32),Z2706,Z3911⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1900 u97 97) u109 109),(R u124 (R u123 Z3099 123) 124),Z4025⟩⟩,⟨⟨Z172,(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3575⟩,⟨Z405,(R u32 Z1399 32),(R u63 (R u15 Z2398 15) 63),Z3797⟩,⟨Z719,(R u98 Z1737 98),Z2762,Z3935⟩,⟨(R u18 Z974 18),(R u98 Z1950 98),(R Z3201 u61 61),(R Z4045 u91 91)⟩⟩,⟨⟨(R u65 Z221 65),Z1212,Z2230,Z3618⟩,⟨(R u15 Z519 15),(R (R Z1473 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3837⟩,⟨(R u15 Z784 15),(R (R (R Z1793 u97 97) u107 107) u115 115),Z2805,Z3956⟩,⟨Z1037,(R (R Z2010 u111 111) u119 119),(R u63 (R u32 Z3273 32) 63),Z4088⟩⟩,⟨⟨(R u15 Z308 15),Z1247,(R Z2299 u61 61),Z3686⟩,⟨Z613,(R u32 Z1514 32),Z2598,Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R Z2911 u128 128),Z4000⟩,⟨Z1072,Z2040,Z3357,(R (R Z4118 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4144,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,(R u57 Z2076 57),Z3517⟩,⟨Z363,Z1337,Z2374,Z3756⟩,⟨Z652,(R u32 (R Z1627 u31 31) 32),Z2736,Z3917⟩,⟨Z926,(R u34 Z1910 34),(R u124 Z3111 124),Z4029⟩⟩,⟨⟨Z185,Z1182,(R u98 Z2161 98),Z3582⟩,⟨(R u1 Z421 1),(R Z1418 u60 60),Z2435,Z3805⟩,⟨(R u15 Z725 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2779,Z3942⟩,⟨(R u82 Z997 82),Z1971,Z3223,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),Z1224,(R u124 Z2261 124),Z3633⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),Z2511,Z3847⟩,⟨(R u32 Z789 32),Z1799,(R Z2880 u55 55),Z3982⟩,⟨Z1044,Z2016,Z3319,(R Z4104 u109 109)⟩⟩,⟨⟨(R u15 Z315 15),Z1256,Z2330,Z3704⟩,⟨Z617,Z1532,(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4007⟩,⟨(R u18 Z1077 18),Z2044,Z3447,(R Z4124 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4129 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2052,Z3464⟩,⟨(R u15 Z320 15),(R u18 Z1293 18),Z2337,Z3722⟩,⟨(R u15 Z622 15),Z1545,(R Z2671 u60 60),Z3900⟩,⟨(R u82 Z902 82),Z1868,(R u57 Z2971 57),Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4153 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3543⟩,⟨Z387,(R Z1362 u31 31),(R Z2380 u109 109),Z3764⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3924⟩,⟨Z940,(R u98 Z1932 98),Z3194,(R Z4038 u91 91)⟩⟩,⟨⟨(R u1 Z195 1),(R u32 Z1196 32),(R Z2193 u59 59),Z3594⟩,⟨Z497,Z1452,Z2472,Z3813⟩,⟨(R (R u15 Z749 15) u31 31),Z1763,Z2788,Z3949⟩,⟨(R u82 Z1009 82),Z1988,(R Z3229 u128 128),(R Z4059 u115 115)⟩⟩,⟨⟨Z287,(R Z1233 u96 96),(R u124 Z2268 124),Z3651⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z814,(R u34 Z1811 34),Z2898,Z3993⟩,⟨Z1057,Z2025,Z3328,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4135 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),Z2056,Z3489⟩,⟨Z332,(R u82 Z1316 82),Z2345,Z3733⟩,⟨(R u15 Z632 15),(R u32 Z1618 32),(R u124 Z2693 124),(R Z3907 u107 107)⟩,⟨(R u82 Z910 82),Z1877,(R u124 Z3004 124),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4161,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1158,(R u34 Z2125 34),Z3560⟩,⟨Z402,(R (R Z1367 u31 31) u59 59),(R u63 (R u15 Z2392 15) 63),Z3791⟩,⟨Z705,(R u34 (R Z1729 u2 2) 34),Z2756,Z3931⟩,⟨Z970,(R u98 Z1943 98),(R Z3198 u61 61),(R Z4042 u91 91)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1202 32),Z2224,Z3613⟩,⟨(R u15 Z513 15),(R (R Z1469 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3826⟩,⟨(R u32 (R u15 Z780 15) 32),Z1768,Z2799,Z3953⟩,⟨Z1025,(R Z2007 u119 119),(R u63 Z3267 63),(R Z4081 u107 107)⟩⟩,⟨⟨Z300,(R u57 Z1239 57),Z2285,Z3682⟩,⟨Z598,Z1510,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),(R Z3997 u109 109)⟩,⟨Z1069,Z2032,Z3337,(R Z4115 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4141 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),(R u57 Z2067 57),Z3496⟩,⟨Z345,(R u82 Z1329 82),Z2369,Z3739⟩,⟨Z638,(R u32 Z1623 32),(R (R Z2721 u55 55) u61 61),(R Z3912 u115 115)⟩,⟨Z917,(R (R Z1903 u97 97) u109 109),(R u124 (R u123 Z3100 123) 124),Z4026⟩⟩,⟨⟨Z175,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3577⟩,⟨Z406,(R u32 Z1400 32),(R u63 Z2399 63),Z3799⟩,⟨Z720,(R u98 Z1739 98),Z2769,Z3936⟩,⟨(R u18 Z981 18),Z1958,Z3220,(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1214,Z2236,Z3619⟩,⟨Z522,Z1481,(R Z2487 u128 128),Z3839⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R Z1795 u97 97) u115 115),Z2859,Z3957⟩,⟨Z1038,Z2011,(R u63 (R u32 Z3274 32) 63),(R Z4091 u115 115)⟩⟩,⟨⟨(R u15 Z309 15),(R u57 Z1248 57),(R Z2300 u61 61),Z3688⟩,⟨Z614,(R u32 Z1515 32),Z2604,Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R u57 Z2921 57),Z4002⟩,⟨Z1074,Z2041,Z3385,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4145,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1132,Z2077,Z3521⟩,⟨Z379,Z1343,Z2375,Z3758⟩,⟨(R (R Z666 u79 79) u109 109),(R u32 (R Z1628 u31 31) 32),(R (R Z2747 u119 119) u125 125),Z3918⟩,⟨Z934,(R u34 Z1911 34),(R u124 Z3112 124),Z4030⟩⟩,⟨⟨(R Z188 u66 66),(R u32 Z1184 32),Z2166,Z3586⟩,⟨(R u1 Z423 1),(R u124 Z1436 124),Z2446,Z3806⟩,⟨(R u15 Z735 15),Z1746,Z2781,Z3943⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),(R (R Z3224 u125 125) u128 128),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),Z1227,Z2262,Z3635⟩,⟨(R u15 Z529 15),(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3848⟩,⟨(R u32 Z793 32),(R u34 Z1800 34),(R Z2881 u55 55),(R Z3983 u91 91)⟩,⟨Z1046,Z2017,Z3321,Z4105⟩⟩,⟨⟨Z316,Z1267,Z2331,Z3716⟩,⟨Z618,Z1533,(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4008⟩,⟨(R u18 Z1081 18),Z2045,Z3456,(R Z4125 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2053,Z3465⟩,⟨Z323,(R u18 Z1297 18),Z2339,Z3724⟩,⟨Z628,Z1546,(R Z2673 u60 60),(R Z3901 u91 91)⟩,⟨(R u82 Z906 82),Z1872,(R u57 Z2972 57),(R Z4017 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4154 u115 115),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1154 u31 31) u55 55),Z2117,Z3546⟩,⟨Z389,(R (R Z1363 u31 31) u59 59),(R u63 Z2385 63),Z3765⟩,⟨Z702,(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3928⟩,⟨Z949,(R u98 Z1936 98),Z3195,(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1197 32),(R Z2195 u59 59),Z3595⟩,⟨Z498,Z1453,Z2474,Z3816⟩,⟨(R (R u15 Z750 15) u31 31),Z1764,Z2793,(R Z3950 u107 107)⟩,⟨(R u82 Z1012 82),Z1997,(R u63 Z3235 63),Z4060⟩⟩,⟨⟨Z288,(R Z1234 u96 96),(R u124 Z2269 124),Z3661⟩,⟨Z565,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z816,(R u98 Z1826 98),Z2901,Z3994⟩,⟨Z1058,Z2026,Z3331,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4136,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1113 82),Z2057,Z3491⟩,⟨Z333,(R u82 Z1319 82),Z2354,Z3735⟩,⟨(R u15 Z633 15),(R u32 Z1619 32),(R Z2696 u115 115),(R Z3908 u109 109)⟩,⟨(R u82 Z912 82),Z1881,(R u124 Z3007 124),(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z139,Z4164,Z139,Z139⟩,Z1167,(R u34 Z2128 34),Z3572⟩,⟨Z403,Z1394,(R u63 Z2394 63),Z3793⟩,⟨Z706,(R u98 Z1735 98),Z2757,Z3933⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R Z3199 u61 61),(R Z4043 u91 91)⟩⟩,⟨⟨(R u1 Z212 1),Z1205,Z2227,Z3614⟩,⟨Z516,(R (R Z1470 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3830⟩,⟨(R u15 Z782 15),Z1769,Z2802,Z3954⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),(R u63 (R u32 Z3268 32) 63),(R Z4083 u109 109)⟩⟩,⟨⟨(R u15 Z302 15),(R u57 Z1242 57),Z2294,Z3683⟩,⟨Z606,(R u32 Z1512 32),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1836 98),(R (R Z2909 u119 119) u128 128),(R Z3998 u109 109)⟩,⟨Z1070,Z2034,Z3339,(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4142 u115 115),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,(R u57 Z2070 57),Z3498⟩,⟨(R Z347 u79 79),(R u82 Z1331 82),Z2370,Z3741⟩,⟨Z643,(R u32 Z1624 32),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z922,Z1905,(R u124 (R u123 Z3105 123) 124),Z4027⟩⟩,⟨⟨Z176,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3578⟩,⟨(R u1 Z417 1),(R u32 Z1406 32),(R u63 (R u15 Z2401 15) 63),Z3800⟩,⟨Z721,(R u98 Z1740 98),Z2776,Z3939⟩,⟨(R u18 Z983 18),Z1962,Z3221,(R Z4049 u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1215,Z2241,Z3620⟩,⟨(R u15 Z524 15),(R Z1494 u95 95),Z2488,Z3840⟩,⟨(R u15 Z786 15),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2872,Z3960⟩,⟨Z1039,Z2013,Z3317,Z4095⟩⟩,⟨⟨Z310,(R u57 Z1251 57),(R Z2302 u61 61),Z3690⟩,⟨Z615,(R u32 Z1516 32),(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R u57 Z2922 57),(R Z4005 u115 115)⟩,⟨Z1075,Z2042,Z3392,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,(R u57 Z2080 57),Z3524⟩,⟨Z380,Z1344,(R Z2377 u109 109),Z3759⟩,⟨Z671,(R u32 (R Z1629 u31 31) 32),(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨Z935,(R u34 Z1916 34),(R u124 Z3113 124),Z4033⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1187 32),Z2174,Z3589⟩,⟨(R u1 Z424 1),(R u124 Z1440 124),Z2458,Z3808⟩,⟨(R u15 Z737 15),Z1751,Z2782,(R Z3944 u91 91)⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),(R (R Z3225 u125 125) u128 128),Z4056⟩⟩,⟨⟨(R u65 Z238 65),(R Z1229 u96 96),(R u124 Z2265 124),Z3639⟩,⟨(R u15 Z530 15),(R Z1498 u125 125),Z2541,Z3849⟩,⟨(R u32 Z794 32),(R u34 Z1801 34),(R Z2883 u55 55),(R Z3984 u91 91)⟩,⟨Z1048,Z2019,Z3323,Z4106⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1285 u91 91) u121 121),Z2332,Z3718⟩,⟨(R u15 Z619 15),Z1534,Z2647,Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4009⟩,⟨(R u18 Z1083 18),Z2046,Z3460,(R Z4126 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
