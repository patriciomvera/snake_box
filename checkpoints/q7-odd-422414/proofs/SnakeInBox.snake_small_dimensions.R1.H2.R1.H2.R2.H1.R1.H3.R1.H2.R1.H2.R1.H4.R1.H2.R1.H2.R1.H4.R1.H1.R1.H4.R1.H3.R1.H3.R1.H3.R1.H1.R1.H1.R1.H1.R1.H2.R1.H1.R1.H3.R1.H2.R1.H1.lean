import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4228341815) (lf 1639378441399517260) (lf 117660227125306)) (node (lf 10403094675) (lf 114912858300559) (lf 14020102025498824900700) (lf 10403094675)) (node (lf 53328528777241) (lf 12617996333166656798742) (lf 3440955) (lf 53328528777241)) (node (lf 62125695688721) (lf 106390194929471084095537184) (lf 3441021) (lf 62125695688721))) (node (node (lf 13356032135) (lf 118211393167559) (lf 132506789224625) (lf 1753174)) (node (lf 47832446984211) (lf 62128917192721) (lf 210015311609918) (lf 47832446984211)) (node (lf 126455515504774) (lf 66526963769429) (lf 3490127) (lf 126455515504774)) (node (lf 12483715218) (lf 1612345848116297766) (lf 123154966773776) (lf 12483715218))) (node (node (lf 11476885643) (lf 14564335817) (lf 68727597867093) (lf 128658296356966)) (node (lf 84628054252200188107210760) (lf 8855378520966094717072) (lf 3350935) (lf 84628054252200188107210760)) (node (lf 15772115115) (lf 123709622493337) (lf 3457383) (lf 15772115115)) (node (lf 66524279136309) (lf 62129454243913) (lf 136349643374616) (lf 66524279136309))) (node (node (lf 11745222791) (lf 7315529805) (lf 13872528070710125068344) (lf 11745222791)) (node (lf 837755303000948874) (lf 14832804051) (lf 3162411) (lf 837755303000948874)) (node (lf 25841409253391) (lf 139103322218709) (lf 3359091) (lf 25841409253391)) (node (lf 846779546229620890) (lf 1630362445917470794) (lf 123156980039726) (lf 846779546229620890)))) (node (node (node (lf 9799024774) (lf 12617973936) (lf 16175177963) (lf 128655343566906)) (node (lf 12013756563) (lf 936862535504150670) (lf 139105067245789) (lf 12013756563)) (node (lf 1368103) (lf 1108004270019068102) (lf 3350935) (lf 1368103)) (node (lf 1450129) (lf 123709890961617) (lf 3408255) (lf 1450129))) (node (node (lf 40133852274697) (lf 127008023109831) (lf 132506722107568) (lf 138552827412566)) (node (lf 10268893319) (lf 123709085573321) (lf 8658067569) (lf 10268893319)) (node (lf 7046832169) (lf 66526963769369) (lf 3490135) (lf 7046832169)) (node (lf 11437260579666835947558) (lf 135805324288199) (lf 136349106503696) (lf 11437260579666835947558))) (node (node (lf 9731940491) (lf 14564270217) (lf 16645005524) (lf 131957099724906)) (node (lf 972861642219094152) (lf 5704933395) (lf 3547567) (lf 972861642219094152)) (node (lf 129205167022219) (lf 136904298930329) (lf 3391851) (lf 129205167022219)) (node (lf 12416639129) (lf 13282160193960348811304) (lf 113260167282716) (lf 12416639129))) (node (node (lf 44533509398543) (lf 15906480331) (lf 136905775325369) (lf 44533509398543)) (node (lf 121508719730837) (lf 14564368533) (lf 3457327) (lf 121508719730837)) (node (lf 11142112669538808283150) (lf 139103322218653) (lf 3375481) (lf 11142112669538808283150)) (node (lf 1126002723126591642) (lf 138004481728715) (lf 136351119769646) (lf 1126002723126591642)))) (node (node (node (lf 9597689991) (lf 178126521466952) (lf 16175177933) (lf 117661569302606)) (node (lf 46731190542357) (lf 113813011087502) (lf 1139548161054703836) (lf 46731190542357)) (node (lf 56628540203047) (lf 1108003719927611542) (lf 3227973) (lf 56628540203047)) (node (lf 32439284441139) (lf 15101264080) (lf 3539327) (lf 32439284441139))) (node (node (lf 1138699) (lf 1035941177416278150) (lf 203417436438578) (lf 1966192)) (node (lf 14429642899) (lf 132506252353741) (lf 8657969249) (lf 14429642899)) (node (lf 32438747488267) (lf 119311441764505) (lf 3440993) (lf 32438747488267)) (node (lf 135802102669491) (lf 1108013067185963206) (lf 102264782405656) (lf 135802102669491))) (node (node (lf 25839664226311) (lf 129206509478091) (lf 16712130743) (lf 138554572243056)) (node (lf 1269787) (lf 14228807826) (lf 3277079) (lf 1269787)) (node (lf 1548465) (lf 9150593986187843141784) (lf 3309933) (lf 1548465)) (node (lf 1531963) (lf 136904835915977) (lf 126454307012636) (lf 1531963))) (node (node (lf 114910844559497) (lf 14832738445) (lf 1121531563521802424) (lf 114910844559497)) (node (lf 990895282651873420) (lf 9003002018649834406036) (lf 3359031) (lf 990895282651873420)) (node (lf 792729753094504590) (lf 1135030266232471708) (lf 3473785) (lf 792729753094504590)) (node (lf 1423171021246464028) (lf 1062978719843958954) (lf 117659958689846) (lf 1423171021246464028)))) (node (node (node (lf 11208351879) (lf 14228750536) (lf 13577380161132188991536) (lf 128656685744206)) (node (lf 1237015) (lf 53331750412305) (lf 1139544861982818492) (lf 1237015)) (node (lf 127005338427527) (lf 66526963769431) (lf 3211591) (lf 127005338427527)) (node (lf 3691405331) (lf 1884387) (lf 102264245534736) (lf 3691405331))) (node (node (lf 10403029131) (lf 14027399367) (lf 8121131093) (lf 128657893703776)) (node (lf 118209782145159) (lf 123709085524113) (lf 3219847) (lf 118209782145159)) (node (lf 12550791339) (lf 136903762043081) (lf 3309923) (lf 12550791339)) (node (lf 1107986675685277846) (lf 1108013067185733798) (lf 123155503644696) (lf 1107986675685277846))) (node (node (lf 11745239183) (lf 128656552321162) (lf 2039929) (lf 11745239183)) (node (lf 12550643867) (lf 5704933397) (lf 3178789) (lf 12550643867)) (node (lf 1941693) (lf 68725987057741) (lf 3457393) (lf 1941693)) (node (lf 11584834533905444192282) (lf 136355080093896) (lf 138548935098396) (lf 11584834533905444192282))) (node (node (lf 936845489248256136) (lf 12322848423588720623630) (lf 16846250171) (lf 936845489248256136)) (node (lf 1261710) (lf 48934106488855) (lf 3506487) (lf 1261710)) (node (lf 96218677297294) (lf 6510338127) (lf 3219847) (lf 96218677297294)) (node (lf 16980091067) (lf 68727060930667) (lf 131953610063926) (lf 16980091067))))) (node (node (node (node (lf 1138823) (lf 4228341807) (lf 1639378441600868428) (lf 1523770)) (node (lf 10403111059) (lf 114912858267791) (lf 14020102025498824900668) (lf 10403111059)) (node (lf 53328528777233) (lf 119311441649815) (lf 3473723) (lf 53328528777233)) (node (lf 1450159) (lf 106390194929471084095471648) (lf 3539325) (lf 1450159))) (node (node (lf 7305658333200028598407) (lf 127007486189767) (lf 132506990739664) (lf 123159664394326)) (node (lf 10256777027746147745798) (lf 101553901350691461298487368) (lf 2056439) (lf 10256777027746147745798)) (node (lf 126456052375686) (lf 53332287332377) (lf 3211601) (lf 126456052375686)) (node (lf 4094107701) (lf 1612345848116068390) (lf 126453501706256) (lf 4094107701))) (node (node (lf 13624369291) (lf 15638077641) (lf 68727597867061) (lf 131956831289446)) (node (lf 84628054252200188107194376) (lf 8855446076609906966672) (lf 3416479) (lf 84628054252200188107194376)) (node (lf 15771984011) (lf 136903762026649) (lf 3506535) (lf 15771984011)) (node (lf 66524279136297) (lf 62129454243881) (lf 138548666662936) (lf 66524279136297))) (node (node (lf 13892706439) (lf 7315628109) (lf 13872528070709319761976) (lf 13892706439)) (node (lf 51129237020685) (lf 16443416787) (lf 3359023) (lf 51129237020685)) (node (lf 11142112670088899674150) (lf 123709890928797) (lf 3391859) (lf 11142112670088899674150)) (node (lf 1126003273486450858) (lf 1630362445917470762) (lf 126455514972206) (lf 1126003273486450858)))) (node (node (node (lf 1543626759) (lf 1540280) (lf 139104127639757) (lf 131953878499386)) (node (lf 14161240211) (lf 936862535504150670) (lf 139105067049149) (lf 14161240211)) (node (lf 30239724216359) (lf 972895731106496662) (lf 3547567) (lf 30239724216359)) (node (lf 1974449) (lf 123709823844560) (lf 3441023) (lf 1974449))) (node (node (lf 109960827576454) (lf 118211393151111) (lf 7852417075) (lf 1835104)) (node (lf 12282175639) (lf 132505178595529) (lf 8658067553) (lf 12282175639)) (node (lf 7046897705) (lf 66526426767385) (lf 3318163) (lf 7046897705)) (node (lf 11437260579666835947542) (lf 128108608413863) (lf 138548129792016) (lf 11437260579666835947542))) (node (node (lf 112710479093899) (lf 8560262142083443769480) (lf 16913440980) (lf 136355146301546)) (node (lf 972878684850667668) (lf 5839151123) (lf 3383707) (lf 972878684850667668)) (node (lf 1450155) (lf 136903761928345) (lf 3457387) (lf 1450155)) (node (lf 16711622839) (lf 13282196222757367775272) (lf 117658213859356) (lf 16711622839))) (node (node (lf 82209907429036952849072140) (lf 14832771277) (lf 136905641107641) (lf 82209907429036952849072140)) (node (lf 846763051944411276) (lf 16443482325) (lf 3506479) (lf 846763051944411276)) (node (lf 97318524510375) (lf 139103053717661) (lf 3408249) (lf 97318524510375)) (node (lf 1548349) (lf 138004481728683) (lf 138550143057966) (lf 1548349)))) (node (node (node (lf 10134560903) (lf 1679561) (lf 1974385) (lf 1687630)) (node (lf 85772108734610) (lf 1712209) (lf 1139548161054703804) (lf 85772108734610)) (node (lf 10847144912192706764806) (lf 1777753) (lf 3293509) (lf 10847144912192706764806)) (node (lf 3691421747) (lf 1859683) (lf 83572547584016) (lf 3691421747))) (node (node (lf 5033287691) (lf 1035945575462789254) (lf 203416228479026) (lf 2031736)) (node (lf 12282159239) (lf 123709085556881) (lf 3162371) (lf 12282159239)) (node (lf 58827831894059) (lf 123709622509769) (lf 3473761) (lf 58827831894059)) (node (lf 101717107859607) (lf 1108013067185963174) (lf 113259898847256) (lf 101717107859607))) (node (node (lf 43433863553039) (lf 113813212455051) (lf 16577781975) (lf 138555109113976)) (node (lf 32437539397643) (lf 14363025554) (lf 3375385) (lf 32437539397643)) (node (lf 1450125) (lf 1810525) (lf 3375473) (lf 1450125)) (node (lf 11584834534455804051498) (lf 136905372803273) (lf 128653330300956) (lf 11584834534455804051498))) (node (node (lf 792713258540826760) (lf 8707854109071898132620) (lf 1121531562716496056) (lf 792713258540826760)) (node (lf 990895282651824268) (lf 1761367) (lf 3408183) (lf 990895282651824268)) (node (lf 96768768688294) (lf 1135030266232406172) (lf 3506553) (lf 96768768688294)) (node (lf 1548475) (lf 1126029664986939562) (lf 1490998) (lf 1548475)))) (node (node (node (lf 13355835527) (lf 1630279) (lf 13577380161132188794928) (lf 131955220676686)) (node (lf 30238247673875) (lf 62127843434513) (lf 1056863) (lf 30238247673875)) (node (lf 127005875298439) (lf 53332287348761) (lf 3260743) (lf 127005875298439)) (node (lf 11289668611578937106450) (lf 1917155) (lf 113259361976336) (lf 11289668611578937106450))) (node (node (lf 10403045515) (lf 14564270279) (lf 8121131061) (lf 131956428636256)) (node (lf 7896026202252887867526) (lf 132505178546321) (lf 3285391) (lf 7896026202252887867526)) (node (lf 11745452171) (lf 119311441666201) (lf 3342691) (lf 11745452171)) (node (lf 1107986675685179542) (lf 1108012517094375590) (lf 126454038577176) (lf 1107986675685179542))) (node (node (lf 13892722831) (lf 1679437) (lf 66528306077753) (lf 13892722831)) (node (lf 102814874558611) (lf 6241853525) (lf 3326245) (lf 102814874558611)) (node (lf 1433647) (lf 68725987057693) (lf 3482023) (lf 1433647)) (node (lf 103916399583387) (lf 136355549880520) (lf 100067235512366) (lf 103916399583387))) (node (node (lf 936845489248239752) (lf 12322848423588720590862) (lf 138555311341754) (lf 936845489248239752)) (node (lf 1228942) (lf 52232641470535) (lf 3522871) (lf 1228942)) (node (lf 1450033) (lf 6376054863) (lf 3375485) (lf 1450033)) (node (lf 1548445) (lf 62129722712141) (lf 136351656640566) (lf 1548445))))) (node (node (node (node (lf 1204359) (lf 4228309039) (lf 139104396091627) (lf 123157785346106)) (node (lf 12013723795) (lf 113813078204559) (lf 14020102025498824769596) (lf 12013723795)) (node (lf 53328528744465) (lf 118211661586583) (lf 3522875) (lf 53328528744465)) (node (lf 11879702673) (lf 106390194929471083827036192) (lf 3359103) (lf 11879702673))) (node (node (lf 13745036271623) (lf 127008023060679) (lf 132506990739632) (lf 131955757547606)) (node (lf 10268893331) (lf 123709085573325) (lf 2048246) (lf 10268893331)) (node (lf 3825541159) (lf 66526426865689) (lf 3162451) (lf 3825541159)) (node (lf 1499191) (lf 1612345298024710182) (lf 128652524994576) (lf 1499191))) (node (node (lf 13624500363) (lf 14027399305) (lf 139104933028053) (lf 136354877866086)) (node (lf 119309428007049) (lf 8855446076609906933904) (lf 3449251) (lf 119309428007049)) (node (lf 129205167055019) (lf 136904298930377) (lf 3309929) (lf 129205167055019)) (node (lf 66524279136281) (lf 66528037642313) (lf 100066027552796) (lf 66524279136281))) (node (node (lf 13892968591) (lf 14027432139) (lf 136905775554745) (lf 13892968591)) (node (lf 103914386186389) (lf 14832836821) (lf 3408175) (lf 103914386186389)) (node (lf 11142112670088899674126) (lf 139103322218701) (lf 3424627) (lf 11142112670088899674126)) (node (lf 1126003273486450842) (lf 1630361895557480490) (lf 128654538260526) (lf 1126003273486450842)))) (node (node (node (lf 2617368583) (lf 1540272) (lf 16980484331) (lf 136351925076026)) (node (lf 15944596496403) (lf 114363102478478) (lf 139104664395965) (lf 15944596496403)) (node (lf 56628540153895) (lf 1108004270019068054) (lf 3178821) (lf 56628540153895)) (node (lf 16174686353) (lf 15101296856) (lf 3473791) (lf 16174686353))) (node (node (lf 109961364447366) (lf 127008023044231) (lf 203417436569682) (lf 1884262)) (node (lf 14429659287) (lf 132506252353743) (lf 8658034801) (lf 14429659287)) (node (lf 7046766601) (lf 123709622509781) (lf 3375457) (lf 7046766601)) (node (lf 11437260579666835849238) (lf 127008828350631) (lf 85772107743256) (lf 11437260579666835849238))) (node (node (lf 1171471) (lf 1663051) (lf 16712130791) (lf 138554169589866)) (node (lf 972878684850667656) (lf 1522263958689046546) (lf 3490065) (lf 972878684850667656)) (node (lf 1548459) (lf 9150593986187843240088) (lf 3178861) (lf 1548459)) (node (lf 16711622809) (lf 136905372803303) (lf 1277980) (lf 16711622809))) (node (node (lf 97316511015049) (lf 15906513101) (lf 136904835801273) (lf 97316511015049)) (node (lf 990878240020267148) (lf 14832803989) (lf 3522863) (lf 990878240020267148)) (node (lf 97318524510351) (lf 139103053652125) (lf 3424633) (lf 97318524510351)) (node (lf 68723570860061) (lf 1126029664987136202) (lf 102266795671606) (lf 68723570860061)))) (node (node (node (lf 13355786375) (lf 1745097) (lf 62129454063665) (lf 123159127523406)) (node (lf 116558434312338) (lf 53331750412361) (lf 1139548161054572732) (lf 116558434312338)) (node (lf 100617059360903) (lf 53332287348821) (lf 3342661) (lf 100617059360903)) (node (lf 32439284424723) (lf 7181492323) (lf 85771570872336) (lf 32439284424723))) (node (node (lf 5033517067) (lf 7047028807) (lf 2007157) (lf 2064508)) (node (lf 14429642887) (lf 132505178579089) (lf 3187075) (lf 14429642887)) (node (lf 58827026554891) (lf 136904298930391) (lf 3490145) (lf 58827026554891)) (node (lf 135802102669479) (lf 1044962122311188646) (lf 117657945423896) (lf 135802102669479))) (node (node (lf 9731956875) (lf 129206509461643) (lf 16577781943) (lf 9731956875)) (node (lf 10537361555) (lf 1744981) (lf 3490073) (lf 10537361555)) (node (lf 1941681) (lf 68725987057749) (lf 3408241) (lf 1941681)) (node (lf 11584834534455804051482) (lf 136355549880550) (lf 131951865233436) (lf 11584834534455804051482))) (node (node (lf 936828446616682632) (lf 1695823) (lf 16980599019) (lf 936828446616682632)) (node (lf 10403111055) (lf 52232775721043) (lf 3424567) (lf 10403111055)) (node (lf 96768768688270) (lf 1135028616360984732) (lf 3539321) (lf 96768768688270)) (node (lf 12685107357) (lf 1126029114627145898) (lf 123157516910646) (lf 12685107357)))) (node (node (node (lf 11208417415) (lf 56630687948871) (lf 13577380161131920359472) (lf 136353267253326)) (node (lf 30238247673863) (lf 62128917192781) (lf 1056831) (lf 30238247673863)) (node (lf 100067236438150) (lf 48934106505241) (lf 3359055) (lf 100067236438150)) (node (lf 102816619585683) (lf 1892455) (lf 117657408552976) (lf 102816619585683))) (node (node (lf 11476787339) (lf 15638012103) (lf 8389566549) (lf 136354475212896)) (node (lf 1253401) (lf 132506252353681) (lf 3293443) (lf 1253401)) (node (lf 15772016811) (lf 136903762043033) (lf 3359079) (lf 15772016811)) (node (lf 1107986125593821334) (lf 1908841) (lf 128653061865496) (lf 1107986125593821334))) (node (node (lf 11745222795) (lf 6241755211) (lf 13872528070710125199448) (lf 11745222795)) (node (lf 12550627475) (lf 7852499029) (lf 3162407) (lf 12550627475)) (node (lf 26941189349391) (lf 68725718556701) (lf 3506545) (lf 26941189349391)) (node (lf 138001394393243) (lf 1925227) (lf 102266258800686) (lf 138001394393243))) (node (node (lf 1204243) (lf 12322848423038629232654) (lf 2072701) (lf 1204243)) (node (lf 10335993998) (lf 52232641470487) (lf 3359035) (lf 10335993998)) (node (lf 26941189333009) (lf 1843297) (lf 3391869) (lf 26941189333009)) (node (lf 2072765) (lf 68727060930637) (lf 138550679928886) (lf 2072765))))) (node (node (node (node (lf 1204363) (lf 12685090993) (lf 132507057873101) (lf 126456320278586)) (node (lf 14161207443) (lf 114363102478534) (lf 14020102025498287898684) (lf 14161207443)) (node (lf 19596214312) (lf 135804116066455) (lf 3178813) (lf 19596214312)) (node (lf 16174686383) (lf 106390194929469984315408416) (lf 3383707) (lf 16174686383))) (node (node (lf 22541666230281) (lf 118210990497927) (lf 132506990543024) (lf 136353804124246)) (node (lf 118207768879251) (lf 132505178595533) (lf 8658067577) (lf 118207768879251)) (node (lf 7046766631) (lf 66526963769417) (lf 3424599) (lf 7046766631)) (node (lf 34638441930803) (lf 128108608643239) (lf 131951059927056) (lf 34638441930803))) (node (node (lf 15944059559947) (lf 15638143177) (lf 16913465589) (lf 138553901154406)) (node (lf 828746454143238280) (lf 1728595) (lf 3482023) (lf 828746454143238280)) (node (lf 129204361715851) (lf 123709622395033) (lf 3359083) (lf 129204361715851)) (node (lf 66524279021593) (lf 66528037642281) (lf 102265050841116) (lf 66524279021593))) (node (node (lf 7600842263877932630150) (lf 14832738507) (lf 136905775456473) (lf 7600842263877932630150)) (node (lf 121508719730843) (lf 16443449557) (lf 3440943) (lf 121508719730843)) (node (lf 11142112670088899641358) (lf 123709890863261) (lf 3252619) (lf 11142112670088899641358)) (node (lf 1126003273486385306) (lf 138004616012003) (lf 131953073193006) (lf 1126003273486385306)))) (node (node (node (lf 4764917767) (lf 1507504) (lf 15906726093) (lf 138550948364346)) (node (lf 29139004497941) (lf 114363102445710) (lf 139104127525053) (lf 29139004497941)) (node (lf 30239724199943) (lf 1108004270018969750) (lf 3195205) (lf 30239724199943)) (node (lf 1466419) (lf 15101296848) (lf 3506559) (lf 1466419))) (node (node (lf 109961364504713) (lf 963883583378350214) (lf 203417436569650) (lf 1917034)) (node (lf 12282159251) (lf 123709085573265) (lf 8658034785) (lf 12282159251)) (node (lf 1400875) (lf 136903762043093) (lf 3408225) (lf 1400875)) (node (lf 11437260579116744491030) (lf 135805189808295) (lf 100065759117336) (lf 11437260579116744491030))) (node (node (lf 25839664226315) (lf 58829040082955) (lf 16712130775) (lf 136355548954736)) (node (lf 972878684850651272) (lf 118211795902611) (lf 3522833) (lf 972878684850651272)) (node (lf 1941675) (lf 9150562459341049888920) (lf 3244397) (lf 1941675)) (node (lf 136351858475160) (lf 132506789404873) (lf 123155772080156) (lf 136351858475160))) (node (node (lf 114908697059465) (lf 15906611405) (lf 1121531563521933528) (lf 114908697059465)) (node (lf 990895282651873428) (lf 16443416725) (lf 3162419) (lf 990895282651873428)) (node (lf 97318524477583) (lf 1008927826794610844) (lf 3449251) (lf 97318524477583)) (node (lf 68723570810909) (lf 1126029664987136170) (lf 113261912113206) (lf 68723570810909)))) (node (node (node (lf 10134610055) (lf 1745101) (lf 13577380161132188991568) (lf 126457662455886)) (node (lf 116558702747794) (lf 62128917192783) (lf 1139548160517701820) (lf 116558702747794)) (node (lf 127005875364007) (lf 53332287348809) (lf 3162439) (lf 127005875364007)) (node (lf 3959873587) (lf 194620672491619) (lf 100065222246416) (lf 3959873587))) (node (node (lf 9597722763) (lf 5973352521) (lf 8389599349) (lf 126458870415456)) (node (lf 14429905047) (lf 132506252353737) (lf 3195139) (lf 14429905047)) (node (lf 1342104577880973322) (lf 123709622509721) (lf 3514795) (lf 1342104577880973322)) (node (lf 1107986675685277862) (lf 9076843046387410583718) (lf 1245208) (lf 1107986675685277862))) (node (node (lf 9731956871) (lf 113263389532298) (lf 16577650871) (lf 9731956871)) (node (lf 10537361547) (lf 7852433491) (lf 3522841) (lf 10537361547)) (node (lf 1548429) (lf 53332555767837) (lf 3441009) (lf 1548429)) (node (lf 11584834534455803985946) (lf 131957033582792) (lf 136349911810076) (lf 11584834534455803985946))) (node (node (lf 936845489248256140) (lf 12322848423588720623686) (lf 16980598971) (lf 936845489248256140)) (node (lf 1261718) (lf 52232775720983) (lf 3473719) (lf 1261718)) (node (lf 96768768655502) (lf 6510338135) (lf 3187075) (lf 96768768655502)) (node (lf 16980091067) (lf 1941613) (lf 128655075131446) (lf 16980091067)))) (node (node (node (lf 13355901063) (lf 12027664488512367419398) (lf 132507057660081) (lf 138552290541646)) (node (lf 47832447000599) (lf 62128917192777) (lf 778303) (lf 47832447000599)) (node (lf 126456052433063) (lf 66526426882073) (lf 3457359) (lf 126456052433063)) (node (lf 12215279762) (lf 1612345848116297798) (lf 1179664) (lf 12215279762))) (node (node (lf 13624270987) (lf 13490512009) (lf 8389566517) (lf 138553498501216)) (node (lf 84628054252200188107210772) (lf 8265082710607389065360) (lf 3326211) (lf 84628054252200188107210772)) (node (lf 12550758539) (lf 136904298930389) (lf 3424615) (lf 12550758539)) (node (lf 1515577) (lf 66528037642343) (lf 131951596797976) (lf 1515577))) (node (node (lf 13892706443) (lf 6241787981) (lf 13872528070710125199416) (lf 13892706443)) (node (lf 12550627467) (lf 14564368595) (lf 3211559) (lf 12550627467)) (node (lf 34637770743847) (lf 68725718491165) (lf 3539313) (lf 34637770743847)) (node (lf 138001260109979) (lf 59930565173291) (lf 1425454) (lf 138001260109979))) (node (node (lf 10134659219) (lf 114912858300615) (lf 68727329366109) (lf 10134659219)) (node (lf 18143888220177) (lf 12617996333166656897046) (lf 3391803) (lf 18143888220177)) (node (lf 62125695688745) (lf 106390194929471084095537232) (lf 3416479) (lf 62125695688745)) (node (lf 16980091037) (lf 1639371844329750604) (lf 113262180548666) (lf 16980091037))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19562d081810bc1 0x14f232bc2410431 0x15bc27346598b0e 0x18dc1df863c8cb7) (w 0x16ee19485ba8cbb 0x193c31d83290b7d 0x19142dd86368cbf 0x19862b7856c8b77)) (q (w 0x198e2b6856f0aad 0x199e22f8665883a 0x138a19dc33b0431 0x5942b486698b0e) (w 0x15b42b785308cd7 0x1184337c3850cdb 0x19ce1df845c8ce3 0x19d626585850941))) (q (q (w 0x118233bc5870ad1 0x14b233cc4c50ada 0x161c2c2467b8b0e 0x19fe250852d0cfb) (w 0x19642b44681870a 0x1a162c384fc8d07 0x1a1e32182a10b45 0xe94344c4c70a81)) (q (w 0x19f633e85688d17 0x19dc278468d8942 0x1a3e00b828e8cef 0x154a348c2650cad) (w 0x1a562c286938b0e 0x153a34bc2530431 0x84420085110ace 0x133629b84cc8803)))) (q (q (q (w 0x154a288c11102c5 0x12822a7c1630cd2 0x2a407d45678b1e 0x18ac1bb86208b1f) (w 0x1a6609981648cd3 0x3f2277c57709dd 0xeac1ec469b816e 0x904187469d847a)) (q (w 0x1a4c29e469f8472 0x118c33184188a7b 0x1a4e25383f9077e 0xe42350c3470721) (w 0x114c25246a3855a 0x1a9e05680f68d4b 0x3e2354c0ad01f5 0x2b406446ab80ca))) (q (q (w 0x1942f740c9866e 0x17400446ad8bb6 0x1ac6265857a8d5f 0x147a359c5370a69) (w 0xadc1c8451f8ab6 0x148629b85208d6b 0x131427a46b789d6 0x1aee2bf84fe8d73)) (q (w 0x2235ec6a70cd1 0x1b0606a86bf81ae 0x82c361c151041d 0x84426085148d8b) (w 0xaa410c46c789b6 0xe341c8836506c2 0x1b2e11482868d93 0xe3a2c5c58b0941))))) (q (q (q (q (w 0x8641b286cd854a 0x1b3e36483470682 0x1b461b283610431 0x125c369c1550419) (w 0xcc419d46d583fa 0x1b5e08b81728677 0x1b662ef80650c25 0x184a36dc37b0c41)) (q (w 0x13a236ec00900be 0x17c30a46df898e 0x17c00446e18012 0x1b841bb86110dc7) (w 0xde41bd86228dcb 0x3dc05280ad0dca 0xa9410c46e581f2 0x1ba62c384f08dcf))) (q (q (w 0x6e2375c6770359 0x15bc29346ed88ae 0x1074264855e8a4f 0x13a42ad858c8ddf) (w 0x1bc60b384e98942 0x1bce0e480ab018d 0x59c37ac4c909d9 0x1be609d81748def)) (q (w 0x1bee0fe81830419 0x3e237ec57f0af9 0x1c0606f86ff80be 0x22381c06502e9) (w 0x7f4106470581be 0x41c26084da8e0f 0x136e02e80f88983 0x374384c0a501ed)))) (q (q (q (w 0x1c360a581e28e17 0x1c3e06f80dd0011 0x1c4623c814507e5 0x754389c6bb09e5) (w 0x65c0ea4715835e 0x14762c3851c8e2f 0x18f238cc27b0a5a 0x178238dc4ab094e)) (q (w 0x13d238ec63f0df6 0x6fc238465b8cb6 0x1c860c5820c8e3f 0x12a42df472383fa) (w 0x72436247258b86 0xbb407480968e4f 0xa1c133821881d3 0x1cae1528729871e))) (q (q (w 0xe34396c07f01d1 0x25a397c0cf019a 0x3dc174808101ca 0x82c05586f30e5e) (w 0x45c0bc40978392 0x1bce0a7817281cb 0x1072397c3bf0745 0xe5431c453d8a7a)) (q (w 0xcc4167830c8e63 0x109412183d88663 0x91c2144733884e 0x131c2ac47358482) (w 0x15b421b84608ab3 0x151a2b6c557098a 0x198c23145478b0e 0x4cc0eb4663882e)))))) (q (q (q (q (q (w 0xbcc334473783da 0x15962b785648e73 0x18ec2f086f30849 0xef432e81090222) (w 0x15a4279845f0352 0x15842b184cb0986 0xe5424f849b085e 0x18fc21b86390c6e)) (q (w 0x99412c46f38c7a 0x1cf614782910e77 0x44431d81870bc1 0x13cc22f81a90cba) (w 0x158c26584c30ad2 0x126c21786f30ac2 0x18e431b8395093e 0x1cfe31e863f086e))) (q (q (w 0x8323a0c457039d 0x65c30281f30e1a 0x6fc251873f031e 0x188c22b85f508a6) (w 0x161c2b0470d8e72 0x1ce621b84848b0f 0x8a39fc00501c1 0x44431647438456)) (q (w 0xcec18547458be6 0x15823a3c2850677 0x10bc358c4850d62 0x1d2624d819703da) (w 0x18c38683790db9 0x180c06e80f68e97 0x10dc1ca835b0e92 0x18bc2f9862d0b9a)))) (q (q (q (w 0x2c422984570e1a 0x35407b474d8e96 0x1d2c058874d0e9f 0x1d362b484628e97) (w 0xde4309874b0cd1 0xde4309474b8e1a 0x1d4e05880088ea3 0xefc3314755816a)) (q (w 0x15aa331c49b07f2 0x1d5e22f84810dfa 0x3ec07c80b50e1d 0x10bc0cb86030eb3) (w 0x11842b484cb0ac2 0x1aa42db875b8652 0x17cc3168395086e 0x19a4317845708a6))) (q (q (w 0x1c340df849b0e96 0x6a2386c6330c6a 0x65c09981690cb6 0xbec1d2474b893e) (w 0x131c2b185410866 0x6a427984f70986 0x5340f442fb893e 0x113c334475d83ca)) (q (w 0x1c3c3ae470d8e1a 0x12ca3afc4a300c6 0x426c84b38aee 0x1d8e09a8761820e) (w 0xb64061810103e1 0xd5421e8485085a 0x41c09683c30806 0xf9412782110646))))) (q (q (q (q (w 0x4051813507c6 0x14342a684b709a2 0x12e425d84d90a0e 0x145c28c851b096a) (w 0xe9411a800f043e 0x13d429f81ad0742 0x134c2bd85490ac6 0x139c26584c3098a)) (q (w 0x127c24d84e309ca 0x3e1ca837706f2 0x3c0b3817b041d 0x127c3a581990326) (w 0x3e315804d0e1a 0x65c30c875f0c11 0x63c007863906f2 0x28e1948460801f))) (q (q (w 0xe5422782fb0c45 0x5ec31c839d0de6 0x13d426284e702ce 0x127c026800f0352) (w 0x10ec21f86528187 0x149425a84d9020e 0xe8416b8129059a 0x1f41ca8433085e)) (q (w 0x18c38781e9033e 0x19a4309844f0946 0x13cc2618563034a 0x4bc27b84c70a82) (w 0x30c1bb837902ce 0x13d426284e702d2 0x13424f800f0352 0x5a431781330c06)))) (q (q (q (w 0x6a427a84c509ce 0x3e026849f001e 0x30e31583790db1 0x444061400f801e) (w 0xbdc0d5400f801e 0x130c2b484f308c2 0x126c2b085630996 0x19dc2304129893e)) (q (w 0x10c417e82f50356 0x4a624f849b0252 0x3c33484530c59 0x4b622b85f2801f) (w 0x4cc0b4400f801e 0x3e0078668826b 0x31c06582490055 0x18c02d80090102))) (q (q (w 0xec30985b701ea 0x71431583790e1a 0x1b942db4081801e 0x7c600b80f6818f) (w 0x3c0e28081018e 0x19a42278632801f 0x4b4334400f801e 0x1602007c00f0103)) (q (w 0x1bf42aa40c78cf2 0x13fc2bf84e4825b 0x5e40a58176843f 0x93e0cb81aa846b) (w 0x47c3a18245005d 0x183409985e8805f 0xb363a8862a823f 0x1aa42db81c50eb5))))))) (q (q (q (q (q (q (w 0x10dc22b85f30936 0x18b41ca844f0c66 0x82a16bc4530c5e 0xb5c31542f583d6) (w 0x3e334800f0c6a 0x76216bc2ab0431 0x5a217bc49f032e 0x132428242fb8222)) (q (w 0xd6c0f6848485fb 0x2d407d43238936 0x173406a83778012 0x113c31984370646) (w 0x132c2bd86690c6a 0x16da1e1c04109fa 0x113c0568633038a 0x3f404c81ab0cd2))) (q (q (w 0x13cc0cb849f0786 0x18b21e1c4ff0986 0x13424f86d905f6 0x4bc1bc845307cb) (w 0xf0c27f84c309ca 0x28e0e280a28787 0x1d4a1e1c3c30cd1 0x3e407b803d00c6)) (q (w 0xbdc0688669059a 0x1d621e1c12f0786 0x3f2201c70f00c6 0xf940d6843d8132) (w 0x15a426584e309e2 0x1af42db81c50146 0x5142ef81110806 0x18cc3168603086e)))) (q (q (q (w 0x113c2298635059a 0x127c24d83c30cd2 0x2040978379001e 0xf0e342857a828b) (w 0xb1c2db87470d51 0x15842b584310146 0x15ec2be84cb0986 0x113c31984370936)) (q (w 0xf962018603032e 0x24218c06301f5 0xf9419185cd01aa 0x18cc21b84030c06) (w 0x1d5407b8755089e 0xfbc1fa826904aa 0xb3404084530732 0x128c0a286690c6a))) (q (q (w 0x10c1fa400f801e 0xc8e25181458082 0xafa007c00f0c55 0xafe21284270486) (w 0xf9601e803f07e9 0x65c094c4370251 0x12d61df84628807 0x18ec25cc40507dd)) (q (w 0x59c0b48655025e 0x6a427a84c509ce 0x127c25185e10222 0x10a431844bb801e) (w 0x59c1de83bf02f6 0x13142b484e708c6 0x132627884f50996 0xb3412a875501ed))))) (q (q (q (q (w 0x13fc17b44d18cd2 0x1c3c0cb860489c7 0x19402d80630976 0x17d41cc80fb009a) (w 0x1d54229863708ae 0xb3433484d10086 0x13f60fe820a8977 0x12ee00784bb037e)) (q (w 0x714045833b0b6d 0xa1404086330012 0x19a4227825100c6 0x3ec16684d10086) (w 0x134402186690eaa 0x6a418984c88677 0x180c04581970616 0x1b6438780090222))) (q (q (w 0xa1404086330c5a 0x127c24d80630502 0x13419d8453089e 0x12ec1bc875501f6) (w 0xb3433484d10086 0x12ee38981a88677 0xe62264c44d0731 0x10341f644d188aa)) (q (w 0x128c33484530732 0xbea19dc00f0676 0xb9c22442fb893e 0x92e1de824a89ff) (w 0x5d2282c55b0a95 0x48a283c14d02a2 0x3ea28bc179003a 0x11242484307860e)))) (q (q (q (w 0x85c13382690a33 0xcec00784a304b2 0x3e07c8043089e 0xb3228dc57f0a91) (w 0x19a4183800f0522 0xc1e17e81d2801f 0x19a4292c0b101ed 0x152438786028a93)) (q (w 0x18c36e454b800a 0x3c2a6c2cd04ea 0x374301454b8a96 0x18bc099854a8ab7) (w 0x130c271433b8676 0x18b404082fb09ca 0x3c026854901a2 0x152c19d866908a6))) (q (q (w 0xcee17584968103 0x30c00780810a99 0xab41c5400f801e 0x30e03180088103) (w 0x118a261c0630b1d 0x1ea271c429077a 0x7dc24a45498492 0x12d624d84b4892b)) (q (w 0x8622a5c3f9090d 0xc441868221065a 0x158e11d82308ac3 0xc3a2c0c311061a) (w 0x106a2f0c3330442 0x15bc29f461987f2 0x15be17282188a7f 0x19e6135869f061a)))))) (q (q (q (q (q (w 0x106234fc2e10719 0xf7e0b183a107be 0x96235ec3d90845 0xccc10c46e58086) (w 0x196c0b146f3865a 0xd1410c465b835a 0x1c4e11d82188e1b 0x8623a1c6f30721)) (q (w 0x112c237474785c2 0x1bde37b85748e97 0x6f43a8c08901ed 0x1d6e18f84608eb3) (w 0x154c273854107bd 0x13dc26584c5098e 0xefc0d684f109ea 0x44424f849b038a))) (q (q (w 0x131617082d087bf 0xf7a263c3d708dd 0xaa437344cb8302 0xabc02d828889e3) (w 0x15060ac86d289eb 0x12d2373c0650521 0x1bde24f81110dee 0x6f2276c6ef09d9)) (q (w 0x1d7e04486ef8242 0x14323b2c0af01ee 0x12ce10880010966 0x2440468029004a) (w 0x24607f80bf0182 0x6460c881950ec1 0xefc088853d0741 0x1a7c18641958936)))) (q (q (q (w 0x14f60e7820a8a1b 0x3e234fc2b70431 0xb7c168476780aa 0xc443b5c30f0ed3) (w 0x3ec3b7c01b0edb 0x1dce0028771816a 0x1dd61c8826b0719 0xd3e1098217069e)) (q (w 0xa223bbc6db0c25 0x20c07d42898466 0x41a3bdc0f90ef3 0x9041c646c78d8e) (w 0xb9c248477d871e 0x1246121839085cf 0x18c431783df0c65 0xf7e2ef85b70c5a))) (q (q (w 0xdc61b8821706e5 0x15721b9c2a10709 0x8ec186455d8a6e 0xeb41cc477f8622) (w 0x1e06159838e875b 0x19f6250867d08c1 0x19fc1c04783886e 0x9c0e380c08f0b)) (q (w 0x1e1e2298398838f 0xb23c4c3350619 0x10a200ac015047e 0xd0410c423f879a) (w 0xcfc3864347868e 0xac6158869e8e1b 0x1a7e21481550845 0x1a4410c826d07e1))))) (q (q (q (q (w 0x19bc231478b8482 0xb2337c3bf0652 0x1e3603d80770022 0xa323c7c2290621) (w 0x3ea3c8c0430076 0x157429a479380b6 0xa5614a83848a6b 0x12822aec1ff0415)) (q (w 0x15fc2c447958b12 0x12042bec4a10afa 0x145628a82108aff 0x16162c2867b06fd) (w 0x1642294c5370a51 0x12840ec858985fa 0x13ee28584fa83b3 0x19ee25081ab0b22))) (q (q (w 0x1e5e184801f0619 0x1e66146801b050d 0x6ba3cdc1bf041d 0x8c4184479d89f6) (w 0x1e64119479f8f2e 0xcd426347a1850e 0x1e9634686728f47 0xe7a34ac6950941)) (q (w 0x4b424047a7877e 0xec23d5c4170f53 0xf3423747ad87b6 0x1ec612887a08f5f) (w 0x1e7a289c5130421 0x161425047b3866a 0x1ed638c83848b0b 0x17722c4c5890941)))) (q (q (q (w 0x11412b47b78402 0x7523dcc3ef07da 0xb941c845898b12 0x10923dec38f0f77) (w 0x8a418447bf877a 0x1f0e1e684228f83 0x3dc3e2c03b01f5 0x1ebe22687ae8f8f)) (q (w 0x19ca3c7c4530f1d 0x29c1984673895a 0x28e25780a2814f 0xe32198c4b106e5) (w 0x80438a437386c6 0x1cae109872a8e2b 0x2337c4af0cdd 0x12fc00044bd897a))) (q (q (w 0x625b8000897f 0x842083c4d9020d 0x164425042118a1e 0x12862c684a0896f) (w 0x133a26ac53709a9 0x142c26b44cf8a16 0x13662bb84dc89af 0x226ec57709c1)) (q (w 0x15e410840018af2 0x12f629584bc8423 0x12fa270c52b0a25 0x80c39b44bf8a12) (w 0x8040e585da8a13 0x143e00b80ba8a17 0x3ba289c6950835 0x6aa077c1f501b2)))))))) (q (q (q (q (q (q (q (w 0x3e2295c55f09f6 0xfc12c453781a2 0x3ea2bbc28f050e 0x7ec1064579803e) (w 0x3b403f80948b1b 0xd9c3c040ed81ee 0x144e1fc85128b23 0x83234ac22d0621)) (q (w 0x86239bc17b03d6 0x3740cf47bb8f76 0x1f2e0f387c983c6 0x12923e6c20d0296) (w 0x113c3d147cf889a 0x1f4620487b88f47 0x1e6a3e9c44f0949 0x142c2ee479b82f6))) (q (q (w 0xc119828e8a17 0x222eec259007e 0x1f5e05987d5815e 0x3ea3ecc0190011) (w 0x13842a247db8132 0x1f7e22a84a48fbb 0xffe1ff84e10aa1 0x222a8c05701f5)) (q (w 0xff436347e18106 0x83c0bd841c8fc7 0x15a423181bf08b6 0x116e2b4845d0aa6) (w 0x1f96068809901ed 0x62c3f3c1f30419 0x1fae00d83108fd3 0xf222c2c2970b09)))) (q (q (q (w 0x2b418643c98256 0xdac1b682188fdb 0xb9e17282e68fdf 0xfe424045198a32) (w 0x1fce3c387b88fe3 0xc243fac08705a1 0x1fe611287f7861e 0x12923fdc1eb0e41)) (q (w 0x63410647fd88f2 0x109c12184248fff 0x97c12e82769003 0xcc00584be84bf) (w 0x1182005c27b04ee 0x83a019c45d0792 0x2e434a4277831a 0x100613184008793))) (q (q (w 0x976131825d07c1 0xeca131c4370fe1 0xc3a25fc3bb047a 0x7a234ac453045a) (w 0xac41c747f1833e 0x33439680ce9007 0x5040f340cd8416 0xff420b40cf83e6)) (q (w 0x200c196838c87fb 0x85411c87f68e5b 0x85422987f8900b 0x201e1e7869e8ff3) (w 0x20261f6814f07e9 0x47233fc67f0705 0x202e1d983b10042 0x46c0d0c1a10379))))) (q (q (q (q (w 0xcbc10c480d8166 0xd0c10c480f8672 0x73410743438696 0x2046175874a8697) (w 0x204e1e6844d0f5e 0x195e172826b0cad 0x82a40ac4070845 0x7342394817839a)) (q (w 0x854121874a9033 0x41c26e81369037 0x13761de83a2826f 0xe3240ec4750f9d) (w 0x11d4252481f8da2 0x205615888149043 0x3e2104c1f30411 0x2096068882380b6))) (q (q (w 0x1e82413c4070431 0x1d3a414c2870476 0x1a3c187474f8162 0x1114263468f8456) (w 0x10342494445842a 0xa8408183829057 0x20be29a841a905b 0x20c610a82210fed)) (q (w 0xe02419c03d0519 0xb1c188466d8cda 0x20ae0fe882a858f 0x82a41ac21b073d) (w 0x99c2b748378396 0x20ee0c4820c9073 0xf3436582690845 0x944143483d854e)))) (q (q (q (w 0xa9e15382d6907f 0x3e216bc2130f61 0x210614887b18086 0xe12421c18b084d) (w 0x21c3e048458632 0x211e1148453061e 0x212604580830f1d 0x212e1d882470f59)) (q (w 0x10722aec1bf0ab9 0x14d615083310a6a 0x1262426c1fb0e41 0x2bc07b484f82aa) (w 0xd14368838e90a3 0x215611d857690a7 0x862418c44f1061 0xd14368485785d6))) (q (q (w 0x214e429839090b3 0x108a42dc2fd03ad 0x1b3242ec21904de 0x1b361a2870d0da2) (w 0x1c3242fc1970e29 0x5542494861854a 0x11c4175844a90c7 0x219e12383da90cb)) (q (w 0x20be150882f0661 0x10bc16481a70335 0x14ec2778397085a 0x66e3f184c1020e) (w 0x69e22184410fc5 0x7b41e383c50335 0x118422e867303de 0x10dc24282630902)))))) (q (q (q (q (q (w 0x1bf42968587093a 0x66e29886610a5e 0xb2623c87c9019d 0x10b601d80d50011) (w 0xc3a221c12f02c9 0x1c641bf44ef866e 0x14ee0c281768a5f 0x1f8a38cc1ed090d)) (q (w 0x8623e4c3c5078e 0x472434c36706c6 0x5e20b7c01902de 0x2054386486b8246) (w 0x36407c486d867e 0x21c603280fa90df 0xfd41f7826904ad 0x8541a848738946))) (q (q (w 0xabc1c7434d869a 0x21d60c4858c86a3 0xa3414782670e25 0x21de00a80748e27) (w 0x8f43d0844f07b1 0x1a0c1d1423d8752 0x9bc35e43a988c6 0x1af60f581d68d07)) (q (w 0x7b428483c30a95 0x44437584b48787 0x21e629f83a08dd7 0x1d2a408c81108dd) (w 0xfdc20d487b87ae 0x21400b800890fb 0x220623683d890ff 0x127c24d84ed02cd)))) (q (q (q (w 0x220e03282cc89db 0x2217bc12f05ed 0x2d43344885810a 0x22260918234910f) (w 0x1cee373873b051d 0x21aa445c88301f5 0x10c02086e70452 0x2dc058800901f2)) (q (w 0xb34334888b110e 0x17c42048839106 0x3dc424854c9083 0x8a4420875501f6) (w 0xeea443c669059a 0x65c0d4488b823a 0x1534031875e8353 0x3c05b80fb01ee))) (q (q (w 0x221c33482cd1106 0x139435d87168ebf 0x82c0bd81eb02ce 0x177c24f8111041e) (w 0x11c1ab84b2911b 0xe1c2db825b013a 0xcf440781ad00d6 0x18cc35c84cd0d66)) (q (w 0x1bdc1e084e709d6 0xa840c084ed02ce 0x40c088849f0936 0x1ae40d440478626) (w 0x2204214433d837e 0xcf4273816702f6 0x22340df80470c62 0xc4418682210506))))) (q (q (q (q (w 0x156c06a808b0b9a 0x1f42cf80f701a2 0x17c2a6805b0eaa 0xb34007849f009a) (w 0x177c088862b0cd2 0x17cc443862d1106 0x1024318400f8ebe 0xe4c2cf83f10302)) (q (w 0x86c00a83a500e6 0x4cc0bd862f1082 0x10401c82fb02ce 0x1b7c30180f90086) (w 0x6fc0d684f70d12 0x44424f80fb0132 0x57435e820c808f 0xfc20aec49f02f6))) (q (q (w 0x4cc31782218a82 0x180c24f815d02c6 0x210410d83a50726 0x1b7c34486bb008e) (w 0x6fc0d684f709e6 0x2642ef8111093e 0x10c02080d101f6 0x7ac42f404781f2)) (q (w 0x1c3c30180470416 0x2d4056875501a2 0x3c07d80f90132 0x18b43af85f30222) (w 0xb3444185df110e 0xe64110400f8cd2 0x197431d40478082 0x88624f865a82bb)))) (q (q (q (w 0x74a166c4bb03a9 0x86210fc165043e 0x8a44454225844a 0xcf609081a085f7) (w 0x1d8a1abc1810b31 0x127c0b1816700a2 0xe1e1cc83f080a3 0x58a0cac1810329)) (q (w 0x14c0b343a58dea 0xc3400d85628967 0x640d044bb8622 0x10ec363433d867a) (w 0x6c1dd44398872 0x127c10f44cd8032 0x110e22181e8843f 0x13ae00180070175))) (q (q (w 0x6ec0db80b31109 0x13b60888636836f 0x13c22a6c3cd0765 0x156e1c6839106c6) (w 0x158e05280a90011 0x1f8232dc04d01f5 0x3ec07c828f003e 0x1ba40d646698eee)) (q (w 0xefc04f81c508b6 0x21841a386330b6e 0xa4c24f849b0626 0x3c1568631054a) (w 0xfa412c46f78eee 0x4c426a809087d3 0x65c0d5821f09f2 0x1d7e0c0849f03da))))))) (q (q (q (q (q (q (w 0x1f8c10885230545 0x38c014804f00d6 0xd7405f80c10122 0x1f8c318404f86be) (w 0x13c189831d0102 0x1ddc36d800f06fa 0x6e2027c35d06a6 0x3ea035c0af0ea2)) (q (w 0x240318081803a 0xe443de87128123 0x16c157835101c7 0x3e2108c00f0373) (w 0xa8e00480e100c6 0x3c18ec6cd0d91 0xd7624f86ea86a3 0x8341afc1590e65))) (q (q (w 0x5ec0c086310a47 0x1f5c07d805b0b3e 0x18ba366c4510eee 0xfbc31a86310d26) (w 0x5340ac81fd0e66 0x1a4e319862d041a 0x18bc25a81330cd5 0x5540c583ef0c62)) (q (w 0x16dc18f86930296 0x1340df849f0392 0x18c07b870f0c06 0x18b43bb87d701f6) (w 0x114431984d10946 0x56c37786c50d9a 0x1b6c36e80f70112 0x1ddc3eb80fb00c6)))) (q (q (q (w 0x134621b8634896b 0x88c368466b88ea 0xe6c0aa83b10932 0x75c31a81eb041a) (w 0x19ac31781330a12 0x11842318435077a 0x72c2db8633063e 0x139c35d86610392)) (q (w 0x127c24d816709ca 0x34402681bf001e 0x3542e6870f0c06 0x11540de8109094a) (w 0x1b7407b8089096a 0x1f5c07d80630db6 0x109a0ebc6c50eee 0x12d610682ad02b2))) (q (q (w 0x75c0bd81810c62 0x3ec02d859f001e 0x180a0ebc7770fae 0x139e3fe84e5832e) (w 0x3c02d82af0cd1 0x1bdc1b945098eee 0x1ff431682a30222 0xa441f482590776)) (q (w 0x13c4004801d003e 0x3e43348083054a 0x75c2f9877701f6 0x18d2151c00f094a) (w 0xdce23a84e70252 0xd7431687ad0736 0x21842db8633013e 0x17cc0df83130682))))) (q (q (q (q (w 0x18c415484f1094a 0xd763bb800f055a 0x43c08581ef0ec5 0x1bf40b38165090e) (w 0xfe42af85550dea 0xfa624f849b0c32 0xef404f852b0839 0x18cc0e6846f0b6e)) (q (w 0xfa431784e706e6 0xd4c17583630b9a 0xd74364838d0c6a 0x13c414186310302) (w 0x127c24d8293055a 0x3c25285f3037e 0x1b6c36e807d009a 0x18c203ec77700c6))) (q (q (w 0x205404f85cd0ebe 0x11b42db825b06ce 0x180c31983490e1a 0x11d43fe83730c6a) (w 0xc4c25281bf001e 0xe6c405435d85ca 0xfa60ad846d06e7 0x3dc30180d10785)) (q (w 0xfa41a785630e16 0xdd4109872b0466 0x1b6c36e849b0b9a 0xb941a9877700c6) (w 0xe441c7835d0c5e 0x167c151804d00fa 0x75c2f9800f0a12 0xf7a1f4c6350d8a)))) (q (q (q (w 0x8642bb80990446 0xd9c07b83470e1a 0x104c0c083e901aa 0x18c36d86dd02b6) (w 0xe3c1ae82e50eee 0xa8c026807d0722 0x17cc00785090b3e 0x210a111c6c503ae)) (q (w 0x1a7c123821904de 0xe3c17282230c62 0x167c151807d0722 0x1b140eb800f0a12) (w 0xd9442a86d08447 0xe441c7835d0446 0x167c151804d00fa 0x1b143bb800f0a12))) (q (q (w 0x73a03ec1d70be6 0x3c111c6cf06a2 0x15b430c42a38eee 0xab431986310302) (w 0xe3c18984690526 0x6fc007849b071a 0xd463bb82110b3e 0x126c21b80c704c5)) (q (w 0x1ca4133823c818f 0x18c434f82470432 0x195c1728633018e 0x6fc007831308d2) (w 0x18d41a883530eee 0x1f3430140c78c5e 0x1bf424381eb03da 0xfe430c85cd0aaa)))))) (q (q (q (q (q (w 0x13c431883630302 0x31c1c88293055a 0xa8c31a835106a6 0x128c007849b0c5e) (w 0x31e3bb82110b3e 0x156424087c90839 0x126c2b585710dfa 0x1f243d4841a847b)) (q (w 0x10dc0c9823d08be 0xfba11ec49b0252 0x13dc097855910fa 0x3ec04c81ad0442) (w 0x202431682810222 0x8f431984c9089a 0x13c431882d50302 0x127c24d8293055a))) (q (q (w 0x8442cf84a3001e 0xa8e1a986350eee 0x15d438786f50885 0x100c0c784610c06) (w 0x6041a8c129086e 0xd76251849f0936 0x128c24f849b06a1 0x1cd441343518626)) (q (w 0x18c41a8817b084e 0x18cc026806306ba 0x1ef418984690e26 0x6fc00782a30722) (w 0x18d43bb82110b3e 0x3fc085804e8547 0x15642e681ad0836 0x3bc26784d709f6)))) (q (q (q (w 0x118430185750ae2 0x4a421b84030326 0x6042db823d013e 0x18c41a382d505d2) (w 0xab415284f10c66 0xe3c18984690526 0x126c31a82a3071a 0x17cc0df800f093e)) (q (w 0x88c3bb82110b3e 0x3c0eb807d018e 0xe3a027c6c50eee 0x1f6007838d10c2) (w 0x94047808d0ec1 0x8ca063c0c1017e 0x3c14682910552 0x4a6001825501df))) (q (q (w 0x1c341a282530511 0x1ddc02f8003001e 0x11bc226812883af 0x186417583bd0c5e) (w 0xe4414984f1083a 0x1b24319863500fa 0x3c24d8313063e 0x4a63bb804f00be)) (q (w 0x8460e5886108e5 0x4cc1b086bd0931 0x10d40d3862f0c6a 0x18cc23083c50cd6) (w 0x12941de83f70422 0x180c22a841d0836 0x1c3c077829309e2 0x13ac06880430f22))))) (q (q (q (q (w 0x1a142b980fb01f2 0x4a406384d309aa 0xc007849f0936 0x17c3ed80bd0062) (w 0x60407f8777009e 0x426f8112818f 0x23c046802500a2 0x19ac05f80c10c5e)) (q (w 0x3fc24d831f08c2 0x218417584708003 0x18cc03e81cb004b 0xe7422a84a50002) (w 0x1e440d280ef09e2 0x3ec07c84eb0086 0x155c37a84d70cc2 0xc00780c70abe))) (q (q (w 0x17c3ed80bd0062 0x60c08777009e 0x1c32012c02509e1 0x941c8828d04a6) (w 0x96007807d089a 0x14600781d70721 0x14415482331081 0x17c001800f004a)) (q (w 0x6fc36240258eee 0x1a5a000c00100a3 0xe3c14682e50476 0x3c156828f0722) (w 0x13542b9846280fb 0x18cc18f81c7078e 0x1b1424d81bf0396 0x3fc00080fb09d6)))) (q (q (q (w 0x1f6c05e807d0c62 0x63bb804f00be 0x167c157887709e9 0x3e402180390002) (w 0x13c02f800f017a 0x17c3d840018eee 0x18ca03ec7770087 0x6ac39c81bf004a)) (q (w 0x140434286b90af6 0x180c0f6819703aa 0x2ac068870f0be6 0xd4c07d80f90132) (w 0xc24f849b071a 0xd1c02f86cf0c6a 0xa343bb800f054a 0x17c00085b700fa))) (q (q (w 0x3e2000c777009e 0x42e6802581ae 0x63bb804f00be 0x1c5425284e708f5) (w 0x180c08483af03da 0x17cc11981790b9a 0x210402080d701be 0x158c05480ab0c6a)) (q (w 0x34407d80990d9e 0x177c36d86d901f2 0x1ddc00782a90002 0x13ac0728232809f) (w 0x3ec00188410082 0x4f439d407d81f2 0x2400e801f02f2 0x3e4041804f00fa))))))))) (q (q (q (q (q (q (q (q (w 0x436c85df01f6 0x1ddc00782a90db6 0x1e4400f8008809f 0x3e4041804f051e) (w 0x436d86d901f6 0xe5421740018eee 0x2361e98422809f 0x17d2063c21d04f5)) (q (w 0xc1c25b40e589da 0x4a610085f281df 0x8143db41c78c06 0x7240f981c683af) (w 0xec3ec41c7841a 0x71a108c17502e6 0x67c0f041c78306 0x8f610285f28447))) (q (q (w 0x7240e382538bbe 0x124c1758448838f 0x6407d4289892e 0xa8e3368460851b) (w 0x10c4090c0650241 0x6409042d581f6 0xba625f822e8243 0x1122183c1f90f95)) (q (w 0x854168433b8676 0x111a1a2c30f0462 0xa8430d433b8676 0x1c3c30243518532) (w 0xebe204873286bb 0x3ea1e4c3c90975 0x60441743df816e 0x19a1f4c49f093a)))) (q (q (q (w 0x100e22b84bb022e 0x177a090c78f0241 0x110e30184238406 0x11a62d881010b8d) (w 0x48425d81170885 0x22c04481bd07be 0x48605b84570012 0x16b21a2c7690689)) (q (w 0x16da221c5d70652 0x482243c6330652 0x10a2090c0b70f8a 0xa643da44cf8562) (w 0x19ba269c49f093a 0x48407b44d78542 0x41426b4121816e 0x48400281a089af))) (q (q (w 0x2dc14680b708ae 0x18435741218242 0x137e0a6820c851b 0x60c273c1730306) (w 0xc4c10d84d289db 0x17d4269c30d0622 0x171418680ff066a 0x165c07b842d0116)) (q (w 0x5d402680590d5a 0x56c22780050162 0xa340ba442d8402 0x60c0e385af085a) (w 0x60c26f81210402 0x134c19a835c885b 0x171c04580ff061a 0x166405881fb01ee))))) (q (q (q (q (w 0x164146820d0bfe 0x134030816f00ca 0x60c37c416f889e 0x3ec058801d0012) (w 0x13b421685b102de 0x17b200ec121038e 0x740eb850b0406 0x71c0e7401d8242)) (q (w 0x48a00ec121003a 0x48e0ba817300c2 0x12420b7c0410a2d 0x14920ebc3db10ce) (w 0xb3c10c442d81ba 0x15402b80088923 0x6c3b583c889a7 0x13d606f800900c6))) (q (q (w 0x1c3c216844f0ee1 0x10b4106814b0446 0x142600e81f30396 0x142e2e6835b0c69) (w 0xa8a28bc4370b55 0x79a151c49f093a 0x149606f80f9007a 0x14240e387410949)) (q (w 0x157e0a5820c8a57 0x6c29584a30ed9 0x7421680b501f6 0xe343ba83748a57) (w 0x71c28481ce8ac7 0x2406f80f7016e 0x142600e842d0a56 0x79607c887f03c9)))) (q (q (q (w 0x14ae0f080850445 0xdd20f2c52503c9 0x37c07c452585ca 0x15ce0c187e68adb) (w 0xa3407c45c584a6 0xed61cd83b48cd3 0xdd6109821506e9 0x18aa0b6c16d0419)) (q (w 0xdd43be466b8a16 0xacc15c82188cdb 0x9ac368836e8cdf 0xb121b7c2eb0fde) (w 0xe0a161c2c30426 0xefc20c42c5852e 0x85415888068d0b 0x124c1b784968d27))) (q (q (w 0x125e1e6842486df 0x1a5e1c682eb0ac5 0xb443fb80050461 0x1abe23688668d5b) (w 0x86235bc6b702cd 0x9c36343d187a2 0x12bc32940278052 0x1282014c71b0c7e)) (q (w 0x16c2345c3950d16 0x18ca35ec60d063e 0x1882366c5b7063e 0x7436246d988ae) (w 0x17c636c801d8be2 0x1b662fd831f0b5d 0x8040e886cd0be1 0x17c422885f28be3)))))) (q (q (q (q (q (w 0x12343a544518402 0x90c2378183041a 0x12361c8838d042a 0xf3403280590581) (w 0x8340a681230a0e 0x864175846f0306 0x1dd41c8838d091a 0x17d418d801c891b)) (q (w 0x80c2ed8313091a 0x72246c20103a2 0x7442d7848d0db2 0x5c200ec4510402) (w 0xb020b8c20f0366 0x1040b88187030a 0x123603e80088403 0x123410080e701c1))) (q (q (w 0x3ec07c80af0166 0xc4c1c687750722 0x6f408b835e81cf 0x2405788510112) (w 0xb040c3820f0396 0x18402e806500b2 0xc4c3ba839101ce 0x1f43eb80fa81cf)) (q (w 0x61c0c282c100ca 0x74409080e7041a 0x1dd41c8801d08a2 0x4ec0b8407d8626) (w 0x2cc08a802281cf 0x1c1c336402380c2 0x4ee42880d50306 0x17407d818301cd)))) (q (q (q (w 0x914011813b0012 0xc4c1c8807d0472 0x72c3624023803a 0xc6418f85b880fb) (w 0x170418d863c81cf 0x48431340e781ce 0x188c19485b482e3 0x39c0b881210403)) (q (w 0x740e8802300fa 0x8e0578758803b 0x1dd41c6824310ad 0x85c16041218722) (w 0x8043134451842a 0xc6c30840e781ce 0x22c18642018b66 0x5cc08b8732891b))) (q (q (w 0x177a2d7c14d02b2 0x1b1200ec203003a 0x1ad200ec01d038e 0x1a6a101c213068e) (w 0x87431645b58e1e 0xcb427845c18602 0x22f8c38f0bb7 0x22c262400185e6)) (q (w 0x33e23c80ce85e7 0x232262c4a90c31 0x129c39c408d8556 0x152e254854a8557) (w 0x201230cc0a90aa1 0x12c4162469b8482 0x1b3610b872a858b 0x203236cc44f0f65))))) (q (q (q (q (w 0x115c37746db800a 0xf0e25483c28dbb 0xf22375c2e50e25 0x12b43d243c9802e) (w 0x1bde25387828ddf 0x161237cc4a90f55 0x12c441745858962 0x100e00c84028e0f)) (q (w 0x1f0222dc4ad08b5 0xce4418471388a6 0xb161bc82c48673 0x1b6a131c4ad04c5) (w 0x114c17d46db88aa 0xf2622b83c885f7 0x1cea2c2c3790b09 0x5c3f5471580ca))) (q (q (w 0x1ca60fd820a8e37 0xe82395c5070419 0xc39f4733872a 0x187c14c85aa8e73) (w 0x165414c85c88e7f 0x1d2e38683908e83 0x19643a8c21d0745 0x1d7e0e5820e8eb3)) (q (w 0x1094400811707b2 0x4a40a6815902e6 0x21423b5c423041a 0x1d7c094477181aa) (w 0x84602082108ebf 0xf6a3c1c3eb0735 0x194a25fc3b3097e 0x223c7c647077e)))) (q (q (q (w 0x3dc07d87918076 0xe4424585248f4b 0x4ec1a782c1071e 0x18543ac845a8917) (w 0x197431b863d0c46 0x834252848b0c76 0xb540da8109003a 0x14243d280f701aa)) (q (w 0x1d7c08a8117038e 0x6cc07d80590ed6 0x6d609484e7041e 0xe8c310821d0c25) (w 0x122e1df845b0cb2 0x127c30d80c70c49 0x5c4063861c8a4b 0x74424f85250916))) (q (q (w 0x142416a8109003a 0x1343b5875f022e 0x4a410781b301f6 0x7f4335417189ce) (w 0x5c428e852d06fe 0xdf400e849f093a 0x1e9407b80d5036a 0x4a410781b3022a)) (q (w 0x45c316820d09ce 0x3ea0b8c12909ce 0xa6c2d481b580b2 0xea2245c64f0c3a) (w 0x1eec1c743a9893a 0x4ee09d8525869e 0x16403b81570419 0x18ec14c85a70eb3))))))) (q (q (q (q (q (q (w 0x1ea6149861b0276 0x188a3d5c13b0c29 0x1eae3d5821d0276 0xa5c15087590b35) (w 0x1ea41df83a90f56 0x454084801d0f4a 0x122c28481bf0526 0x83c0d9811705aa)) (q (w 0x1d7c0b8812909ce 0xa5c31b401d8ed6 0x743d486170276 0x142416a81c70f4a) (w 0x5c4149820f0366 0x45c08a875f0ed6 0xe2a00ec12909ce 0x85410b82e10582))) (q (q (w 0x7600e84228253 0x98a09dc1bf05e9 0x5c626285550dfa 0x22131c47b0949) (w 0x720dbc1b7022a 0x2200ec4230306 0xa6c30a42d58046 0x7b415542f58b42)) (q (w 0xba617483ba8717 0x18a21d4c3f90e0d 0x14243764423886e 0x1bb6171830c8917) (w 0xa8a144c4770511 0x1bca151c32906b6 0x60c104470786ce 0xb8e171844a8413)))) (q (q (q (w 0x1e9a225c4370ca1 0xbac43d4759872a 0x1dae1df845e8ebf 0x10fe28a843f0981) (w 0x130624f849d1059 0x4b62a5812d0989 0x36e0fa80db03c1 0x78619d84770925)) (q (w 0xc34188823b0add 0xca415086708adf 0x6ea338c49f093a 0x109a3d2c019002e) (w 0x5540f044118822 0x1ea60aa83ee83c3 0x1eae253857d0555 0xe423d8c8470011))) (q (q (w 0xe4400747b3866a 0x12e623a84b88f6b 0x18b23dbc3cd1015 0x4bc0b947bb872a) (w 0x1d1c3cb47c18212 0x40c08085928e8f 0x6a600e81a88f2f 0x19121d2c3a5096d)) (q (w 0x12822fdc5fb0222 0x16223e2c01d0952 0x4842394589803a 0x11c6251834908e2) (w 0x1be122806f0055 0x17dc3e4c1110c81 0x1a5a3e6c1670d32 0xd1a34bc38d0912))))) (q (q (q (q (w 0x61410647d986ce 0x12a414d85128fc3 0x1a36346845e8a27 0x1bba1aac35509c1) (w 0x79407b44e1886e 0xff2377c0d903cb 0xc9c14a429d853a 0xc9e1ac8354852b)) (q (w 0x58c0b2800d0225 0x35606a8708801b 0x3608384d90019 0xf8a083c05901f1) (w 0x133417441138a0a 0xd5606b876682c7 0x125a1acc1f50ddd 0xaf421343fd829e))) (q (q (w 0x141642d84b689b3 0x19ba377c2af0721 0x19fa3f5c38d06c6 0x1fbe2e5835b0532) (w 0x19fa3fbc1830b19 0x3c31182a106b6 0x19bc1c846238952 0x201e1528346900b)) (q (w 0x133a406c01d0ce9 0xcfc1c643d387a6 0x39c33e433f9006 0x7438b44cf801e) (w 0xe3c1a0866e8e2f 0x65c2c44815871a 0x20b614987c2904f 0x109c39a826f0431)))) (q (q (q (w 0x7409980ee8e6b 0x3ec026816681df 0x5fe0bf81a6905f 0x1c320d3c01d0599) (w 0xb361c7839106ce 0x20c607c877b01c1 0x1cd2421c405084d 0x11ac1c6473585ca)) (q (w 0x36099800c88d7 0x10a2423c13303a5 0x112215dc3cf0576 0x1faa177c0f305de) (w 0xf3e2c882cd0e1a 0xe3c159870d0719 0x215615c86d08853 0x215e1b182b10599))) (q (q (w 0x20ea42dc2b90d41 0xa6430e485f83fa 0x219e1c083830632 0x125a43bc2a10ca1) (w 0x16a224bc15902a2 0x219e43383810632 0x21f62eb87411089 0xd6c329873f1089)) (q (w 0x169a422c86710fa 0xd461a8859b052e 0x13061ad819b0981 0x184a2cdc4a90c75) (w 0x1bc2433c3850532 0x87434546f18222 0xa5c340468b8222 0x44435b80c690fb)))))) (q (q (q (q (q (w 0x120413083fe8d6f 0x47e08f864a84c3 0x1d421ffc4e902d1 0xa4c27144818222) (w 0x13a60ac842489c7 0x1be20d3c197034d 0x44439946f987f2 0x16743f786288ea3)) (q (w 0x182c3b5860c8fdf 0x12ac328476b8c0e 0x4cc324487f8962 0x1fbc30848818c16) (w 0xd5e1ab860a8c23 0x172c31486230b39 0x7cc41d459d8c4a 0x188e15086808b97))) (q (q (w 0x1fbe2d983290c39 0xa642d483290b25 0x220e1c083830fde 0x1e5c2d681050b29) (w 0x170c19486528f2f 0x22361ad85d6910f 0x223e328835b0ba9 0x197a446c88d0ca5)) (q (w 0xe041c187ef052e 0x14c2cf47ef86fa 0x4042e448918c26 0x4142db45c98b66) (w 0x4042ea48938b3e 0x16162e485850b7e 0x9e6309889104f1 0x173431a819b0c61)))) (q (q (q (w 0x108c242419b8c66 0x252211c6290c4e 0x25607580f105da 0x18bc31881810751) (w 0x11543fe40eb8b3e 0x167c243886681e3 0x167c07588768753 0x92418740eb870a)) (q (w 0xfc200ac02d002a 0x10941d38073007e 0x63402481430812 0x86416783108093) (w 0x109c21282b50d3a 0x5402480090812 0x560c6811b0576 0x187a024c6f70ca1))) (q (q (w 0x1fe43d641438dee 0x2215dc2291096 0xb1a0d0c1a10236 0x1872163c0990436) (w 0x12432741438286 0x169c28b8672859f 0xb3a1d3c5a90d0e 0xc3a167c143052e)) (q (w 0x19d43a644098452 0x16622e4c3bf084b 0x1834303860b09ae 0x103419d882a89af) (w 0x112219dc47503fa 0x1eaa30fc4ff0dda 0x60429a462783da 0x14b442286108c53))))) (q (q (q (q (w 0xa8444746118cea 0x15a43c28681074e 0xc642ce43a78cea 0xe9e22c837d074e) (w 0x1d022cec7990011 0x1e14340873f06b6 0x221c1ad84428ce7 0x14b43cb86731106)) (q (w 0xc6c31246738cea 0xa842ea469d8b7e 0x152c31845958b2a 0x224c34046ed83da) (w 0x35c37f473f86a2 0x16ac31186508dff 0x16ac31486508c47 0x1a041ad85948c53))) (q (q (w 0x1e9400445958f0a 0x19443c786288e83 0x188e2ca86228c53 0xf7a3a6c0b30aa1) (w 0x16143c243df89a6 0x1ae03587408b0b 0x18a226bc4d70b61 0x1e5c1be80e70b2a)) (q (w 0x62c274820c8b2b 0x19c42480088c53 0x143b247418076 0x1e6601d80e08ecb) (w 0x1cc03b82450059 0x15a4271888c805b 0x1ce33a87850d02 0x18342e384370545)))) (q (q (q (w 0x1de00e85b10c1e 0xdf4073818b00e5 0x7240e5879700ee 0x3ea039c6c5037e) (w 0xa8e05b80f70e82 0xa8c039c84d00e5 0x252271c15b0db6 0x35c07c803703f6)) (q (w 0x188a3d2c7710012 0x138c3d2879700ee 0x56c36d82a301ce 0x72c0e481bf06fa) (w 0xcf407d44e38d8a 0x115c05b8765067b 0x2cc218873e9057 0x135c00e85950f4a))) (q (q (w 0x138c41580e700e6 0x7240df837d02b6 0x18ca039c6c50396 0x135e1be80e7084a) (w 0x1de00e846900ed 0xf7c011801508f5 0x1543ea807709ae 0x18a40ab83bd005a)) (q (w 0x6fc22a87df109a 0x1d3436281cb0392 0xd7c039818d0ffe 0x1b140e587ff031a) (w 0x1d343d2435f80e6 0x19ac02d858488d3 0x11a403b80af01f6 0x39c0df807306be)))))))) (q (q (q (q (q (q (q (w 0x1b140e581c906fa 0xe40c4802c80b7 0x16c004805501f2 0x1b140e480730e9a) (w 0x50c167852e805b 0xc44186821b0626 0x20ac04584551092 0x3dc07d804d0cd6)) (q (w 0x1dc01680b707be 0x72c039835f08d2 0x56c36281bf0392 0x14c30e402d86fa) (w 0x77c07e40398b52 0x115408d84cd037a 0x1ce13386e480b7 0x122a037c01100dd))) (q (q (w 0x740ea4077816e 0x46e00e81d2815f 0x31a0a1c01d0d31 0x12a414e40c786f6) (w 0x74e1bc8294837b 0x4a20eac4ad0d09 0x414338412985be 0xa5622687b683bf)) (q (w 0x1bc214ec21507a5 0x740ec42cf840a 0xb7e00e87cc83b3 0x14121afc4b10a69) (w 0xdec3454379803a 0x78623b81e086f7 0x74a127c01d049d 0x7442341d3895e)))) (q (q (q (w 0x906120881a87a7 0x1ada1bdc20506f5 0x114c15d4469840a 0x3dc02d87048577) (w 0xb202dc0b7085a 0x13d407d448b8fd2 0x1d6a266c42d01ee 0x16fc32786250896)) (q (w 0x3dc02a87d689af 0x138e3a6870f01f2 0x1f5c02f819b0c21 0x3dc05580e70702) (w 0x13d61be866b01f2 0x188c335819b01d5 0x3ae1be80e70f2e 0x2540cdc1530419))) (q (q (w 0x72406c81f50ee2 0x72c24580eb0a0b 0x138c01686c50392 0x92c10c40eb805a) (w 0xfcc1fb840f082e 0x6c13c824d0282 0xd4416184d70022 0x156433082f101f6)) (q (w 0x24c05984310a3a 0x14b4299853105a6 0x13d41c080dd0e1e 0x14143cb866b06e2) (w 0x39c1a681bf0916 0x72c223837d0392 0xb407584790d8a 0x24c271802c8127))))) (q (q (q (q (w 0x115c266802c8127 0x782016c093016e 0xa842cf409383ee 0x24a075c6810c62) (w 0xb40fb820d106e 0xf141e384388127 0xfa41af81df07f6 0x18342cc85b10302)) (q (w 0x77e00e86090c16 0x1262125c4fd0059 0x77c075427985de 0x3ae1be80e710be) (w 0x77e2cc81050b61 0xdfc149859d06a1 0x14b413c835300e6 0x35c0ef801d0cea))) (q (q (w 0x8340aa8153012a 0x217c3cb81ff0ee2 0x6fc0e480e701d6 0x24c016837d0496) (w 0xb4391802d0676 0x24e0fe883680e7 0xa22039c02d00e6 0x1d02075c1f70da6)) (q (w 0x3ac41586db10be 0x92e05b80f701f6 0x3ec01d845700d5 0x92a035c0b701ee) (w 0xb4039806b0396 0xfe431c402d82b6 0xf8c0af83a080e7 0x6042d2415f872a)))) (q (q (q (w 0x19d20e5c1331102 0x154c32c854702be 0x82a0afc3f903aa 0x18aa0eac1f50a0a) (w 0x57c317424b805a 0x18cc3168631077e 0x78a13cc20d02f6 0x9e20d8c4a30362)) (q (w 0x8340a581b10ffa 0x19920d8c6c503e6 0xc7c3de84630526 0x19443c782190302) (w 0x6c432985ab0b86 0x1b140df85050cda 0x6c6310824b069e 0x6cc0f1c28301f5))) (q (q (w 0x149416083b30762 0x1b14282866d07b6 0x6c422a80f10736 0x6c61258727069e) (w 0x1bdc13cc01d0c05 0xbbe05984308587 0x16da178c6bd0c01 0x18cc161834d863e)) (q (w 0x1c9c161c6210c6a 0x6c60d886c5037e 0x1b4107434f8b96 0x2ac0e4809701f6) (w 0x1b140df82c280db 0x92c0d8806d069e 0x44036802a8363 0x2ac101809701f6)))))) (q (q (q (q (q (w 0x1b639081b08023 0x1b204bc03b00cd 0x9e433e40ab8d86 0x1092161c437069a) (w 0x183c18f801d0f7e 0x56431982c30b86 0x440df82070c42 0x1b412581b10fd2)) (q (w 0x1bdc3c740118156 0x19ac3d5406d884a 0xe42055c63d0c7e 0xd0440141b1868e) (w 0x1f4008424b871a 0x3ec04b80f68023 0xe414980c6812f 0xc4c1a683910c8a))) (q (q (w 0x13f400840398b82 0xf1c1df800c8683 0x109431c843b0dbe 0x7419d84cf0942) (w 0x18f431d860501ce 0x8340f08278801b 0xe3427f884e868f 0x1b2411d8840869b)) (q (w 0xe601c86128477 0xe4004823b0da1 0x1d9419e80990166 0x162c29384a10a3e) (w 0x218c2518189068e 0xd340ad83610892 0x694016817b001a 0x724008820d03c2)))) (q (q (q (w 0x20ba01cc341037e 0x1882059c1090366 0x1b7c05984bf0072 0x218c25183470942) (w 0xcec1cd83610892 0xb40bd800d069a 0x4410681e1034a 0x7f41a081bf0392)) (q (w 0x24c00887230022 0x15243c6400d8022 0x1b402440118722 0x115408b84be8073) (w 0x18ec27086368093 0xc64302406d8c7e 0xe2c2e140938c02 0x13042e340b38b5a))) (q (q (w 0x183c30586050b32 0x15cc2ef41a5803a 0x1e5c1d3423b801a 0x39c02c81a500da) (w 0x53436b85070c66 0x60c106820f0392 0x342ef823b0fee 0x60c00685de80db)) (q (w 0xcf60c185de834b 0x7430082c30c1d 0x1af418f80b28587 0xe341a9857d0846) (w 0x7ac16180390626 0x8ec03681fb0c66 0x83c0e481bf041a 0x1e0c0b9406d834a))))) (q (q (q (q (w 0x11540248117094a 0x342ef81a500da 0x8342d785de80db 0x1b6006806d0316) (w 0x18fc31c865d02bd 0x57e31d86370c7a 0xe320d2c06b00d9 0x19b400487750e8e)) (q (w 0x3dc01c80df0626 0x115c3b280b70a12 0xb40af806d037e 0x30c30e415f82f6) (w 0x3ec07b851301be 0x115c3b280b70a12 0x193c325883b0b52 0x694103815f0ca6))) (q (q (w 0x4da061c06d02f6 0x117c09280350346 0xe841f083e30906 0x19642a386fd0cc2) (w 0x10642a985550aae 0xefc1fc8395086e 0x17a42f585e30bca 0x75406140358bce)) (q (w 0xd60e8817b006a 0x19d2061c6550c75 0xd43f341258a12 0x4a609482d0806b) (w 0x18fc21b865d0d19 0x12ea09bc63b0c7a 0x3ec21684d30252 0x115c05b8509026e)))) (q (q (q (w 0xd2094c1bf00da 0x57e03684570ffa 0x68e32181810b45 0x6dc08a805d0b69) (w 0x1dc284819d0376 0x4a203bc457016e 0xf7c03280d90ce6 0x1ac21680fb01ee)) (q (w 0x57c03680b700ee 0x724104803480ef 0x1b422b87fd00ee 0x1de22b8262806b) (w 0x10fa08ac03500da 0x1c64241825d05ba 0x7b4055412983da 0x1dac09285688157))) (q (q (w 0x105a092c1bf086e 0xefc22f841d02fe 0x57c31385d082bf 0xa4c1a980b30656) (w 0xb409b8391071a 0x6fc01c83130392 0x7433a857b0ad2 0x69409287c50ab2)) (q (w 0x185a059c06d006a 0x86c142827d0e5e 0x6cc1f8830f049a 0x5cc0ac804d0212) (w 0x60c09e820d02ea 0x147c34480b30bbe 0xe418983990f8a 0x115c08a8125003a))))))) (q (q (q (q (q (q (w 0x6940df803500da 0x7b41a987aa8167 0x2cc32f85d5071a 0x49400e80390626) (w 0x6940e481bf00da 0x20aa059c635006a 0xd4059806d0fee 0x2ac30240358c66)) (q (w 0x1a52055c63f0b9e 0xf7c3a083c90ed2 0x2dc21680f701f6 0xd4078839b0576) (w 0x1bcc28640b380da 0x1e32078c2b30cde 0x62441d80f102ae 0x2dc15180ab0cda))) (q (q (w 0x69428481c90db6 0xd405985df005a 0x13b2016c06d08ae 0xb601a802d022e) (w 0x2dc3b886bf01ed 0xb401a806d0db6 0x60c0b9402d8166 0x124352839b07d6)) (q (w 0xb401a806d022e 0xd636d82a2805b 0x1b441587e90059 0x1ff41cd805a8157) (w 0x8a02dc7df08ae 0x1dc01a81a1002a 0x3ec0e4803b00b6 0x115c05b806b01ee)))) (q (q (q (w 0x56016806d0156 0xb400a81870a45 0x4e409e807680b7 0x61c02d811702e6) (w 0x56036802d002a 0x20ac006402d81d6 0x52016c02d0bbe 0x18ea016c02d0df6)) (q (w 0x16e32786250632 0xd2035c0930c19 0x542ef800d10be 0xd34106400d805a) (w 0x3201ac36903fe 0x122006c01501d6 0x1154410800d0736 0x52006c015005a))) (q (q (w 0x20ca006c00d0e46 0xd142c04015808a 0x1260a684b8805b 0x1dda036c28104ad) (w 0x2e407d409385de 0x143b740ab8126 0x2e422b80ab0167 0x12442b040938126)) (q (w 0x5d42ef40ab8bc2 0x3ae12082c08173 0x1b72078c0010c41 0x24428808910e2) (w 0x22607880b70126 0x2dc044805f01f5 0x22c428405f81e2 0x115c05b8581005a))))) (q (q (q (q (w 0xb6049805f0eee 0x1a8a02fc38f001d 0x13a044c2d70e1a 0x79c0c781eb0d62) (w 0x1eb2027c49b03d2 0x20e441f839b0e5a 0x1ec419a83330de6 0x1b2c114828f007e)) (q (w 0xb422a8093001e 0x52c1f8411581e2 0xeb420180770022 0xc440048023085a) (w 0x20e4368826f04e2 0xccc37982f30076 0xe4407b80fb066e 0x45405b8093001e))) (q (q (w 0x17c016845501e2 0x17e04587908047 0x146203bc0f701f6 0x45619a86f304da) (w 0x153c2624125871a 0x45c16a4137893e 0x3dc07d82a30076 0x24c007832d0cde)) (q (w 0xb422a80b70046 0xc3404980768047 0x2dc01684550046 0x6fc127402381e2) (w 0x944379402d8132 0x24e33b824e80ef 0x131a05bc49b0ead 0x2d42a841178ebe)))) (q (q (q (w 0x18c41fc862e8273 0x5fe05a80f682bf 0x3da0c7c0ad0369 0xc7c2d9419d85e6) (w 0x69605a830a8343 0x73c36241b38456 0x3c19b8023036f 0x2c405541bb8f6a)) (q (w 0x6ec07840ab801e 0x2411381a48377 0x1ddc199821505a2 0x54c03c41a5801e) (w 0x23c013407580ea 0x3c2013c0bf0182 0x3c0dd8391066a 0x136c06f847a80f3))) (q (q (w 0x243cf86d10d4a 0x86417086790162 0x3c1c487770e8e 0x87a047c07904d6) (w 0x42c30980530322 0x8c2f98221021e 0x30609985cd03da 0x5ec0ddc1cf041d)) (q (w 0x18d431780c10393 0x18cc01185f3038a 0x1e400782bd0b3e 0x1fa430140c18b6e) (w 0x26443486d10182 0x2c400480310fda 0x1d1c10c82e10cf2 0x9ac00783890eee)))))) (q (q (q (q (w 0xc604785df00f2 0x34406f83c30c05 0xc416086310ece 0x1b4431a83530c5e) (w 0x2c400488690b9a 0x1d1c10c82e10cf2 0x9ac00783890eee 0x1a6c04785df00f2)) (q (w 0x322018c0790eee 0x1e400786a900de 0x3ec00d830a811f 0xf402740c1816a) (w 0x30400480df01f2 0xb843a48603085a 0x86431a84d10b9a 0x8c2f986d110d2))) (q (q (w 0x9ac007838906a6 0xe54251863300f2 0xc4229862d0c5e 0x674185404f8eee) (w 0x32603c800f0712 0x8c02e816f09b5 0x177c26585b682df 0x2c40d2816f015a)) (q (w 0x18c42cf80c90132 0x13c15b82b90472 0x18cc01884530c5a 0x8c2f9862f0eee) (w 0x180a018c079001e 0x155437e86ed0ada 0x18c40af8055082e 0x1ebc1de80090582)))) (q (q (w 0x19e436c846f0162 0x18d42e682e105d6 0x1b4443482190e8e 0xd4c31782930936) (w 0x1e4135800f0712 0x1a6c3bb8031089e 0x1ddc03c8031089e 0x1ddc396800e8063)) (q (w 0x5be1c6800e809f 0x156424187370989 0x11842b585710dfa 0x126c0e2816f0626) (w 0x8c2f980790526 0x34b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,778327),(5,1012735900909727103666564030482),(6,136351723815006),(7,1835103),(8,8301971678659016269964),(10,114363102224523),(14,516155),(17,1499231),(18,10537255051),(19,46524764912514075155326585993439658001),(20,138555109933185),(22,1396217599444344887),(23,313095504809186275352397138723650315337863),(24,128657693196383),(25,7627077366491404415415201427030088),(26,139104865755293),(28,41875712499087292425256904553784655928),(33,13893197963),(35,1058472369826521227),(36,1139543212648317117),(39,132505916784735),(40,57),(45,9150666047630171045977),(47,116008879775878),(53,9150593984536695742522),(54,941364485930737802),(55,14026924169),(57,8634085101539662078048),(58,114358941237384),(59,8670983143871089336523),(60,1704031),(62,2039991),(64,11208343687),(68,616566986015756824574745510095),(70,1121528814205788361),(71,118207768854623),(72,113810661851274),(73,1697889498870243350),(74,6936682921528885657740),(75,927837190817448070),(81,13872496542762679066649),(83,1108003720128569491),(85,9076766471998128939103),(87,1414163272303001626),(89,1108003715900629127),(91,309521584107519482298668646456),(92,96768432914478),(96,118761685926023),(97,8855446057364291846193),(99,12322888959833724805134),(100,995413728437649503),(102,995414277253963912),(103,15772115098),(106,10537345171),(109,842270998262947987),(113,1013431426153570446),(114,8486511180284925698087),(115,1117015867252736089),(116,121508719665298),(117,623997044508981732303743582352),(118,8117522241875204046988),(119,38689574254271261716135983),(120,1753183),(131,11745312913),(137,1914089222441812010),(138,76473782476093027077775569),(139,623997044508981743849622405320),(141,1414163272303001642),(143,9150639005139001606187),(144,134705812611288),(145,1035927981665935530),(146,9335178524913699578065),(148,517289347883093678829758634118849734443037),(150,37783101309053563100954672),(154,91277847263391892178780174),(155,2535581007247608215315230474190886),(156,14429593735),(157,499769),(161,11142315338119512449038),(162,1126029114626760843),(174,9150666050929376960608),(175,131957099831405),(177,74357461319992925412966543),(182,103365838463119),(183,14765719647),(184,37783396483988587360682032),(191,14429667463),(199,118209245290641),(200,2176963526717463412742),(202,2454451367624186462040841685164049),(205,1540237),(206,14832787606),(208,7600743172038122463310),(209,8855473062466562695215),(210,4462439634387475035270891917008921),(211,2213875032013177929754),(212,1396148323836420134),(216,123709018439833),(217,972895731106570375),(218,11745280145),(219,16644489368),(220,15101190289),(221,136351657099416),(222,13577366650333038387277),(227,12416393279),(228,136351656902705),(229,594281947880267333963476230187),(233,12987052816778052313120),(235,136355549880545),(236,4722789853673566847002),(239,6862873421734660751393),(240,1139547057784578225),(241,114912858267798),(242,137451571470490),(248,10335936647),(256,7896134288640320413774),(257,132506252288153),(264,792729752087707787),(273,6936818044912077586578),(274,1040449725651321031),(282,11745411214),(286,12214329391),(287,1121528813870252208),(288,1135044011805515977),(293,132506252443801),(295,1396148323836420118),(297,12215238719),(303,12322848430735546228806),(304,63140926257732844179407098236942032968),(305,138554975797434),(315,16174743697),(316,1523775),(324,1139547061005811899),(326,11745247375),(330,9187564043226314096814),(334,1121528813467541680),(339,132505379938511),(341,1711436585998450748),(344,132506252378321),(351,72846488503903778604712080),(354,12987016787981905813536),(355,1108003711403745303),(356,1058449279075926186),(358,136904298856605),(359,38689426680315922522431502),(363,8671005660219488985293),(367,747786514375139103323181146126),(369,16913440979),(371,1139548160517677269),(372,74357461319992925412966534),(376,9150548933144977547322),(377,14832787611),(378,8265069165717538734161),(379,11585325446056640962586),(381,69823804979453883109982342),(382,3547451),(387,1139548157229056170),(398,139104932864207),(401,1112518315744649355),(403,1824026575072108616),(408,106389641527148872540094481),(412,136903627759817),(413,16980574443),(414,1450030),(415,136905372737756),(417,136903761952921),(421,16711549081),(424,1080977169931051089),(426,10537279627),(427,8855274904080005603375),(428,16778748061),(430,1008891537675518010),(439,9335178530960275210428),(440,138553499295900),(441,9076852054136756551854),(442,138553297805468),(443,118207299043466),(444,4722789854223926640666),(445,38689574294818503111663663),(451,1062978720112394410),(466,38689094494803559316799526),(468,7140022261010161706786314215211040),(471,1117025214511497392),(474,1053969871657287846),(487,136904298438801),(488,1121524415823773900),(489,11585037196439035723823),(498,1126029114626662539),(510,1121528813869990059),(511,38689094494803009225408526),(512,4575283480919710269512),(516,9076838534540707881110),(520,132505111470256),(530,38690090808160015501213752),(532,136904298954897),(534,14429937811),(536,13892763783),(542,10335928343),(545,9150287705671201398812),(546,76473745677191467822153941),(549,1135039055613829232),(552,1080981022584717456),(557,15200662114420969373776),(564,2089320948200596116642836349575182),(565,1121531012490952889),(568,1130540410768654489),(576,108202698242195238399959087),(579,136349643186265),(582,9076770979992514510995),(586,1139548161054572731),(587,136905372786877),(592,233105055793214),(601,91276814245717717129936913),(602,132506252337328),(603,237503102304318),(604,1139543212648317098),(606,222652312666118),(607,9150693078025170075814),(609,13892788359),(610,13577366650333239574576),(611,75264709168105197135397064),(612,16712130787),(616,16912425077),(618,3514649),(620,1085497267669303441),(622,1612416766616059942),(623,1441963),(626,12482699315),(627,11812593830),(628,132506721951920),(629,963870386017198219),(631,9076811512392046551190),(632,123709286916303),(637,3547447),(638,2072760),(643,12685009038),(645,138548934877277),(647,7896026202252887867535),(648,91277699689437103546294314),(649,309519165923775795572653817873),(650,224306009833544),(651,1134986279055695888),(653,3416427),(656,3514703),(659,3449175),(660,3514711),(661,6936818044912077586583),(667,1163291),(669,96218408689806),(670,136352059801752),(671,3449191),(672,237),(677,14020088508102268911676),(678,9187586566722344992934),(685,123709555335325),(686,16979828793),(687,1540267),(689,1135030815652741276),(690,3449203),(691,235304079048766),(695,9076793497994342793366),(699,1053956675907190982),(700,13355827335),(703,38690238436163497690366014),(707,3383667),(708,4722789854223926706202),(709,230906032537662),(710,1441949),(711,10268819591),(712,123708816728209),(717,1080987064529297504),(733,9150621011629736509529),(736,103371643502711450154688534),(738,12550848575),(740,316949224232528776009641082936),(741,1532049),(749,1013429227600093391),(750,579425459516329135913662243016),(760,1013430877001801935),(765,9150620988537844391975),(780,10268844167),(783,1117027963961532566),(788,1974504),(810,8264925050529462878257),(811,14832836817),(812,3383655),(813,1228815),(815,9150666047626010296409),(817,2535600816102068336287974356025400),(819,316949224343254281945193316400),(820,11745312914),(821,138553498763357),(822,138553566240924),(823,123709286916241),(826,227057741840446),(828,9076793497994342834326),(829,38689094494807957900247062),(830,38690090862203211029659704),(831,38689205319407381120532512),(832,38689205319405182097276960),(833,74962293182699961126068424),(835,8855473062466563088465),(836,3481959),(839,9076770979996071747719),(840,119311240405195),(841,132506655137993),(843,1130538211745661084),(845,135254360334537),(846,8855401009271242760281),(847,16175136976),(848,123709018415257),(849,132506252411087),(851,14429667481),(852,14429659278),(853,13892968602),(854,609136020532996766752719880392),(855,131957033476281),(857,3514721),(858,132506252411081),(860,3449143),(861,3416379),(864,10537361542),(866,184),(867,378344154973241384),(868,139103322177743),(869,1040449725382910154),(870,123708951339206),(871,139103322103961),(872,139103322218696),(874,16980590812),(876,75264118786712700272099528),(879,3481903),(880,8264798949191549976654),(881,113809252540550),(883,113813011087535),(884,3383607),(885,995414828620832910),(887,123709555335313),(889,123709622509772),(890,3547439),(891,4612231005665252327480),(892,37783212016547851070570576),(893,2072751),(895,13892821131),(896,13893066891),(897,113811266068650),(899,1013431426757615773),(900,10336018579),(901,12550611091),(902,136904298930380),(903,12550627462),(904,1062978718233223343),(905,1040450275608510671),(906,1053956125547159690),(907,1414163272303042586),(909,1108003719927160967),(910,123153624596526),(911,1121531563521802297),(912,1974460),(913,2072817),(914,1135039057694302232),(916,1507485),(917,11812593806),(918,132506252443863),(920,1053965465020031072),(921,1612347497450889254),(922,1085489020795486384),(924,102265051635847),(925,8634008580482332213386),(926,1053956125546889354),(929,123709488234700),(930,126456051392551),(932,309520072286103623964014600221),(933,136904298856652),(935,14429692051),(936,13208350699117684908079),(937,118207634555014),(938,14429642890),(940,13208413754460539248710),(942,137451504287898),(944,234209172063862790),(945,32340684347767820887670790),(947,10335953035),(950,1108003719121911954),(953,16510541959),(954,15101264077),(955,14362984543),(956,10403078286),(957,1204366),(958,15101296841),(959,1108003719927636118),(960,123709823754385),(962,38689205319407381657403424),(963,16577749207),(964,9187586557925178097814),(965,8670987647470515396778),(969,13892763793),(970,228707009282110),(971,702645114417979425),(972,837755303000948879),(973,466993),(974,15975159621249294188566),(975,74357424381469331744735432),(976,8486466158589753508040),(977,75264635363109005894017224),(979,13208413754460270772294),(980,1126029114626941098),(981,4612231005665520762940),(983,1121530463808970968),(984,8523368657784717525126),(985,136904298914000),(988,9224435015574619799756),(989,15435915363),(992,96768767647783),(993,1121528814205984976),(995,1228939),(996,8634112112688173015079),(997,1126003273486483626),(999,16779256039),(1000,9224457533572756652236),(1001,16779256023),(1004,1013431426757140633),(1005,1163287),(1006,198467486580808),(1008,12617900177),(1009,37783101318056363772248104),(1010,221207),(1012,1974459),(1013,1013428677441200273),(1014,1108004270019068057),(1015,58491062446391488167112047417361137696),(1016,9224214310052061986962),(1017,75566977480465455043428556),(1018,14228807831),(1019,1433757),(1020,127008090284233),(1021,1974333),(1022,16510705851),(1024,132506990485680),(1025,132506252443860),(1026,123709555376273),(1027,1013429227197423769),(1028,137454725906634),(1029,9076843046387410452654),(1030,227057741840443),(1031,136903762043084),(1032,9298280544712330551512),(1033,9298280541963484373208),(1034,123709823328401),(1035,16711647385),(1036,1121531562716496025),(1038,139104932946151),(1039,139103322177736),(1040,16980558059),(1041,13892796561),(1042,13892722715),(1043,4722789854223926747162),(1044,8486479672687237652682),(1046,1121528814205984849),(1048,102265051529354),(1050,1612398074985767010),(1052,121510599155912),(1053,1540241),(1054,9187564043225576104141),(1055,1058460275534569670),(1057,1139543212648169648),(1061,74962477695182193261486278),(1062,1974429),(1063,1139544860908814513),(1065,139104932864208),(1066,1139534415615631505),(1067,1121528813467705501),(1068,1139547610023698649),(1069,123708548259985),(1070,8892375600151817486536),(1071,2072721),(1072,1121520016837714127),(1073,1139548161054310577),(1074,9298280544711592313016),(1076,123709890822301),(1077,8486322025257252274310),(1078,9187564045425740357849),(1079,12550643854),(1081,9113750042583590322314),(1082,1286289),(1084,1896072624640639014),(1085,623997044508981743849286828232),(1086,316946805790553200696800821280),(1087,138554572284001),(1090,98416425255046),(1092,1035927981598556294),(1093,74357461319984127709397126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa407b80b300bd 0x17e19b80ad0fda 0x57c26881a50b6e 0x18cc3bb800f0c6a) (w 0x18bc018804f0c62 0x8b437d809682bf 0x10ca0d2c84b0606 0x161c12787a7058e)) (q (w 0xe5422d86e90cb2 0x65c0d2862d077e 0x45433784770c06 0xe6c1c68313065a) (w 0x1ddc03c8293038a 0x18c431980230be6 0x57c3178031009e 0xcdc1c6404f801e))) (q (q (w 0x3c02785b7022b 0x198a027c0310eee 0x1cb41c686310626 0x1e4149800f038a) (w 0x18cc01185f30eee 0x454007415f8c6a 0x6963aa8776822b 0x4542db812502bd)) (q (w 0x13c25184530c5a 0x18bc3bb8079001e 0xcd41c6404f8062 0x1ddc007804f02bf) (w 0x77429e40318062 0xa0c25280f908f6 0x2f427882e10612 0x1e400783890046)))) (q (q (q (w 0x78c277404f8062 0x3c02785b7015a 0xe24364803100f2 0x13e0188079001e) (w 0x2f603c85db001d 0x13c0078031071a 0xe32027c0010c42 0xaa415286f310d2)) (q (w 0x3e20e7c079001e 0x1c3c21681d18dc6 0x112c0d987490c16 0x17541a982e10ca2) (w 0x73c1ca816f0d92 0x192432184f10de6 0xa9401185f90c9e 0x73e0078079055a))) (q (q (w 0x191c32081c902e1 0xbb404781cf0046 0x114c149835309e2 0x2f40b78079001e) (w 0x8c03288888393 0x1e4149819483ab 0x16ac28b86f8832b 0x17f20eec0790526)) (q (w 0x7740c0819502e2 0x1e41498023072a 0x10dc3334171877e 0x169432681c50302) (w 0x7241df81710bee 0x16dc0e782af0046 0x7542ef82ed011e 0x13c424d82e10366))))) (q (q (q (q (w 0xa4c05e816f06a6 0x3c018804f08a6 0x1c3c0f2408f80f2 0x4b409b81eb023e) (w 0x192c2d486530302 0x7542ef808f0bf6 0xd4c27882e10366 0xa4c01180bd02de)) (q (w 0x3c2518079055e 0xc40278453039e 0x23e37986c8809f 0x3c01882a5009e) (w 0x1e8a027c0f100f2 0xcd417082eb0e26 0xaa4278838d017b 0xcd40188079055a))) (q (q (w 0x3ea018c00f009e 0x1f2a027c77b0176 0xc4078411f8946 0x93c3f287168063) (w 0xaac2c184fb05fa 0x18d41a985cd03da 0x1fca078c0230be6 0x21a42a0869b0946)) (q (w 0x18cc30181c501e2 0xc401187770be6 0x16dc03c826b001e 0x1aec06880ae81e3) (w 0x6ac02a84f301f2 0x1ebc04c81a50582 0xb840f686d90cf2 0x21a410c871f0b9a)))) (q (q (q (w 0x204434d81970242 0x1ddc2f98603089e 0xe24011849f0c6a 0x3c403c826b001e) (w 0x1e2c06882f6815f 0x10bc04c839301ee 0x13ec17e8587049e 0xcb423085750ad2)) (q (w 0x13440cb816f0626 0x3c24d8633038a 0x16dc057803100f2 0x180c01185f30eee) (w 0x2bc007877702be 0x3c61f280f8815f 0x30400481218646 0xefc31882b105c2))) (q (q (w 0x18b43dc83f7016e 0x10b425284530f0e 0x3c1a9838904d6 0x1ddc018847900f2) (w 0x2de01185f3038a 0x6040b281a50cb5 0x177c09781490dea 0xfcc2ba86310b3e)) (q (w 0xac4337826d0e22 0xcb4379869108c2 0x3c24f849b0626 0x1ddc018847900f2) (w 0x134405b816f09a2 0x16dc2f98633038a 0x8e05780230c6a 0x11e401187d30eed)))))) (q (q (q (q (q (w 0x382011c031015e 0xa0c13f80f9008e 0x2ac17087130612 0xa9401884f110d2) (w 0x431084a30552 0x1e400783890046 0x11c379838c808f 0x1e40078023054a)) (q (w 0x3f2023c0010c42 0x2be05a80ab80c6 0xa0412a875301f5 0x13c417088090366) (w 0x1e40078031071a 0x3c03c82a50de6 0x8c02384a50f0e 0x10c2023c0010c42))) (q (q (w 0x1c042168009016a 0x43108023008e 0x3c02f87768047 0x1dd412b8808808f) (w 0xec02384a30f0e 0xcdc01880fb01ee 0x8c3bb80ad001e 0xc2c1798114808f)) (q (w 0x2b435480f70506 0x3c0118079066e 0x8e0008621008e 0x11d4007812500f1) (w 0x692023c0310046 0x1e1c11c80c90242 0x3c02384a50da2 0xc4011847500f2)))) (q (q (q (w 0xa9404740318eee 0x3c018802300f2 0x19d4000c0010c42 0x12b42538650801f) (w 0x129c254864e8047 0x408883fe8063 0x17e1358682808f 0x18ea03cc0230ca5)) (q (w 0xa5c318407380e6 0xae41c8408f8c26 0x18ac2438784816f 0x101440040c18002) (w 0x18cc25686308193 0x48619986d0822b 0x1a9a018c03100f1 0x1cc31f407981b2))) (q (q (w 0xb84172879e80e7 0x21fc2cd863e824b 0x1e7c09286ac825b 0x21a438387f8824b) (w 0x5260008384826f 0xe0a0afc0010701 0x41bf416f8002 0x656000830082e3)) (q (w 0x9ea0d2c00105fd 0x43c241ab8002 0x72600083308367 0x19ea0e7c0010ded) (w 0x433e41d58002 0x78e00084b683bb 0x1e520f3c0010b15 0x42b341e98002))))) (q (q (q (q (w 0x87e00084a08413 0x762005c0010015 0x412f41d98002 0x89e000880c8443) (w 0x19fa11dc0010d01 0x42bf424d8002 0x95e00087aa84a3 0x144a12ec0010b11)) (q (w 0x4077425f8002 0x9b600083a481df 0x11a2138c001059d 0x41bc427b8002) (w 0x9fe00087ee84fb 0xe2140c001104d 0x42e440398002 0xaae00085c08547))) (q (q (w 0x1092157c0010751 0x400642b38002 0x6000887c801b 0x109c3d082690bb9) (w 0x14c05c4269855a 0x31c31042b9809a 0x12042f942bb8c5a 0xc1a161c62d0c42)) (q (w 0x5c05942c788ee 0xb3e0e686c48167 0xb561dc821b0355 0xb7615480bd09e1) (w 0x5c2176c7350721 0x12bc18c82090d66 0x846003821085df 0x8c217bc13303b1)))) (q (q (q (w 0x8c63f6830b08a6 0xb5a036c26500d9 0x23415382190f86 0xb5e0b985de811b) (w 0xe3a173c2e71005 0x2dc40f42ff86ca 0xc0e35a881e8603 0x148406382b90b3d)) (q (w 0xe5410e839f0a86 0x181c13885ec8573 0x10141b742df85be 0xc3e001873a860f) (w 0x9961f682650f71 0x7c606c81f110dd 0xc8e10188690495 0x1b42198c2a102dd))) (q (q (w 0xa221a0c81510b6 0xd1623b87cb029e 0x1f2c0a581f70419 0x11e41b9434788ee) (w 0x61c091434d8946 0xd7e0e281dc869f 0xd5a143c267050d 0x72e0b381690396)) (q (w 0xc5618a83170a29 0x95a1abc7790d55 0x1e740f1436f83da 0x7660cb81d886f3) (w 0xdf62c981c50b51 0x1022046c4070119 0xfc036437f88a6 0xe0643c81e680db))))))) (q (q (q (q (q (q (w 0x190c2d181a304bd 0x18da12fc6410c8e 0x1a7431d43838e62 0xaae1558612870b) (w 0xbd61a882f50c75 0x8061c282970401 0x7c00481830421 0x19435580fb0106)) (q (w 0x95404842118dce 0xd4603283568123 0x24400480210e29 0x60c0ba804502ee) (w 0x246108835100ca 0x1a8c1c7818b0e69 0xc640af4177855a 0xd5e23b84948423))) (q (q (w 0xcc21c2c2050a21 0x85405e43318962 0x17e109805e817b 0xd12109c0ad0461) (w 0x8c01c41f983f2 0x9e07f80268047 0x11a01cc4ad0545 0x12c40004047840a)) (q (w 0x8c623a83068003 0x31a011c4590045 0x129c31a42a380a6 0x1bec2ef43078c66) (w 0x1834253860e868b 0x1c8c183800c8713 0x25601b80948717 0x1f41c581150019)))) (q (q (q (w 0x176425485d4801b 0x168432a84b280fb 0x18dc1c183808717 0x1b603683868703) (w 0x5241c1c31b0b6d 0x4f609e8122870f 0x1054145821b0745 0x11c1c28111009a)) (q (w 0xd0c40c40478526 0xb9432b885c8517 0x1d0c37987ea85cb 0xb9440943438b22) (w 0x60413d43a1879a 0x11ac24c427b80a6 0x90c21083d68747 0xd941b083d08487))) (q (q (w 0x90c1c843a5871a 0x128c2374243874a 0x119425243a58926 0x90c1d284890d8a) (w 0x5460a8838d02aa 0x90e25184490925 0x14f21d2c21d0eb1 0x340fe820d02a2)) (q (w 0x18cc10e87a6874f 0x4cc13e43a98c5a 0x340ff853c84fb 0xee604382d2875b) (w 0x18841d487bb0c5d 0xa3c01f87b08753 0xf0e229868f0d96 0x8ea046c2170119))))) (q (q (q (q (w 0x8418743c58632 0x86032817910d6 0xc3e251878707e9 0x1a8a1e4c3bd1069) (w 0x91e1ea83d9048e 0xfba1e8c5290349 0x201c1c643d582b2 0x35c1bb43d7871e)) (q (w 0xa363a78669051a 0x11ba1ecc44d0245 0xf6e1c6856305d6 0x2fa091c4970245) (w 0xe3a013c02705b2 0x7140d640bf85da 0x210c064823085b3 0xf3414183b08193))) (q (q (w 0x20fa118c44d047e 0x25407c423f854a 0xab411483c2812b 0xbb6409838c854b) (w 0x9ac227869b0581 0x12a40f6825c84d7 0x6ee00681ba84bb 0xbf40d487c10235)) (q (w 0x221d8c19709f6 0x4e41aa83c38e9e 0x7dc006834686ab 0x18c4258862a868f) (w 0xece22683b287bf 0x167a1f0c00d0a79 0x5c03343e38392 0x3407b80f909d6)))) (q (q (q (w 0xfa6099860287cb 0x4bc00682c70c5e 0x113c1d08124858f 0x16ac25485a687d7) (w 0x18d4254863087db 0x17f425485f887df 0x1fa41f743f3801a 0xb1e31783e9058e)) (q (w 0xfa631b84ab0c8d 0x342fa84ab0bf9 0xfde227878887eb 0x201433783490021) (w 0x1814255860e8023 0xa624b802887ff 0x1ae41c2879b0351 0x46c28185010dbe))) (q (q (w 0xb1c1c2c111032e 0x7cc1ff81eb07ea 0xfd401483e887eb 0xe142f940298e42) (w 0xb1e0f582c7001a 0x9a414982b90bfd 0x1f4c21383bd0c42 0x18241ce84e9053a)) (q (w 0x5340ac838908f6 0x9a60f98029058e 0x341cd82950c59 0x9a6183815b04d2) (w 0xa4134815909b1 0xa6391818b041a 0xf7a0c8c1910235 0x21640a842698052)))))) (q (q (q (q (q (w 0x9a410581550746 0x21542144151841a 0x7f40a8426990a6 0xa41f78029022a) (w 0xef418983da8053 0x14a442b82c3032a 0x13dc27c833f0d12 0x1274088821d035e)) (q (w 0x27c01484750946 0x18b4309800d0c42 0x180c00685f3032e 0xbb208ac02908f2) (w 0xa423a83cd10da 0x454156808882a3 0xe32044c1510052 0xcd435186b5024a))) (q (q (w 0xfbc25181510112 0x992044c02908ea 0xe64429831d081a 0xfbc014881d0112) (w 0x1a8c3ba87d0822b 0x21b20a8c7cf0732 0x454252815108ce 0x2262db80290112)) (q (w 0x2fa08ac00d036d 0xe4205fc18d057a 0x22408a41518626 0xa419d80308113) (w 0x1b4417383028063 0x22423a84050406 0xa618380290062 0x1400980e90195)))) (q (q (q (w 0x33403882450056 0x205c1a5838d0722 0x22401481cd0692 0x18d4255862a8027) (w 0xf7a014c0130e46 0xd14009c0290026 0xc605280088053 0xd2c038c029060d)) (q (w 0x22600985df0306 0x2e2065c0130679 0x96c01340e98026 0x1c4189870d034a) (w 0x135407f8029025a 0x3ac1c840278a52 0x6b427c80270eea 0x4b41f980710212))) (q (q (w 0x177c02c83ed00fa 0x5cc014849d0026 0x2640588621004f 0x341ec81bf0e06) (w 0x17400487f700e2 0x177c10780e900c2 0x27c013407d8026 0x3dc04587890c42)) (q (w 0x18402e800900fa 0x6fc1ec87f701d2 0x1c941f98703041e 0x4c2ef800d025a) (w 0x32c04480710052 0x34091820c804f 0x177c01380cb00e2 0x157c0a680138026))))) (q (q (q (q (w 0xa6c13d40138026 0xa60c2834a804f 0xde2038c0130411 0x8140ec819702c2) (w 0x3ec06880990026 0x166403ec04d01f2 0x1f603e85fe8113 0x165a065c4dd08e5)) (q (w 0x17ba044c00d0112 0x34044805300fa 0x128c23a837280fb 0x3a600981488113) (w 0x118a075c01302bd 0x4c22e41238026 0x526009845e825b 0x105a0afc0130835))) (q (q (w 0x4c0b741618026 0x5c6009817082df 0x10720c6c0130909 0x4c0d941958026) (w 0x75600981d48367 0x772007c013001d 0x4c01941dd8026 0x78e00981e28067)) (q (w 0x7a20f3c01303cd 0x4c10f41e98026 0x8260098226840b 0x93210fc0130475) (w 0x4c12842278026 0x3be00980ee8477 0x9c2126c01304d9 0x4c13042518026)))) (q (q (q (w 0x986009837a84b7 0xa02136c01304fd 0x4c09442718026 0x9ee00982ae8253) (w 0x30213fc0130565 0x4c16f40c18026 0x76600981d88503 0xe1a108c0130421)) (q (w 0x4c1c0429b8026 0x11e0098046853b 0xd7a157c01305ed 0x4c13e42b38026) (w 0x4e00983c484fb 0xae60d786b903cd 0xc02e814710d5 0x51e0cb81d480bb))) (q (q (w 0x44e10283950225 0xff2102c6f503c5 0x5ae251854d02d6 0x17ca15ec3bf0e65) (w 0x5ec27342c3801a 0x181c3a885ec858f 0x65c15742df8c12 0xbb6179830a85cf)) (q (w 0x5c217bc35b06dd 0x31403d41718a5a 0x1bc2c7407b841e 0xe4406682450056) (w 0x3ca015c349039a 0x742037c1fb0336 0x17c41c640c58d82 0xd9c1548742819b)))))))) (q (q (q (q (q (q (q (w 0x156a066c0cd10d2 0x942079c2cd10c2 0x894445419b809a 0x7520e8c4530006) (w 0x77c302422589ca 0x3400e82530fc2 0x77c2ae822483bf 0x7fc1a385f3013e)) (q (w 0xda431085b7001a 0x34227853c83bf 0x1c6c004424583fe 0x1d3c1688377048a) (w 0x252122c1df06d6 0x77c3a7824501ae 0x16403a41df83fe 0x94c04f822480eb))) (q (q (w 0x1d43108347038a 0x9a412486f30c66 0x16dc36883010cde 0xd941b0800d0be6) (w 0x173407f85b680eb 0x77c03a81ff8b3e 0x16e407f85ce80eb 0x217c112c7970b42)) (q (w 0x1d8a03ac1df00ea 0x664304810b021e 0x93c0d681650326 0x3e404c804d03aa) (w 0x78c27d86f501ee 0x171c08185988217 0x174c08185a48327 0x3440c98197055e)))) (q (q (q (w 0x8342ef817b0216 0x7f437d833b03f2 0x13f40df81cd038e 0x1d400685f30c56) (w 0xa04367807c8217 0x5ec0f180890dea 0x94c2ef81e110c6 0x1bec19d81d7041a)) (q (w 0x1124006872303fa 0x42c1b080750056 0xce2a2803280fb 0x18d431981c5039d) (w 0x93a044c5b70be6 0x4640bc410b813e 0x3ac315411980c2 0x3408f41998d66))) (q (q (w 0x71e19b87ec823f 0xee20efc17b04a1 0x10c12c41e1860a 0x1d52021c7f5042e) (w 0x10e1dc804304aa 0xb4c05a86e30521 0x10e043804303c2 0xe6c0e882050501)) (q (w 0x3429540878bbe 0x62e0c5841083a3 0x642044c23d0111 0x4d4069817d021e) (w 0x4cc029827d02ca 0x1bd417e83b10bbe 0xad430a85a103c6 0x83c0df818b054e))))) (q (q (q (q (w 0x17d40f6801d0c72 0x3ba069c217001a 0x61c2ef80ef832e 0x173c0f6863901a6) (w 0xb9a069c00d0bea 0x1bd40b2804d0a6e 0x61c2ef813303c6 0x17d400e863902f6)) (q (w 0xb620bec605001a 0x34413e418b813e 0x7ac077419183d6 0x17d431c85df041a) (w 0x34c15f40ef801a 0x141c0ac806500b2 0x3bc0ad820d0e3a 0x34e0be8605109a))) (q (q (w 0xdfa00ec01d028d 0x203c077c7130086 0x8fc3794147907a 0x1de03b86ca82fb) (w 0x1bca0f0c4f104c9 0x171413c41ed8f02 0xefc09141f9801a 0x7e4009861c8247)) (q (w 0x1c60fc8070840b 0x3a0f1c1f903c5 0x7e410f400f83f2 0x7560fc81d4842f) (w 0x19a0f4c1f903d1 0x1c00286cf0682 0x6ce0fc81b2843f 0x8f62ad87d907ad)))) (q (q (q (w 0x59a11fc2ff0e85 0x7e40b2416783f2 0x5a60fc816882cb 0x6ba0d6c1f90359) (w 0x7e40e741af83f2 0x7760fc81dc839f 0x89a0f3c1f903cd 0x7e411d422783f2)) (q (w 0x9160fc82568477 0x8a124c1f90499 0x7e401c402383f2 0x9360fc827e8073) (w 0x302000c1f90001 0x7e417740c183f2 0x72e0fc81ca84a7 0xe2a12ac1f904bd))) (q (q (w 0x7e414e425783f2 0x97e0fc82b284b3 0xbda009c1f90025 0x7e4043427983f2) (w 0x9f60fc836e810f 0x4d2089c1f90225 0x7e415c413583f2 0x62e0fc818a84ff)) (q (w 0x13a0fcc44d0a99 0xab416e404f801a 0x90e22782428523 0xa02003c0070129) (w 0x78a04ac1e30dea 0x88418a429d8dea 0x2e05082f90016 0x4ac1fd87dd0795)))))) (q (q (q (q (q (w 0xf42095c19502be 0x97c0ea80710856 0x9c2110c1c5013e 0x107c13242a983d6) (w 0x7142d942af855a 0x20400442b38c3a 0x3e40f5816c8103 0x7640cb80d10236)) (q (w 0xca412f411b825e 0x97a0b6c5a90a2e 0xd540b6425f886e 0x41400685f3075a) (w 0x7640988760820b 0x3dc02c80d10bbe 0x27404d812701f6 0x171c12781a90132))) (q (q (w 0x10d421d807506ae 0x77412685d909f6 0x175c0e281cf03c6 0x40408287970886) (w 0x75203ac00d0be6 0x26e0cb82710276 0x27643a81010b99 0x41607d80250ea9)) (q (w 0x2401d81fb000d 0x4143a7844f0166 0x16dc03a809d0f2e 0x76028801c80eb) (w 0x18aa04ec7670011 0x4840f6407580ea 0x97c30741058602 0x6240dd41218c1a)))) (q (q (q (w 0x38407a808b07ee 0x3d603a83431062 0x4e407a875301ed 0x26c30140f58b96) (w 0x34406f8099024f 0x3d402a876701f6 0x171a02ac00d0be6 0x26c07ac59901fe)) (q (w 0x35c01d80fb0132 0x16dc00685f301a2 0x1440ea413b80aa 0x17cc00e80f480a3) (w 0x1c1c076401d801a 0x4440d140ed865a 0x1a6c18780870396 0x4dc1b188690562))) (q (q (w 0x3b41c687750722 0x17cc00e81e30dea 0x1540ad85b7001a 0x13403a80f70132) (w 0x3e401f8037007a 0x1b2c123401d8276 0xccc19a82e51072 0xde15686a30e5a)) (q (w 0xfe2d380ff0ba9 0x16a41be80390b45 0x99c18983350d96 0x21e3a1838f0722) (w 0x168c0dd804d03bd 0xe3407780bd1062 0xdc04384f1065a 0x20c40cd85d0810f))))) (q (q (q (q (w 0x2f6278832d01de 0x174401cc1c50071 0xc4c19a86cb0bae 0x1d0c1c7839104ce) (w 0x21c07f8181017a 0x342f98037007e 0x7402a80750b6e 0x19c39c817e810f)) (q (w 0x1540ad80871062 0xcd408a4087803a 0x8e43aa830a817b 0xe441b1886905a2) (w 0x21c3a780bd071a 0x7fa00ec075003a 0x7422c83e103ea 0x3fc2d4408780aa))) (q (q (w 0xfac16040bd8bae 0xe441d3829106ea 0x2f419a838d0eea 0x21c03a80550b6e) (w 0x3340038066810f 0x21bc06c81f503e2 0x1540ad8075010e 0xa340ff4007803a)) (q (w 0x174a00ec0070bbe 0x5d202ac5a501fe 0x1f840c28059029a 0x1e00385df003a) (w 0x11bc18483ab02e5 0x2dc09282eb05c2 0x113c00884290dde 0x6ec0a68157066a)))) (q (q (q (w 0x9fa008c7e1030a 0xccc05b401d81ca 0x21e0f6838c80eb 0x128c106861f109d) (w 0x2b436a81fd059e 0x15bc0aa8242816f 0x7f41b6836b041a 0x1a9c05b82f300fa)) (q (w 0x1f642f8007015a 0x60c3d480950bbd 0x34106855f02f6 0x7ac1388602812b) (w 0x1e1c004842d012a 0xec02684a308a6 0x17cc35380d10d52 0x9ca04ac007001a))) (q (q (w 0x5c205bc2850506 0x1ec149862b001e 0x1ee189866b00ce 0x4240d3819306b9) (w 0x2dc03d818f02e6 0x81c0ac814d02ae 0x344354803b03d6 0x17cc362842d037e)) (q (w 0x864188830d001a 0xdc4056877f014e 0x254353808b038e 0x1ee03e800701aa) (w 0x54c0c180b700cd 0x1ec106883b02aa 0x1dfc188821906e2 0x35404580a7038e))))))) (q (q (q (q (q (q (w 0x1f435386a90076 0x2400380ad012a 0x1c35386a90076 0x1f60a6855e80f7) (w 0x21cc140817b0b19 0x134006807900fa 0x2b421886a70076 0x114c35480610bbe)) (q (w 0x157c08f403b8f0e 0x2cc01d873903e6 0x1ec14e86a90d4e 0xc4c0774007800e) (w 0x18606882a88077 0x1bcc1c6869b10d1 0x35c02580ec80f3 0x674186404b866e))) (q (q (w 0x1e603c874280f7 0x1b1a04ac22d0ed9 0x582053c441037a 0x29c14f825308fe) (w 0x15a40e181c1025a 0xc64007824d0aa6 0xa601485de814f 0x61c0b5823102e9)) (q (w 0x6fc10d80ca8167 0x26402181ad0612 0x149c1554043889e 0x2de2f981e7013e) (w 0x2f600681830279 0xa92053c3bf014d 0x188203bc2ad00ee 0xa1c2bb403b8076)))) (q (q (q (w 0x3bc114817c8197 0xce1938032819b 0x35e30682110c09 0x5bc075823704b5) (w 0x3fe153828e81db 0x12425c814b0191 0x32604780e88093 0x1872074c1cd0e51)) (q (w 0x10dc319412d8342 0x28a09dc42f0c6a 0x18d421b81c50126 0x1292049c6330b6e) (w 0x341cd82950166 0x8842d840b3889a 0xe3c3be82c0827b 0x111417184c68297))) (q (q (w 0x54e10a844f061a 0x29e00380a70c41 0x6b20a9c04302a5 0x4b40914155838a) (w 0x186c30b861d0566 0x16c40c5860c8247 0x9c2cc412d8222 0x6ea013c6070bfe)) (q (w 0xe43064157830e 0xe6303860b0b62 0x32c07182851051 0xab401b86a3071e) (w 0x38e09881d88197 0x1e4c04c8825024d 0x6cc108803a824f 0x8d20acc0710d66))))) (q (q (q (q (w 0x20603283510102 0x7ac07b802d0415 0x65c17383d301a2 0x57c18b840082c3) (w 0xcc40c081c905b6 0x18842cf86310542 0xe64024833b0fa6 0x3c2a980710d66)) (q (w 0x11d423e83dd0bbe 0x5ae40e833a82bf 0x3ea0afc09102be 0x12404c80c30336) (w 0x177c1cc8637003a 0x57c0b58605032e 0x3da00ec091001a 0x6fc04c820b00c2))) (q (q (w 0x1260cb81a9035e 0x3430180618e8a 0x177c061c1e309f6 0x130c06a800882bf) (w 0x142c05186ff0b6e 0x18cc31a8159086e 0xea051c00f0ad2 0x73415081c90536)) (q (w 0xee2cf86c50c62 0xa2c1f3882d0535 0xf340fc8621011a 0x1f3c01d844d028e) (w 0x180c02481090146 0x13ec03886b302be 0x49c00e809103c6 0x584301401d8c56)))) (q (q (q (w 0x18ba046c5df0077 0x2442ef801d0076 0x760f182fd09f6 0x1aac01080410101) (w 0x3e40c8820c8043 0x4d4124804d02f6 0x10609981e30dea 0x24603281870e55)) (q (w 0x12200ec01d0585 0x51407840a38222 0x3c61e1850a81ab 0x182093c0590a75) (w 0x18630181e309f6 0x142a099c6fb02bd 0x49c17a82270fee 0x78c27d80490212))) (q (q (w 0x177c00e81330c06 0x57a061c62b0186 0x10dc0194133817a 0x183406b806b03a6) (w 0x1acc31085ff0c1e 0xce007856900e2 0x1ae06a807d10e5 0x2c4189848d0d4d)) (q (w 0x3c400481b304da 0x24a06bc0710d66 0x35a049c099015a 0x1dcc30180930f8e) (w 0x74099816b08a6 0x18cc18c80c88127 0x35c104852c81af 0x7404986210c06)))))) (q (q (q (q (q (w 0x3c404782268127 0x1f1c04c805081af 0x1dcc301819701ae 0xa6c074850a80a3) (w 0x184c0478631058a 0x14431080710d66 0x4cc0b58093089a 0x3b2028c62b003a)) (q (w 0x18cc31a84370642 0x1c435980f10366 0x9da047c00f0af6 0x2b40ea827b037e) (w 0x1dcc04787c70132 0x65c03886b308a6 0x1c8c1ee84130c06 0x24e0cb813a811f))) (q (q (w 0xeea035c4a300d5 0x1ac0b182e90af2 0x23c049839301af 0x13ec2b280490212) (w 0x1c8c0f181e70c06 0x23e0998051003a 0x18aa074c3cd0c51 0x4cc02880e9011e)) (q (w 0x134063812a80a3 0x34410780f902f6 0x2c127809b037e 0xa5c16282db062e) (w 0x1c435985210002 0x3c2a981e309f6 0x12408484be8003 0x114c0f184fb0736)))) (q (q (q (w 0x2e02880c30c06 0x85c009800100b5 0x42409382f5040a 0x13ec0b080490bbe) (w 0x18bc30181e305fa 0x14400e800b0c42 0x186c16381948003 0x6ac02682348017)) (q (w 0xef410d82f50016 0x4241d983bb024e 0x18bc0b080490bbe 0x13ec03885210736) (w 0x3c2a981e305fa 0x740008603089a 0x631580c300a2 0x61c26f800d069d))) (q (q (w 0x232009c5df0017 0x78c27d82fd0016 0x114c131405b8c5e 0xe7420987230066) (w 0xce02d80e901a6 0x177c084818709cd 0xcc046c1610092 0x18bc0f184fb05fa)) (q (w 0x60008051003a 0x1aa200ec1110081 0xb0a019c6a70f32 0xf8c31840018002) (w 0x16dc0e2810a8083 0x3bc2dd40518c66 0xd04013408f8626 0xc7c11040c38c16))))) (q (q (q (q (w 0x5843e48048818f 0x34e0f182fd09f6 0x34c01c83130d91 0x3401085df0d9e) (w 0xcc37d821e8073 0x34c01340ed8d52 0x177c06980c2804f 0xd407686210df6)) (q (w 0xefc31940358072 0x4240b9817b032a 0x13ec30180490236 0x3c2a981e305fa) (w 0x18b411f82930c62 0x18341df82de8187 0x34069860b0c0e 0x48a076c1e70a7e))) (q (q (w 0x30c31086310752 0x15a401a80ed0bbe 0xe40f3853f001e 0xe600080358676) (w 0x414061c26b0719 0xe32077c7b3066a 0x782015c3490056 0x114423a814b0816)) (q (w 0x21cc247855e81e3 0x34410805d04ca 0xe64078815f08ea 0x1761348853063a) (w 0x42415d804d02f1 0x180c024811b0c26 0x188431880270bbe 0xc7442980ef0526)))) (q (q (q (w 0x13ec038852104d2 0x9e02e81e305fa 0x120201cc0010072 0x181c30685ff077e) (w 0x63c008405d8c16 0xbb411c82c081df 0x1a9c1c687750722 0x542056c0ad066e)) (q (w 0x7140ca824d0526 0x18b40078553077e 0x16dc0dd817b0c66 0x57c31880ef015a) (w 0x177c051805c81e3 0x3c4310862d017a 0x79c29f81e309f6 0x8407685de80bb))) (q (q (w 0x6142ef40a3801a 0x4e41798212817b 0xcdc353808700ea 0x24c3064075815a) (w 0x18bc3098395074a 0x14fc043c6210c62 0x28c03a81e70aca 0x3c63fb85de815b)) (q (w 0xe42056c0ad0c59 0xc4c082c7750582 0x19b431981c50046 0x8e2db80ef051a) (w 0x177c01180870c59 0x79c2b2853f01da 0x4cc011c0ad0146 0x20c2043c0390002))))))))) (q (q (q (q (q (q (q (w 0x1eca051c3cf00b2 0x1b2056c3350186 0x99c1f8406d8a82 0x1b43a5838f04de) (w 0x12408d810902f2 0x78c17e84fb0c06 0x124301406d8732 0x13ec03685df0222)) (q (w 0x177a036c62d03c6 0x1b4006802100c2 0x6d400884ea80c3 0x177a008c00d0146) (w 0xb3c301801101a6 0xf04094401180da 0x18d41cf85cd07f2 0x8743fb862f072a))) (q (q (w 0x18c430985df021a 0x2b406980490c42 0x3c2bd81e309f6 0x4430181e70a7e) (w 0x1b40f4851b00c2 0x3e439c804e8023 0x46008862c809f 0xe60008039010e)) (q (w 0x49425182af075d 0x1d0c3798399056e 0x4b2030c72d00be 0x21e2ef81110092) (w 0x1242ff82a30b31 0x92c02f81b10526 0x148427d8621010e 0x2fc03881e300c2)))) (q (q (q (w 0x2c2ef811102ee 0x22c109405f8c5a 0xcc3538337000a 0x2e005815e8067) (w 0x4f430640398072 0x78c27d805100c3 0x188436786c90626 0x9f431a4087819a)) (q (w 0x8f41a985cd0c66 0x180c028808b87ae 0x21c31081e309f6 0xbc403040a3819a) (w 0x13ec02880c38c42 0x1f8a028c62103c6 0x8ec0c685cd03de 0xe341e38353026e))) (q (q (w 0xc4c192832b0292 0x18340908437038a 0x15a419d860b0c1e 0x1d42db800f0af6) (w 0x12c00440d38146 0x4dc3a78079071a 0x97431a404b88a6 0x26407b80d10c62)) (q (w 0x173431981c5049e 0x16dc06981970096 0x28c22980750ee6 0x12e0f184fb0676) (w 0x1f407d887302c5 0xba203ac0090152 0x1d400180d50946 0x78c27d80490212))))) (q (q (q (q (w 0x79c2b280930726 0xe4c08480d680eb 0x12c30180930092 0x78c0f384fb0aca) (w 0x472025c33b0146 0x56c033407982b6 0x34e0c385de80cf 0x177a02cc0590bbd)) (q (w 0x8d42ef406580ca 0xbe0ad802e81ab 0x222a06bc15b1015 0x56c17d40ed82b6) (w 0x42e0ad829481df 0x177a04bc15b012d 0x41c2ef410d8fc2 0x4460ad834c820f))) (q (q (w 0xf9208dc15b04ad 0x4642ef411d82b6 0x48e0ab85de8233 0x177a048c0910bbd) (w 0x842ef40818102 0x49600386208043 0x2e2070c87501c1 0x4340a680bd00b2)) (q (w 0x18b405386308173 0x4c31586330c6a 0x382053c001068a 0x16407d808309d6) (w 0x1c0068029020e 0x5ec26286308053 0x3c43cb40598696 0xa431a82f500b2)))) (q (q (q (w 0x18ac3178013014e 0x34010800f0aa6 0x4e1a280010266 0x4c316801d0c05) (w 0x1732009c1330c5e 0x2e42cf810301e2 0x83200ec0010c56 0x12fa010c3d50f52)) (q (w 0x38a010c0210946 0x28407b84bd01a2 0x213401040298132 0x8413c85cc8043) (w 0xe4c319862b0c6a 0x180c02480930212 0x79c27d85650676 0x4e009807d03c6))) (q (q (w 0x86127809f0b6d 0x13ec36281bf039a 0x4092860303c6 0xbf401d40018026) (w 0x431781e309f6 0x143c07c4001803a 0x98a009c00701ee 0xe4c049401d889a)) (q (w 0x3400085f28077 0x418e80868003 0x1b140df802080b3 0x12c310802b0043) (w 0x6e40f184fb019a 0x20e30180010072 0xa425e82cb0349 0x24c09883970a72)))))) (q (q (q (q (q (w 0x59c0b2810f0c06 0xc4c0bd86eb009a 0x12d4048838f0c42 0xab403b80e90d46) (w 0x1bd42b280590106 0x1c40f181e70a52 0xe41ce800107ba 0x58403280d48053)) (q (w 0xbf402481090c5e 0xa601481e309f6 0x1940408025009d 0xa60148602804b) (w 0xe600080a30265 0x7fa02cc0f50b61 0x6e401c80f30056 0x16f201cc0290002))) (q (q (w 0x1840b0864b0442 0x1b3c36480250626 0xbf427d8007063a 0x494000803903c6) (w 0x4401140618052 0x92032c0010196 0x1c31781610116 0xe40f182fd09f6)) (q (w 0x180c03080290002 0x15602a85bc80ef 0x50c0c0803f0b7d 0x16402680550b3e) (w 0x3a4015804f004a 0x1940dc807701e6 0x78c37a800700c2 0x9601480010072)))) (q (q (q (w 0x402f800100ba 0x18343fd82448053 0x1ac0b140398c1e 0xec03a81090ef6) (w 0xd4c01980390092 0x94191824b0406 0x79c2b281e309f6 0xa4000804b0e46)) (q (w 0xef403c82d48067 0xcac0a4805304b6 0x7141a98123064a 0x1cb422987730242) (w 0x16c42ff8599086e 0x34307860d0186 0x2fc20983dd004a 0x1484007857b0ad2))) (q (q (w 0x4025872300e2 0xb5a01cc0330052 0x714319403f81a6 0x1dcc04b8099049e) (w 0x13e01284530b6e 0x1ac0b187db0135 0x13c08e803b01a2 0x1f40248109007e)) (q (w 0x13ec2b280330072 0x1c8c05f81e303ce 0x401280290096 0xce03680008053) (w 0x219201cc1cd08e1 0xcd41c6807b005a 0xb40108620805b 0x78c27d80390c06))))) (q (q (q (q (w 0xcc226881d0f9e 0x2010c0010052 0x8a014c723006a 0xa4000802100b6) (w 0x8e435080508047 0x75c22983b5045e 0x8c0128119097e 0x8e010839b0002)) (q (w 0x42401181610c5d 0xbf427d804900fa 0x8e301802103c6 0x78c17e84fb0119) (w 0xa4010862e8053 0xba2011c0230c06 0x42431781610232 0xbf4301804900fa))) (q (q (w 0xe6c05681e309f6 0x941348027089a 0x9601180010042 0x8c012801d0021) (w 0xcfa008c0210002 0x2c39186930742 0xb0c01180010022 0xe3412081168003)) (q (w 0x2e19a844f0f66 0x3fc10d84dd0d3d 0x1cc0894011854e 0x8631c801d8c6e) (w 0x2011c4790001 0x37c00040258282 0xa606c8000804f 0x2016c0dd0001)))) (q (q (q (w 0x11dc000403383ea 0xe60fb8000806b 0x201dc1f30001 0x76c000403f827e) (w 0x12e38580008093 0x2027c70f0001 0x33c00040518fd2 0x1563fe800080a7)) (q (w 0x202cc1e50001 0x10b4000405b8446 0x17e06d800080bb 0x2030c2890001) (w 0xd6400040658b96 0x1b63ae800080d7 0x2039c7cb0001 0x1fc400040758222))) (q (q (w 0x1ee164800080ef 0x203ec3470001 0x1c04000408183a2 0x608f80008107) (w 0xe5434f83c9051d 0x16dc18d80b6810f 0x16dc30c859e8117 0xec02d408d8532)) (q (w 0xec19e820c8123 0x1860a780608127 0x25e01183d500f5 0x3e407b801700cd) (w 0x113403c82e88133 0x26e0cf806c80f3 0x24c033875501f9 0x15e02b80f8813f))))))) (q (q (q (q (q (q (w 0x1acc14d82010191 0x98431c40a18c42 0x29e011873c8147 0x18da05cc10b0125) (w 0x28e30a85f50146 0x29a044c0e70111 0x18c055809b003e 0x114c04a4005800a)) (q (w 0x232016c0b5005a 0x3ac31086130636 0x1c4359862b02de 0x3dc01d8080811b) (w 0x24600680908103 0xfe04e809f007e 0x20607c803d0101 0x1d1431d811b0c29))) (q (q (w 0x78c37a866b044e 0xe402c409585ea 0x2040044059806a 0xfe02e803e8103) (w 0x18841cd80790145 0x3403e804b0112 0x2e404540798126 0x12c04480790142)) (q (w 0x1f431080710102 0x24c029839b007e 0x15c04c403f801a 0xe049803f0006) (w 0x184039403f809e 0xe401a800d0fa6 0xe402880948073 0x34049802d0272)))) (q (q (q (w 0xe601f80030052 0xe403e866b0119 0xe0018029007e 0x8c3e9866b0181) (w 0x1a9c011806b00fa 0x68c02385a68047 0x5a4124822700d2 0x1140978745003a)) (q (w 0x2403b866b0be6 0x14fc0f186f500d6 0x34049862f03ce 0x21ea00ec0031046) (w 0x89c189868702a6 0x13ec03886b30082 0xce40f3853f03c6 0x4bc0f5805a8073))) (q (q (w 0x18fc010863b0a96 0x19ac007857b0072 0x3431785f30e8a 0xcc415e85a8801f) (w 0x86020808f0cbe 0x3c010815d04b1 0x1c4359866b0e8a 0x3431781e70a7e)) (q (w 0x3bc02c801d0946 0x1a9c00680930736 0x2bc06288230046 0x54048400f8006) (w 0x2bc11382930012 0x441978042802b 0x1b84072863701fa 0x13ec13a80150bea))))) (q (q (q (q (w 0x19ac0f3853f03c6 0xe6c0778059018a 0x2bc011800d0126 0x21a008c00f0006) (w 0x89c04782930dc6 0x560f3853f0366 0x18f42dc843d02a9 0x542fa86e101ca)) (q (w 0x314335800f0022 0x18bc0f184fb04ea 0x24c1cd80ef00b2 0x8c35380af001a) (w 0xa3a007c05d0006 0x8ac09c86a9005e 0x13c031802d016a 0x3c001800d0126))) (q (q (w 0x19ac0cc8070801f 0x441c1862a8023 0x2604180088023 0xe0c0d940158006) (w 0x1fc07b401d8c42 0x741a9850b00de 0x1c24007807d0c56 0x340418005002a)) (q (w 0x5602780058006 0xa400a84c30021 0x3c03e8621000a 0x19404c40038006) (w 0x3dc003800d09d6 0x140528080800b 0x3dc07c80170126 0x157c02f40058006)))) (q (q (q (w 0x4c11280078066 0x208c4428031001a 0x3e400b80050106 0x167a002c00301ee) (w 0x16da007c5cd0206 0x173400781010c32 0x14014804f0c56 0x31c31940038006)) (q (w 0x242002c5f30b6e 0x5c007c067007a 0x4607c80f70162 0x3bc01b800b036d) (w 0x2c404d80350022 0x3e400b800d0126 0x14c1cd800301ee 0x11b41c8400b80ca))) (q (q (w 0x3b406b86c50506 0x1a5c2634011801a 0x4411986cd0e1a 0xc03e866d0126) (w 0x2cc06540118946 0x141cd80030022 0x474042800700da 0x19400586210176)) (q (w 0x5c006809300a6 0x3a003c0f701f2 0x1c02580650012 0x24c07b80f9002e) (w 0x16da004c04f000f 0x4143108313016e 0x2e336800d015a 0x1abc2af807500e5)))))) (q (q (q (w 0x41400586c50076 0x194014866d0126 0xc003807d001a 0x1ea005c11500a2) (w 0x3e006803b004a 0x9441db82550c2d 0x157c0eb817b0002 0x17cc01d8051041a)) (q (w 0xac026801b0032 0x13c054861901f6 0x2c03e800f0736 0x1c0018093001a) (w 0xe024855e8003 0x2e02a84c9012d 0x18c218801f0e79 0x4013800b0012))) (q (w 0xe0038003001a 0x10c405a80050c41 0x4001800d0012 0xc261804e8007) (w 0x70002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h79 h80 h84 h86 h95 h96 h97 h109 h111 h119 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z1566 63),(R (R Z2778 u22 22) u50 50),Z4054⟩,⟨(R u65 Z437 65),Z1988,(R Z3198 u61 61),(R u65 Z437 65)⟩,⟨Z790,(R Z2195 u59 59),Z3593,Z790⟩,⟨Z1192,Z2458,Z3876,Z1192⟩⟩,⟨⟨(R u65 Z130 65),Z1777,Z2904,(R (R Z4114 u45 45) u109 109)⟩,⟨Z528,Z2031,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z528⟩,⟨(R (R Z966 u81 81) u84 84),Z2235,Z3686,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R Z2616 u55 55) u59 59),Z3909,(R (R (R Z1286 u81 81) u90 90) u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1836 98),Z2977,Z4153⟩,⟨Z590,Z2060,Z3328,Z590⟩,⟨(R u86 Z1058 86),Z2262,Z3789,(R u86 Z1058 86)⟩,⟨Z1398,Z2653,Z3938,Z1398⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1917 34),(R Z3094 u59 59),(R u79 Z343 79)⟩,⟨(R Z669 u109 109),(R u98 Z2148 98),Z3517,(R Z669 u109 109)⟩,⟨Z1141,Z2367,Z3833,Z1141⟩,⟨(R Z1494 u95 95),(R (R Z2721 u55 55) u61 61),Z4025,(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u86 Z2783 86),Z4060⟩,⟨(R u65 Z449 65),(R Z2006 u111 111),Z3209,(R u65 Z449 65)⟩,⟨Z917,(R Z2217 u111 111),Z3613,Z917⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2472,Z3882,(R u96 (R u86 Z1222 86) 96)⟩⟩,⟨⟨Z159,Z1789,(R (R Z2910 u119 119) u128 128),Z4123⟩,⟨(R u79 Z543 79),Z2042,(R u63 Z3266 63),(R u79 Z543 79)⟩,⟨(R u18 Z983 18),Z2242,Z3722,(R u18 Z983 18)⟩,⟨(R Z1363 u59 59),Z2628,Z3916,(R Z1363 u59 59)⟩⟩,⟨⟨(R u86 Z276 86),(R u98 Z1840 98),(R (R (R Z3015 u90 90) u114 114) u121 121),Z4158⟩,⟨(R Z613 u80 80),(R u57 Z2074 57),Z3339,(R Z613 u80 80)⟩,⟨Z1069,Z2268,Z3803,Z1069⟩,⟨(R u96 Z1426 96),(R Z2670 u50 50),Z3949,(R u96 Z1426 96)⟩⟩,⟨⟨Z363,(R u98 Z1937 98),Z3107,Z363⟩,⟨Z716,(R u98 Z2158 98),Z3540,Z716⟩,⟨(R Z1155 u55 55),Z2371,Z3858,(R Z1155 u55 55)⟩,⟨(R Z1499 u95 95),Z2743,Z4032,(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u86 Z2795 86),Z4103⟩,⟨Z472,(R (R Z2010 u111 111) u119 119),(R Z3224 u128 128),Z472⟩,⟨Z935,(R Z2222 u111 111),Z3635,Z935⟩,⟨Z1236,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3886,Z1236⟩⟩,⟨⟨Z194,(R Z1795 u97 97),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4129 u45 45) u109 109)⟩,⟨(R u79 Z551 79),Z2051,(R u63 Z3272 63),(R u79 Z551 79)⟩,⟨Z1037,Z2253,Z3760,Z1037⟩,⟨Z1371,(R Z2641 u119 119),Z3924,Z1371⟩⟩,⟨⟨Z306,Z1881,(R u127 Z3051 127),Z4164⟩,⟨Z618,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3427,Z618⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2274,Z3816,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1447,Z2681,Z3955,Z1447⟩⟩,⟨⟨Z398,(R u98 Z1949 98),(R Z3120 u128 128),Z398⟩,⟨(R Z721 u80 80),Z2166,Z3572,(R Z721 u80 80)⟩,⟨(R Z1176 u95 95),(R Z2378 u109 109),Z3862,(R Z1176 u95 95)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z2749 u119 119),Z4039,(R (R Z1521 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2881 u55 55),Z4109⟩,⟨Z512,Z2020,(R Z3229 u128 128),Z512⟩,⟨Z962,Z2229,Z3644,Z962⟩,⟨(R u57 Z1251 57),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3902,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1826 98),(R u57 Z2968 57),Z4136⟩,⟨Z558,Z2055,Z3320,Z558⟩,⟨(R u86 Z1051 86),Z2257,Z3773,(R u86 Z1051 86)⟩,⟨(R Z1390 u95 95),(R Z2645 u119 119),Z3931,(R Z1390 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1903 u97 97) u109 109),Z3071,(R u79 Z334 79)⟩,⟨(R u79 Z647 79),(R u34 Z2126 34),Z3488,(R u79 Z647 79)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2343,Z3829,(R u86 (R u82 Z1120 82) 86)⟩,⟨(R Z1473 u61 61),(R (R Z2697 u84 84) u114 114),Z3960,(R Z1473 u61 61)⟩⟩,⟨⟨(R Z404 u80 80),(R Z1982 u55 55),(R u127 Z3165 127),(R Z404 u80 80)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2179,Z3578,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2390 63),Z3868,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u86 Z1535 86),Z2755,Z4046,(R u86 Z1535 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1568 63),(R (R Z2779 u22 22) u50 50),(R (R Z4055 u45 45) u109 109)⟩,⟨(R u65 Z443 65),Z1991,(R Z3199 u61 61),(R u65 Z443 65)⟩,⟨Z792,Z2205,Z3594,Z792⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2459,Z3879,(R u96 (R u86 Z1210 86) 96)⟩⟩,⟨⟨Z139,Z1778,(R (R Z2906 u119 119) u128 128),Z4115⟩,⟨(R Z534 u15 15),Z2032,(R u127 Z3253 127),(R Z534 u15 15)⟩,⟨(R (R Z967 u81 81) u84 84),Z2236,Z3690,(R (R Z967 u81 81) u84 84)⟩,⟨(R u18 Z1299 18),(R (R Z2619 u55 55) u59 59),Z3912,(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1837 98),Z2978,Z4154⟩,⟨Z591,Z2061,Z3331,Z591⟩,⟨(R u86 Z1059 86),Z2265,Z3791,(R u86 Z1059 86)⟩,⟨Z1403,Z2654,Z3939,Z1403⟩⟩,⟨⟨(R u79 Z344 79),(R u34 Z1922 34),(R Z3096 u59 59),(R u79 Z344 79)⟩,⟨Z689,(R u98 Z2151 98),Z3536,Z689⟩,⟨(R Z1151 u55 55),Z2368,Z3835,(R Z1151 u55 55)⟩,⟨(R Z1495 u95 95),(R (R Z2722 u55 55) u61 61),Z4028,(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2787,Z4061⟩,⟨(R u65 Z450 65),(R Z2007 u119 119),Z3213,(R u65 Z450 65)⟩,⟨Z922,(R Z2218 u111 111),Z3620,Z922⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z2482 u111 111) u128 128),Z3883,(R u96 (R u86 Z1223 86) 96)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1790,(R u57 Z2922 57),(R (R Z4124 u45 45) u109 109)⟩,⟨(R u79 Z544 79),Z2043,(R u63 Z3267 63),(R u79 Z544 79)⟩,⟨(R u18 Z985 18),Z2243,Z3756,(R u18 Z985 18)⟩,⟨(R Z1364 u59 59),Z2630,Z3917,(R Z1364 u59 59)⟩⟩,⟨⟨Z282,Z1850,(R (R (R Z3016 u90 90) u114 114) u121 121),Z4160⟩,⟨(R Z614 u80 80),(R u57 Z2080 57),Z3341,(R Z614 u80 80)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2269,Z3806,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u96 Z1427 96),(R Z2671 u50 50),Z3950,(R u96 Z1427 96)⟩⟩,⟨⟨Z377,(R u98 Z1942 98),Z3113,Z377⟩,⟨(R Z718 u80 80),(R u98 Z2160 98),Z3542,(R Z718 u80 80)⟩,⟨Z1156,Z2374,Z3859,Z1156⟩,⟨Z1500,Z2744,Z4033,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u98 Z1735 98),Z2859,(R (R Z4104 u45 45) u109 109)⟩,⟨(R (R Z506 u66 66) u90 90),Z2011,(R Z3225 u128 128),(R (R Z506 u66 66) u90 90)⟩,⟨(R Z941 u17 17),Z2223,Z3639,(R Z941 u17 17)⟩,⟨(R u57 Z1239 57),Z2488,Z3895,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1796 u97 97),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4131 u45 45) u109 109)⟩,⟨(R u79 Z555 79),Z2052,Z3317,(R u79 Z555 79)⟩,⟨Z1038,Z2254,Z3761,Z1038⟩,⟨Z1375,(R Z2642 u119 119),Z3928,Z1375⟩⟩,⟨⟨Z310,Z1882,(R u127 Z3061 127),Z4167⟩,⟨Z626,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3432,Z626⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2329,Z3826,(R u86 (R u82 Z1114 82) 86)⟩,⟨(R Z1469 u61 61),Z2690,Z3956,(R Z1469 u61 61)⟩⟩,⟨⟨(R Z400 u80 80),Z1955,(R Z3122 u128 128),(R Z400 u80 80)⟩,⟨(R Z723 u80 80),Z2170,Z3574,(R Z723 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2379 u109 109),Z3863,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z2750 u119 119),(R (R Z4040 u45 45) u109 109),(R u96 (R u86 Z1528 86) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1746,(R Z2883 u55 55),Z4110⟩,⟨Z515,Z2021,(R u63 Z3235 63),Z515⟩,⟨Z963,Z2230,Z3647,Z963⟩,⟨(R Z1256 u17 17),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3906,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1827 98),(R u57 Z2969 57),Z4137⟩,⟨Z562,Z2056,Z3324,Z562⟩,⟨(R u86 Z1052 86),Z2258,Z3774,(R u86 Z1052 86)⟩,⟨(R Z1392 u95 95),(R Z2646 u119 119),Z3934,(R Z1392 u95 95)⟩⟩,⟨⟨(R u79 Z335 79),Z1905,Z3086,(R u79 Z335 79)⟩,⟨Z650,(R u34 Z2128 34),Z3496,Z650⟩,⟨Z1129,Z2345,Z3830,Z1129⟩,⟨Z1481,(R (R Z2699 u84 84) u114 114),Z4017,Z1481⟩⟩,⟨⟨(R Z405 u80 80),(R Z1983 u55 55),(R (R Z3175 u109 109) u121 121),(R Z405 u80 80)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2181,Z3579,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1182,(R u63 Z2399 63),Z3873,Z1182⟩,⟨(R u96 (R u86 Z1540 86) 96),Z2756,Z4048,(R u96 (R u86 Z1540 86) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z1571 63),Z2781,Z4056⟩,⟨(R u65 Z446 65),Z1997,(R Z3200 u61 61),(R u65 Z446 65)⟩,⟨Z795,Z2211,Z3596,Z795⟩,⟨(R u96 Z1216 96),Z2460,Z3880,(R u96 Z1216 96)⟩⟩,⟨⟨Z146,Z1780,(R (R Z2907 u119 119) u128 128),Z4120⟩,⟨(R u79 Z539 79),Z2039,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R u79 Z539 79)⟩,⟨(R u18 Z972 18),Z2239,Z3697,(R u18 Z972 18)⟩,⟨Z1341,(R (R Z2620 u55 55) u59 59),Z3913,Z1341⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1838 98),Z3003,Z4156⟩,⟨Z611,Z2062,Z3333,Z611⟩,⟨Z1064,Z2266,Z3799,Z1064⟩,⟨Z1404,Z2664,Z3944,Z1404⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1932 98),Z3101,(R u79 Z346 79)⟩,⟨Z703,(R u98 Z2154 98),Z3538,Z703⟩,⟨(R Z1153 u55 55),Z2369,Z3837,(R Z1153 u55 55)⟩,⟨(R Z1496 u95 95),(R (R Z2726 u55 55) u61 61),Z4029,(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u86 Z2788 86),Z4063⟩,⟨Z460,(R (R Z2008 u111 111) u119 119),Z3222,Z460⟩,⟨Z926,(R Z2219 u111 111),Z3632,Z926⟩,⟨(R u96 Z1228 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3884,(R u96 Z1228 96)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1792,(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4127 u45 45) u109 109)⟩,⟨(R u79 Z545 79),Z2045,(R u63 Z3269 63),(R u79 Z545 79)⟩,⟨(R u18 Z986 18),Z2250,Z3758,(R u18 Z986 18)⟩,⟨(R Z1366 u59 59),Z2636,Z3918,(R Z1366 u59 59)⟩⟩,⟨⟨Z300,Z1852,(R u127 Z3049 127),Z4161⟩,⟨(R Z616 u80 80),(R (R Z2086 u33 33) u45 45),Z3397,(R Z616 u80 80)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2272,Z3810,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u96 Z1439 96),Z2678,(R (R Z3951 u45 45) u109 109),(R u96 Z1439 96)⟩⟩,⟨⟨Z385,(R u98 Z1943 98),Z3117,Z385⟩,⟨(R Z719 u80 80),(R u98 Z2161 98),Z3543,(R Z719 u80 80)⟩,⟨Z1158,Z2375,Z3860,Z1158⟩,⟨Z1510,(R Z2747 u119 119),Z4034,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1736 98),Z2878,Z4105⟩,⟨(R (R Z509 u66 66) u90 90),Z2016,(R Z3226 u128 128),(R (R Z509 u66 66) u90 90)⟩,⟨Z960,Z2224,Z3641,Z960⟩,⟨Z1247,(R u57 Z2499 57),Z3896,Z1247⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1802 34),Z2965,(R (R Z4132 u45 45) u109 109)⟩,⟨(R u79 Z556 79),Z2053,Z3318,(R u79 Z556 79)⟩,⟨Z1039,Z2255,Z3762,Z1039⟩,⟨Z1376,(R Z2643 u119 119),Z3929,Z1376⟩⟩,⟨⟨(R u79 Z328 79),Z1894,(R u127 Z3062 127),(R u79 Z328 79)⟩,⟨(R u79 Z645 79),Z2117,Z3437,(R u79 Z645 79)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2341,Z3827,(R u86 (R u82 Z1115 82) 86)⟩,⟨(R Z1470 u61 61),(R (R Z2695 u84 84) u114 114),Z3957,(R Z1470 u61 61)⟩⟩,⟨⟨(R Z401 u80 80),Z1958,(R u127 Z3152 127),(R Z401 u80 80)⟩,⟨(R u79 Z761 79),Z2171,Z3575,(R u79 Z761 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2380 u109 109),Z3864,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u96 Z1529 96),(R Z2752 u119 119),Z4041,(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1763,(R Z2884 u55 55),Z4112⟩,⟨Z520,Z2025,(R u63 Z3236 63),Z520⟩,⟨(R (R Z964 u81 81) u84 84),Z2232,Z3680,(R (R Z964 u81 81) u84 84)⟩,⟨Z1273,Z2594,Z3907,Z1273⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1828 98),(R u57 Z2971 57),Z4139⟩,⟨Z565,Z2057,Z3325,Z565⟩,⟨(R u86 Z1053 86),Z2259,Z3784,(R u86 Z1053 86)⟩,⟨(R Z1393 u95 95),Z2647,Z3935,(R Z1393 u95 95)⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1910 34),(R Z3092 u59 59),(R u79 Z340 79)⟩,⟨(R u79 Z656 79),(R u34 Z2134 34),Z3498,(R u79 Z656 79)⟩,⟨Z1132,Z2348,Z3831,Z1132⟩,⟨Z1483,Z2700,Z4018,Z1483⟩⟩,⟨⟨Z406,(R Z1984 u55 55),Z3177,Z406⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2183,Z3589,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1188,Z2435,Z3874,Z1188⟩,⟨(R u96 (R u86 Z1541 86) 96),Z2767,Z4049,(R u96 (R u86 Z1541 86) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1643 96),Z2782,Z4059⟩,⟨(R u65 Z447 65),(R (R Z2005 u111 111) u119 119),(R Z3201 u61 61),(R u65 Z447 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2216,Z3598,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u96 Z1217 96),Z2461,Z3881,(R u96 Z1217 96)⟩⟩,⟨⟨Z158,Z1781,(R (R Z2909 u119 119) u128 128),Z4122⟩,⟨Z542,Z2040,(R u63 Z3265 63),Z542⟩,⟨(R u18 Z974 18),Z2240,Z3719,(R u18 Z974 18)⟩,⟨Z1342,Z2624,Z3914,Z1342⟩⟩,⟨⟨Z249,(R u98 Z1839 98),(R (R (R Z3013 u90 90) u114 114) u121 121),Z4157⟩,⟨(R Z612 u80 80),Z2064,Z3335,(R Z612 u80 80)⟩,⟨Z1065,Z2267,Z3801,Z1065⟩,⟨Z1414,Z2665,Z3945,Z1414⟩⟩,⟨⟨Z349,(R u98 Z1936 98),Z3105,Z349⟩,⟨Z707,(R u98 Z2157 98),Z3539,Z707⟩,⟨(R Z1154 u55 55),Z2370,Z3854,(R Z1154 u55 55)⟩,⟨(R Z1497 u95 95),Z2731,Z4030,(R Z1497 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u86 Z2789 86),Z4064⟩,⟨Z471,(R (R Z2009 u111 111) u119 119),Z3223,Z471⟩,⟨Z934,(R Z2221 u111 111),Z3633,Z934⟩,⟨Z1235,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3885,Z1235⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R Z1794 u97 97),(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z4128 u45 45) u109 109)⟩,⟨(R u79 Z550 79),Z2046,(R u63 Z3270 63),(R u79 Z550 79)⟩,⟨Z1023,Z2252,Z3759,Z1023⟩,⟨(R Z1367 u59 59),Z2640,Z3923,(R Z1367 u59 59)⟩⟩,⟨⟨Z303,Z1862,(R u127 Z3050 127),Z4163⟩,⟨(R Z617 u80 80),Z2094,Z3399,(R Z617 u80 80)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2273,Z3813,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2679,Z3952,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z386,(R u98 Z1948 98),(R Z3118 u128 128),Z386⟩,⟨(R Z720 u80 80),(R u98 Z2163 98),Z3553,(R Z720 u80 80)⟩,⟨Z1161,(R Z2377 u109 109),Z3861,Z1161⟩,⟨Z1519,(R Z2748 u119 119),Z4038,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1739 98),(R Z2880 u55 55),Z4108⟩,⟨(R (R Z510 u66 66) u90 90),Z2019,(R Z3227 u128 128),(R (R Z510 u66 66) u90 90)⟩,⟨Z961,Z2228,Z3642,Z961⟩,⟨(R u57 Z1248 57),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3901,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 Z1810 34),(R u57 Z2966 57),Z4135⟩,⟨(R u79 Z557 79),Z2054,Z3319,(R u79 Z557 79)⟩,⟨(R (R Z1044 u17 17) u22 22),Z2256,Z3763,(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z1389 u95 95),Z2644,(R (R Z3930 u45 45) u109 109),(R Z1389 u95 95)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1900 u97 97) u109 109),(R u127 Z3063 127),(R u79 Z331 79)⟩,⟨(R u79 Z646 79),(R u34 Z2125 34),Z3439,(R u79 Z646 79)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2342,Z3828,(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z1471 u61 61),(R (R Z2696 u84 84) u114 114),Z3959,(R Z1471 u61 61)⟩⟩,⟨⟨(R Z403 u80 80),(R Z1979 u55 55),(R u127 Z3154 127),(R Z403 u80 80)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2177,Z3577,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 Z2388 63),Z3866,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u96 Z1530 96),Z2753,Z4045,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1768 u33 33),Z2901,Z4113⟩,⟨Z522,Z2028,(R u63 Z3246 63),Z522⟩,⟨(R (R Z965 u81 81) u84 84),Z2233,Z3684,(R (R Z965 u81 81) u84 84)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R Z2615 u55 55) u59 59),(R (R Z3908 u45 45) u109 109),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1829 98),(R u57 Z2972 57),Z4140⟩,⟨Z588,Z2059,Z3327,Z588⟩,⟨(R u86 Z1057 86),Z2261,Z3787,(R u86 Z1057 86)⟩,⟨Z1394,Z2652,Z3936,Z1394⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z1916 34),(R Z3093 u59 59),(R u79 Z341 79)⟩,⟨(R u79 Z658 79),(R u98 Z2145 98),Z3500,(R u79 Z658 79)⟩,⟨Z1140,Z2349,Z3832,Z1140⟩,⟨Z1492,Z2707,(R (R Z4024 u45 45) u109 109),Z1492⟩⟩,⟨⟨(R u65 Z434 65),Z1985,Z3194,(R u65 Z434 65)⟩,⟨Z788,(R Z2193 u59 59),Z3591,Z788⟩,⟨Z1189,Z2456,Z3875,Z1189⟩,⟨(R u96 Z1542 96),(R (R Z2776 u22 22) u50 50),Z4053,(R u96 Z1542 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
