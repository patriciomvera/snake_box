import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2521491 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214550582) (lf 90119) (lf 90119)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 139104664527069)) (node (node (lf 113811198697611) (lf 131956831289446) (lf 113811198697611) (lf 113811198697611)) (lf 1396146124410372118) (lf 50033349713947) (lf 3350935)) (node (lf 32437539397643) (lf 175930450870320) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 3825541159) (lf 99740291179273090748661770) (lf 132506990739664) (lf 15704342552))) (node (node (node (lf 4764917767) (lf 131953878499386) (lf 4764917767) (lf 4764917767)) (lf 7583703081) (lf 14832836821) (lf 3350935)) (node (lf 3422773267) (lf 3825639449) (lf 138553297895628) (lf 3342667)) (node (lf 10403111055) (lf 125358554317000) (lf 59930565173291) (lf 3375481)) (node (lf 58827831877675) (lf 14832738507) (lf 8121131061) (lf 15704342556))) (node (node (node (lf 1138699) (lf 15369617486) (lf 1138699) (lf 1138699)) (lf 3959840787) (lf 52232641372183) (lf 3195173)) (node (lf 46731190542357) (lf 32439015923739) (lf 860261) (lf 3490135)) (node (lf 1876137) (lf 118211393151111) (lf 68727060930667) (lf 3473791)) (node (lf 6862972516324592599178) (lf 113813078204559) (lf 66528306077753) (lf 737315))) (node (node (node (lf 7453250302387237781643) (lf 15435874394) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416622771) (lf 66526426882121) (lf 3195187)) (node (lf 12282159239) (lf 8389107771) (lf 127558852821190) (lf 3457383)) (node (lf 88859811084653856798556166) (lf 14027399367) (lf 132507057627309) (lf 16107044880)) (node (lf 12685025453) (lf 132505178595533) (lf 1925307) (lf 102266258800686)))) (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 96768768688270) (lf 14363025554) (lf 25636634718)) (node (node (lf 13892968591) (lf 136355146301546) (lf 13892968591) (lf 13892968591)) (lf 100617327796375) (lf 12765561280206010400794) (lf 3473729)) (node (lf 50031738707979) (lf 614467) (lf 136904835915977) (lf 3539313)) (node (lf 7046897705) (lf 1053955576194228362) (lf 1085497268139327664) (lf 286748))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 97318457409704) (lf 16443416725) (lf 3514795)) (node (lf 12013707411) (lf 8120639529) (lf 14832836817) (lf 3457359)) (node (lf 417827) (lf 43435608825863) (lf 1630362445917470762) (lf 3539321)) (node (lf 58827831861259) (lf 15906611405) (lf 68727597867093) (lf 11677319203))) (node (node (node (lf 5033287691) (lf 136353267253326) (lf 5033287691) (lf 5033287691)) (lf 102816485367955) (lf 12617996332616565440534) (lf 3326245)) (node (lf 14228553877) (lf 1414162721943142426) (lf 1908965) (lf 3440987)) (node (lf 1026919682631073954) (lf 963883583378350214) (lf 68726792478765) (lf 229392)) (node (lf 1417261) (lf 114363102478478) (lf 13872528070710125068344) (lf 1876131))) (node (node (node (lf 9887797121270329483274) (lf 16912449626) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416622741) (lf 66526426767385) (lf 3359031)) (node (lf 963870385950048390) (lf 8389107765) (lf 127008761233574) (lf 3228009)) (node (lf 100616656707719) (lf 15638077641) (lf 9298240007367613317292) (lf 286744)) (node (lf 15906218125) (lf 16174948557) (lf 68727329366077) (lf 11677679662)))) (node (node (node (node (lf 1335435) (lf 12482797626) (lf 1335435) (lf 1335435)) (lf 3288719405) (lf 6241853525) (lf 8658034801)) (node (node (lf 44531361882121) (lf 138555109113976) (lf 44531361882121) (lf 44531361882121)) (lf 101167352037526) (lf 51133398294557) (lf 3195205)) (node (lf 51129237020685) (lf 630857) (lf 136904835670185) (lf 3473779)) (node (lf 15637749927) (lf 5436448843) (lf 6644457523) (lf 12482723868))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 48934106587207) (lf 3457297)) (node (lf 14161207443) (lf 136901614297257) (lf 14765719760) (lf 3162451)) (node (lf 1466531) (lf 56630687883271) (lf 15906726091) (lf 3391869)) (node (lf 102816082665643) (lf 1695823) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 11476770955) (lf 15369683030) (lf 11476770955) (lf 11476770955)) (lf 1482805) (lf 118761685926086) (lf 3244331)) (node (lf 30238247673863) (lf 12550824107) (lf 57731273482311) (lf 3318163)) (node (lf 56628003282983) (lf 1646665) (lf 110016382146554406048989228) (lf 12482723856)) (node (lf 4094042157) (lf 62127843434573) (lf 136904835801273) (lf 15704809578))) (node (node (node (lf 1171471) (lf 15705350250) (lf 1171471) (lf 1171471)) (lf 9002857885867424759956) (lf 16711885015) (lf 3506487)) (node (lf 48932092846103) (lf 95509714816837451367415836) (lf 62129454243881) (lf 3391851)) (node (lf 127005338427527) (lf 1663051) (lf 62129454063665) (lf 12482723864)) (node (lf 26941189349391) (lf 50033618231379) (lf 14020102025498824769596) (lf 128654538260526)))) (node (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 102762974726248130400632852) (lf 3187075)) (node (lf 1204243) (lf 3825655849) (lf 68725718556701) (lf 3342661)) (node (lf 10478164998020038557708) (lf 1876169) (lf 9150634525732254580904) (lf 3277173)) (node (lf 15637881001) (lf 7315529805) (lf 203416228479026) (lf 737308))) (node (node (node (lf 22541666230281) (lf 16912449603) (lf 22541666230281) (lf 22541666230281)) (lf 3557187603) (lf 48934106488855) (lf 3375389)) (node (lf 7748434236364146507923) (lf 136351858458792) (lf 126459139874978) (lf 3359063)) (node (lf 1417379) (lf 127007486189767) (lf 15772442795) (lf 3359103)) (node (lf 102816082649227) (lf 12322848423588720590862) (lf 1117027413064843444) (lf 13825064995))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 4094107701) (lf 118211594469526) (lf 3408175)) (node (lf 47832446984199) (lf 1548349) (lf 1612345848116297766) (lf 3342691)) (node (lf 56628540203047) (lf 5973352521) (lf 132507057873101) (lf 737296)) (node (lf 90673421238059478307651596) (lf 62127843418129) (lf 136904768684216) (lf 16644333688))) (node (node (node (lf 43431850270727) (lf 16644874360) (lf 43431850270727) (lf 43431850270727)) (lf 30239992635415) (lf 1117012018962530504) (lf 3473723)) (node (lf 10330573028832560988168) (lf 4094107697) (lf 66528037642281) (lf 3178861)) (node (lf 8486322021408760414342) (lf 50033081278475) (lf 13577380161131920359472) (lf 737304)) (node (lf 1360113478899384334) (lf 6107619411) (lf 16980549821) (lf 102266795671606))))) (node (node (node (node (node (lf 548871) (lf 12214640694) (lf 548871) (lf 548871)) (lf 96218744414351) (lf 118211795902611) (lf 139104664395965)) (node (node (lf 11745222791) (lf 136354877866086) (lf 11745222791) (lf 11745222791)) (lf 101717107957927) (lf 12765570287955625001034) (lf 3375425)) (node (lf 50029725442059) (lf 175930450837552) (lf 136905372803303) (lf 3408241)) (node (lf 7046766631) (lf 129206509478091) (lf 132506990739632) (lf 16107044888))) (node (node (node (lf 4765048839) (lf 136351925076026) (lf 4765048839) (lf 4765048839)) (lf 7583703057) (lf 16443449557) (lf 3416479)) (node (lf 5570256915) (lf 8120639541) (lf 6376087639) (lf 3359055)) (node (lf 10335993998) (lf 1630279) (lf 59930564976683) (lf 3408249)) (node (lf 32438747488267) (lf 15906480331) (lf 8389566549) (lf 16107044892))) (node (node (node (lf 2885787659) (lf 126457662455886) (lf 2885787659) (lf 2885787659)) (lf 92484965266054652776169490) (lf 12617996333166656897094) (lf 3227941)) (node (lf 10182981059645284720658) (lf 1414163272303001642) (lf 893029) (lf 3539287)) (node (lf 1482925) (lf 127007486173319) (lf 62129722712141) (lf 3506559)) (node (lf 8633913991695816810658) (lf 114363102478534) (lf 66527500640313) (lf 1335386))) (node (node (node (lf 15944059559947) (lf 15704342618) (lf 15944059559947) (lf 15944059559947)) (lf 12685058227) (lf 48934106505241) (lf 3309875)) (node (lf 14429642887) (lf 33539064504349) (lf 127558852821158) (lf 3506535)) (node (lf 88859811120682653817520134) (lf 14564270279) (lf 9298240007368016167084) (lf 16643981328)) (node (lf 11879686285) (lf 14027448521) (lf 16913350842) (lf 11677491246)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 96768768655502) (lf 1744981) (lf 8658067577)) (node (node (lf 927837190347636870) (lf 138554169589866) (lf 927837190347636870) (lf 927837190347636870)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3522881)) (node (lf 12550627475) (lf 680003) (lf 136904835915945) (lf 3359091)) (node (lf 7046766601) (lf 128656552321162) (lf 7852548179) (lf 1335324))) (node (node (node (lf 11208351879) (lf 737347) (lf 11208351879) (lf 11208351879)) (lf 131953275027628) (lf 9003002018649834406036) (lf 3547567)) (node (lf 14161191059) (lf 8120639513) (lf 1810649) (lf 3490127)) (node (lf 811043) (lf 56630687948871) (lf 1630362445917274154) (lf 3187075)) (node (lf 90067113590792198824411146) (lf 14832738445) (lf 68727597867061) (lf 11678277678))) (node (node (node (lf 2885902347) (lf 138552290541646) (lf 2885902347) (lf 2885902347)) (lf 102816619585683) (lf 119311441748167) (lf 3162407)) (node (lf 1237015) (lf 12685107379) (lf 1941733) (lf 3473755)) (node (lf 1368103) (lf 1035941177416278150) (lf 68727060930637) (lf 1335312)) (node (lf 3288703019) (lf 114363102445710) (lf 13872528070709319761976) (lf 15435874339))) (node (node (node (lf 11543879818) (lf 15435874405) (lf 11543879818) (lf 11543879818)) (lf 16443187381) (lf 14564384981) (lf 3408183)) (node (lf 31337759301653) (lf 4094009373) (lf 1908841) (lf 3309929)) (node (lf 127005875314855) (lf 14027399305) (lf 1974385) (lf 1335320)) (node (lf 8707709976289488486540) (lf 16174948553) (lf 68726792364093) (lf 11677769774)))) (node (node (node (node (lf 1335443) (lf 113262180548666) (lf 1335443) (lf 1335443)) (lf 3288719401) (lf 7852466261) (lf 1056889)) (node (lf 10035389090457605750796) (lf 100617260679318) (lf 68725718605901) (lf 3227973)) (node (lf 10478020865789331144716) (lf 11953940565911115726914) (lf 9150666052579048063176) (lf 3506547)) (node (lf 12416589993) (lf 6241755211) (lf 203417436569682) (lf 548892))) (node (node (node (lf 13356032135) (lf 15704342595) (lf 13356032135) (lf 13356032135)) (lf 3691421747) (lf 48934106587159) (lf 3522833)) (node (lf 12013756563) (lf 101717040857256) (lf 1859683) (lf 3277139)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 15906726059) (lf 3416479)) (node (lf 96218878664843) (lf 43435743043599) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 3825639475) (lf 972895731106496662) (lf 3309867)) (node (lf 47830433718279) (lf 12550824091) (lf 57731273252903) (lf 3514795)) (node (lf 30239321546759) (lf 5436416071) (lf 110016824868412175078228012) (lf 548880)) (node (lf 7315267629) (lf 62127843434569) (lf 136905574121688) (lf 16107044899))) (node (node (node (lf 25839664226315) (lf 16107044965) (lf 25839664226315) (lf 25839664226315)) (lf 1499191) (lf 136903762043081) (lf 3522871)) (node (lf 48929945329673) (lf 103916332548268) (lf 66527500755017) (lf 3441003)) (node (lf 127005875298439) (lf 50033081294923) (lf 13577380161132188991568) (lf 548888)) (node (lf 26941189316623) (lf 5839167571) (lf 14020102025498287898684) (lf 131953073193006)))) (node (node (node (node (lf 2617368583) (lf 15369453626) (lf 2617368583) (lf 2617368583)) (lf 3288702993) (lf 14564368595) (lf 3195139)) (node (lf 1812127763) (lf 3825655833) (lf 68725718491165) (lf 3162439)) (node (lf 1269911) (lf 1745101) (lf 9150666052578913616040) (lf 3309941)) (node (lf 1400875) (lf 7315628109) (lf 2007157) (lf 827420))) (node (node (node (lf 40133852274697) (lf 117661569302606) (lf 40133852274697) (lf 40133852274697)) (lf 32439284424723) (lf 52232641470535) (lf 3391773)) (node (lf 15944596496403) (lf 1531963) (lf 128658163130530) (lf 3408215)) (node (lf 1482915) (lf 113812943986823) (lf 15772246187) (lf 3383707)) (node (lf 129205167055019) (lf 12322848423038629232654) (lf 1135041811574325428) (lf 13825761358))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 7852204085) (lf 1777753) (lf 3457327)) (node (lf 12282159251) (lf 4094124085) (lf 1612345848116068390) (lf 3359079)) (node (lf 56628003266567) (lf 7047094345) (lf 132507057873069) (lf 1875984)) (node (lf 11879686315) (lf 62127843385361) (lf 1121530463204868280) (lf 16912449571))) (node (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 1396146674501828646) (lf 52233044189267) (lf 3506491)) (node (lf 10330573028832560971784) (lf 175925887434800) (lf 62129453998121) (lf 3244397)) (node (lf 8486322024707295297670) (lf 58829174300683) (lf 132507057856721) (lf 827416)) (node (lf 1360112928808026126) (lf 50033618214931) (lf 16980484317) (lf 12214362166))))) (node (node (node (node (node (lf 548883) (lf 15369420854) (lf 548883) (lf 548883)) (lf 792729753094504590) (lf 14363033811) (lf 1139544861982818492)) (node (node (lf 13892706439) (lf 138553901154406) (lf 13892706439) (lf 13892706439)) (lf 101717107957911) (lf 12765570287955625000986) (lf 3408193)) (node (lf 50031738724379) (lf 1441222253529727024) (lf 132506789404873) (lf 3457393)) (node (lf 3825606697) (lf 113813212455051) (lf 132506990543024) (lf 16643981336))) (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 132503030849709) (lf 14564368533) (lf 3449251)) (node (lf 5570453523) (lf 66524279119897) (lf 6376087631) (lf 3408207)) (node (lf 319523) (lf 47834058006599) (lf 58830516477995) (lf 3424633)) (node (lf 58827831894059) (lf 14832771277) (lf 8389566517) (lf 16643981340))) (node (node (node (lf 1812062219) (lf 128656685744206) (lf 1812062219) (lf 1812062219)) (lf 102816619602099) (lf 12617996333166656897046) (lf 3260709)) (node (lf 12080816274) (lf 1414163272303001626) (lf 958565) (lf 3359067)) (node (lf 1876141) (lf 127008023044231) (lf 62129722712109) (lf 3539327)) (node (lf 8633859947400709554314) (lf 936862535504150670) (lf 13872528070710125199448) (lf 1876003))) (node (node (node (lf 24740957921293) (lf 16107044954) (lf 24740957921293) (lf 24740957921293)) (lf 16443154611) (lf 66526426882073) (lf 3326259)) (node (lf 14429905047) (lf 68723570860061) (lf 1044962122311188646) (lf 3539303)) (node (lf 100617059377319) (lf 15638012103) (lf 8855504637150434525356) (lf 16912449552)) (node (lf 15906250925) (lf 132505178595529) (lf 2072701) (lf 113261375242286)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 96218677297294) (lf 6241820755) (lf 8658067569)) (node (node (lf 44531361898509) (lf 136355548954736) (lf 44531361898509) (lf 44531361898509)) (lf 101167352135846) (lf 1810525) (lf 3547567)) (node (lf 12550627467) (lf 811075) (lf 136905372803273) (lf 3391859)) (node (lf 11879653543) (lf 128656686538890) (lf 7852548147) (lf 11677319196))) (node (node (node (lf 13355835527) (lf 827459) (lf 13355835527) (lf 13355835527)) (lf 131953275027624) (lf 1761367) (lf 3383707)) (node (lf 10403111059) (lf 66524279021593) (lf 1810641) (lf 3539279)) (node (lf 1368227) (lf 47834057990151) (lf 1630361895557480490) (lf 3219847)) (node (lf 90068884478223274941366282) (lf 15906480269) (lf 66528305913909) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 14362034262) (lf 5033517067) (lf 5033517067)) (lf 819754100241744018) (lf 119311441649815) (lf 3211559)) (node (lf 30238247673875) (lf 12685107371) (lf 2007269) (lf 3490139)) (node (lf 30239724216359) (lf 1035945575462789254) (lf 68727060930605) (lf 11677319184)) (node (lf 4094009387) (lf 113813011087502) (lf 136905641238745) (lf 15436374118))) (node (node (node (lf 13691363466) (lf 15436914790) (lf 13691363466) (lf 13691363466)) (lf 12685058197) (lf 136903762043093) (lf 3424567)) (node (lf 48929945346069) (lf 8389107757) (lf 66528037642343) (lf 3342697)) (node (lf 100617059360903) (lf 15638143177) (lf 62129722695761) (lf 11677319192)) (node (lf 1433647) (lf 1080978823360118984) (lf 14020102025498824900700) (lf 15369355310)))) (node (node (node (node (lf 89070240874630) (lf 117660227125306) (lf 89070240874630) (lf 89070240874630)) (lf 3288719377) (lf 7852499029) (lf 1056881)) (node (lf 10035389090457605750792) (lf 1515577) (lf 51133398229021) (lf 3260741)) (node (lf 10478164998020038606868) (lf 1679561) (lf 9150666052579048063144) (lf 3539315)) (node (lf 15637815465) (lf 7315497035) (lf 203417436569650) (lf 13825064988))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32439150206995) (lf 52232775721031) (lf 3227925)) (node (lf 14161240211) (lf 136351858475188) (lf 7181492323) (lf 3342675)) (node (lf 10773348927599370633250) (lf 98531217821732469624815622) (lf 130307900137643) (lf 3441021)) (node (lf 129204361732267) (lf 12322848423588720623686) (lf 136905641074869) (lf 548899))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 4094074931) (lf 118761685926038) (lf 3391789)) (node (lf 47832447000599) (lf 12550758555) (lf 56631493189671) (lf 3162467)) (node (lf 56628540153895) (lf 5973286983) (lf 110016824881924623227781164) (lf 13825064976)) (node (lf 7315365933) (lf 44535523123217) (lf 136905574121656) (lf 16107462768))) (node (node (node (lf 43431850270731) (lf 16108003440) (lf 43431850270731) (lf 43431850270731)) (lf 31339772796967) (lf 16711885013) (lf 3359035)) (node (lf 10330428896601853558792) (lf 138551150198964) (lf 66527500754985) (lf 3457387)) (node (lf 6715398561535624495238) (lf 58829979623499) (lf 13577380161132188991536) (lf 13825064984)) (node (lf 1360113478899417126) (lf 6107603027) (lf 16980549869) (lf 136351119769646)))) (node (node (node (node (lf 4764852231) (lf 126456320278586) (lf 4764852231) (lf 4764852231)) (lf 7583703085) (lf 14832804051) (lf 3293443)) (node (lf 3422740499) (lf 8120639543) (lf 16980353237) (lf 3211591)) (node (lf 1269903) (lf 1876173) (lf 1925227) (lf 3342709)) (node (lf 32438747504683) (lf 7315496973) (lf 8389599349) (lf 1875996))) (node (node (node (lf 11275411590) (lf 13825163342) (lf 11275411590) (lf 11275411590)) (lf 3959873587) (lf 52232641470487) (lf 3522845)) (node (lf 46732801122323) (lf 33539064487979) (lf 1876069) (lf 3424599)) (node (lf 1417385) (lf 127008023060679) (lf 1062978719843958954) (lf 3408255)) (node (lf 129204361715851) (lf 114912858300615) (lf 2039929) (lf 14362001443))) (node (node (node (lf 13624369291) (lf 827482) (lf 13624369291) (lf 13624369291)) (lf 7852236853) (lf 66526426882133) (lf 3506479)) (node (lf 14429642899) (lf 4094124077) (lf 1612345298024710182) (lf 3408231)) (node (lf 56628540137479) (lf 7047159881) (lf 139104396091597) (lf 15435874320)) (node (lf 12684992683) (lf 12396716465226540220488) (lf 2072811) (lf 16912769148))) (node (node (node (lf 11745222795) (lf 16913309820) (lf 11745222795) (lf 11745222795)) (lf 1396146674501828630) (lf 51133398278219) (lf 3522875)) (node (lf 1269787) (lf 1441222253529727024) (lf 108807456308923179341512744) (lf 3342701)) (node (lf 1384489) (lf 58829979607051) (lf 132507057856689) (lf 1875992)) (node (lf 97318524510375) (lf 5839151123) (lf 16980484285) (lf 113261912113206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126456051843126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96768768688294) (lf 14228807826) (lf 1056863)) (node (node (lf 113811198697607) (lf 131957099724906) (lf 113811198697607) (lf 113811198697607)) (lf 101717107859607) (lf 12765570287955624935450) (lf 3440961)) (node (lf 50031738707987) (lf 581699) (lf 132506789404841) (lf 3482023)) (node (lf 7046832169) (lf 129206509461643) (lf 132506722107568) (lf 16912449560))) (node (node (node (lf 11208302727) (lf 13825065027) (lf 11208302727) (lf 11208302727)) (lf 132503030849705) (lf 16443482325) (lf 3482023)) (node (lf 10134659219) (lf 3825541145) (lf 6376054863) (lf 3440975)) (node (lf 352291) (lf 56630151028807) (lf 1630362445917470794) (lf 3449251)) (node (lf 58827026554891) (lf 15906513101) (lf 7852433461) (lf 16912449564))) (node (node (node (lf 2885804043) (lf 131955220676686) (lf 2885804043) (lf 2885804043)) (lf 100617462112403) (lf 12617996333166656798742) (lf 3309861)) (node (lf 14228299922) (lf 1414163272302936090) (lf 1876195) (lf 3391835)) (node (lf 1876149) (lf 1035945575865450695) (lf 68726792478797) (lf 196624)) (node (lf 8633913990596238000266) (lf 936862535504150670) (lf 13872528070710125199416) (lf 1335397))) (node (node (node (lf 42333143965709) (lf 16643981402) (lf 42333143965709) (lf 42333143965709)) (lf 12685090997) (lf 66526426865689) (lf 3391797)) (node (lf 118209782145159) (lf 4094074909) (lf 127558852591782) (lf 3211625)) (node (lf 127005338443943) (lf 14564335817) (lf 9298226494919463764140) (lf 229400)) (node (lf 15906349229) (lf 16174948559) (lf 68727329366109) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 138550679928886) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 7852433491) (lf 1056893)) (node (node (lf 44533509398543) (lf 138554572243056) (lf 44533509398543) (lf 44533509398543)) (lf 101167352135830) (lf 68725718605909) (lf 3178821)) (node (lf 102264984453258) (lf 598083) (lf 136905372803241) (lf 3424627)) (node (lf 12416524455) (lf 1679437) (lf 7852417075) (lf 12214255644))) (node (node (node (lf 11208417415) (lf 1876035) (lf 11208417415) (lf 11208417415)) (lf 131953275011240) (lf 52232775721043) (lf 3326221)) (node (lf 12013723795) (lf 136901614297269) (lf 1777873) (lf 3211601)) (node (lf 1400995) (lf 56630151012359) (lf 15906726115) (lf 3375485)) (node (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 112434676557187076642734132) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 837768498751226002) (lf 118211661586583) (lf 3162411)) (node (lf 47830433718291) (lf 102816351084699) (lf 1892455) (lf 3539291)) (node (lf 25841275035655) (lf 1035945575865442438) (lf 62129722466349) (lf 12214255632)) (node (lf 7315234859) (lf 1712209) (lf 136905641238713) (lf 15704342563))) (node (node (node (lf 13691617421) (lf 15704342629) (lf 13691617421) (lf 13691617421)) (lf 16443220149) (lf 14564384969) (lf 3473719)) (node (lf 48929945346057) (lf 8389107741) (lf 62129454243913) (lf 3359083)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 62129722695729) (lf 12214255640)) (node (lf 26941189349415) (lf 1728595) (lf 14020102025498824900668) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 12482986042) (lf 1105927) (lf 1105927)) (lf 7583703087) (lf 7852433429) (lf 3162371)) (node (lf 10035389090457605734408) (lf 3825655861) (lf 68725718605853) (lf 3293509)) (node (lf 10478164998020038606860) (lf 1745097) (lf 8855486620552901755048) (lf 3178869)) (node (lf 12416524425) (lf 6241787981) (lf 203417436438578) (lf 14362001436))) (node (node (node (lf 13745036271623) (lf 16643981379) (lf 13745036271623) (lf 13745036271623)) (lf 3959857203) (lf 52232775720983) (lf 3424537)) (node (lf 14161436819) (lf 136351858475176) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 1384611) (lf 118211393167559) (lf 15772442827) (lf 3539325)) (node (lf 102815948431499) (lf 12322848423588720623630) (lf 1135043461982748884) (lf 1335363))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 7852171315) (lf 118761685827734) (lf 3359023)) (node (lf 47832446984211) (lf 846779546229620890) (lf 1612345848116297798) (lf 3309923)) (node (lf 30239724199943) (lf 7047028807) (lf 139104396091627) (lf 14362001424)) (node (lf 7315234829) (lf 62127843434513) (lf 136905573990584) (lf 16643981347))) (node (node (node (lf 25839664226311) (lf 16643981413) (lf 25839664226311) (lf 25839664226311)) (lf 31339772698647) (lf 16711885001) (lf 3391803)) (node (lf 10330573028832560988180) (lf 138551150149804) (lf 66528037642313) (lf 3539307)) (node (lf 8486285992611741450374) (lf 58829979639883) (lf 13577380161132188794928) (lf 14362001432)) (node (lf 1360113478899417102) (lf 5704933395) (lf 16980549853) (lf 138550143057966)))) (node (node (node (node (lf 2617434119) (lf 128655343566906) (lf 2617434119) (lf 2617434119)) (lf 3288670225) (lf 16443416787) (lf 3326211)) (node (lf 5570224147) (lf 66524279136281) (lf 16980353229) (lf 3244363)) (node (lf 1237135) (lf 1876181) (lf 59930565173323) (lf 3252619)) (node (lf 58827026571307) (lf 14027432139) (lf 8121131093) (lf 15435874332))) (node (node (node (lf 109962438189190) (lf 13825253454) (lf 109962438189190) (lf 109962438189190)) (lf 3691405331) (lf 47834326425623) (lf 3178789)) (node (lf 29139004497941) (lf 33539064422427) (lf 827491) (lf 3473751)) (node (lf 1482921) (lf 127008023109831) (lf 1941613) (lf 3441023)) (node (lf 129205167022219) (lf 114912858267791) (lf 66528306077785) (lf 14362632278))) (node (node (node (lf 13624500363) (lf 1876058) (lf 13624500363) (lf 13624500363)) (lf 93091568025198314593337364) (lf 48934106603545) (lf 3522863)) (node (lf 118209782145171) (lf 4094124061) (lf 128108608413863) (lf 3424615)) (node (lf 88858040197222780681601030) (lf 7047028745) (lf 139104396091565) (lf 15704342544)) (node (lf 15906218155) (lf 14027448525) (lf 2072763) (lf 100067235512366))) (node (node (node (lf 13892706443) (lf 128658296356966) (lf 13892706443) (lf 13892706443)) (lf 1396146674501730326) (lf 52232909905947) (lf 3277117)) (node (lf 50029725442067) (lf 175930450870328) (lf 108807751456828358694338600) (lf 3285391)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 132506789224625) (lf 15435874328)) (node (lf 97318524510351) (lf 6107586579) (lf 16980353213) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224e11182170e99 0x2256183830d09ad 0x225e092812b09b1 0xf2244cc3670641) (w 0x1d8a44dc3cd06c2 0x224c2bc489d8446 0x1b6e39d86da913f 0x1cec34148a18d06)) (q (w 0x1a2e315868a9147 0x1a1c452c7270e49 0x22a61118302914f 0x1712455c73b0cad) (w 0x1ce430448ad89da 0x1c942e448af8c5a 0x1cec39c48b18c4a 0x22d636d87209167))) (q (q (w 0x1b8245bc73b0ce9 0x22ee26e88b98c4e 0x1c8245ec18f051d 0x22fe30488b39166) (w 0xa3a32bc8a30cad 0x64428d48c1852a 0x231601483ca9187 0xf2c463c39f1131)) (q (w 0x232e39d87009193 0x18242bc88cd8e72 0x190c38f86fa919f 0x6ec10645538aa6) (w 0x234e0ac81f491a3 0x182246ac2170605 0xb7c3d148d78e86 0x236e065828e91b3)))) (q (q (q (w 0xf3246ec14b0525 0x13b444f48c99192 0x23860d281f691bf 0x48a471c5c30af1) (w 0xa7413d48e581ca 0x23a617082fc91cf 0x23ae10b81f50cae 0x23b62c383a70b05)) (q (w 0xd841a583e10641 0x2194112858291df 0x1a0a478c53f0a82 0x155c2c048f3916e) (w 0x23de281858291eb 0x231a31ac71f0c69 0x5bc27148c78836 0x23ee3df801491f3))) (q (q (w 0x23f63ef80890ff9 0x1aaa354c7070d51 0x197632e86ab8da6 0x1a12336c6250cd9) (w 0xc0447fc7310e66 0x1b1639d86c49203 0x19da33dc6290cf5 0x19ec36649038e66)) (q (w 0x1f0e3e180148cf7 0x216a482c6c50e5d 0x52483c8690946 0x1ecc00a49098fba) (w 0xc4c31086988f67 0xcfc1e1490b8c92 0x1cfe39f8608921b 0x243e24f849d0641))))) (q (q (q (q (w 0x24463f480891079 0x244e25284a71099 0x24563e1807f1079 0x7e448bc6270cb5) (w 0xf7c19049198d12 0x1ffc25188009237 0x2144251885e923b 0xc843e48014923f)) (q (w 0x248639d86688f93 0x1a0a491c8a70b91 0x249e13f89259242 0x1af2314c6290ce1) (w 0x1cec35c46bd8e4e 0x1ebe3d780148d73 0x196c494c7070e81 0x197a32dc1f90c12))) (q (q (w 0x24ae0fc865f8c56 0x2162496c6bd0d4d 0x24c63ff892f853a 0x1cc2499c16f0525) (w 0x22410449358e66 0x21443df8148926f 0x24e634783128f7f 0x1f7643e87dd0291)) (q (w 0x188609a86210c91 0x188e311870d0b2d 0x192609681310525 0x24ee086810b0f85) (w 0x43449ec07d0245 0x25060448122927f 0xb122a9c5530269 0x24641804943847a)))) (q (q (q (w 0x251e39d86a2928b 0x1aec363c7330d8d 0x12c24a5c4851293 0x1434487832107d2) (w 0x25362eb85d90b62 0x253e4428503111d 0x223a4a8c61310b1 0x214a4a9c84b07ce)) (q (w 0x1afa4aac8570a06 0x256626d89579172 0x139a4adc7270d4d 0x5bc106495d82de) (w 0xf241a6805f12bf 0x21824b0c0810796 0xb7c3d3496387f2 0x228c39c496585c2))) (q (q (w 0xbbc39cc6090602 0x207416f879e9147 0x25a60dc820c92cf 0x25ae3c682ef0fed) (w 0x25b63d082ef1115 0x524b7c4ed09b5 0x192400a47ab8f56 0x1eee3dd80148c93)) (q (w 0x161a4b8c1b90411 0x100c22a48ef91de 0x5de096817692e7 0x16142c183690a31) (w 0x25de132824e92eb 0x17523a1c6d30e85 0xa3a4bcc4c9099a 0x189c382497b8496)))))) (q (q (q (q (q (w 0x132c1d3856892fb 0x1bbe39d86ee92ff 0xd0c1e549818e42 0x18b433a82c69307) (w 0xadc09f82b4930b 0xade10a8302856b 0x181c10a89190605 0x1c3e393870e930f)) (q (w 0xf344c4c39f0715 0x1cec385498b8796 0x17c239dc6830e17 0x2c087498d8b3a) (w 0x26460c98228931f 0x17c44c9c8ff05fd 0x20040ac8860932b 0x26660ac8986932f))) (q (q (w 0x172a4cdc8ff0be1 0x189439a499d8e42 0xf2a312c7250be2 0x132c2b34725879e) (w 0x17b449a8722933f 0x1a0c17f49a18b8e 0x269647982c49347 0x1cac30b49a785fe)) (q (w 0x4d4003863f1353 0x26b60cf81a71357 0x1c324d7c59f0b91 0x1c2c390470d8e66) (w 0x26ce10785849363 0xc024dac29d1111 0x195c18049b785de 0x185c00349b983ee)))) (q (q (q (w 0xd841a646178c32 0x26ee49a87028c33 0x165a4dec0310795 0x8f416149bf8b3a) (w 0xf3430c83c89383 0x270e25a852c8c33 0x19624e2c1db038d 0x82a33bc6770e66)) (q (w 0x9f24e3c20d138a 0x18b433489c9847a 0x832334c2ff0d06 0x271e4e3812d025e) (w 0x272e14d829d0f09 0xbfc479c8f3058d 0x1fd24e6c60705c2 0x1f7a4e7c823034a))) (q (q (w 0x56413f49d1853a 0x27561f2832093a7 0x17ca315c62b0cf9 0x32c091467d8a7e) (w 0x27660ac84dc93af 0x12e609984c70971 0xb1a4edc6270cdd 0x18b410686750336)) (q (w 0x19d614e83028c5b 0x1a8a4eec4ed0b95 0x189c34446a39196 0x52c0cd820c8c4f) (w 0x181c16f89a69197 0x189e3138704934f 0x8f44d347058606 0x278611e859893bf))))) (q (q (q (q (w 0x9f24f1c4230b71 0x1bd24f2c2ff124a 0x27a633c89e78e0e 0x27ae0ee81e10411) (w 0x8324f6c18d0411 0x1b824f7c9c700b6 0x69429549db93b6 0x1bc639986f093e3)) (q (w 0x27a429449f38cd6 0xf941e549e9858e 0x27de31582c293eb 0x16024fcc5050b01) (w 0x1cac35849fb8a7e 0x1ac618984010d1e 0x212a4fec4eb09ad 0xf9c25849ff8b3a))) (q (q (w 0x21404487aa9403 0x2816107820a9407 0x1d82454c6071151 0x172a503c7f3042a) (w 0x85c5034a0988ca 0x224c5034a0b83da 0x277630389dc940f 0x1c02506c5410be5)) (q (w 0xbc0914a0f8d72 0x11ac1904a11810a 0x284e22c8455066e 0x115450ac3630695) (w 0xcdc22b4a1788b2 0xef422b4a1988de 0xc8420d841d0962 0x15da50dca191426)))) (q (q (q (w 0x1c9c36f4a1d8a82 0x22f645e8176943f 0x1162510c33f0799 0xc82511c02f0066) (w 0x2241e44a258842 0xac01983c4944f 0x28ae0a1822e9453 0x1462463c8c708ad)) (q (w 0x28b62c08585032a 0x28be235846f0641 0x11621c6c05d0719 0xf9c2c24a318682) (w 0x28d623b83209467 0xa4a4d9c53f1365 0x4f415c4a378462 0x28ee51784569473))) (q (q (w 0x16ea51ec41d0641 0x28fe2e985d904d6 0x29062ce84650b91 0x8ae116813d0455) (w 0x9fa116c1930565 0x174a4edc4db13b6 0x1762521c4eb0b36 0x291e14a8a4589d6)) (q (w 0x145a524c41d080d 0x292e2e985d70332 0x8bc0c981950bb1 0x2936105820d0366) (w 0xf2a527c1bd0419 0x279c2954a51823e 0x246e1f1891a94a7 0xf0a52ac0890799))))))) (q (q (q (q (q (q (w 0x128c47d4a5787ce 0x22f41494a598f86 0x1dae3b5801494b7 0x297642084a510bd) (w 0xc4c00389a90d1d 0x2ec01d80371353 0x297e07b80f90182 0x298642484a510cd)) (q (w 0x1eea09bc1370029 0xc82531c7c3094a 0x133451f4a6587d6 0x12943fe4a678ba6) (w 0x12943bc4a699002 0x106c2034a6b8eea 0x1164537c45714db 0x20ea539c02d14e3))) (q (q (w 0x29d6489883d0946 0x4d253bc34d0789 0x129c3f3490b9216 0x128c40b4a798fca) (w 0x4143cb4a7b902a 0x128c4304a7d909a 0x128c3f44a7f90a6 0x128c3bc4a818fce)) (q (w 0xa6c3b64a838eee 0x125c2f94a858fbe 0x2192543c6070a82 0xd22544c8570946) (w 0x26941804a8b86c6 0x144423985d2934b 0x174c0cc85d6951b 0x9f44928302951f)))) (q (q (q (w 0x2a46123828e924b 0x22ce30488b30b91 0x1b1c39e4a938b3a 0x2a5e3048483152b) (w 0xe601c82ad01f1 0xdce1b983791351 0xbfa1bcc47108a9 0xbfa54cc60f05de)) (q (w 0x159a491c6131246 0xb042cc45678752 0x15042934a9b8a5a 0x2a7e2818586953b) (w 0xfc61fd83f11351 0xfee10784eb0b0d 0x2a8615583030b96 0x299251ac4751469))) (q (q (w 0x7942b34a6587d2 0x1b2a551c5870b02 0x14b424186f50e0e 0x2a9619f84588deb) (w 0xf224f6c9ed0419 0x1a82553c05d00aa 0x1c1c0861f0d02 0x9f431486c09553)) (q (w 0x5ac28384e28c53 0x2ab60c681769557 0x1d0e30487430d81 0x1cf2557c73d0c11) (w 0x1cc630487310e66 0x1a64189473d8bda 0x2ac639785ee8d33 0x1b8630489290dc1))))) (q (q (q (q (w 0x15ec2e9492989ae 0x1b0636986c09567 0x1d1255ac3cf0769 0x18241648ab78c56) (w 0x2aee3458a989573 0x1d14339c68d0ce5 0x115255ec60904fa 0xf0a55fc4510062)) (q (w 0xb12560c3c9005a 0xf9c5604ac385ca 0x2b1e3398280958b 0x2b2655f834b08a1) (w 0x2b2e1e18ac10699 0x12c2566c4711495 0x22fc4564acf88e2 0xa3c0178176917f))) (q (q (w 0xe9c2584ad1851a 0x2acc2584ad38752 0x2336466860895ab 0xc4c36a872b0d1d) (w 0x2b5e27684d68d1f 0x176256cc0b1051d 0x2b6e28584e3031e 0x142c56ec16b09c5)) (q (w 0x1a4e349831295bf 0x138427180330691 0x2b8e1a184e895c3 0x230e27088c309d1) (w 0x2b2a572c5030ba5 0x64428b4ae78706 0x1a5e34b831295d3 0x1402575c2ab0ed9)))) (q (q (q (w 0x2bb626b84dd0306 0x1b32577c4711591 0x2adc30446cd8da6 0x1fbc45f87f28da7) (w 0x29e42358ac8956f 0x1b4e36982c494f3 0x15e236fc95b0dbd 0x2a54242495b879e)) (q (w 0xcac1da4a958c12 0x2bce19f845095e3 0x248a57ac5030b01 0xcc1494af78556) (w 0x2bee19183b895f3 0x237a57ec29b0605 0x4c412748df879e 0x5d60968174849f))) (q (q (w 0x16da0bdc12d02f5 0x13342dc45b7899a 0x16ee26685ba8b73 0x93225dc1330975) (w 0x4bc0e0424d8262 0x70e09781c28383 0x7120e3c12f038d 0x4b40bc41c5825e)) (q (w 0x1596265856482f3 0x144a28ac4c90a29 0x132428b45138992 0x146e264851a8a2f) (w 0x158a2b4c4cb0ad1 0x132428c45638996 0x25de09889768a33 0x278a501c07f1405)))))) (q (q (q (q (q (w 0x4bc4e249e3899a 0x6b609381ac938b 0x13f2456c6111159 0xc1c19a44fd8982) (w 0xe061848380866b 0x6ba1bfc30906fd 0x130427f41af824e 0x1406260850089ff)) (q (w 0x90a2d7c4c50b5d 0x4940af42438252 0x1556261855482bf 0x10022a8c4c30aa1) (w 0x49c0d544018616 0x58e09281628357 0xcca0b0c12502c1 0x4ac25b4333860e))) (q (q (w 0x293e03e8a4e896f 0x23aa554c3091551 0x49c4d648eb8c2a 0xdce1848372935b) (w 0x25321f8c30b07e1 0x183c451494d92f2 0x293603e8a4c9147 0x1a30ec61d000d)) (q (w 0x186c003461f8c3e 0x186e31f8134800f 0x4d231fc6410269 0x191409a46418c86) (w 0x4d632381348c87 0x97a0ecc65503b1 0x1a44189425f8cce 0xc4e34a83128c8b)))) (q (q (q (w 0x182220cc6b70831 0x1d0430446478e8a 0x18ee399863a8c13 0x97a0ecc73303b1) (w 0x1ccc20c425f8e66 0x18de39386368833 0x18ca318c7070c61 0x1a3431e46338d1a)) (q (w 0x195639586d48c7b 0x192a333c72b0d35 0x1cac327464b8e56 0x198639686608c9f) (w 0x18fa003c72d000d 0x1cb4322463f8e5a 0x1a3638f86e88c8b 0x1a4a320c71f0c81))) (q (q (w 0x1bfc32146918e3e 0xc4e37f83128c87 0x1a5a30ec6d10c39 0x1a0431746938da2) (w 0x199634086648c5f 0x5230fc6810c3d 0x4ec00a412d825a 0x4ce09980148277)) (q (w 0x52097c12f0029 0x4e400a41318262 0x1a063db80148273 0x5234ac7c70029) (w 0x1f5400a46978f9a 0x1ade3c580148d37 0x52368c7d90029 0x1d2c00a46d58fa2))))) (q (q (q (q (w 0x360068148802b 0x522008c0110291 0xc3425b40138026 0x131c25d4149897e) (w 0x12ee30788e8896f 0x135a374c00912c1 0x117434946ff92ae 0xc8c1e1470788c2)) (q (w 0x1c9e232876c8e3f 0x1a92395c37715e1 0x1cac3f2472d8d8e 0x161a399c3cf07ce) (w 0x267c0f2813d0a32 0x2b0a3a2ca2d0e83 0x3944e8474b820a 0x1ede01582928f17))) (q (q (w 0x1f1e008800d0261 0xaac3e6c105134d 0x1f5616f82fe8fa3 0x242a3ecc3a90b09) (w 0xaac18148e986b2 0x13cc27a890a92c3 0x2c0588a5a89e7 0x2b0e457868293a3)) (q (w 0xeea578c8cd0aed 0x15745164aff925a 0x2c0e4a4848a9603 0xf0c582c0590715) (w 0x2bcc3f24b078796 0x161c0f2899e9613 0x279c3044b0b8b02 0x2c363f887f3153a)))) (q (q (q (w 0x15da587c2230aed 0x1882588c3cf1126 0x25ac1804b1385da 0x36c0994b159126) (w 0x189c1804b1781c2 0x2b0c1814b1985c2 0x2c760f289909637 0x122a58fc9bb0bdd)) (q (w 0x1a0c1804b218e5a 0xc0c45385ca9647 0x160410784eb164b 0x343d54b278b0a) (w 0x242a594c0110026 0x8c44604b2b8342 0x2bc62a08af0965b 0x1a9a597ca070e71))) (q (q (w 0xdca598c5930e1e 0x1cb42414b3387fe 0xddc25283f90e66 0x1212399c3e70fca) (w 0x1cc42f84905920a 0x2a042528b08966b 0x1b343714b098fd2 0xddc19584d70906)) (q (w 0x2ce656182fe966f 0x17cc59dc53f0b09 0x17c259ec935041e 0x24161728105120a) (w 0x2cd63f082e51669 0x15043f885e10fc1 0x2cfe2f885ed05ca 0x1fd42ce87f30e62)))))))) (q (q (q (q (q (q (q (w 0xa7c2e34b41891a 0x394276876d0fbe 0x2c2453c8a130fde 0x1cd44528b411502) (w 0x108424687f3167e 0x1fd42ce878d083a 0x1fb4190849d0fee 0x159c09e8518967f)) (q (w 0x17b25a0ca2d1616 0x24d424185930a3e 0x1c8439186c50e16 0x1c9c2e2451f8b3a) (w 0x12b458584eb0a3e 0x24143f085e10fe2 0x1e3424687e707f2 0x1fdc3fa859d0fd2))) (q (q (w 0x2cfc3f68321093a 0x1c8e2ce8b348a3f 0x171a393c6a90775 0x13ac45787210f16) (w 0x1c8c2f084ad1616 0x1084246851f08aa 0x1fd42ce878d083a 0x1fb4190849d0fee)) (q (w 0x14c41e4451f967e 0x3745168b411406 0x2c2453c8a1307ce 0x108459f851f1502) (w 0x1fb4190841d093a 0x1f840828a948a3f 0xc123c5c3f90e47 0x224c59ac7370d16)))) (q (q (q (w 0xa543fb896b0be6 0x1e2c2f087f10a82 0x1e343fb848d0fe6 0x2cfe1a683ca8f17) (w 0xe2c5a0c0590012 0x1f945a2cacb1687 0x1fc425a8733166e 0x2b943f787230bc2)) (q (w 0x12343f383f90f16 0x175c3f4878d093a 0x109c28f85d309d6 0x1cce3f683210842) (w 0x17c43a5858f0909 0x1cbc48186c70f17 0x41417288af155e 0xed25a4c7e1168f))) (q (q (w 0x1d325a5c5730d46 0x15041bb8b4b07ae 0x1f945a485e10fe2 0x1fb43f98a4b15e6) (w 0xc8c2e984eb0f1a 0x163c2f8474d88a2 0x22dc49a874b1697 0xb9417f86830d0a)) (q (w 0xa542f087e10e46 0x1fc425a89288e47 0x1d3457287ef0e46 0x123439984510646) (w 0x1e3424e87f7083a 0x174c27585d70fd2 0xc8421084270a3e 0xb5c2f147238fda))))) (q (q (q (q (w 0xe1c02f826104ce 0x1eac08d83c90566 0xf9c06e80e51406 0x29e422a8abf1496) (w 0x175c3918a811612 0x1074213851f151e 0x1fb41908421093a 0x1c8e48085f08a3f)) (q (w 0x1cce2ce849705de 0xac096474d9126 0xbbc31285c88f57 0x1baa312c59d092e) (w 0x187c37649298d26 0x13f255fc4fd14f3 0x266a5a6c63f0dce 0x1e344b58a99092e))) (q (q (w 0x266e15585e50b3a 0x110c29389e70d7d 0xfe41bb832b096a 0x22b44c08a9c969f) (w 0x2ce24c0c59d096a 0x2d463f08b3985be 0x237c44982ab0e09 0x28043f984b10eda)) (q (w 0x1fbc46fc4a50fca 0x2d42584c7e91612 0x18945a8c7f70bbe 0x2d425a9c2ab0f1a) (w 0x1e343b682ab1336 0x24124cdc7e90fea 0x152c4854905892e 0x2ce43c64b518a9a)))) (q (q (q (w 0xaac17089229673 0x230c29b84b696ab 0x1fbc501833f079a 0x2c2446f8a010806) (w 0x2a04252846b0fca 0x147c3f683210fd2 0x15ca46fc99b0fea 0x2c742c0499b919a)) (q (w 0x2c262818ae09407 0x175a58ec4970f19 0x17c45abc2950b36 0x1e3424b82ef1532) (w 0x11d445786830e5e 0x2d6646f87ed0642 0xa542ef8b390fc1 0x2d643fb85b10bae))) (q (q (w 0x237c3f6832108ea 0x2d6617087389673 0x1e2e24b81050f15 0xc0c313c6270af1) (w 0x2ce659c87e896b7 0x2d763f284a50fd1 0x24061778901150d 0x25f42f88a430af1)) (q (w 0xc043428689126a 0x1e343fb896b092e 0x13ac3138300950f 0x16c43f085d305be) (w 0x1e344498a870bbe 0x1fcc25883cf0fd2 0x2ce45ae84751402 0x1fb4190851f11be)))))) (q (q (q (q (q (w 0x189e05b89d08a3f 0x25843b648df880e 0x1d343c648939126 0x258610787328e9b) (w 0x12c41d485850f1a 0x1d363a687f307d2 0xfa43c682df165d 0x127c2ef84b10fc2)) (q (w 0x1fa428f874d0fee 0x13ac2c0474d8fea 0x2a1e1bb8a9693a3 0xcd6322869d0669) (w 0x2ca254bc371152d 0x188437e4b298fda 0x2d7e2a085ec9673 0x115c22880b1080d))) (q (q (w 0x154637d855096c3 0x13825b1c4b709c1 0xd842c04b65867a 0xda42c14b6786ca) (w 0x641dd4b698b0a 0xed25b5c32d088e 0x115a5b6c3970726 0xe4c2934b6f8646)) (q (w 0x1a3437d43938736 0x2dc631086ec8d1b 0x138a5b9c59d16bd 0x135a5bac4e906ca) (w 0xdb447a49d193a2 0x1a0c18148f586ce 0x2de6059828e96ef 0x110a5bdc32309c1)))) (q (q (q (w 0x2bac5494b7d8656 0x191c3458b1495d7 0x116c5754b7f8fe6 0xfac1f4851e95d7) (w 0x2c543f94b818962 0x191c3458aeb1702 0x2d82575c7f50fee 0x2d8258ac31706c2)) (q (w 0x128219ec317067a 0x1d345c1c315062e 0x2c2a3a6caeb0956 0x165a282c3150a0a) (w 0x5242c94aeb87de 0x116c5a9876c970b 0x224a5a9c7f51702 0x2d4c3f986470d16))) (q (q (w 0x1f82449c7f50fd2 0x121c0828b538bbe 0x12341bb88d70d9a 0x1d3444987e90f1a) (w 0x224c2ee87f09127 0x188438e474d8e9a 0x2e062cd85d49127 0x6b632086510359)) (q (w 0x5d25c3c0e308ad 0x2e2627184e10066 0xa4c1488261049d 0x2e3607081731717) (w 0x2bea5c7c2950605 0x2bee091845700e2 0xc825c8c50d0641 0x13825c9c47308da))))) (q (q (q (q (w 0x14245b24b958a12 0x13841b18ae096cb 0x2e662138a3e972f 0x22625cdc50315ca) (w 0x28fa44cc421074a 0x16025cec3170a1a 0xb8417f4b9f8ab2 0x2e8e17083009743)) (q (w 0xbc0c7828702e9 0x1752272c45709ca 0x28fa5d2c5b3055e 0x6aa5d3c31706d2) (w 0x164a5d4c61b0c9e 0xa4a5d5c73f0e1e 0x9bc2dd4bad8496 0x2ec615885d8975f))) (q (q (w 0x64c2ec4bb38a16 0x2ed62ab850f0b06 0x147a5dbc1db0451 0x1e325dcc3170636) (w 0x2c742f087e1168e 0x48a5ddc7e90fee 0xe845674bbd80e2 0x2c642bc4bbf873e)) (q (w 0x145c09f85ba9633 0x2eee2ee8bba9783 0x2c74543858b0bd9 0xddc4578b0d0e5e) (w 0x1fc43f985410fd2 0x1fb451f85031776 0x2f0e3fb8bb90e9a 0xc8c1958b610fcd)))) (q (q (q (w 0x149c29f89d1178b 0x2c3450f86f114ca 0x1fbc25a873f155e 0xddc3f687f71786) (w 0x2ee43f48bbb0fe2 0x2f0e1e784b0961b 0x1fb4586890f113e 0x14243f988af0e02)) (q (w 0x227e3a684eb0a06 0x12345e18b7b0769 0x235c35583f9150e 0x1fc43f48377113e) (w 0x2b3a5bdcbbb096e 0x13944878323156a 0x1aac5bd87e716ca 0xddc25b87ed11ae))) (q (q (w 0x2c343f48bbb0fe2 0x13963a6889f0bb2 0x73c576868d0aa9 0x14b41ad83990ada) (w 0x1bc41da84d70a4e 0x1cfc55786ab143e 0x1fbc25a8bc511ae 0x2ee458685e509ca)) (q (w 0x1fac5dd87f106ee 0x13963f4874d0b7a 0xdca2b6c3f51665 0x164c2cc85a30142) (w 0xfe45be456d8ada 0x5242d1868e8d1b 0xa3c11885990b2e 0x32c06a83250fbe))))))) (q (q (q (q (q (q (w 0x1c3c34684450886 0x174446b873f0d82 0xe3c22d87e30fd6 0xfe43b687ed146a) (w 0x13943a684710fce 0xc942b645a38fd2 0x110c241848501a6 0x1b04366870f088a)) (q (w 0x15b61fc88d70e7e 0x15b2347ca65173d 0x1fac5cb84b3163a 0x1db422d83b10f52) (w 0x13943a684710fce 0x15b628e85a30fd2 0x1fda2d1c7430d19 0x168c3f7856d0bba))) (q (q (w 0x139422d84710fce 0x26a22b6c74d0fd2 0x1e343a1c1030922 0x110c24580cf064a) (w 0x1b043668b6b088a 0xddc54388d70d56 0x1db41fc856d0fe2 0x28d4238838f0fce)) (q (w 0x1fb43f484e508b6 0x1d343d487e30fd6 0x15b656d8b8889cb 0x1c7a3a6c4f116a1) (w 0xb943c547a986e2 0x110c3d484828f17 0x138235cc6b90d8a 0xd8c565489f867e)))) (q (q (q (w 0x12d426b4ab58786 0x243419187ef161b 0x16d42eb4b1d8786 0xd0446284569667) (w 0xc5c2d88a4a918b 0x2dee20f832096cb 0x2df6287850302ed 0x164c2cc82570b5d)) (q (w 0x2f162d88320973f 0x2d825e3c0451355 0xf225e4c317066e 0x3945524bcb80ae) (w 0x1a76322869c979b 0x2f3e10e82210c41 0x28925e8c02b02e9 0x1c41e44bd38742))) (q (q (w 0x2f5e1b283c297ab 0x11525ecc3870791 0xe8c2c04bdb81be 0xf84281890d17bb) (w 0x2f861c183c297bf 0x2b9a4eac3e113a9 0x64c2c34ae7862a 0x243458283ca97c7)) (q (w 0xe8c3a04b05867e 0x2f765ee8b0a8e83 0x28f23a0c7411459 0x140c44f4a3d8742) (w 0x2f9e1ad84d697cb 0x2bca5f4c1a90a59 0x2fae19f84570162 0x2fb6270836d1185))))) (q (q (q (q (w 0x165a5f7c6c10e25 0xce45ca4bf18b36 0x2fce0c68174972b 0x110a5fac3f90889) (w 0x167455b4bf787f2 0x2fee2ce892297f3 0xfe424189490891 0xf0c1c184b697fb)) (q (w 0x2fe25ffc3151186 0x11c419f87f5145a 0x13943f28bb91236 0x2ffa5fcc45b0fda) (w 0x2ee448d8ab7067e 0x1fd43f684e50fca 0xfbc08f8aa4956f 0xf0c1c18741152e))) (q (q (w 0x14fc39e4a978796 0x167455b8a9717f2 0x11c42378a2f0fea 0x13943f28bb91236) (w 0x1fdc3f484970fda 0x281a54bc45b0f1a 0x17cc107853f0b0a 0x1a0c397896b0602)) (q (w 0x2a5c3f383f90d72 0x1f945dc891b08b6 0x1fa424b87ed09ca 0x28fa35cc78d0fee) (w 0x2dcc58e87f509d6 0x287c49a85e10fe2 0x2d1c39f8aaf0fc2 0x1fdc3f484970fe6)))) (q (q (q (w 0x12c425083a10f1a 0x1fb45dc891b0d72 0x2d2254bc4e50fca 0x2c7255bc4970bc2) (w 0x13ac55b87f10dc2 0x1fdc3c68a970b02 0x12841d08ad30fd2 0x2ee448d86b90962)) (q (w 0x1b8627287e50fda 0x1fd233dc67b058d 0x2dfc5cd858512c2 0x2b4c1d086e11596) (w 0x1ae425884a1062a 0x1f945dc891b0fd2 0x1fdc3c687ed09ca 0x2cbc16f8b528d73))) (q (q (w 0xa32370c6b90f1a 0xb6439c49618462 0x160410785cd0c0a 0x28d4487855d0b0a) (w 0x1fb45dc891b08ee 0x2a5e27287e50d72 0x116c3b682ab164d 0x15743f68bb91236)) (q (w 0x13943f286b90a3e 0x2c1a54bca970fea 0x23d618a836311ea 0x2ee448d86e1152e) (w 0x1ae43f684e50fca 0x90c33286988dc3 0x1374209827904ae 0x4141ba85930b32)))))) (q (q (q (q (q (w 0x1214241809b096a 0x1c3c5fb84490fde 0xce436086cd143e 0x2c1c46b873f0646) (w 0x1f9c1fc8bbb0fe2 0x1fa43f187eb1792 0x243c1a8849f091a 0x246c37084b10f1a)) (q (w 0x13943f287ed1772 0x18042e942798d72 0x104e2d985d686eb 0x9e2272c4270641) (w 0x9e2332c7f70c1e 0x1bfa35cc7f30c2a 0x1fc4195868d096a 0x13ac28185dd0fde))) (q (q (w 0x11c42ae87e70b02 0x1b863f6845b146a 0x157c30089910bb5 0x1fae28685810b0e) (w 0x1fb437084b1121e 0x1fd2370c7e50fd2 0x9e43708a978c26 0xd2a370c6b90cca)) (q (w 0x100c22b824f15f2 0x1caa55bcac901ca 0x2adc3f383f91642 0x99c1bb81050566) (w 0x1e344a687f10fc2 0x143c30285dd0bbe 0xfac1e787e50af6 0x16c457287ef093a)))) (q (q (q (w 0x16c42e987ed14ca 0x12bc54b87ed14ca 0x1fa433286b90dc2 0x18ac16346b984f2) (w 0x1f9630a87f28dc3 0x173430281e10451 0x161455bc581032a 0xf7c30a87f30aba)) (q (w 0x1fb423b8a35121e 0x2a5c33286b904f2 0x1fac3f94af984f2 0x12c43f6890f0c2a) (w 0x2a5c332827915f2 0xf9c3f2466584f2 0x9e635c82790cca 0x28d2332c50309c1))) (q (q (w 0x187438d46b987be 0x1fae21185ba8fcb 0x93a3f6c26f0ba9 0x2a5e146829101b6) (w 0x16a62d585a916a1 0x4b22d5c1050909 0x115a57cc02f0162 0x193c0d74b1d8682)) (q (w 0xaac40641af8c36 0x2c86177880e8c9f 0xd0422b841b1191 0x13e45a84b2f9462) (w 0x16744064b4789ee 0xa8c17482fe9693 0xbfc12d85f096a7 0x84c30d4b7385d2))))) (q (q (q (q (w 0x23cc5d14b7f8422 0xa8417f48f385c2 0x84c09a4bbb85b6 0xb7c5914bf98422) (w 0x443d74b23915e 0x1e3a5ffc8050026 0x16742c94b219642 0xac1008bf29803)) (q (w 0x2ffe0068bfe97e7 0xf32601c2250411 0x5e41064c058102 0xfe44a54c0793da) (w 0xcc106494b97ee 0x302e15585c89813 0x303623a868f1469 0xf2a607c16709c5))) (q (q (w 0x2bfc3464c118112 0x2c0c3464aff8656 0x25242214b0387f2 0x228426c49498916) (w 0x2ffe4028bfe9143 0x2c9610b84ed1649 0x13b42e588b509b5 0x6440bc48b58556)) (q (w 0x30560b382069827 0x28b260bc1e10b09 0x12dc2744c198752 0x274645c89d09837) (w 0x16525cccb990ba5 0x2f045254c1d847a 0x9941264bc1947e 0x114457c8456983f)))) (q (q (q (w 0x4f4112897495f3 0x13640f785289843 0x25f445c89e70aea 0x197c0fb4c238c0e) (w 0x166455d8714984b 0xa4c1488231052a 0x181c14d89e4984f 0xa6c49249e585be)) (q (w 0x30a64938302924b 0x71a615c0af0261 0x271c6038179027a 0xf2a616cc0700b6) (w 0xf2a4c4ca551312 0x28c452a88c7918e 0x249c17f4c2f8682 0x249e30382df0536))) (q (q (w 0xa42492c6071249 0x4b41064c3182de 0x38c6174c33825e 0xcfc52a4c2f8112) (w 0x8240c7805f02f2 0x301a61ac0890416 0xf2c1e4833f00be 0x30e614d8c28986f)) (q (w 0x1384274819102e9 0x30f611e827a9877 0x115a33bc677058d 0x30fe1a08a310836) (w 0x1daa493c0d5124d 0x13a2620c77701ba 0xcfc61d4c43867e 0x63c127828e988b))))))))) (q (q (q (q (q (q (q (q (w 0x311e5c58177027e 0x31260ad81511355 0x1d42625c4b50b25 0x8f42cb4c4d8432) (w 0x166c58f8574989f 0x2c7e2ec85d709d6 0x14f2614c6071851 0x1a741994c518972)) (q (w 0x197c0fa469d860e 0x132444f886c98a7 0x85c57e4c55898e 0x28844638aa495fb) (w 0x112c46448c7867e 0x195c0fa4aa58836 0x315e1c283c88caf 0x316618684bf1355))) (q (q (w 0x139a62dc29b04fd 0x160443a4c5d867e 0x115a62fc4c90996 0x31862c08b6706da) (w 0x318e1b6836508ad 0x3196341892104f5 0x175c54782670565 0x31a63018bae98cf)) (q (w 0x28525abcb570b2d 0x285622c8455005a 0x13a2635c45b16dd 0x2e8a636c02b005a) (w 0x36c47d4c6f842a 0x3c0744c7181c2 0x31c40914c738012 0x302e2328c0a98eb)))) (q (q (q (w 0x7d4161814b12c1 0x30aa4b0c65f0c56 0x31de148828d01c2 0x2fea63cc0bf01f5) (w 0xcec4fa4c7b85de 0x2c2c1b283ca93eb 0x140c2714c7d87ca 0x32060a581f498ff)) (q (w 0x320e30380d51871 0x128c3ac8a83042a 0x260e0428982990b 0x2d42643c46517f5) (w 0x3e454484170076 0x175422d850301ee 0x21742cd82570bae 0xf72644c82b0f82))) (q (q (w 0x24c5a886450d5e 0x297c088803b00e6 0x126c24c80f701f2 0x28045a88a888077) (w 0x244c01d845b08c6 0x20ac3e0885d14ea 0x17c424c848d0946 0xee25186071912)) (q (w 0x13ac28185751511 0x17bc2cd85d50223 0x321c43382330076 0x35449284a305de) (w 0x1a1c31b8685126a 0xc0c344863112fa 0xee10a86070536 0x29ea088c6070221))))) (q (q (q (q (w 0x354492823d0bbe 0xec43443dd9506 0x1d64541821507ba 0x5640a68a7f0f32) (w 0x251201dc4a3190a 0x1d643cc82df042a 0x2cc53d812300e2 0x181c06d828f0496)) (q (w 0xa3c169810e87bb 0xf743e1802f1422 0xec4008c770296 0x296201dc4a314ea) (w 0xf7648f800d0026 0x126607080db14b1 0x1774357c59d10d1 0x284619c890e924b))) (q (q (w 0x321e2f0823d14f5 0x20ac42e823f1359 0x322e11e89e49913 0x1e6406a8c8713c9) (w 0x178453d8a830946 0xb0c0a58a3693cb 0xf740f5819b11d6 0x279440084990562)) (q (w 0x218c2f08a7b05ea 0x16c443482ef143a 0x22dc3cc85d304d6 0xf7c036822b0d06) (w 0x13ac0f68b110a7e 0x25f41f38a890af2 0xec14a83030d12 0x181c3ac8215079e)))) (q (q (q (w 0x247c53a84a31236 0x321e1d0838a91d7 0x32240fb80710792 0x12c445589e510c6) (w 0x8cc0a6815711d6 0x35413e8a75190a 0xc0c34189211506 0xa543038759042a)) (q (w 0x5da642c4a30076 0x17740198b9909be 0x28a2644c4b10796 0x69453d893b190e) (w 0x1c40918c8910c6 0x247c0a581f903ea 0x28a625881ed14ea 0x166c21d89fd0ba5))) (q (q (w 0x29fc25a85950b32 0x29d405987c31306 0x126414982310946 0x92c0d28a7a8877) (w 0x1c4042891503ee 0x29d4489843b0246 0x28a4149870b0db6 0x1a0c45588eb0562)) (q (w 0xec14a86070606 0x200424c8759042a 0x1b221dc4a3190a 0x2e6c11581eb0756) (w 0x14fc0fc8c4914fe 0x17cc2d2819b00e2 0xb0c02581230be2 0x264059886905ea)))))) (q (q (q (q (q (w 0x2e2c2ee82df134e 0x10ec43185e114f6 0x72451482930462 0x126415782b107ba) (w 0x12c42468c851002 0x1f0442e891f11d6 0x22ac3cc81ed1056 0x1a1449a8683116e)) (q (w 0x128c3ac82150606 0xbd601d82950c0e 0x309c0d1843d14bd 0x27942f0880114f6) (w 0x17741e48869023e 0x1f0442e84b70706 0x18dc54187991056 0xe3c257845b0d0e))) (q (q (w 0x12cc0fb891f146a 0x22ac0fc814b09c6 0xa5430383030d06 0x29d42518759042a) (w 0xeae01d82f50ba2 0x1264149824b14f5 0x5644318801034a 0x52c1d58a7f15ce)) (q (w 0x22ac53a81f903ee 0x1d6410a83030d06 0x12bc01d82950c0e 0x128c48f82f5146a) (w 0xf241c188628757 0x29ec0a581f5034a 0x48c059810b0526 0x297c06580d51002)))) (q (q (q (w 0x29d41d5807100e6 0x1e6441587c110ba 0x18dc34188ab1506 0x1d6410a83030d0e) (w 0x116c01d82950c0e 0xbd451a838f095e 0x90a1d5c4a3123e 0x12d42cc859304ae)) (q (w 0x198c091810f0576 0x10f406a80cf0c3a 0x1f0442e8a5f0196 0x1f0c00b87991056) (w 0x69c0fb43dd8946 0x2b9c43183dd00e6 0x1f0c042898314fe 0x12bc51a838f0756))) (q (q (w 0x29d448f82f508b6 0x1a0c38588ab1506 0x85418186870c6e 0xa5430384a30eb2) (w 0x280c2c342f58076 0x177448343ab87ce 0x219c27184b70b3a 0x186c0ce8a7a87bb)) (q (w 0x94409186170216 0x264038807300ee 0x29640fc81f50572 0x13e40b9814b031e) (w 0x2a245928a7f07ba 0x172c2e484eb0756 0x219c15a84650932 0x1a1c45588a505ea))))) (q (q (q (q (w 0x2a0c10a83030d06 0x181c01d82950eb2 0x20ac3e0885d14ea 0x218a01dc1ed0946) (w 0x3f416381a5124a 0x185c2a7861a85eb 0xdc05f80bb0aee 0x297c07c80f707b2)) (q (w 0xb7c17a43dd8c0e 0x32c091893b14f6 0x119427c85c907ba 0x20ac3e0885d10ce) (w 0xec03f80410012 0x1a0c45b8a830f32 0x25f43438637114a 0x181c14a83030d12))) (q (q (w 0x29d42518759042a 0xd7c63c813485eb 0x1bb400884ff0392 0x187c30e82af0562) (w 0x35406780d31002 0x20ac3e0885d07ba 0x16f414a80410946 0x19c1ec809686bf)) (q (w 0x34c21dc61f0d32 0x3ec07c80c10176 0x21741af818b09f6 0x104251882b0f82) (w 0x1dc21d40fb852a 0x60c07a81f90176 0xb9c08c435f8316 0xe6c2a780f30c7e)))) (q (q (q (w 0x19c1ec8577012e 0xd7c27f86e70c8a 0x3ec22f8463086e 0x247c26782f50b7a) (w 0x10441587c110ba 0x22ac54187990076 0x18dc342863b0d06 0x1a24318897d0d0e)) (q (w 0x85430382950606 0x186204bc4a30eb2 0x762079c009070e 0xbac0cf80650a8a) (w 0x29da0ecc21501f7 0x247c51a8477070a 0xbd653a807f0012 0x187c0fc801f01e9))) (q (q (w 0x454050808d0122 0x2fc173825f0232 0x18ec34188ab0c42 0xc0c34386370d0a) (w 0xf72046c2150c0e 0x30422f8419087a 0x166c246808d0d32 0xf6417a85d30962)) (q (w 0x1f0442e85771622 0x2a0c02081ed1056 0x1a244be86870c6e 0x1fc079886303b2) (w 0xc0c3428a750076 0x1e643ac82150c0e 0x10bc52f408d8946 0x12bc17a4091887a))))))) (q (q (q (q (q (q (w 0x244625859b0ba6 0x3cc431808d0a86 0x13b427884ef10ce 0x1f0442e809714fe) (w 0xec03f80411056 0x1a0c3858a830f32 0xa5418186870c6e 0x128c3ac82150c0e)) (q (w 0x29d40f683ab1512 0x110421a8a5e811b 0x3cc25a88628123 0x29d403f84cf09ae) (w 0x28d42e58866812f 0x241c48784b108b6 0xe1c1c288630a82 0x181c1e583c90672))) (q (q (w 0x30653a807f123e 0x244060809714fd 0x15d42bc83cf07b2 0x21741d58a89011a) (w 0x1040f6882b0f82 0x2a0c3cc8a750076 0x18dc45286830db6 0xc0c344897d0d0e)) (q (w 0x1d6410a8607052a 0x24404b408d8946 0x2174048c5750a86 0x1e64020882b0f82) (w 0x18dc34186db1506 0xc0c344897d0d0e 0x1d6410a8607052a 0x128c431808d09d6)))) (q (q (q (w 0x29d401d807f01e6 0xd945a04097899e 0x2a241f386190796 0x1fc00484cf012e) (w 0x25e0468a750076 0x30207ac6071411 0x140c0888a8912b6 0x29fc07a88670183)) (q (w 0x25f404684eb012e 0xc0c3438689114a 0x2a0c01d8607052a 0x2362518759042a) (w 0x25e27586070181 0x1f0442e86070121 0x24602084a31056 0x3061f3850d167d))) (q (q (w 0x3cc43180911512 0x3d4433809714fe 0x1b6c452863712fa 0xc0c34186870d12) (w 0xec03f80090c0e 0x854541879914ea 0x24627584a30eb2 0x4204bc3650699)) (q (w 0x180430185b303d6 0x14c19084a10a22 0x109c1e2838500be 0x247c17a84b10bae) (w 0x2404b8a7500fe 0xbbc2a085ee80a7 0x1c0c434859b126a 0x12bc2bc8b651496))))) (q (q (q (q (w 0x14c1e7891b07c6 0x218c0608a890456 0x2448f860701e6 0x13ac3cc8a7500fe) (w 0x1a2c4db886880a7 0x15e42eb87090b62 0x181c1e7891b095e 0x175c21384b08183)) (q (w 0xf241c28321146a 0x140c2848a890182 0x244155886700a6 0x1fc0f6891f09d6) (w 0x2a0c3cc8a750076 0x2342518759042a 0x12bc62b8a3480a7 0x1fc48f85d90123))) (q (q (w 0x14c0468a750076 0x2ec01b8abe8183 0x3dc07c83dd0622 0x2a9c4eb803914be) (w 0x20ac3e0885d099e 0x119403f80410946 0x149c0cf8c588073 0x2ec01b89fb0a56)) (q (w 0x275c07b80f9017e 0x2a2430c8aa706e2 0x3cc27684f510c6 0x243e0803914fe) (w 0x29d401d807f0082 0x1bbc23280530f32 0x1a244be86370d06 0xc0c34388a501ea)))) (q (q (q (w 0xaac3ac82150c0e 0x2a0c25180c110ce 0xa3c131824e806f 0x241c400893b0c0a) (w 0x16a406580d513ae 0x13dc58883dd0a7e 0xf9c2568a8909f2 0x3d42e4859b006e)) (q (w 0x1a24452863712fa 0x119415583030d0e 0x85404680c110ce 0x181c3cc87591506) (w 0x128c41587c110ba 0x104007800903da 0xde53a803b00fe 0x11e201cc3630699))) (q (q (w 0xd342588a8915ea 0xc6c1d083a30a82 0x218c1c5852b062a 0x52c106819b0a76) (w 0x1a0c49086ef04fe 0x32c1e483711532 0xc424c891d0536 0x244453a8a810796)) (q (w 0x1e645418913006e 0x322c53d403b8946 0x2a0c25187990bbe 0x2474065803b120e) (w 0x18b4341403b8932 0xb7c49382ff0296 0x270a029c29b0c0e 0x218c18186830dde)))))) (q (q (q (q (q (w 0x82c0cd81bb041e 0x260c0198a7f041a 0xa6c0298a7b1276 0xf2c54187990c0e) (w 0x3f453a83c906e2 0x128c488803b0246 0x14e01b8a811226 0xcc10682cf0525)) (q (w 0x23609183cb1276 0xb7c30388c105fd 0x43c059879914f6 0x29d40298801011a) (w 0x128c488803b0246 0x2ee01b8a811226 0x12c405fc5dd0941 0xc5418b83630716))) (q (q (w 0x66c106816f069a 0x2ec34188b7058e 0x29ec08782df0016 0x3f40298801011a) (w 0xf243cc803b0246 0x244453a8a810796 0xee48984a3006e 0x2d9c23288b51511)) (q (w 0x176425085fb10ce 0x25c18b83630962 0xa1c0b786e914fe 0x48c1068c730296) (w 0x2402e838500be 0xf241e583230076 0x2a0448989110c0e 0x2a0c2518a75006e)))) (q (q (q (w 0xc0c45389dc8077 0x14e30382ab08ca 0x15e411b84ef0e99 0x25f453d82c50bde) (w 0x3f449d88b7126a 0xbbc34186850d12 0x166c43483030246 0x174c5b28295050e)) (q (w 0x29fc02988670bb2 0x5940b6816f0a2e 0x181c0a58c831002 0x244441587c110ba) (w 0x1e6401b8a811226 0x12bc1f183cf1506 0x88c48f891b0816 0x29d401d83e71512))) (q (q (w 0x1762029c4a30eb2 0x8bc0ca8193095e 0xec1f3820d03b6 0x29d454080530416) (w 0x244c25180371222 0x18142ef82f2811b 0x166c29f85a9120e 0x3d42e4857709ee)) (q (w 0x1a1c34488a512fa 0x219c15584650606 0x8bc09f817d011a 0x14c106820b03b6) (w 0xf9c2568a890446 0x1d64541803b079e 0x20ac01b8a811222 0x181c251885d0f82))))) (q (q (q (q (w 0x26aa01bca751226 0x165201dc06300ca 0x14342c04053896a 0x23619583b880cb) (w 0x70205dc3d70af1 0x185444740c18286 0x3de25084b081eb 0xb8407cc9f70c8d)) (q (w 0x6ac30e86528223 0x4400687b28233 0x343e141d99036 0x4b410342f58022) (w 0xd7e008800d025e 0x82410380550f55 0x76600981d88757 0x4ba126c24d05ad))) (q (q (w 0x4c1af43c58372 0x125c59a8a0c86bf 0xe9c4cf43dd85de 0x4ea20cc5830b0e) (w 0x4ba217c07d0106 0x81c10581b30106 0x2240bb4435844a 0x2dd41a444378056)) (q (w 0x64c0c782068877 0x110619184e8887b 0x13ee10681b5138d 0x101a295c55f1841) (w 0x153e22b834b062e 0x22a2d4c16d0419 0x194e50a862d82de 0x14622a7ca6d0a9d)))) (q (q (q (w 0x29942c3466398c6 0x1c0e05b824e8dcf 0x2e2a3a6c00b1719 0x12dc27147ab82da) (w 0x23062ab8582916b 0x81c041818f02f1 0x34452f48eb8412 0x24961bb83b4922b)) (q (w 0x249e041807d0029 0x256e511803314dd 0x1b2a4d5ca8f0565 0x1c9e24183230e4e) (w 0xa4a4dbc0e50c91 0x174444f49c382da 0x100c19049d797d6 0x4344ad864893cb))) (q (q (w 0x27ee169829293ef 0x48a4fec02d0245 0x38c4fe4a038116 0x28262ce876493fb) (w 0x288e16b80af0499 0x832514c4b5100d 0x13245704a5f85aa 0x82a537c4c70632)) (q (w 0x22d253bcc6d02e2 0x319417e4a7b8bc2 0xa4017820a957f 0x2ba259acc2b1623) (w 0x2cfe2ea85d706da 0x108c18b8ae90bb1 0x23a25c6cb3f0b76 0x7440c28259072e)))))))) (q (q (q (q (q (q (q (w 0x15d42f785ed0ae6 0x11a45a848e98c1a 0x71a152c2ad054a 0x10f4156c20b00ae) (w 0x30860c9818f027a 0x85c613c4ed0ae9 0xc5c532850498af 0x235c35583b68a0b)) (q (w 0x822632c4a506ee 0x29942584c7980e2 0x181413385d49907 0xddc2434c858b66) (w 0x323636f84d69913 0x101c5b0800b0695 0x18342a0899a991f 0x32461b6851a9337))) (q (q (w 0x14a2649c5d10332 0x142c2714c95834a 0x326632e81f8992f 0x2c1a64dc5090641) (w 0x3276565834d0742 0x182264fc90f1401 0x1dba45dc4b51176 0x2be2650c80d08ca)) (q (w 0x146a651c0090066 0x79c4ba4ca586d2 0x5b401a4ca7828a 0x31da01ac08301c2) (w 0x15fc1044ca9825a 0x2a5a655c3690a2e 0xfb2656c13f02ca 0x12c4657c3170636)))) (q (q (q (w 0x28fe5cc8a3f1963 0xa32659c3771115 0x2cc4bb4cb584ca 0xd945644977851e) (w 0x15c1034cb788a2 0x32ee20f84069973 0xc6c24e85650c09 0x32fe03e812c997b)) (q (w 0x82a61bc081186d 0x2fbc2cc4cb99972 0x82a5f7c3f917ea 0x30ca660c1950322) (w 0x297c0dc812301ba 0x42c3244cc3841a 0x331607288e5021a 0x32ae04b8cab0795))) (q (q (w 0x48a63ec31518f9 0xb540dc813701ba 0x330c6628c0702f2 0x226a661c0890bc6) (w 0x106244dc3150716 0xd942ec4cc78a1e 0x25ee06d897a9993 0x258a4b8c07d12e1)) (q (w 0x332e22284470656 0x31a201bc42d006d 0x2d45244c69884e 0x159e26585669493) (w 0x31c2574c4c915d1 0x183c5d14c7181ca 0x28763068a1c9747 0x1923e3c0130f8d))))) (q (q (q (q (w 0x182c4c6406587ca 0x28363068a0c931b 0x14aa5fac4a317e9 0x6d4601452b828a) (w 0x270e07389c2999b 0x2c52395c4a50e55 0x12943464b1586ce 0x2e7618c8b9c8d1b)) (q (w 0x2d4a47ac36711e9 0x239463a4b538c16 0x31660958c5898eb 0x189262bc61118ad) (w 0xc7c5b246258c16 0x168e25285a296cb 0x30da61ac0091869 0x49c08c4c378012))) (q (q (w 0x2cfe4bc8b3e8233 0x22fa663c13d198d 0x182c54948bf8c22 0x2dae2538b6a9527) (w 0x2402399c60b0e65 0x183c4ca49018c1a 0x2c663068b18932b 0x2c0a5a8c4c316a1)) (q (w 0x128c4a44b03894a 0x2d1e2608b469293 0x31225b9c60f16e5 0x13042794c49824a) (w 0xf7630a83dc89e7 0x2cda329c02b0ca5 0x184c5934b37894e 0x2c7e3068b1e964f)))) (q (q (q (w 0x2fda550c6131541 0x11cc5e44bf78946 0x23ce30788f2999f 0x2bf2637c60f18dd) (w 0x12945434afd8c2a 0x252e251894a950f 0x262257fc4a715fd 0x183c5ac4cd18112)) (q (w 0x446307811096b3 0x2ff21eec22307b9 0x129c5a74bfd8946 0x2c9630a8b24969f) (w 0x1592655c9ed1955 0x206c0ec456583be 0x334e177899483b3 0x12d426c4cd5904a))) (q (q (w 0x263e004898e99af 0x304a66cc5431215 0x71a66dc03309be 0x33761038cb903be) (w 0x136a66fc315133d 0x36c5484ce18656 0x338e29d82089523 0xa3a672c4eb0831)) (q (w 0x2c0bb4ce784c6 0x132c2c14ce9849e 0xcac4424ceb8992 0x47c1484ced9096) (w 0x5bc0b2897499df 0x337e66f851899e3 0x48a677ccef0415 0x226c1a6497792ee)))))) (q (q (q (q (q (w 0xeaa67accd119e7 0x14e425b4cf780b6 0x138c5ba851a8a73 0x33e606d812e8a37) (w 0x33ee44284ed1121 0xc6c20e83ed0961 0x5ac54b4cfd862e 0x3406326815e99ff)) (q (w 0x175227fcb7109fd 0x2144fa4d038a06 0x31dc0b6812c93eb 0x36c0708c329a0b) (w 0x3426127828a9a0f 0xa3a615cc2b0519 0x2632685c5d504ca 0x13b44444d0d85ca))) (q (q (w 0x4c6194d0f90fe 0x5b4070828a9a23 0x4400986d09a27 0x2e2a68ac879001a) (w 0x10ec2744d1781c2 0x2de606d8b788877 0x2246828d071282 0x346e06d81229a33)) (q (w 0x289a68ec59d10b5 0x347e271843b0afe 0x1152690c3770a59 0x6d41034d23883e) (w 0x34961fc8592836b 0xa92693c4670d39 0x167443e42a588ce 0x4c0994d2990f2)))) (q (q (q (w 0x34ae263800d0022 0x4b2696c2450f8d 0x107c2dd4d2f8026 0x34ce2ce888e9a63) (w 0x34d63d2849710cd 0x19fa69bc1cd1751 0x31c138467f8c86 0x328665087fe9a73)) (q (w 0x2f0269dc4b515ad 0xda45eb4d3d884e 0x13b42e34bd78a2e 0x28344dd8a1c9a7f) (w 0x35064be8a1c9377 0xa3a6a1c0310521 0x351601781691a5a 0x28926a3c5e1096d))) (q (q (w 0x289622a845906c6 0xa426a4c46517e9 0x16ea6a5c02b0052 0x15842c24d4d848a) (w 0x353e51a847514ca 0x92c16b80ad051d 0x354e31f8d009aa3 0x2cda6aac1950a35)) (q (w 0x337c20c4d5787f2 0x356606f828e99bf 0x26326adc16f0519 0x1762398c60b0e62) (w 0x30c26aec5d50fd6 0x17c68f4d5f81ca 0x2244af820b138e 0x12dc3a6816f0876))))) (q (q (q (q (w 0x231402c876a9a3f 0x114405883c30796 0xac46954d6188ae 0x1aac1dd4d63855e) (w 0x2bcc5414d6591ae 0x1df448d8899083a 0x28bc5f5876a9acf 0x24341e583a100fe)) (q (w 0x359c4c1877d067e 0x88c4804d679506 0x135c1918d609ad3 0x85418086830db6) (w 0x2e642758cc30eda 0x1dfc303877d096a 0x147417785e51ace 0x11c43b38747118a))) (q (q (w 0x31045124cc39506 0x1df41d08a3d070e 0x24d433e853c944b 0x31bc4dc86850336) (w 0xf243b68071042a 0x12e43b88a25144e 0x330c3c088c50bc2 0x1d9c5c1874705de)) (q (w 0x359c303848d08e2 0x19f62f28a83006e 0x1d1c3b382150e65 0x1e143bc8a270eda) (w 0x310450c4cc38cfa 0x23146618387144a 0x28962558a83006e 0x1d043c18d690e8d)))) (q (q (q (w 0x1df43b38b831986 0x28943c085e51ace 0x115a33ec7790cfa 0xcdc23783cb023e) (w 0x19f43c3890f144b 0x29ac256877d1506 0x10b40718c408cfb 0x246648c82fc9883)) (q (w 0x4c008800d0da9 0x340974cc390e2 0x343dd4d618026 0x359e42080130022) (w 0x35ae42181590ff9 0x355a6b6c2470519 0x140c5c44d57896a 0x35c625a88609adf))) (q (q (w 0x16026b9c5b114c9 0x12a62e986050952 0x56464a89f304f5 0x24a24f9c23d096a) (w 0x61c2808395081e 0x14b42cc859506ae 0x27cc0fa84d909ba 0x22e448b84b5034a)) (q (w 0x19ac386866f13ce 0x19ae0ac823d04f6 0x2022494c15913b5 0x8224edc7f9034a) (w 0x27ce004802b038e 0x1a5a6bac0110029 0x21b40088013001a 0x7dc32e83b69aef))))))) (q (q (q (q (q (q (w 0x314e62986468cbb 0x35e640681591105 0x18226bdc0a30b31 0x1c1462b4d7d8c1a) (w 0x85c1804705842e 0x8ee11d828098af 0x313a1d6c3ad0ad1 0xdac01f456987f2)) (q (w 0x133426485d2807f 0xcac1bb887e86d7 0x21fa627c3b9076e 0x7e4470880902b2) (w 0x1854309888c9aff 0x2c6e14e8b1a9b03 0x121a51cc1431471 0x179425044878cf6))) (q (q (w 0x295c19083631906 0x16742f7467b90a2 0x2c4e1748b129b07 0x2b8a27ec14d09f9) (w 0x13dc34c4ae382e2 0x23e40b78d549b0b 0x7dc00d81629aab 0x7c0b0416383ea)) (q (w 0x138c660851a9b0f 0x186c32581629b13 0x11ec20686b082c7 0x1ac66b68a9688f7) (w 0x35b615e856f0a51 0x8226c5c9e70a51 0x31b421d4d8d8102 0x3646339827a9b1f)))) (q (q (q (w 0x145c6c9c3e90b09 0x17542eb8a3508ee 0x325e0b38c969b2b 0x10622a8c6410aa1) (w 0x191a6cbc8f703be 0x8943df46e18dc2 0x2d9c1e54d99844e 0xc5c33d4d9b945a)) (q (w 0x166233dc3e71596 0x3f44a04d9d8802 0x272416280cb1b3f 0x368611e8921116e) (w 0x2ea6d1c0fd0245 0x12342584da58446 0x22bc6d08a749b4f 0xb8430782ff0d06))) (q (q (w 0xa6c3bb4da18ffe 0x1ffc40a8da11b53 0x304e0158c129b43 0x186a6d5c40f0b5d) (w 0x157c3df464b8c96 0x1ffc11e88149b5b 0x2bae2cd8aea9b5f 0x250a373c50d0dcd)) (q (w 0x36c634188b714fa 0x1ddc3ff829b05f6 0x83c40a879705be 0xa6c6d882fe9b67) (w 0x1e5c16f87ff0eee 0x7741794db1902a 0x143c6ca826711d6 0x17f42fc858311ee))))) (q (q (q (q (w 0x18146b985848bf3 0x157451a8ad48bfb 0x215c2fc85fd0bea 0x2144309861510b2) (w 0x36c46d98da110b6 0x2b5611e86d28bf3 0x250a6b9c62b1285 0x22ba6cac683116e)) (q (w 0x365417d4db394ea 0x83c3bb829b1b6b 0x1e5c53e86e705be 0x216442b890f093a) (w 0x21446d886130c2a 0x368442d87ff102a 0x230461045f98bf2 0x23066d686e78332))) (q (q (w 0x2d626d0c6111a7d 0xd5c2804dad842e 0x2afa6d8c4d909ba 0x564170860f047a) (w 0x36e610a87569b6f 0x12ec34188b71381 0x36da6ddc1a505c2 0x36de6dc885b1b52)) (q (w 0x174c259859b1839 0x21442818c0d0ada 0x27043ff456d8ffe 0x12ec34188b705c2) (w 0x5242d285949383 0x187c30e86d9026a 0x27240ab814d0136 0x6744a1823d187a)))) (q (q (q (w 0x22dc38589c10346 0x20a425d86831242 0xb843ff87bd109e 0x36e46db8da90a3a) (w 0x36ea4e0c85b0ffe 0x270442a8db91b52 0x216c2fc87e70ffe 0x28cc42b49c1902a)) (q (w 0x3e2519c53f0a82 0x29f440a40f9834a 0x16546d58598983b 0x195438e81491b57) (w 0x16526dbc61b0c42 0x1b5c09a81490b42 0x36f60ce81f49b77 0x2afa6dfc5570b09))) (q (q (w 0x184c11e8dc19b72 0xb7c3cb4dc382b2 0x36ea6e1cdc31b8b 0x26c0d1819d0c3a) (w 0x1c2c13e82c50586 0xbf43418921116e 0x1ef442788291b72 0x37040a681571b86)) (q (w 0x22dc4d14dc18c26 0x36bc6e081a50586 0x1f9c42c89310c26 0x371440a87ff0bf2) (w 0xf9c2c34931902a 0x169c23f84009b5f 0x1ad40a485950b32 0x187430f8db70dae)))))) (q (q (q (q (q (w 0x26c0d281a3033a 0x22bc4e489430586 0x53449088b70e16 0x2afc341815902ae) (w 0x215223fc23d05fa 0x5640d288530ada 0x22dc3858c3d0586 0x215c17d86831242)) (q (w 0x213c414847f0c2a 0x36e42de85e50f7a 0x37143ff823d0fce 0x17e43ff88151b52) (w 0x23ca23fc9311382 0xac43df456d8336 0x15845c845a7855e 0xb0a2fcc5850b0e))) (q (q (w 0x32e459a46d7834a 0x24c60b78c31051a 0x270659f82651719 0x1662373c2270dcd) (w 0xdb42eb4abf896a 0x2cd65d285b30a2e 0x155256ec19915b9 0xe542aa4b399672)) (q (w 0xe540a88b38971b 0x245c64a852d03ea 0x12d455786090de2 0x213c39c82dd05b6) (w 0x6942b585e50f7a 0x1bf42aa4b91902a 0x32542968621072a 0x2abc07c86f1046e)))) (q (q (q (w 0x17943de884f096a 0x84c40a81a50ad6 0x22d25c8cb910422 0x1a0c45581f50296) (w 0x20546dc81a50602 0x36aa45ac8550a06 0x13b44674dc18e3a 0x2abc378852c919f)) (q (w 0x1bb46d84dc3896a 0x99c1464dc78c42 0x74c2a84dc984c6 0x347439885ef0736) (w 0x1cbc5a982ff0552 0x15ac5ac88af0d06 0xb8430787bd109e 0x372e28e881510b6))) (q (q (w 0x2d646e6c2230ead 0x216c6e58dcf90ae 0xc9c26b4dcb902a 0x20ec09a84f30d26) (w 0x164c5198549081a 0x1cc425a85ef0726 0x2d4c17f82a91a3a 0x1cbc378870d143e)) (q (w 0x2abc39f820f0d06 0x372c42a8b59115e 0x1ef4427882910a6 0x205442d82e10c1e) (w 0xa544984a3390b2 0x183c5d182ff041e 0x15b44af4b5385c2 0x15b623f881514fa))))) (q (q (q (q (w 0x183c5198ac316a5 0x28ce23f881510b6 0x2134561c7330f2d 0xa8c2e34dcb90b2) (w 0x160c0be84eb0aa2 0x372c10781d312ea 0x26342f7853f0736 0x1a143438935114a)) (q (w 0x183c3de8851109e 0x147442c881505c2 0xaac3bb4dcb8ad6 0x183c6e58dd185fe) (w 0x372e42c881505c2 0x22b42e382a50eed 0x1a1c49a88a50bde 0x1ef442788290d0a))) (q (q (w 0x37345d142a589da 0x34746e58857054a 0x205442d82e10c1e 0x1712152c85310b2) (w 0x13cc23d84d706aa 0x29411b83930a92 0x14c4c685ef081a 0x1c2c49a88a51896)) (q (w 0x1a1434386db0dde 0x34746e884b50d06 0x183c3de884f1052 0x216440a885b05c2) (w 0xa9442a88531466 0x125c3cb40a58fce 0x1a1449a884d131a 0x11fc3f380a516a6)))) (q (q (w 0x216440a885b05c2 0x21346dc8ac2814b 0x29642c80a510b6 0x19ea152cb5910b5) (w 0xf9c57385850a62 0x1b343c587968cf7 0x191c46b872f0c56 0x183c426867b1b66)) (q (w 0x2054152820f10b6 0xd2400584348cf7 0x2e742ec8a010b4e 0x140c606895d1732) (w 0x294428867b02de 0x205442d8dcf08fe 0x86b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(26,891813343278465159),(27,778327),(28,1035947225669755014),(29,16616688715103144019930474951534026758),(31,114910240514182),(41,1666395640982986802),(50,1121528814205788361),(70,100949106390486919353589774),(72,9187505488733301489803),(75,1049465171377447046),(82,1135043459902029910),(93,111225898279992691517685777),(95,129207449059532),(96,837769048171569290),(121,8671005660219421343883),(122,138554572284028),(123,1135025867581948108),(124,38689574254271261716135983),(125,1032476148866230692937556271121),(136,563001634427650090),(140,163425616307353245215308726278),(150,91819019944070),(151,94018043199622),(152,98416089710726),(153,124804368777350),(154,14905419600110310195234),(155,92918531571846),(156,95117554827398),(157,99515601338502),(164,194620672491619),(175,10846928735012546469894),(176,10847144907794660253702),(177,411078048925814595148352666896638757109794),(186,819750800968704134),(187,1035923583082487942),(188,1035927981128999046),(189,1035927981531652230),(213,10994520702001000833034),(214,2150183021712667094620374800023562),(215,2150183023526277184971203076702218),(218,1058442681200779430),(224,837765199746654346),(225,1053944579064430763),(226,1053937981860438154),(227,1053944578930204810),(236,837768498281513018),(277,16107577518),(278,101717040857265),(285,11437247068317056942099),(289,11289668611578937106450),(294,56826413423925238221193362),(295,102266662445202),(303,126034796609696959604080660),(316,11677712430),(338,9298122835152689651760),(342,70729023428980979902275750),(346,16644513974),(347,1441222253261217809),(378,8412526040113757700186),(393,14794739153262386675778),(409,12027664488512367419398),(410,2069053393575331976329668780900358),(414,127008090284233),(431,8412526042313250930856),(437,16711983320),(441,2028466290842674116885172300431366),(442,9335174027911947329752),(444,136903627784342),(447,12175256455500821782538),(448,12175328513094859710474),(454,128656686538907),(457,1630361895557636173),(469,792729753094414482),(470,1135039063398908045),(482,842269349062525062),(494,37783101309053011734274065),(504,2028466291749516060052333485178886),(509,132505110650929),(512,12470404365078758055954),(521,1139547609419415733),(524,9298244509318241452204),(535,99517547561103),(538,76170997569308868079239254),(539,1035941725024346255),(541,8523413693231168536710),(542,101716571013289),(544,127008760971335),(573,2028476197083329784508317662986258),(575,117660227911766),(579,232760536037143348928926007322),(588,963870935705796703),(596,76473745668184818726011068),(603,1917155),(604,1884387),(605,1441220604195176496),(626,1103507267864068296),(633,2454431560583041301546289728946210),(637,6862977020473640075402),(638,891350682082698669771368816679),(639,2434149150677748454006948261855266),(640,13282196226605859799080),(642,9298244509318174769353),(649,1117024664621465800),(650,1117024664621465768),(651,1080992019110232232),(652,1117020816129196200),(653,9150666051479267508390),(655,918844286824349742),(661,9335169526511208620205),(668,1859755),(679,69521167678165653793161350),(680,2271899778577775211286597128749090),(681,2515288693821595256373964144181282),(682,13429788193594314162220),(689,1135039063399415980),(690,1080994218401956011),(691,1135037413930541228),(692,13651113082135461191735),(694,571992982544172073092700094512),(721,4722830403664949731407),(723,9187442420744721891414),(724,824254950485901447),(725,104575551798932480008347677),(727,13724936103172250435636),(731,138555110105300),(732,136355885252788),(733,138554908508340),(764,75264524628591471362441389),(766,626472924403067048164236689584),(772,28455207006),(779,14351864145614343323654),(780,8486466158039661658246),(781,14315123789751604543522),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,229255959691314),(786,4612231004015984836637),(787,1035943925054292115),(788,1544765462205054998),(789,3547451),(790,69823066965553753801965702),(791,3350797),(792,3481873),(793,3547409),(794,3252501),(795,3449113),(797,3416349),(798,3547421),(799,14499591230488700059682),(800,14647165183078376472610),(801,14794739135668052885538),(802,14499591248083033849922),(803,28992077918),(804,824241204979908742),(805,10884029392041627942946),(807,1116992766971658265),(809,532377693099126095157727977610),(810,3187043),(811,1445681871819456550),(813,4722789847626051534862),(814,232756908816962640674497576974),(815,3547439),(816,3219763),(817,9150634525731381903510),(818,1121528813870399686),(819,3187015),(820,4722636731286639009814),(821,19940691831599649017217128282678812719),(822,3449143),(825,3547447),(826,1441222257623359536),(827,1364623676401860634),(830,14831837208),(831,11695686131284848214050),(832,80273610948675),(837,3547457),(838,12618036867212637823055),(839,8892389116999087325389),(840,14647165200672710262850),(841,14942313105852063088706),(842,80273610948709),(843,1035908187906162790),(844,15052993570294320398402),(845,1080944184179867760),(846,247614002861602096447494873094),(849,3023183),(852,3481935),(853,3514703),(855,138546586230874),(856,837770698042949779),(859,80273610948636),(860,1121521666105155791),(862,3449175),(864,3514711),(866,3383643),(867,3416411),(870,3514715),(872,1116972981198831736),(873,4722789854223926706202),(874,1053922586415644778),(875,11585037196439035723823),(877,3383655),(879,2941263),(880,4722789854223926640666),(883,9335137971074227364009),(884,64685206127272410331078795),(888,3416427),(890,264948790558054204299589271594),(895,1544791853705740358),(897,116010960453811),(898,38690090848700109735526447),(899,122408203798455938494070850),(901,3383667),(902,3416435),(903,3449203),(911,114363102478407),(913,4722929496600915443760),(914,113812742193233),(915,492728548786953075409384194062),(917,100949254004974105169363023),(918,2842959),(920,563016480183779388),(921,563016479982092317),(924,70375052902448),(925,3039553),(926,4722929496601989464156),(927,28186771550),(928,5111781311226121239412233716981960),(929,136128400889713847613745612530154444308486),(930,5111781311226121239412233716990152),(933,11585118278274758623261),(934,127006076756103),(949,80273610948632),(965,7708172398800220013483082117505053),(980,114363101438023),(981,6863013050369096958087),(983,819735405792378934),(985,837749804301860922),(987,824256598411174023),(989,927821796849270862),(991,963869287847886934),(993,80273610948698),(995,1026919683100868776),(996,7822338331537795268742),(998,3505291234010257047581),(1000,36573511334576542389084185),(1002,1441222253462618141),(1004,1085489020191482032),(1006,1135006073687965820),(1010,13761568335255637671942),(1013,138554908549300),(1014,1121523863249158325),(1097,13761721467540317995042),(1098,196819561537603),(1099,196819561537571),(1100,125359158403281),(1101,1053956125748215946),(1102,136347495833649),(1103,1044962122311327951),(1104,1445712661903589414),(1105,68725785362461),(1106,3449209),(1107,3088705),(1108,1441214009541328913),(1109,3383599),(1111,27717009502),(1112,15532735037343984713784),(1113,4722911482202540408888),(1114,41377110008945748344388082979310108719),(1115,3383611),(1116,3481959),(1117,4722848424660931493926),(1118,69519986937908557633470598),(1119,4464634545523806421080),(1120,42041724014260707548796762850833326166),(1121,74962256293719262832951494),(1122,972895730972352647),(1123,8523422700980246069390),(1124,8412692695292820635790),(1125,96216797241383),(1126,24764219486),(1127,38690090848697360352673840),(1128,1058448728514674830),(1129,11142297321521979711530),(1130,1441222257086496815),(1131,28723642462),(1132,131948912025659),(1133,101167352135703),(1134,100617260548135),(1135,1035944476689227950),(1136,11142315338119512449038),(1137,911162559004888571988586995760),(1138,118209782169742),(1139,1396182408629731366),(1140,34714767393885933500583382057903757640672481845282),(1141,8486335539904828006570),(1142,132506722082992),(1143,596757225119620152176533700742),(1144,70124154677265752803598426),(1145,562982392235900954),(1146,1139543211440201929),(1147,1121528814205984944),(1148,1044962122311065775),(1149,963850593868234838),(1150,819733752497750062),(1151,3121473),(1152,37783101309055213106495517),(1153,3416379),(1154,316950433268988321034756644893),(1155,138552827412575),(1156,1134987379708313724),(1157,2028448957264014187371642338213922),(1158,1040449725382910154),(1159,139103523545288),(1160,78621121822766),(1161,14362075215),(1162,25577393810342749760629556947743772732714110763015),(1163,3481903),(1164,38687840089184949303033870),(1165,125358554357967),(1166,117659958763574),(1167,15369683039),(1168,3383607),(1169,544999332492312632),(1170,100949253964441708053258310),(1171,96217066496016),(1172,31435871654542306642878486),(1173,1950085030084919310),(1174,2810191),(1175,1117010361103884343),(1176,1040432681274704047),(1177,1040432131183337622),(1178,3416445),(1179,113811266068650),(1180,14315123807345938333762),(1181,102814740168794),(1182,96217603424395),(1183,102816082477195),(1184,113811198787734),(1185,1414163272303042586),(1186,4722636725238720937998),(1187,3383631),(1188,27506309415048039130251290),(1189,3394610785512998879258),(1190,1139547611097399480),(1191,9298280537558256320614),(1192,136353804197974),(1193,1135022013384884302),(1194,9187528005075795230806),(1195,2941271),(1196,1544791853705510950),(1197,968365739173101703),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1072111691360620170398830813226),(1201,126450683011155),(1202,16911933499),(1203,126456320278589),(1204,842269348726947979),(1205,138550142541870),(1206,138554169442365),(1207,13208413754460270542886),(1208,102816149790859),(1209,972895731307430035),(1210,74962293209726508034556072),(1211,9039742366815723110542),(1212,16711983288),(1213,102816686727315),(1214,3481969),(1215,1135039063399211180),(1216,37783396483988588098945098),(1217,127007553347719),(1218,1860019635412615194),(1219,3505133601425021083662),(1220,8634008580482332213386),(1221,1053956125546889354),(1222,1711436585998450748),(1223,12483518599),(1224,101716705263788),(1225,209465555517496),(1226,563013731270230072),(1227,1035927975893524519),(1228,31133344988682524920258574),(1229,4612194984016132948048),(1230,15200693644016407478328),(1231,1135037413930401964),(1232,316950433453554850310979813432),(1233,226507985748024),(1234,4722636731286236299290),(1235,3505147117172510924826),(1236,2028448957264014187361744988487686),(1237,9187577545776107536564),(1238,2170465435547780508135207559380998),(1239,13872528070708245995576),(1240,3088755),(1241,132505110683697),(1242,1117021357562339383),(1243,968374534997622918),(1244,4722636725238720970766),(1245,37783101309053563100954672),(1246,936862532081139847),(1247,1666400589724663858),(1248,623997044287575777866839122087),(1249,968374537145409671),(1250,1053944579265749130),(1251,8633913992245169733770),(1252,1396148323836420118),(1253,16643465271),(1254,4612113892831339560986),(1255,9150422825756194070571),(1256,128457260727661745998151750),(1257,11437445227251558113302),(1258,1085492868750647503),(1259,75264155684704447117074579),(1260,13208332681418425950255),(1261,8633913996085943459883),(1262,113643491664804369251631160),(1263,3505147117172846469146),(1264,1666385743700254775),(1265,136355885293748),(1266,8412683687543608770707),(1267,3481963),(1268,32644945174212514352021530),(1269,103915594293390),(1270,96218677321870),(1271,8633913992245169840270),(1272,13355929156954310008879),(1273,70729023428980979902242951),(1274,132505044328583),(1275,64986662710820436945584274),(1276,1085497268072218825),(1277,842273746773565590),(1278,118210855911559),(1279,1135020363916157006),(1280,132505916866767),(1281,7600842269375960531078),(1282,96218408665137),(1283,16107552817),(1284,138546586230800),(1285,16106528815),(1286,14020088508102268911676),(1287,3023191),(1288,9335092958170114023623),(1289,8412683686994054316182),(1290,8486470663288824971407),(1291,8486470663288824971398),(1292,118211393167510),(1293,8412683685344585539734),(1294,13577366650333239574576),(1295,3449191),(1296,1040449725315760270),(1297,56826413423925238221193367),(1298,118211460325577),(1299,114363102478511),(1300,1035927977034801206),(1301,131953543487656),(1302,74962293209726508034818248),(1303,125358889951436),(1304,968389382498336903),(1306,136904500256972),(1307,100616455241779),(1308,16644513965),(1309,1026938926232289430),(1310,1026942225236975816),(1311,76171514195261814583525582),(1312,113643749973274491781316633),(1313,136903694131305),(1314,136903694680169),(1315,136903694032953),(1316,14832787611),(1317,75264635363109006095352008),(1318,9187559531376926834827),(1319,129204361674891),(1320,114363102445719),(1321,1914089222441615402),(1322,113813011087535),(1323,132505044336838),(1324,963850593868234847),(1325,8486326530506415587462),(1326,15369617503),(1327,842269348727054478),(1328,136353267253343),(1329,927821796849270879),(1330,132506453704913),(1331,1135044010866049236),(1332,113261912252470),(1333,13825204248),(1334,14564352146),(1335,127008962691278),(1336,118210788769938),(1337,968356393055805575),(1338,14362984543),(1339,1040455770549117063),(1340,13318846477486608433158),(1341,127558852501670),(1342,117653516017691),(1343,126458199326815),(1344,117659421892654),(1345,14362075160),(1346,100067235536942),(1347,4722848418613416312911),(1348,131955757547615),(1349,977398780709625990),(1350,1121530462063894697),(1351,136905573990569),(1352,101167352160403),(1353,563016480183746616),(1354,4722789871818260496410),(1355,837770698043064486),(1356,175930249510941),(1357,916185040805901156987932467227),(1358,13356005721448725102666),(1359,1121528813870252208),(1360,113650834045464184061886489),(1361,76171219020335037466517712),(1362,8412692696942356586638),(1363,114363102093451),(1364,262466865186225991416331452422),(1365,1085494518957400233),(1366,1035925232752582790),(1367,27918336094),(1368,15200693646216236204092),(1369,9187577559523492823249),(1370,8486479672687237652682),(1371,5132066196709925222530982016852142),(1372,4722789853673566847002),(1373,238052656480285),(1374,4722789852024635015190),(1375,1666390692912054322),(1376,114363102478471),(1378,132505044336775),(1379,1950088878576943126),(1380,8486475169637500305608),(1381,8486466158589753508040),(1382,75264635363109006095343816),(1383,136903963369680),(1384,8486331036855090659496),(1385,15906570445),(1386,4722789854223926747162),(1387,13208413754460270772294),(1388,950360688727310483),(1389,1121523315976634537),(1390,1040455771153162409),(1391,1121523315976364201),(1392,8560329705974331457736),(1393,1040455772629491847),(1394,1121530463808970968),(1395,8671005660219488985293),(1396,1080992019110232231),(1397,203426094538802),(1398,7302553858654636807934968194465862),(1399,9187514494833246453960),(1400,38690238422652149052342320),(1401,1040450275608510671),(1402,1121528814205984976),(1403,544999332492312601),(1404,972895730300936330),(1405,827009236169686802115452338255),(1406,1441214006856900633),(1407,31133197558862717653696526),(1408,626472622171585122908373622984),(1409,31133197558862717653696538),(1410,8634116676221453066444),(1411,1053956675907190982),(1412,75264524642109967228846280),(1413,9298244509318241714380),(1414,1612347497450889286),(1415,13577380161132188794897),(1416,96768768532615),(1417,15089999657227509891106),(1418,14430118089),(1419,124806851911818),(1420,4612194982365254606896),(1421,576527279065587760),(1422,972895730904776839),(1423,616559428347343398083389521968),(1424,138550679412790),(1425,576512433309745181),(1426,4464621029226359226415),(1427,8892393607397393498168),(1428,810743601982406702),(1429,145657470096019569166547312004427082432546),(1430,100615380738099),(1431,8412683685340961161351),(1432,184175983083602),(1433,1121515068766748853),(1434,626472924366146514227314466984),(1435,2170475350252355925755882562535503),(1436,2515296122368525333366585419956258),(1437,132505111232621),(1438,1032514838219060994814773788721),(1439,9187577558973266985127),(1440,69521130771167260804972683),(1441,579425459516329135913662243016),(1442,70730646913614396473835720),(1443,2535600816102142132265419658395682),(1444,1116992771535577142),(1445,114852675792873177769017395),(1446,2271889873848535090615370251567138),(1447,32644945196747556865630287),(1448,2535581007851665260734022372622370),(1450,4612231017759880208409),(1451,13651712129605042642994),(1452,68725785452592),(1453,4722875446807511892016),(1454,113261375381550),(1455,114852675792886373922201692),(1456,118761685942470),(1457,128658431598790),(1458,9335174029561080512725),(1459,132506990485703),(1460,132506990485680),(1461,103375480398456633684475911),(1462,12322848430735546228806),(1463,118761685434439),(1464,13318999609771288756258),(1465,1711543788650594357),(1466,127008761258150),(1467,226507985715248),(1468,101167351947411),(1469,1103507267192979656),(1470,9187564044322335940742),(1471,14315123789751940145186),(1472,136904768422005),(1473,16913244361),(1474,13652184952591946137682),(1475,118761685827719),(1476,8560329705972183711912),(1477,837770147146154130),(1478,13429788193594314154028),(1479,175934276632624),(1480,344405802658258953181252256917966496956463),(1481,1121521666105204940),(1482,1121523315976560841),(1483,8560329705974532849870),(1484,9298280537015480721624),(1485,76171514199764864455123160),(1486,1135044011470029001),(1487,112443752373287389384835154),(1488,1441222257891827768),(1489,175930249535536),(1490,1139547610493149365),(1491,9298280534815652061385),(1492,2028384577127457100133599765872650),(1493,576524530555273298),(1494,842273746773524627),(1495,138554908508349),(1496,1121523865061089449),(1497,1121523315305275561),(1498,9335174030111171870889),(1499,97318457401512),(1500,117109666349102),(1501,1441222253462593561),(1502,10335993871),(1503,136903627743435),(1504,623997044287575777868986876104),(1505,14765719633),(1506,9335174032309725266120),(1507,16616688715104353167133541411229655046),(1508,118761685901513),(1509,936862535503929483),(1510,1040449725517127863),(1511,15089945614031377539106),(1512,819750800968704143),(1513,1026942225639629000),(1514,114363102478351),(1515,8855486620551492485288),(1516,1058460275534053515),(1517,972895731106373779),(1518,9298244509318241714379),(1519,9187564043225576104141),(1520,1058460275534569670),(1521,1085495067505270953),(1522,9187564043226314367183),(1523,13208332681419164295238),(1524,13355924648406880313355),(1525,1040450275608486035),(1526,74962256293719262833090758),(1527,29622150978320222617223190),(1528,203426093482034),(1529,100067437764751),(1530,1540281106246066198),(1531,1540281106246066246),(1532,14905419600110645796898),(1533,563016479780864056),(1534,3394610784962370650134),(1535,819754099772031030),(1536,1666400589724794962),(1537,1085463729074946190),(1538,932356186829086859),(1539,8486322025257252274310),(1540,896312544523829383),(1541,13872528070710125060121),(1542,9187564045425740382425),(1543,1044962122311000233),(1544,114363102445743),(1545,1049465169229701263),(1546,1040428282691272873),(1547,1085497266528559277),(1548,614091105752709613889171071176),(1549,128658364219558),(1550,117660227125275),(1551,134702389682322),(1552,1053944579802652841),(1553,8620303888645783627377463232553007),(1554,1950085030084952078),(1555,111225898316026438285582384),(1556,3505133605823738855446),(1557,6789226069126523469958),(1558,579425458483194356600140841094),(1559,1026938926433427591),(1560,1040432681274695830),(1561,788210208669253766),(1562,64987400589598832329089163),(1563,7933036814229268979851),(1564,4722614207239979999254),(1565,8523413684433464967302),(1566,1396148323836420134),(1567,968391031765778567),(1568,118207634554904),(1569,1040455773166624934),(1570,69823804979453883109982342),(1571,69520097640890996886749318),(1572,2089335797133173826439968242941962),(1573,1666395640982986834),(1574,837731656990597167),(1575,6774904233074746505169469876854798),(1576,1062978720112394410),(1577,4722789847626051567654),(1578,125908511481958),(1579,1441222257086529583),(1580,29922832695026112912244742),(1581,1396146123604959254),(1582,1044962121573064870),(1583,15369633904),(1584,8892393611251523592342),(1585,128107534688406),(1586,4722848418062922276878),(1587,1121530462130905270),(1588,16443482301),(1589,118207567044679),(1590,127008760782983),(1591,1441220604195102737),(1592,100615448510550),(1593,117659959222411),(1594,824243403734728790),(1595,101167352037514),(1596,96768768688143),(1597,563016479780831261),(1598,9298244509316563935374),(1599,1121528813870399654),(1600,1360178899908419626),(1601,1085492869287575764),(1602,9335174027362191507637),(1603,128657693171850),(1604,104576031423286146071388186),(1605,3505147116621345792022),(1606,1508763056686776390),(1607,69521204589671502350762184),(1608,1117024664621359272),(1609,131957033476281),(1610,13355929156955920621615),(1611,1121523315976298665),(1612,1508732266602610702),(1613,9187528014429429596364),(1614,579425459774610575093317304454),(1615,9335137994166052184264),(1616,1117010367546597430),(1617,118761685573767),(1618,1117024664621293736),(1619,74962293182682366792278184),(1620,828762946549137542),(1621,576949579437753854169768378502),(1622,837770698043023529),(1623,131955691233486),(1624,1080984871345234126),(1625,9298212923638247186507),(1626,1103483076057931942),(1627,8597218685024632193230),(1628,96768768655499),(1629,16443400338),(1630,76473561182725833286451372),(1631,788221753809821830),(1632,128104850071694),(1633,1053941280395296874),(1634,968376736503939206),(1635,9298280541963685331113),(1636,1121515067961565368),(1637,103371643502711450154688534),(1638,1085496714558021774),(1639,136903627759817),(1640,1053956125547159690),(1641,563013731270197277),(1642,76169189346985196162318365),(1643,1612347497450889254),(1644,153825742750172195952898288667683769876514),(1645,128106460790951),(1646,8744810635517526139046),(1647,5111781311226231937892171847663784),(1648,13208337187767973437478),(1649,1058457524674879630),(1650,9298244509314483322985),(1651,851281496925184150),(1652,69520097627382948394500263),(1653,16175112368),(1654,9298194954321929101383),(1655,828762948562706598),(1656,614091105974070521880817033383),(1657,579425459516324627911827079302),(1658,579425459516324614717687545990),(1659,792729752087707787),(1660,824252750187544710),(1661,9298276032309361516649),(1662,1080982672120635598),(1663,8523233532751855911081),(1664,14462490573459618586630),(1665,1121530463808970936),(1666,828762948495360138),(1667,824254949210833034),(1668,56221839838157080735432850),(1669,9187523484988258820246),(1670,14020088512499308519453),(1671,9150639029324163661929),(1672,564555066033151200969620537478),(1673,828762948696924295),(1674,1116991675178483832),(1675,837770147146121351),(1676,932346290217803914),(1677,100615649910926),(1678,1135024761962668118),(1679,72846414748457077996708015),(1680,13355924648408021327914),(1681,1103500670391722134),(1682,1666395640378908759),(1683,20106601897586539520666268628722851846),(1684,138555109974133),(1685,124806650757288),(1686,8412557571359201657000),(1687,68915413320611904489603206),(1688,138554908500148),(1689,1135039055613829232),(1690,136347831435357),(1691,2028392006581302911773276692037642),(1692,73752297262757529670533266),(1693,13208413754460539248710),(1694,5111783788315346990716298077077704),(1695,113643749955257346237980728),(1696,15680295474736128458800),(1697,896317493198766215),(1698,68915671629080378624761991),(1699,1859771),(1700,12618117932005862875158),(1701,101167351849095),(1702,9298262511619103187123),(1703,9187564041576442626221),(1704,6936818046012461760659),(1705,2028374673607142817089751238328326),(1706,74962256293718160435454127),(1707,32342603061380007271784527),(1708,968375087236792467),(1709,1040432681274720431),(1710,1135044010865787060),(1711,1040449723772100783),(1712,8412526040113959207050),(1713,1121521114201645228),(1714,4722789864670293966862),(1715,927840490828922958),(1716,37783101309055213106339857),(1717,8486430115490425069607),(1718,7342512083313423121744144143638577),(1719,75264524642109965081100456),(1720,126451018653786),(1721,1950091627960131610),(1722,68915413320611903080284176),(1723,1035926881885814886),(1724,9150620988537844391975),(1725,1666385741552508947),(1726,233104854622302),(1727,747786514375139103323181146126),(1728,16644964481),(1729,14020102025499160444988),(1730,1010195646232350740450671951938),(1731,10847144907794660253719),(1732,74962256293718159898493070),(1733,1914089222441812010),(1734,932341891634380939),(1735,8523413693231168536719),(1736,1950089428668399654),(1737,132506990518448),(1738,1445688469694636058),(1739,623997044324487282614945054891),(1740,8892294512816187367510),(1741,614091105974079553821231145102),(1742,916177786918906049288787607570),(1743,113811198754843),(1744,13872496542763753201720),(1745,10067492891),(1746,13577380161131920351249),(1747,14497218653),(1748,117653516001335),(1749,112443752373287389384572978),(1750,563012082136997935),(1751,132506722099376),(1752,891425031574052344718489354278),(1754,2213875032013178011674),(1755,503638508511075218679651362702857299361826),(1756,117653515935791),(1757,67133518578305132504567109716080394274),(1758,11142099159290017587238),(1759,1139543212648169648),(1760,123324084749819051956928562),(1761,4722848424660931526698),(1762,117653516034107),(1763,487304290122605574901487157182466651111458),(1764,103916131229862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521491,get4 s2521491 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521491 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc42f8858f0911 0x24d430c84970e96 0x5b43cb88b70d8a 0xbfc27d86830d0a) (w 0x3cc68c82950b4e 0x213442d82e10c1e 0x10d453a808914fa 0x29640a847f014a)) (q (w 0x2940b78a050ad9 0x216c21a8a750112 0x36e415240a588fe 0xa9605287e7102a) (w 0x53c03480771231 0x190431780c3054e 0xe0434f86a10c6a 0x75c2c784891552))) (q (q (w 0x90420b839d0086 0x23cc2f885f3046e 0x125c3a58115022e 0x18ec49a8797183a) (w 0x1a0c34288b70d8a 0x21344898db91746 0xb8430787bd109e 0x1f9c28e881510b6)) (q (w 0x17ba021c2a5014a 0x10c2f140699486 0x2961f38d9a8087 0x10a061cdc50601) (w 0x2c8c3cb41178bba 0xcbc45d414f8c26 0x185c044814b1076 0x90430d8209040e)))) (q (q (q (w 0xa8c0cd81a90342 0xbfc16382c50552 0x240c0a7820f1b8a 0x1ef44278829155e) (w 0x3554105414f8c26 0x1d3421d8d1f0112 0x1a0c0a7885302de 0x21643098c1d115e)) (q (w 0x45c25b8855102a 0x184c457414f88fe 0x184c061881483af 0x21640eb86831b72) (w 0x257a061c14f0fce 0x29f4163414f8112 0x157c2c141d79b8a 0x13ac5d28d990f7e))) (q (q (w 0x59442984b509b2 0x31c2152c14b02de 0x8c4106829300fa 0x307416382c50336) (w 0x22dc23f82a51b8a 0x177442a88150db6 0x6940eb43818086 0x185442b83810fce)) (q (w 0x20542ee8855115e 0x75e45b80c30086 0x36c1048223124d 0xa94147819b10ae) (w 0x18ac50f8231058e 0x33bc323873f0da6 0xc0417f820f052a 0x10c40a8dc5183a))))) (q (q (q (q (w 0x75c341811710aa 0x2ce21c0c47f0186 0x1bc429685270342 0xa9441d86dd06ee) (w 0x18146828dc90dd2 0x16046cc85cd1522 0xe3c2ae83e90b0a 0xa9c4a68a3508ee)) (q (w 0x1ef442782950542 0x11fc3bb88150bca 0xeda150c85110ae 0x81c1bb82a50dbe) (w 0x27ac0ee883b00e2 0x16142fe8a01079e 0xabc2d388c11a9e 0x364a152c47f10a2))) (q (q (w 0xa944a68a350aba 0x214415082fb041e 0x214c25a88151b8a 0x45c42a88571a3e) (w 0x10c06181d70d06 0x143425442a188fe 0x243c2fd85f70bfe 0xe0430a88570542)) (q (w 0x2134061804310a2 0x2e4445a88528543 0x2154180821710ae 0xa843f380431b8a) (w 0x75c3418117102a 0x50c54b42a58186 0x16040a5850f0452 0x245c1f481f50b0a)))) (q (q (q (w 0xb1c4a68679146a 0x36e417d8a7d052a 0x20543f381a510a2 0x185442b811710aa) (w 0x253208bc47f0086 0x15742af8a350b4e 0x215c08b838190a2 0x371423f80430c2a)) (q (w 0x1a0c40a82a1054a 0x27c2061c0c303ae 0x224052411786ee 0x21442ee8a751a3e) (w 0x232c26c40a588fe 0x1a0c45b86db058e 0x214c27684b505fe 0x22dc163819b12be))) (q (q (w 0xaac6e282ff0d06 0x29d460e80890eee 0x181c40a85dd10aa 0x29442b847f10b2) (w 0x2612052c0430186 0x181c180868314fa 0x177442a41d7834a 0x161410782a183ae)) (q (w 0x29d405287e707ce 0x205402180c31b8a 0x215c10b82a0854b 0x10c40a8dc5054a) (w 0x29605287e70186 0x280451388f51685 0x17ec68f855d07ce 0x83c61388528543)))))) (q (q (q (q (q (w 0xb1c0cd820912be 0x1a0c34488b712fa 0x371423f881505fe 0x20542ee82a110ae) (w 0x11fc052853f0c0e 0x216402187770556 0x30c53a8089183a 0x248c2c689e88543)) (q (w 0x29f422d82df134e 0xa9653a8a010f2e 0xb7c477820f03ad 0x1e5c4fa833906ca) (w 0x694152890f093a 0x15741f38855160e 0x29d429f88510aae 0x138a152c7770556))) (q (q (w 0x12dc27581a51902 0x25f42ee857510aa 0x214c34186891156 0x215c10b870511aa) (w 0xaac15087e7054a 0x181c02188150eee 0x29429f88590186 0x75c68c87e6814b)) (q (w 0x174455a820f070a 0x2bd42c28581146a 0xe0403283e7193e 0x215440a8dc510a2) (w 0x10c23f80a50bba 0x246a150c0c314ea 0xe146088a3516ca 0x137467a86190646)))) (q (q (q (w 0x214c0a5816d096a 0xb1c0cd895f041a 0x1a0c04488b70db6 0x88c0eb83010fce) (w 0x21543ab82a110ae 0x29d46e285dd14fa 0x181c021881510a2 0x10e23f80a50186)) (q (w 0x2960d2867711c1 0x1e9a061cd410d11 0x1ec0fb41d78b3a 0x19d2152c2150543) (w 0x2cec4464381842a 0x105e2ce8994873b 0x10d65ff850f1015 0x1226183830b0891))) (q (q (w 0x52c0f9820b04f1 0xc0a0f9c20f00e2 0x19fc17844a9843e 0x15b6177879485e3) (w 0x79e0f381e111ed 0x4b22d3c0870419 0x142c27345fd8372 0x18be2138d4c8bff)) (q (w 0x18d64578683056d 0x18ee3a7829b0e8d 0x19064e5864f0edd 0x1ce2327c2ab0c49) (w 0x446b04677842e 0x196e0ac865a8cf3 0x2fda33dc18d1711 0x236c5fa467f8646))))) (q (q (q (q (w 0xbbc68e89948d3f 0x56419588ba8ddf 0x85403d89b88e0b 0x1d8c14e874e8f7b) (w 0xc0417f8215102b 0x1e8c177888e90a3 0x22d630b86f8915b 0x230641e81050f29)) (q (w 0x232e26284c10b89 0xa4246dc18d0b05 0x7e4181814b052a 0x23ce28185d891df) (w 0x235617f88d51159 0x246600680131ae9 0x1d3a4c2c5b10bad 0x273c44449b9842a))) (q (q (w 0x27a6004834a939f 0x2c6a4f8c2df0e91 0x19da502c613042e 0x35342eb46778c2a) (w 0x290e19584dc9467 0x29f64228541108d 0x2aa63fe829d1091 0x2b0e5ff829d1a29)) (q (w 0x4400680130d35 0x8f41fc85989677 0x1f04415890a96a7 0x1cdc2f84b9190ba) (w 0x41c084861c97ff 0x32060a58440983b 0x2bd233fc45b0cfd 0x76c33c4c9f8aba)))) (q (q (q (w 0x353e0ac8cd69a83 0x21fc4438d3f1111 0x208c0d288889aab 0x35d646088129ac3) (w 0x366641081a5110d 0xbd2626cc4d1041 0x21d459d42f58026 0x366e19588809677)) (q (w 0x104a17ac85f05e9 0x1d6c48c4db3855e 0x20f403d87589233 0x36e410c81f89b73) (w 0x212a6e2c8650eb2 0xcc50b4dcb94fa 0x13a26e6c29108b2 0x230a6e7c287089e))) (q (q (w 0xcfc62a8bed067a 0x5cc3244bed899e 0x4fc67f4dd19716 0x2bcc20f8b6099ff) (w 0xcfc22b4dd3867e 0x440068d2e9bab 0x2676457899c9a5f 0xcfc4644dd789da)) (q (w 0x278c69185b89bb3 0x376e28384189a47 0x24342c283a3160d 0x166c3024ddd867e) (w 0xc42268a8a9bbf 0x86446680ba9517 0x2b446748a96919b 0x221c699805299d3))))))) (q (q (q (q (q (q (w 0x378e2a0873c9bc3 0x3796654817318ed 0x280a6f3c07f118d 0x1d346e88beb016a) (w 0x2122501c0e508aa 0x48a6e8c76300f6 0x9401f4de980fe 0x7a60f483ac807f)) (q (w 0x2321d6c3190a09 0x1294492408d894e 0x249630a8da48a0b 0x342a347c31d0d1d) (w 0x18446134d0b855e 0x25d66758974984f 0x339a5d3c319174d 0x130427f4ce784ce))) (q (q (w 0x33f620d8cfc89ff 0x34da5d4c1271751 0x130c2a84d37824e 0x11ee185847a8aa3) (w 0x313a59cc4c31671 0x5142fc4c4f8946 0x129e25387048bf3 0x2702382c4a51ac9)) (q (w 0x129464449c192f2 0xd9e1b38ba69913 0x2fba1c0c6130701 0x184c58d44a38946) (w 0x2bc63068af09637 0x22025d3c0e119f1 0x4c25f7c88d1bc2 0x2fdc4144cf980fe)))) (q (q (q (w 0x3944fb4d65860e 0x3696613886493ef 0x7126f0c1df0cf1 0x1c0c6e64deb83b6) (w 0x4143d04703851e 0x2f0e2468bc29b9b 0x6946cc82190ebd 0x128e25a84a28433)) (q (w 0x2326f6c1050f4d 0x12244144def87ae 0x1e7c08288609be3 0x37d612581309be7) (w 0x1dfa6fbc16f0a35 0x1e1a6fcc85308ca 0x337c4ba4dfb8b3a 0x37f604080f299bf))) (q (q (w 0x1a72653cca719bd 0x101a34ec4d90046 0x3941474cdf99fa 0x1360268ba89bff) (w 0x380662881ff0791 0x23a2701c3710a79 0x125c68648e996a2 0x21846d2886696a3)) (q (w 0xab615682069a1b 0x92c6ac4da582ca 0x381e0d886789c0b 0x2c92704c1651971) (w 0x37c52d4e0b8556 0x7944bf4e0d8496 0x2041048c510792 0x1a6a4bfc1bd070e))))) (q (q (q (q (w 0xb5a707c97b127e 0x2dc5c54e1185b2 0x22f45d64e138526 0x42c35b48bd8496) (w 0x195c1804e15821a 0x434085869a8caf 0x386603e88e49c2f 0x1b4270dc0db1281)) (q (w 0x166270ec10b021a 0x1ba70fc1290256 0x17c5e5406f87c2 0x2afe1fc8abe9797) (w 0x24f22a7c54f142d 0xaa42544e218196 0x388e10a88e08953 0x3822580cb010641))) (q (q (w 0x388c3a34e09844e 0xe8c5164e238f02 0x2c1c1e18315063a 0xc6c1f08b009c4b) (w 0x89c0b282069c4f 0x2b6605b8ad89c53 0xe2649e89410711 0x38ae02e80550c31)) (q (w 0x273a716c4b51a41 0x31bc0fb88910bba 0x38be41187f5042a 0x2692718c45b08a9) (w 0x1a461149a58c0e 0xc043428689126a 0x85c30382ef0a82 0xcc4c54069896a)))) (q (q (q (w 0x178416982931847 0x29d424c80850086 0x263a169c0370012 0x11c422b803313f6) (w 0x1b5a169c2d301ce 0x1a0c14988b70462 0x181c32b83010296 0x21463a4657834a)) (q (w 0xdc169800914ea 0x115c0168c749c67 0xdc71980e708e2 0x195a169c00905a6) (w 0x64c1174e3385be 0x5b404389c69c6b 0x38e64ff80529c6f 0x82c10681931c0d))) (q (q (w 0x1fdc4b58bfa9c0f 0x26964b289a492d7 0x229426b8d270b95 0xf6c34186870db6) (w 0x88c5ad88a907b2 0xf66155860709da 0xf9c1c58e270e81 0xf645448ac513ea)) (q (w 0x247c00b8a7f096a 0x213c16988591226 0x178442a8a830eae 0x29d40428c75131e) (w 0x27ea00bc0370012 0x31d44c7801702e6 0x126453a8085006e 0x101c51840178012)))))) (q (q (q (q (q (w 0x2392169cc3f0016 0x210a489c017131e 0x29ca518c861094a 0x12944234a738016) (w 0x12943ac4c3f90ca 0x27fc25286ae9a4f 0x1cee39d89be8d5f 0x239448989f713f5)) (q (w 0x5c073800b14e6 0x244e66a8790802f 0x26524fdc0891865 0x2d6a489c91312ca) (w 0x335630384ed0556 0x1e9271dc90f0961 0x38f641188891c66 0xbfc45489f10ea1))) (q (q (w 0x28644f28a1293e3 0x38fe01e836e93cb 0x244a625c3ef1895 0x11bc5e449138556) (w 0x2d9448d8e3a9c83 0x39162ef80429c87 0x1e5c480c901120d 0x1d5c02182230bbe)) (q (w 0x213403f80f310aa 0x22f2723ca89006e 0x23ec021810b1c36 0xdc7238c71002e) (w 0x1e0471987709c8f 0x1f443f04e499c16 0x1f4672489110eda 0x1f443b38e0b0f19)))) (q (q (q (w 0x392671e87f48fa3 0x20744b386570fdd 0x38cc3f9465790fe 0x1f4444388210f46) (w 0x281c1d88e490cae 0x39400b8a5b0462 0x1ccc3bc46579c8e 0x25aa3e8c7870ece)) (q (w 0x1fce3e882ab1c16 0x208c3d281051349 0x259c5fd49a590ce 0x34cc4584e49910a) (w 0x392418187f30d0e 0x17744d287d10556 0x8c422a845b0cae 0x383452d8627140e))) (q (q (w 0x5c30388e51c36 0x71a32bce4701ca 0x12bc10483c90a76 0x2240b28a39045e) (w 0x2de422a8a5b0526 0x195c08580b50166 0x391c07280170c92 0x292c20f8bc08caf)) (q (w 0x11c41b584551c86 0x391c72080e50cae 0x181462885e28caf 0x78420381e5083e) (w 0x12b41d58455045e 0x311c51389ed095e 0x2394662805d00b6 0x39432b800f00fe))))) (q (q (q (q (w 0x27c232bc0171c8e 0x31ac4ee47d18c0e 0x1a0c36d84ed09b6 0x174a3f9c687114a) (w 0xd9425888b18bee 0x11c422b834b06c2 0x177c3e887f314c2 0x2f024d2ca3114ea)) (q (w 0x27c62388a3f18c6 0x1fcc13382d70fa1 0x26944f88a610572 0x23940a581650406) (w 0x2b6405a8293052a 0x153c20180b70c4e 0x28c461f80e5142e 0x5c32b8a5d14ea))) (q (q (w 0x11ac2378b008caf 0x1d042648bdc8fe7 0x2c2c26487448e83 0xf9c23887f28e8b) (w 0x28b41d48744934b 0x244a3a2ce25066e 0xdc72249f18b3a 0xd3418a8b0a947f)) (q (w 0x1e5a585ce25012e 0x193e01b884d0c9e 0x2c2c635c5e10085 0xdc32b83e7002e) (w 0x126445e4b0b947e 0xe41c28c1114b2 0xf9c00b8a35156a 0x1266585891f0cae)))) (q (q (q (w 0x12645008b9d1939 0x195c1f380170bc6 0xdc6358b0b147e 0x132426585808933) (w 0x28fc4d28e3a947f 0x38342f149a587ce 0xf2452d807f0262 0x28b42ac83a3144e)) (q (w 0x28fc00b8471145e 0x39450c89a507ce 0x33e252cc6570932 0x289c1e48a5b0c4e) (w 0x29645008455147a 0x12640728a19147e 0x126632b801707ce 0x161250cc2ef1245))) (q (q (w 0x126453a45678ace 0x2ad61b2834a94b3 0x2c2e40984a5102d 0x31ae43484a51095) (w 0x28bc51685590bc5 0x2b3c52e846b1602 0x296432b84b108de 0x80c7084cf98932)) (q (w 0x38345d6824b1246 0x3314538811d0d5e 0x29ac1558b0119f2 0x116c235846f0896) (w 0x195c56784b114c2 0x296400b80e5142e 0x204a67cc49914ba 0x1f3641e87950f9a)))))))) (q (q (q (q (q (q (q (w 0x318648785fb18c1 0x384622b8b830695 0x11c42378c19145d 0x297467c8c611c22) (w 0x126432b801701ca 0x29745174cf994b2 0xfa41a580e508ae 0x126452c8cf907d6)) (q (w 0x215224cc0170cae 0x17842ef82231202 0x21343cb80430eae 0x1fc5ec4657806e) (w 0x23e42b082289203 0x2bd42818a350b0e 0x241c555864f10b2 0x10c2f085df096e))) (q (q (w 0x247c258845b1506 0xdc32b88570932 0x347466989068ac3 0x1e5c02182ab0bbe) (w 0x2164327c0371506 0x29662b0848d006e 0xea42fd8a351735 0x215c2b08a5915ea)) (q (w 0x126401b891f0cae 0x2be40998c428ac3 0x2b62099c33f17d6 0x36c22c82291472) (w 0x2aac0b78ddd025a 0x2f8425b88c31886 0x4cc238846f145e 0x243419f83cb00b2)))) (q (q (q (w 0x1264267801718aa 0x67c09a4a598ac2 0x2f6641388450d26 0x2f8625283d70eb1) (w 0x12944d785a117b1 0x17240fa8dc5024e 0x172c27b84f91196 0x2d745eccc3f0c0e)) (q (w 0x23e42718a070296 0x22ac45285cb09d6 0x126430386830d0e 0x349c3aa4cf9896e) (w 0x33e42ee86ae9a3b 0x181c34388a50b92 0xe3c1558d1d1152 0x12c422d8a2f14d6))) (q (q (w 0x2b3c5308a5d187e 0xa4a67cca590ac2 0x349e472862d8c5a 0x239400780b70c59) (w 0x1154524841d080e 0x39424c80170956 0x18b667c856114b2 0x29263ca84a50f31)) (q (w 0x33e617786af1245 0x2c9c2ae8c6b1492 0x29645308a6b0556 0x12c4517845b159e) (w 0x37163168a3f0ac2 0x298435782ab1329 0x292433e8b9b05de 0x2964635848d0956))))) (q (q (q (q (w 0x28fc6e280e518c2 0x158624c85610c5a 0x2bcc5f68dcf0bad 0x23e451c89908c5b) (w 0x14fc275828f0b06 0x17bc2e382310966 0x24d445289bf0b26 0x1a0c34286870e16)) (q (w 0x298435782ab1532 0xfbc20f82ef15ca 0x28bc22a8a4914d6 0x158430383e914ca) (w 0x31ac52e849901ca 0x3186257856094b3 0x3c05a80b71a4d 0x5c52c8caf080e))) (q (q (w 0x39463084550ac2 0x38cc42240178932 0xaac4c3807b1026 0x2ee457282151c7a) (w 0x3c2038cfd083e 0x384c0a5816f1406 0x181c00b85dd0bbe 0x115468e8a6b1492)) (q (w 0x5e072849918c2 0xf7c62a833f1475 0x126426780e5002e 0x101e53a80178ac2) (w 0x2a2224ccadd19fd 0x280e1f386578cae 0x5e2b08017080e 0x17ba203c6070cd1)))) (q (q (q (w 0x12ea2b0c6071326 0x19a614e823d0e76 0x1cee14e81591851 0x202c3b78cd5100d) (w 0x2fcc2c24993802e 0x310c6ec8b050746 0xe0c5174a3b921a 0x2b762ac8a2e94b3)) (q (w 0x11bc52c890d145a 0x28ec5f64c619402 0xe140994a3b896e 0x4ca67ec90d160a) (w 0x33fe462890d070e 0x11c423788790641 0x202403487de9a4f 0x203c406878f100e))) (q (q (w 0x2512034c0171016 0x1e943fa82ef1af2 0x1f7e00b86071122 0x1d1448683a11609) (w 0xea44868a2c8e8b 0xcdc48749458742 0x268630389a0866f 0x70269ecd3d1495)) (q (w 0xea42f0853d1796 0x16ec19081430742 0xbbc57b41c1884e 0x20343c7876f1692) (w 0x221257bc017101e 0x1d2263dc79f18f6 0x266450487651432 0x26643b14a1998f6)))))) (q (q (q (q (q (w 0x248a50cca191106 0x1f42491cd33115a 0x1f4649189dd114e 0x2082052c2df0149) (w 0x2072699c7a313be 0x31aa6e2c79f13be 0x15745934cf999f2 0x2f844ef88129b9f)) (q (w 0x1aa708c01714d2 0xe341d7404f809e 0x14fc30289eb009e 0x4742ef8e110aee) (w 0x88c524860701fa 0x3474454868912fa 0x2f8461e8812809f 0x9b4302853f0aee))) (q (q (w 0x298c2ef80b90192 0x8c45ae804f127a 0xd140a5827b17b2 0x230c271844d0896) (w 0x22ac11184b7071e 0x1a244be86831242 0x172c27589dd1462 0x1a1c45285c90b36)) (q (w 0x33e46e78c3f1152 0x11ac52e8a2f1492 0x2984303845b1a3a 0x13e00b8a691396) (w 0x2c9a1c6c0011229 0x112e22d8a3f15ba 0x33e23e8c7d118f5 0x29a4535829f08b6)))) (q (q (q (w 0x29242ee8a61002e 0x112c3e8404f809e 0x1294431444b88b6 0x30fc53e8541094b) (w 0x129625288448fa3 0x1902027c4ab009d 0x13c2584915802e 0xbbc357899494fb)) (q (w 0x31ac53e848d1492 0x2974530829d1c76 0x13e00b804f14d2 0x29d253ec4650ee9) (w 0x190454c404f809e 0xf7462f4add802e 0x21c443e879d0eb6 0x13b44d04bd990be))) (q (q (w 0x22b43d0879f0a82 0x26862ce899505de 0xf6436d815d09b1 0x22a467d84b50d06) (w 0x222c3b2888f110a 0x2fb44d0887b101e 0xec424687450cfa 0x5c32084b7085a)) (q (w 0x1c450c8af697c3 0x1d0451383c912d6 0x116c00b8641009e 0x1d7c4c087649433) (w 0x1a2c51388a906e2 0x2774592872912d6 0x28ec63d8a191246 0x2f84258845b08d6))))) (q (q (q (q (w 0x248e02780170c82 0x14fc2358a3b1459 0x24d43a285f30962 0x2b741ee8685111a) (w 0x34d43b189cb05de 0x219c02786070f4a 0x22244488017101a 0x272c5ec47459246)) (q (w 0x1d163a28017100a 0x177c41081051a65 0x5c40587a310ca 0x1a4c07d81349247) (w 0x13dc27c89af0b42 0x20c43e5875d0fde 0x277446585cb0f3e 0x1a1434388a50b92))) (q (q (w 0x3ee3038a070606 0x30cc4a0810b1859 0x304461b8341089a 0x1fc2465c0170112) (w 0x3ec3c0887f1c16 0x8cc27889ac81f7 0x7d413d84d9019a 0x35e41c684b51872)) (q (w 0x1e143d287631106 0x1f5c41b88771112 0x248436d8637101a 0x1a1c07d87f51156) (w 0x232c50383030d06 0xe3c4d286411246 0x116c2358a2f1476 0x13c00b86071c76)))) (q (q (q (w 0x34461c40fb8e8a 0x1d6c11183d902ba 0x201425e86070efa 0x21b443a84b5002e) (w 0x21e44388b05134a 0xec43a280fb063a 0x268207dc04f085a 0x1e8c4478865092e)) (q (w 0x220c4cc87f4871b 0x322c0ec43d98ec6 0x4ec09b86b70bc2 0x115406580dd0f5e) (w 0x19f44808017118a 0x14d460341378962 0x2246088a270682 0xbbc6c141d9802e))) (q (q (w 0x42c41245358c0e 0x37461e80710246 0x221448481591332 0x17b429a81d68c6f) (w 0x1a1449089350c6e 0x75e30383810d06 0x28243b28cd30e91 0xd0407184528c6f)) (q (w 0x203c5a485ec88a7 0x1a1449a845303ae 0x10740ec851f056e 0x251451683210a7e) (w 0x18dc67f89010c0e 0x5c320804f1c76 0x75e07d84b1091a 0x224513853b180d))))))) (q (q (q (q (q (q (w 0x19a43f041d9802e 0x11540fb83ef0fee 0x14f4038811f0336 0x12c41d08ad30792) (w 0x33fc46281d90972 0x115406e813888a7 0x4de4628901026e 0x203c4008b510f1d)) (q (w 0x12842f084530ff2 0x22ac49a8137083a 0x281c18186830d0a 0x5c30388c503b2) (w 0x114e71d8cff0962 0x114a334c9651049 0x3ec00b864103ae 0x2f543ef41d7809e))) (q (q (w 0x231409b81d9147a 0x14fc516888d0446 0x2b7434289350be6 0xbbc258848d0c0e) (w 0x33fc71d88910f4a 0x3ec0eb8763009e 0xc7418f80be83af 0x2fe07d84b103ae)) (q (w 0x24342ee85e10895 0x5c320804f14b2 0x75c1ec880c83af 0x289c48680170c82) (w 0x13c52c83c900e2 0x1a2c454875a83af 0xa7c43689dd0e52 0x28fc3be8b3b113e)))) (q (q (q (w 0x5142648879100a 0x75c0a384c70282 0x3ec00b80bf08b6 0x3744f2404f809e) (w 0x38ec377885a817f 0xdc48f879710b2 0x5c320848d009e 0x18943cb40fb8962)) (q (w 0x3ec22d8859125e 0xdc00b884d123a 0x31cc09140fb809e 0x2c1c1c583c1154e) (w 0x177c23f41d7802e 0x5c07d890707b3 0x2c32027c04f006e 0x22a427686830db6))) (q (q (w 0x28c41918b67187e 0x17ec19e8b61094a 0x29d423783170bba 0x24542588b831a3a) (w 0x13c53a846f14c2 0x1ef446082c681f7 0x3ea225c2df034a 0x193a229c04f144a)) (q (w 0xdc2298859091a 0xd8c2f08b068c4b 0x3ec18a86250962 0x114c00b804f08fe) (w 0x35e4614404f806e 0x3ee00b880d0fea 0x20821b1c2231375 0x18dc3b144539916))))) (q (q (q (q (w 0x105e17784168c4b 0x369a31bc22319a9 0xbbc506464f88b6 0x1ca617785608ddf) (w 0x174c14a859b1329 0x2d7c3d047458bb2 0x1a1417788ad126a 0x1ef63038303132a)) (q (w 0x2c7a1a0c341170d 0x1e3c40582ef0a82 0x1ef414a829b1012 0xacc4bc47bd802e) (w 0x2d823efc1470282 0x135c20e87e18646 0x2e6c5188aef096a 0x13ac63584a50fa2))) (q (q (w 0x1f4652e8a751732 0x30fc51e8b9b18a1 0x32c0cd892508aa 0x8f464582c30f9a) (w 0x2e6427585e11616 0x25f445b8a5d14ea 0x17cc3e8853f0d12 0xbbc3038685126a)) (q (w 0x2a6434186db091a 0x29a414d8a4918d6 0x34742558b83002e 0xd9445847cd8cfa) (w 0x1f4624e890f16c2 0x12ac52e8a750f9a 0x1fd6492875e8f9b 0x1ff43a789251015)))) (q (q (q (w 0x1f363e6804e90db 0x29d2465c503172d 0x1f3602787cd159e 0x289c61b8bbf0715) (w 0x1612483c04f002e 0xacc29f81431322 0x166c49a85d70be6 0xbbc54c89950d0a)) (q (w 0x123402780170c0e 0x228415b49158956 0x1e34450c4b502b2 0x181c3a487a10f3e) (w 0x221445087f68f1b 0x1e3448a87651116 0x143c5cd84eb0c0e 0x13c00b87df1732))) (q (q (w 0x24543c7478d8956 0x2e64287878d101e 0x12ac02780170fbe 0xbbc10a87228f1b) (w 0x203c3c7874f0b36 0xa54542829b0bae 0x123430389070f1a 0x1f346678e3b0cfa)) (q (w 0x12ac00b804f0fbe 0x1784060853c8cfb 0x12842eb8ad30566 0x76451e841d0382) (w 0x12e433e8901026e 0x2e641a08b9b0a1e 0x1f7c3e68ccf1c76 0x306255804f002e)))))) (q (q (q (q (q (w 0x30469e8cff19f9 0x1f341a08ccf1c76 0x5c02787df0956 0x2b2c1d081d68183) (w 0x12ac2ef8b831736 0x13c3e685e10fbe 0x5c01b80c108fe 0x2a02060c0c10cae)) (q (w 0x135c0ac83231822 0x29fc27584b509b2 0x17cc29f8af50b02 0x1a1454486db126a) (w 0xbbc54c83dd0d06 0x21343e68607092e 0xa6c01b87570f2e 0x2b3c5418017123a))) (q (q (w 0x216a09bc04f0182 0x215409b81c18bbe 0x2b3c00b803708fe 0x331a09bc04f0182) (w 0x140c27181d7831a 0x178423f41d99ade 0x2b3c09b8017006e 0x12b4027c04f0182)) (q (w 0x13c1e786368183 0x34403a8616826f 0x239c6148095013a 0x94409a81830316) (w 0x1a4c107822705ea 0x20f447885831272 0x125c275882b0f82 0x130c2a3854908d2)))) (q (q (q (w 0x33e44c685c70a7e 0xf3c30386af0a6a 0x102c68e801714d2 0x29ac0278a5d14ca) (w 0x1d65248c6b05de 0x261c4cc86eb09f9 0x11a44158db90d26 0x1ccc2e384c30a8e)) (q (w 0x854357853519f2 0x2294318807516ba 0x1a1c3448921126a 0x31ac56e86830d0a) (w 0x34742b58a610c0e 0x13c52e8a650816 0x29a44e58a6b1492 0x100c5314075802e))) (q (q (w 0x115422b893d13fa 0x322c4ef80cb01fa 0x5c53485df1616 0x13c1f48a2f14ca) (w 0x2c2a0c5ca7514ba 0x1a0c45b844b0bbe 0x1d40c58b5d0702 0x34745248a6b1396)) (q (w 0x298400b8a690c0e 0x88c06188a880eb 0xf3c68e89cb0187 0x62e00b8a69009e) (w 0x30e02783cf0185 0x1d461f818b18d5 0x30f4585418b894a 0x248427185df0296))))) (q (q (q (q (w 0x2d6c3418a3109d6 0x347411188a9026e 0x30fc02783cf0c0e 0x298400b8a69053e) (w 0x62c2528075096e 0x1c2c6ce407594d6 0x1f0430f86830d6a 0x41408082ff1056)) (q (w 0x277c16f80cd01a2 0xdc303823d1916 0x3740718a628317 0xacc2ec438194ea) (w 0x2b9456d85030b6a 0x2d7465c83808897 0xc8c0a5815908ae 0x13ac2bf84d709b2))) (q (q (w 0x2bbc25a841f0ba6 0x299425b844b1462 0x30c3418c3f0db6 0x2974252804f1532) (w 0x11c414d8d1d1492 0x29a453a807514d6 0x2acc3024381802e 0x29942d88c670957)) (q (w 0x2b6a27ec04f002e 0xe9c64282b3096e 0x2d6c27585d907da 0x13c1e78d1d0446) (w 0x30fc5348a6b0536 0x29741c08c6b09fa 0x1d453a84710c0e 0x2bba1f6c0170182)))) (q (q (q (w 0x166c1f68a311896 0x1a0c275870b0ba6 0x30fc11188a916b6 0xa6c1c08c6b09fa) (w 0x1d42388a6b1a3a 0x29d402783cf0c0e 0x5c5348a5d094a 0x2c5453a40758182)) (q (w 0x21fa03ac04f00ea 0xe3444640c1826e 0xe06027807507ce 0x33ec06189a11111) (w 0xe04312822316b6 0xf3c00b86070c82 0xe36027807507ce 0x33ec06180c11111))) (q (q (w 0xf3c303822316b6 0x30600b8641009e 0x1d643b284970e91 0x19041c0838d0182) (w 0xf9c25b8bed002e 0xf72060c04f00ea 0x1dbc3a387831396 0x1d9c3c387790f02)) (q (w 0x13c03a83e7002e 0x12d40c540c18182 0x22043d188210187 0xf9c00b880b110e) (w 0x37120c5c04f00ea 0x21843cf881d020a 0x1e9406188228703 0xe040c584ed1112))))))))) (q (q (q (q (q (q (q (q (w 0x1d240618750871b 0xe345ad82230ebe 0x13c1e786070702 0x4dc3a740c38316) (w 0x62c061880d100e 0x4144ef40c3802e 0x1de43b787670317 0x102c2ef80c30ee2)) (q (w 0x1d41f384b717da 0x13c00b80c10c82 0x1d6c09b877c8183 0x246c43c8c5510ea) (w 0x1d402783e70182 0x1d4501804e8183 0xb5c22940c18182 0x984065811b00be))) (q (q (w 0x2b341598de71442 0x166c2eb8a8f18ce 0x1e0c24b829b19a6 0x5c40583e30f46) (w 0x2fc1f3869b00fe 0xd0402783df06d6 0x32c22940c388e2 0x254c72185df1bce)) (q (w 0x1a6c3c180c30f46 0xec400b880b10ca 0xdac1ef80bf0682 0x1d402783e707c6) (w 0x2d6a061c0c108e2 0x30d42758295041e 0x374c62284e10bae 0x181c19f8133096e)))) (q (q (q (w 0x13c1a083cf002e 0x30c060847100ea 0x21fc6b4875c826f 0x30c430879f110a) (w 0xbbc3b3438d826e 0x22a4180829b07bb 0x181c50e87090d16 0xfb6111804f079e)) (q (w 0x52c0ac8a4d1771 0x181c48487871872 0x1e8424b87bc88a7 0x114c1f6878110c6) (w 0xf7c05f83410446 0x1154065859b0186 0xf8c09b8a4b083e 0x11c41b5891b07ce))) (q (q (w 0xe3402780750182 0x150414d8728871b 0x1d7c3b287470e92 0x292c2cd80c3071a) (w 0x11c41b583e3026e 0x304027807507ce 0xe360dc8c068187 0x178c06180690f5e)) (q (w 0x2fc1a085bd002e 0x107c22a811f07be 0xf9c1f181371496 0x304238836b1236) (w 0x4dc5b2804f00ea 0xf9c238836b1236 0x1a6060804f00ea 0x2132060c38b0799))))) (q (q (q (q (w 0xf9c54488551ad2 0x1d43cb804f0eae 0x11fc0e08069006e 0x1a600b803700d2) (w 0xd8a03ac36108a1 0x21d419040c385de 0x1c2c23d89be826f 0x33423484c30936)) (q (w 0x33e439489130d06 0xdc5248a991916 0x8f4357829f18d6 0x2984585801714d2) (w 0x27f41a541c194d6 0x1b642cc8149099e 0x115422b861f07de 0x3f408081251056))) (q (q (w 0x1d2c06580cd01a2 0x8f420389df187a 0x248445b870b162a 0xb8417f8a490d06) (w 0x2c2c0e084710536 0x31ac5358a7514d2 0x147402780170c0e 0x40430f41c180d2)) (q (w 0x33406889a70d32 0x1e7423384690736 0x2d544ca8561080e 0xb8441787c5097a) (w 0x33600b8805047a 0x40603485e10381 0x25f42bb8d331015 0x281c29f83030d12)))) (q (q (q (w 0xe1c5108c0718a2 0x3f4087811d00b6 0xf9c03483cf0c0e 0x5c01b847f009e) (w 0x14dc03f8a208383 0xf9c0348bed0266 0x27c214fc341009e 0x1b4448486b7092e)) (q (w 0x1cec1c043638f86 0x281c06580fb1326 0x1fc4bf81230a3e 0xf7c03483cf0c0e) (w 0x13c08083e307ce 0x1daa07dc0170c82 0x4040e080fb06c6 0x1df207dc0170c82))) (q (q (w 0x21f4694881b019a 0xa7c07d80bf10f2 0xf7c25783410c82 0xdc23f804f0202) (w 0xa6c0c540cd802e 0x1ecc3d786b70ed6 0xe0207dc0170f86 0x4144e6418b82b2)) (q (w 0x203c40087f90f1e 0x22ac00b81f50316 0x62e30383030d06 0x70603081e918a1) (w 0x203c4058b190ff1 0x7a602783cf002e 0x1e1c3b88b190f05 0x176427581e90536)))))) (q (q (q (q (q (w 0x7040cd818b052a 0x281c20f8a130236 0x28844bf8acd0a3e 0x246c07d807f070e) (w 0x11c41a0836b017e 0x181c01b847f019a 0xf7c03483cf002e 0x13c08083e307ce)) (q (w 0x1a200bc0690bc2 0x22bc00bc0170bba 0x13e6f68868806f 0x115a034ccdb15f1) (w 0x223205fc02d0052 0xd2a066c60b0c1a 0x3944728457017e 0x4061d287d881f7))) (q (q (w 0x2ec208dc3a51831 0xdac525418b8a1e 0x7a61bb8a9c8383 0x212214fc4ed1249) (w 0x184c433434b8c26 0x43c4f4845686c7 0x268a1c0c0fb01ca 0x85c17e43a585be)) (q (w 0x2224308888687db 0x114e3208302880f 0x11a630786131121 0x21a223dc56d1095) (w 0xf5c061447f8c1e 0x126e47f8c568187 0x12963ae81590e9d 0x1c9a25ec13d1bb5)))) (q (q (q (w 0x5c22a845707de 0x147e0b385fe89fb 0xd161a2817109d1 0x3d224dc49b1419) (w 0x108456440f58c1e 0x5644054421883a 0x5c54a45359102 0x158628785808a7b)) (q (w 0x10865648421191d 0x4ba2b6c9ff1091 0x17fe14989c301be 0x1212221c0170885) (w 0x5c2414485802e 0x111e00b84468907 0x1112224c0170891 0x5c2454445802e))) (q (q (w 0xede00b83b68917 0xed21dcc0170771 0x5c1dd43b5802e 0x181e00b88a28777) (w 0x2af230fc0171525 0x5c4824625802e 0x18de00b88b28c63 0x1cfa323c0170c8d)) (q (w 0x5c5574657802e 0x1a1e00b88d68cfb 0x2ae2304c0170c11 0x5c3c54689802e) (w 0x1b6e00b8b6c8d5f 0x9e2375c01715f5 0x5c37a4279802e 0x1c2600b8b588deb))))) (q (q (q (q (w 0x16aa088c0170221 0x5c4cd45ab802e 0x1c9e00b88ba8e47 0x2c8a394c0171755) (w 0x5c45f473b802e 0x197600b865c8e7f 0x1cc239ec0170e79 0x5c3694731802e)) (q (w 0x121e00b84868da7 0x35f23a5c0171635 0x5c07c478b802e 0x1e3600b8af081f3) (w 0x1ce23dec0171b59 0x5c6e14739802e 0x1f3600b8c528f8b 0x7ca32dc0170cb5))) (q (q (w 0x5c37041f3802e 0x122600b84888dc3 0x19da3ecc0171409 0x5c56a4677802e) (w 0x20be00b8dd68fef 0x2332450c0171bc5 0x5c66548a3802e 0x22ae00b899c9153)) (q (w 0x18d2457c0171be1 0x5c4674635802e 0x16a601485a8802f 0x161456583a31685) (w 0x336c10648b387ce 0x82413c48bb9a32 0x2336038807b117f 0x216a467c6c1088d)))) (q (q (q (w 0x1bfc22148d78c1e 0x203a37fcced110a 0x18a422248f18c1e 0x23fe30787868c53) (w 0x110a482c60f1109 0x183c43e490792b2 0x24560198d429227 0x183c425807b0ec9)) (q (w 0xcac64683ba923b 0x2486307884a923f 0xbea116c22d0b11 0x321a2c4c60f0cd2) (w 0x19a664e8acb0012 0x1142491c60f1115 0x38fa497ca57147a 0xd3e07280e1069e))) (q (q (w 0x18a249cc60f0ec9 0xac0bc494581aa 0x304c10449538412 0x313c42a4959840e) (w 0x234426496b86ee 0x404250498190c2 0x75427f41019906 0x29ca250c5790aee)) (q (w 0x9ac69849878052 0xaca4c6cae511e6 0x75c53d499384d6 0x23da0ebc5030bc2) (w 0x112c0c984b70a5e 0xfa464f444b8566 0x107451388de932b 0x237e0728455147a))))))) (q (q (q (q (q (q (w 0xa54107893104f1 0xc0462b82ff1333 0xabc65a85d69337 0x30c40188348933b) (w 0x2ecc158851f08ee 0x147e6a3843a8693 0x24c454b81db0b52 0x306a4d0c16f1862)) (q (w 0x26960b983430bc2 0x25ca123c2471ab1 0x39c58e49a781be 0x175c2868b7a935f) (w 0x318c28b49bb8bb2 0x270e0c98cac937f 0x27361578cb51a05 0x305a4eec18103e9))) (q (q (w 0x16c457249df8abe 0x2bd40f28a9e93d3 0x2c3138a1693e3 0x280e0c484fe93ff) (w 0x23ba0b1c9dd02c5 0xbf2477c68b0cbe 0x187409a829705b6 0x5340ab819d0346)) (q (w 0x1a2c32f81f903ee 0x68e03e8c02829b 0x33da17ec9350cf9 0x83c39c49dd801e) (w 0x28360d28688940b 0x296a509c2ef18ad 0x5b446847b78f6e 0x169c04081309433)))) (q (q (q (w 0x1a94363848a944b 0xf2403780609463 0x5b4125812c80df 0x1a3251dc291051e) (w 0x13a2496c08d125a 0x297c0914a3d82de 0x292e01989889493 0x2e252cc3e713e1)) (q (w 0xa4252ec4050192 0x27de071810b13ee 0x122a530c3f90a79 0x12d459b4a6387f2) (w 0x140c6068ae494d3 0x303425b8b9694d7 0x48c018809694e7 0xa6c4a24a759192))) (q (q (w 0x78416b88f10462 0x47c1148bb70522 0x209453a8089086e 0x11d422d80fd009e) (w 0xe8c2c28af511fe 0xe0c5ee850f0ba2 0x11fc1fc8a3507d2 0x3d423888d71226)) (q (w 0x95c4d6443788d2 0x166413c8151019e 0x13642968bf50b26 0x279c35e870f1822) (w 0x1b2419183311172 0x10dc24589490d96 0x13ac4a783f9096a 0xe0c4458bdd08fe))))) (q (q (q (q (w 0x235c22d856b06e2 0x28d41f488ff08e2 0x21ec41c891308d2 0x4fc3f5443781ea) (w 0x2a7c4c882290baa 0x2b2c513850314b2 0xfa423b8471086e 0x3d44898469146a)) (q (w 0x20942f0888a886f 0x252c37f804f096a 0xfe44428ced09d6 0xea423f8af50b02) (w 0x11c446b845b091a 0x244c2348a3507d2 0x241a1d4c43701ea 0x8340a5847f07f2))) (q (q (w 0x1ac114807d00a2 0xebc275850f03c6 0x235c22d85810b0a 0x11a451a83e908e2) (w 0x11fa028c0f51226 0x14fc2ac888b169e 0x116c4428ced00a2 0x10dc490847111ae)) (q (w 0x244c2348a350752 0x140c539405181ea 0x11c407a891300a2 0x1552028c43708d2) (w 0x73c023806b916a 0x1bc45b585270a5a 0x1b8c36e86ab0d82 0x1bfc26b891f07fa)))) (q (q (q (w 0x222c25a858109d6 0x1f6c1c7845b0ad6 0x22141b889211072 0x1441d18af519da) (w 0x3d44898a3507d2 0x10dc234847111ae 0x13c2f088248753 0x22141d4847f1606)) (q (w 0x1441b883a315ea 0x235c22d84371242 0x11a451a83e908e2 0x14630780f51226) (w 0x2142e88b7d18ed 0x295c1e58bdd070a 0x8a21d4c3e91822 0x2e6450043fd8112))) (q (q (w 0x11a407a80511226 0x175c14a8588886f 0x83c23480510bc2 0xc842138b410716) (w 0x120c367868b0742 0x2e6c1f38acb06e2 0x143423f83f9091a 0x244c23488d7086e)) (q (w 0x162602880f51402 0xe2c2c485310b09 0x14345658b410742 0xf9c5008b9b086e) (w 0x14423480f51226 0x162606a88fe886f 0x23fa37fc60f1049 0x1af408a844901da)))))) (q (q (q (q (q (w 0x252c36786c90c7a 0x25943d3804f0b56 0x13e23f83f90c1e 0x123402785e10dfd) (w 0x244c5cd89050656 0x14425884371242 0x13e23480f511ae 0x11fc1fc8a691245)) (q (w 0x248446b8aa309d6 0x2e6c482848d086e 0x3d402889130962 0x32fa027c04f08d2) (w 0x1edc14980b9006a 0x10a42cb811d0462 0xfc157859b1a62 0x23c40c585d90ba6))) (q (q (w 0x1af422480cb0b12 0x23435286a70e1a 0x11a448283470656 0xf3c21b892111ae) (w 0x244c07a8a6507d6 0x9e201ac05100e2 0x160c107822503f2 0x52c0c78d2b0ab6)) (q (w 0x1aa41dc832309ce 0x164c38a87110cbe 0x16d42ec8ae10966 0x11a401a8ae50b36) (w 0xf3c21b892100a2 0x3d40278a6507d6 0x11fa01ac0711226 0xd646b803507f2)))) (q (q (q (w 0xa4c2e780a90855 0x23c41488e131716 0x14423484ad0b12 0x32c48980f514ca) (w 0x11fc1fc85e10892 0x1af450f84db0296 0x2414195808d0d4e 0x1c401a84eb0a06)) (q (w 0x10dc49088d708d2 0xd607a804f079e 0x19cc3868b571391 0x8f422486c30d76) (w 0xfe02884690b12 0x16d46748ccd06bd 0x176447985d70afe 0x3442054c18b0bc2))) (q (q (w 0x33341a3c011001a 0x3bc10a80948853 0x18cc35e844917ee 0x24741dc86ad0d4e) (w 0xabc47f842904f2 0xfc478818b0152 0x29941e784371242 0xd402789391226)) (q (w 0xfe42f086ff00a2 0x11a407a88d708fe 0x83c48e892a807f 0x164c2c182790e2a) (w 0x14bc0a5818f0852 0x139c2cd85b50966 0x140c5728ae111e6 0xfc191832b120a))))) (q (q (q (q (w 0x11a401a847f07f2 0x10dc49088d700a2 0x3d40278a6507d6 0x199448240359226) (w 0x11a407a83230656 0xfe21b892111ae 0x11fc1fc8b310a09 0x235c02885d30b36)) (q (w 0x12d401f83cf1242 0xfac25b8b09120a 0xd44918437009e 0x11fa04ac46901ea) (w 0x135c37186ab0a0a 0xf3c490809509d6 0x2c2448284b5007e 0x10dc02783eb096e))) (q (q (w 0x11a407a80351246 0x328c2fe85e2806b 0x247413c820b119a 0xf9c490893900e2) (w 0x107c2e9857f0806 0x11a401a891314ca 0x46201fc0f500a2 0x28412b832f1892)) (q (w 0x2a6c02584c3039e 0x166426b889509b2 0x122c69085270b26 0x1b1c378870d143e) (w 0xddc25a86a50d4e 0x13c01f83b6809f 0x24841e7851d06ee 0x13ac23f83ef120a)))) (q (q (q (w 0x2e74577841f0ba6 0x244c07a8a6507ce 0xfe0288469006a 0x82c0878c7500d1) (w 0x24744668279037a 0x248449c842d00e2 0x17842e9857f0806 0xf9c5328aef083e)) (q (w 0x244c0288035173a 0xfc49180f508d2 0x6f4034820a809f 0x380a034c8eb085e) (w 0x1aa40fd83b70336 0x56461e866f122e 0x23c4159806904f2 0x241449083cf0702))) (q (q (w 0x2a3c4dd82950806 0x178437f85d30afe 0x2994577841f1566 0x2e741f384b907d2) (w 0x11a44898051006a 0x13c01f892301ea 0x1154072844a807f 0x2b944c688f30b6a)) (q (w 0x11a40288035007e 0xfe07a891314ca 0x24a409d8c3704f1 0x237c06e88f10566) (w 0x2e6428784eb120a 0x10844978323118a 0x3d45ce89131736 0xa5420e84550196)))))))) (q (q (q (q (q (q (w 0xfc25884270bae 0x13e0288469006a 0xacc0a180891321 0x16ec0a183fc80d3) (w 0x237c03440958bae 0xc845df83c9012a 0x2e6c210804f0202 0xfc2588b990a1e)) (q (w 0x14401a8b9d1226 0x243a01ac0f508d2 0x280451f803f9c82 0x2802027c03507ce) (w 0x2d8201fc36b007e 0xdac48d84b1066e 0x14601a804f1b02 0xacc63381431979))) (q (q (w 0x2a3c25b862d00d3 0x2d946ea85b10bae 0xd42ee8d81006a 0x11c4027c051009e) (w 0x2561008c1a80a3 0x50c4ef89e30c09 0x141c04a80a18452 0x31842ae85850b02)) (q (w 0x243c190833f1bb2 0x11ac2378a3f1602 0x13c0288d8107ce 0x177401a404f806a) (w 0x27e45b38e2500a3 0xf9c51f8a01121e 0x208a04ac0351b02 0x17ec04a40a98c26)))) (q (q (q (w 0x2566c080351402 0x174a077c615026d 0x177c0e340f58b62 0x76c01a81019796) (w 0x176c2d880ee866f 0xf7c0ff8cc10326 0xf9c115822f07c6 0x25401a81db066e)) (q (w 0x2a3c0ee867883b7 0x159430285d704ce 0x3bc18f85b1093a 0xf9c01a83e307be) (w 0x7743024337812a 0xe2c56543fd8abe 0x161c5e5855d0a1a 0x25220eca9f0b0a))) (q (q (w 0xfe443244278ba6 0x29e221bc61510ae 0x13745768449003e 0x1c4c1be88b90d82) (w 0x12d42c986f50e22 0x21cc43288871102 0x185442b87d3106a 0x264213859b086e)) (q (w 0x2b2c04b812f06a2 0x2c1c1c583231582 0x12340cd85bd1796 0xcdc20e84b1093e) (w 0xd4027809503b6 0x10765088b0683b7 0x12c424f81db06d6 0x76e04a8035066e))))) (q (q (q (q (w 0x1e8c41082df090d 0x208219bc61510ca 0xcdc43287a3020a 0x1440ed43378c2a) (w 0xc8457a8ae683b7 0x28fa213c06513aa 0x81c13c444b87ce 0x11fe4a9820688d3)) (q (w 0x161c2ae850d1689 0x121e6df8585153e 0x173c30285dd0cd1 0x121c28685030afa) (w 0x19428683748967 0x2542258a01121e 0x332448744b9806a 0x514258849f160e))) (q (q (w 0xd42ee8035012a 0x156e30a8b3a89b7 0x50448785110bb1 0xd404a84db0ab6) (w 0x25420984b90962 0x1c41e54413806a 0x9fc337891703f2 0x304413c8a0702b2)) (q (w 0x174c28483651102 0xabc3c1880b01aa 0x104c14a80950b66 0x127c09b804f10ae) (w 0xd42588615093a 0x19cc4e944db8972 0x112451386c304f2 0x2ff4440843706e2)))) (q (q (q (w 0xdbc06a83230672 0x65c0cc880b0f06 0x4dc26d8b3b0562 0x13c30a885710ca) (w 0x127c24e848d012a 0xa5401a84b90962 0xd9458341378826 0x1774258849f0ba6)) (q (w 0x51448785f7006a 0x25401a84b1026e 0x83c49b8a06826f 0x36640a782788827) (w 0xbec34188b7058e 0x208408282df0826 0x175c14a85dd0bbe 0x2542d881db16ca))) (q (q (w 0xf8c1ef80ef006a 0x18543d18865026e 0x1a42eb414f8972 0xd42d885dd151e) (w 0xf8c1ef80ef012a 0x2082034c4b9026e 0x53c0344095847a 0x4de23b8d8080d3)) (q (w 0x34520a7c6131111 0x23d409b41db8c26 0x38ba163c069006a 0x1b0c044868b0cbe) (w 0x116c309876317ee 0x295c191836300d2 0x10c1f383c900e2 0x104e01a85df009e)))))) (q (q (q (q (w 0x11d456589950641 0x1a4163844b07ce 0x104e2098035009e 0x292225c3df01dd) (w 0x221c2ef8821020a 0x1e8c13c8a070bba 0x21941e48071144e 0x360423a844b0c2a)) (q (w 0xb1c03480350826 0x1dc0678616814b 0x7dc5fa871700e6 0x105432f86bd173e) (w 0x14b437a86f70de6 0x1aa039c3f90b26 0x67c0d380cf0042 0x2fd45fb84830736))) (q (q (w 0x1b0436685270a5a 0xfe4388871313ce 0x157455b848680d7 0x1a4027803507c2) (w 0x25240188d9e80ef 0x116c60883230072 0xe6e1b883f9034f 0xf9c0288e271685)) (q (w 0x13c01a8d8110f2 0x104e30980a5058e 0x1a4052839b1c89 0x30421cdc04f006a) (w 0x27141cd89111176 0x16040f685df0ba2 0x2d041d8848700ee 0x1441638bd3009e)))) (q (q (w 0x1a451a83a3006a 0x366203bc0a50826 0x1ac039839b8bbe 0x1f4c2f28279140e) (w 0x69c4438761106a 0x1e0c44383f9096a 0x1dc42b88651102 0x116c027803500a2)) (w 0x185430980a506e2 0x1ae30a8c5f00d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(11,4722911480553876881456),(26,2064513),(27,3383424),(28,1035947225669755014),(29,16616688715103144019930474951534026758),(31,9335174030109896794319),(33,14362820694),(38,247610677356250354299502420008),(39,14430101633),(40,1925249),(41,1666395640982986802),(50,1121528814205788361),(52,14497210497),(53,126457797533825),(55,596749668299977667944559788171),(58,972895731106586825),(70,12322888959833724805134),(72,9187505488733301489803),(74,1080966172666945587),(75,1049465171377447046),(80,42041866001038103771303380734801461416),(82,13893189761),(84,136351925149754),(93,111225898279992691517685777),(95,118761685377159),(96,8634008583782410600586),(97,37783101309053563033591825),(102,136355549028477),(119,1080980472493310081),(121,8671005660219421343883),(122,1139547610493419733),(123,1135025867581948108),(124,4722848401019082522671),(125,69521204589668203077492890),(128,9335106457972940046507),(136,68723436568618),(139,109411771653779054783848495),(140,163425616307353245215308726278),(141,74962293182703810289180872),(150,91819019944070),(151,94018043199622),(152,98416089710726),(153,8523368657784717525126),(154,14905419600110310195234),(155,131955959603329),(156,95117554827398),(157,99515601338502),(164,194620672491619),(166,589390329183402363656569190938310137233422),(167,136355146375274),(175,10846928735012546469894),(176,10847144907794660253702),(177,411078048925822023393198867443441444667426),(186,819750800968704134),(187,1035923583082487942),(188,1035927981128999046),(189,1035927981531652230),(197,1121528812863414441),(209,1085463729074946187),(213,10994520702001000833034),(214,2150183021712667094620374800023562),(215,2150183023526277184971203076702218),(218,1058442681200779430),(224,9187577558973267247304),(225,1053944579064430763),(226,1053937981860438154),(227,1053944578930204810),(235,9298280541963484094633),(236,623997044324487282064853745838),(237,1116991675178483841),(243,1121528813870096557),(244,109412398870107956041179215),(249,3288653839),(268,72544183090806216125177899),(277,16107577518),(278,72846488539933673860284596),(285,11437247068317056942099),(289,11289668611578937106450),(291,968375087236817043),(294,56826413423925238221193362),(295,102266662445202),(303,126034796609696959604080660),(316,1425454),(335,13577348635934461648913),(336,11142189231282564972561),(338,1360130521329647633),(342,8633913992795529773222),(346,16644513974),(347,1441222253261217809),(355,13893181569),(361,118211392749703),(376,2515266397298923014271456770277404),(378,98967590600794),(382,3121280),(393,14794739153262386675778),(409,12027664488512367419398),(410,2069053393575331976329668780900358),(411,8855274895835950301226),(414,127008090284233),(416,118761685901447),(418,1040455773166362759),(419,8412526041763293757582),(420,75264155630656302175609001),(421,136353267327054),(423,4706088545754927845858890942316695),(431,8412526042313250930856),(433,16644055130),(435,138555176919241),(437,16711983320),(441,2028466290842674116885172300431366),(442,9335174027911947329752),(444,136903627784342),(447,12175256455500821782538),(448,569517707998561919611023319186),(452,8633995072432229269654),(454,69520134529876093897367686),(457,1630361895557636173),(461,9335133493857979064363),(462,9150521906047507890285),(466,1855553419180703773),(468,5111783787106199751614443285954743),(469,792729753094414482),(470,1135039612953878729),(474,1504246261309063238),(475,1504246261309063182),(476,1504246261309030414),(477,1504245711217672206),(482,842269349062525062),(492,139102583701590),(494,8389107736),(502,11806492730052850417711),(504,2028466291749516060052333485178886),(509,132505110650929),(510,9335151512112028033195),(512,12470404365078758055954),(515,1117024664687747178),(521,136354878578817),(523,563016480049266717),(524,9298244509318241452204),(526,626468390562272579184525697228),(528,8486497688185728516296),(531,616566986052672832369568940239),(532,72846451628415734097707150),(535,99517547561103),(538,75264229273503114548084790),(539,131955757686867),(541,8523413693231168536710),(542,101716571013289),(544,127008760971335),(545,1540279456911474758),(546,1540279456911474710),(547,1540279456911376406),(548,1540278906820018198),(549,8855392033414445596801),(553,1441288232415264816),(564,96768433111086),(573,138552290164797),(575,8486322025807343861928),(577,1558296054712647754),(578,1558296054712647706),(579,76473745654659174557671600),(580,188022327369750),(581,1558295504352788506),(588,1040455771220271273),(589,38690238422652148917960751),(592,4103511361042210280158765329497078970909524002),(593,32342566113846465032241174),(594,1035927973007777808),(595,38689574294818503111663663),(596,1441222257623244817),(597,626472924513770026206316077244),(601,5132066196709814515039994125975737),(603,1917155),(605,1441220604195176496),(606,9298244509318174343337),(626,1103507267864068296),(633,2454431560583041301546289728946210),(637,6862977020473640075402),(638,534855082268526168386226962446),(639,297137347494716228791800496162),(640,13282196226605859799080),(642,12322906976431257542726),(649,1117024664621465800),(650,1117024664621465768),(651,1080992019110232232),(652,1117020816129196200),(653,9150666051479267508390),(655,8523359645636318511238),(661,9335169526511208620205),(666,8855473083357954695207),(668,1859755),(670,576511335945879578),(679,8486470661086043586694),(680,277331515939561726010775109666),(681,2515288693821595256373964144181282),(682,13429788193594314162220),(685,1080962878159519873),(688,1121528814205796521),(689,1135039063399415980),(690,1080994218401956011),(691,76171219020328988810018988),(692,13651113082135461191735),(694,1135043459364593742),(721,4722830403664949731407),(723,932341341542989959),(724,824254950485975175),(727,13724936103172250435636),(731,138555110105300),(732,136355885252788),(764,9187564032779745624237),(767,64986515114354248252702858),(771,8389001245),(772,3473536),(779,14351864145614343323654),(780,8486466158039661658246),(781,14315123789751604543522),(782,14942159955973048975366),(783,68727597629496),(784,15089887040847405711394),(785,229255959691314),(786,576491542320398358),(787,1035943925054292115),(788,26599578134316626766872598),(789,3547451),(791,9298262516566905512115),(792,38690238436154151035953181),(793,3547409),(794,70372502659089),(795,576527280542253112),(797,12214280208),(798,3547421),(799,14499591230488700059682),(800,16644489273),(801,14794739135668052885538),(802,14499591248083033849922),(803,3539072),(804,824241204979908742),(805,10884029392041627942946),(807,13959405657),(809,532377693099126095157727977610),(810,3187043),(811,3440768),(813,4722830383871055749134),(814,24181431311148993462222862),(815,3547439),(816,3219763),(817,9150634525731381903510),(818,1121528813870399686),(819,3187015),(820,70730646945142892467445960),(821,19940691831599649017217128282678812719),(822,3449143),(825,3547447),(826,1441222257623359536),(827,7583793199),(828,1026919682631098536),(829,70126220951324129169359015),(830,3408000),(831,1540350382927732823),(832,80273610948675),(835,3506304),(836,576493191252230170),(837,3547457),(838,12618036867212637823055),(839,1085496718383546573),(840,14647165200672710262850),(841,14942313105852063088706),(842,80273610948709),(843,1035908187906162790),(844,15052993570294320398402),(845,1080944184179867760),(846,487301631484064890391735115939970007236679),(847,103369946803126514003673175),(849,3023183),(852,3481935),(853,3514703),(855,940939013525417482114432458781),(856,837770698042949779),(859,80273610948636),(860,1121521666105155791),(862,3449175),(864,3514711),(866,3383643),(867,3416411),(870,3514715),(872,1116972981198831736),(873,576493741612089370),(874,1053922586415644778),(875,11585037196439035723823),(877,1504253408134668358),(879,2941263),(880,576493741612023834),(883,9335137971074227364009),(884,64685206127272410331078795),(885,100953275899619970961244239),(887,14020088508102268911645),(888,3416427),(897,569517405434975541838115930262),(898,4722776353871411855374),(899,122408203798455938494070850),(900,8389091376),(901,3383667),(902,3416435),(903,3449203),(911,114363102478407),(913,563012083009781840),(914,113812742193233),(915,576519583088295974),(916,70376529608786),(917,100949254004974105169363023),(918,2842959),(920,68727597662268),(921,563016479982092317),(924,8590426160),(925,70372703993885),(926,576529479565672540),(927,544999334170386520),(928,623996742093032377856596467912),(929,136128400889713847613745612530154444308486),(930,9187523502576551821372),(933,8120623152),(934,127006076756103),(949,80273610948632),(965,28455182449),(966,563012083009585200),(980,114363101438023),(981,6863013050369096958087),(983,819735405792378934),(985,837749804301860922),(987,8486326530506415587471),(989,927821796849270862),(990,68727060521007),(991,963869287847886934),(993,80273610948698),(994,576519583088328746),(995,1026919683100868776),(996,7822338331537795268742),(998,576487143736950822),(1000,9335174022963406766295),(1002,1441222253462618141),(1004,66528037232687),(1006,1135006073687965820),(1007,16711983286),(1008,118761685942343),(1010,13761568335255637671942),(1013,138554908549300),(1014,1121523863249158325),(1017,626472622171585122908977684688),(1018,13577857542692556046415),(1019,576493741612130330),(1034,136351656124432),(1047,4722911480553876947000),(1064,11807033199945849471023),(1078,13577884615422711234614),(1097,13761721467540317995042),(1098,196819561537603),(1099,196819561537571),(1100,125359158403281),(1101,1053956125748215946),(1102,136347495833649),(1103,1044962122311327951),(1104,4722929496602325114972),(1105,4722875446807444709393),(1106,3449209),(1107,3088705),(1108,12618608822715979259926),(1109,576527279736946744),(1110,138554572144701),(1111,188030850195478),(1112,1139547610493460696),(1113,72846414743953479778762928),(1116,3481959),(1118,69520134534379144305860742),(1119,96768432914478),(1120,113254932635675),(1121,74962256293719262832951494),(1122,972895730972352647),(1123,8523422700980246069390),(1124,8412692695292820635790),(1125,75264524642109967430238414),(1126,792726998207307791),(1127,1932092624492609558),(1128,1058448728514674830),(1129,11142297321521979711530),(1130,11807051246230196125743),(1132,131948912025659),(1133,1085497268139008167),(1134,100617260548135),(1136,11142315338119512449038),(1137,911162559004888571988586995760),(1138,118209782169742),(1139,1396182408629731366),(1140,2329668603827925542803029412029136331589442111276283396130),(1142,132506722082992),(1143,130872972157224901929197582),(1145,1121528813870317752),(1146,1139543211440201929),(1147,1121528814205984944),(1148,1044962122311065775),(1149,963850593868234838),(1150,819733752497750062),(1152,129206576603275),(1153,3416379),(1155,31435871735624144177905702),(1156,1134987379708313724),(1157,2028448957264014187371642338213922),(1158,1040449725382910154),(1159,139103523545288),(1160,78621121822766),(1162,109413756493959),(1163,3481903),(1164,98967590600720),(1165,125358554357967),(1170,1657386792259280913),(1171,96217066496016),(1174,31133197558862717720846350),(1176,1040432681274704047),(1177,1040432131183337622),(1178,3416445),(1179,113811266068650),(1181,102814740168794),(1182,96217603424395),(1183,102816082477195),(1184,113811198787734),(1185,1414163272303042586),(1187,3383631),(1188,27506309415048039130251290),(1189,3394610785512998879258),(1190,1139547611097399480),(1192,136353804197974),(1194,9187528005075795230806),(1195,2941271),(1196,8597218666330316988586),(1197,968365739173101703),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1072111691360620170398830813226),(1201,126450683011155),(1202,16911933499),(1203,126456320278589),(1204,842269348726947979),(1205,6774904233079173723743311811403790),(1206,138554169442365),(1207,13208413754460270542886),(1208,102816149790859),(1209,972895731307430035),(1210,9150670557827942449320),(1211,9039742366815723110542),(1212,16711983288),(1213,102816686727315),(1214,3481969),(1215,76171182131349388753494155),(1216,100953792403915246131601422),(1217,127007553347719),(1218,1139547609419653304),(1219,14429577351),(1220,8634008580482332213386),(1221,1053956125546889354),(1222,9298280541963484332243),(1223,12483518599),(1224,101716705263788),(1225,134702591033512),(1226,1139547611097522381),(1227,1035927975893524519),(1228,1040432123062132782),(1229,11806956639301940420668),(1230,1121515066753458342),(1231,1135037413930401964),(1232,571992983282082390981408579757),(1233,226507985748024),(1234,1040445325926916231),(1235,972895731307700371),(1236,2028448957264014187361744988487686),(1237,9187577545776107536564),(1238,2170465435547780508135207559380998),(1239,972895730905047175),(1240,3088755),(1241,132505110683697),(1242,1117021357562339383),(1243,968374534997622918),(1244,100059182407727),(1245,75264524628593670587252920),(1246,936862532081139847),(1247,8855486620552029077654),(1248,76171514195260712118804647),(1249,837770147884556457),(1251,8633913992245169733770),(1252,1396148323836420118),(1253,16643465271),(1254,9187564043223428407462),(1255,9150639005139001606187),(1256,128457260727661745998151750),(1258,1085492868750647503),(1259,75264155684704447117074579),(1260,13208332681418425950255),(1261,8633913996085943459883),(1262,96768768565387),(1263,1139543210836074669),(1264,1666385743700254775),(1266,8412683685344585105555),(1267,3481963),(1268,9335174030110903435477),(1269,103915594293390),(1270,96218677321870),(1271,8633913992245169840270),(1272,1121528813870252205),(1273,70729023428980979902242951),(1274,132505044328583),(1275,7932942225992777425031),(1276,1085497268072218825),(1277,932341339932147846),(1278,118210855911559),(1279,69521167655635012883234963),(1280,132505916866767),(1281,297137347494716231541116469282),(1282,11879317564),(1283,16107552817),(1284,138546586230800),(1285,16106528815),(1286,4722848400468722704410),(1287,3023191),(1289,11806492736653476880413),(1290,8486470663288824971407),(1291,8486470663288824971398),(1292,8670811988390866698375),(1293,8412683685344585539734),(1294,13577366650333239574576),(1295,3449191),(1296,1040449725315760270),(1297,56826413423925238221193367),(1298,62568515887658852229988495),(1300,1035927977034801206),(1301,131953543487656),(1302,74962293209726508034818248),(1303,125358889951436),(1304,1508755908451713050),(1305,623997043402050974995499638963),(1306,136904500256972),(1307,100616455241779),(1308,16644513965),(1309,6899911046515867697290),(1310,1040455772025577647),(1311,16175112400),(1312,113643749973274491781316633),(1313,13208332681419566997542),(1314,136903694680169),(1315,136903694032953),(1316,842269348727013518),(1317,70729798187724076016025735),(1318,9187559531376926834827),(1319,129204361674891),(1320,114363102445719),(1321,1914089222441615402),(1322,113813011087535),(1323,132505044336838),(1324,1121528813870244013),(1325,8486326530506415587462),(1326,64685353579615713494220947),(1327,842269348727054478),(1328,576511335945920538),(1329,1558295504688332826),(1330,132506453704913),(1331,1135044010866049236),(1332,264950604278825019570458869839),(1333,9187577559523358728420),(1334,14564352146),(1335,127008962691278),(1336,118210788769938),(1339,1040455770549117063),(1341,127558852501670),(1342,927808049665204302),(1347,4722848418613416312911),(1349,119310837670039),(1350,1121530462063894697),(1351,136905573990569),(1352,101167352160403),(1355,837770698043064486),(1356,175930249510941),(1357,916185040805901156987932467227),(1358,13356005721448725102666),(1359,1121528813870252208),(1360,113650834045464184061886489),(1361,76171219020335037466517712),(1362,8412692696942356586638),(1363,114363102093451),(1364,1117005969499996217),(1365,1085494518957400233),(1366,1035925232752582790),(1368,15200693646216236204092),(1369,9187577559523492823249),(1370,1049465170840576134),(1373,238052656480285),(1375,13651072556336153288754),(1376,114363102478471),(1377,9150404814659709632569),(1378,132505044336775),(1379,1950088878576943126),(1380,8486475169637500305608),(1382,75264635363109006095343816),(1383,136903963369680),(1384,8486331036855090659496),(1385,15906570445),(1387,13208413754460270772294),(1388,116010826260627),(1389,1121523315976634537),(1391,1121523315976364201),(1392,8560329705974331457736),(1393,1040455772629491847),(1394,1121530463808970968),(1396,1080992019110232231),(1397,203426094538802),(1399,9187514494833246453960),(1401,1040450275608510671),(1402,1121528814205984976),(1404,972895730300936330),(1406,1441214006856900633),(1407,31133197558862717653696526),(1408,626472622171585122908642083016),(1409,31133197558862717653696538),(1411,1053956675907190982),(1412,75264524642109967228846280),(1415,13577380161132188794897),(1416,96768768532615),(1417,15089999657227509891106),(1418,14430118089),(1419,124806851911818),(1424,138550679412790),(1427,8892393607397393498168),(1428,810743601982406702),(1429,145657470096019569166547312004427082432546),(1430,100615380738099),(1431,8412683685340961161351),(1433,1121515068766748853),(1434,626472924366146514227314466984),(1436,307042983687456028022492430370),(1437,1080962878159519856),(1438,1032514838219060994814773788721),(1439,9187577558973266985127),(1440,69521130771167260804972683),(1443,2535600816102142132265419658395682),(1445,114852675792873177769017395),(1446,2271889873848535090615370251567138),(1447,32644945196747556865630287),(1449,13651032017342168522807),(1453,4722875446807511892016),(1455,114852675792886373922201692),(1456,118761685942470),(1457,128658431598790),(1458,9335174029561080512725),(1459,132506990485703),(1460,132506990485680),(1463,118761685434439),(1464,13318999609771288756258),(1465,1711543788650594357),(1466,127008761258150),(1467,226507985715248),(1468,101167351947411),(1470,9187564044322335940742),(1471,14315123789751940145186),(1472,136904768422005),(1473,16913244361),(1474,13652184952591946137682),(1476,8560329705972183711912),(1477,837770147146154130),(1478,13429788193594314154028),(1479,175934276632624),(1480,27203930336646697224339496),(1481,1121521666105204940),(1482,1121523315976560841),(1483,8560329705974532849870),(1484,9298280537015480721624),(1485,76171514199764864455123160),(1486,1135044011470029001),(1487,112443752373287389384835154),(1488,1441222257891827768),(1489,175930249535536),(1490,1139547610493149365),(1491,100616790794378),(1492,247605539200129040543652315146),(1494,842273746773524627),(1495,138554908508349),(1498,9335174030111171870889),(1499,97318457401512),(1500,117109666349102),(1501,1441222253462593561),(1502,10335993871),(1503,136903627743435),(1504,623997044287575777868986876104),(1505,14496276561),(1506,9335174032309725266120),(1507,16616688715104353167133541411229655046),(1508,118761685901513),(1509,114363102224523),(1510,1040449725517127863),(1511,15089945614031377539106),(1512,819750800968704143),(1513,1026942225639629000),(1515,8855486620551492485288),(1517,972895731106373779),(1519,9187564043225576104141),(1521,1085495067505270953),(1522,9187564043226314367183),(1523,13208332681419164295238),(1524,13355924648406880313355),(1525,1040450275608486035),(1526,9150666051479267893455),(1527,916151800548483178192161341490),(1528,203426093482034),(1529,100067437764751),(1530,1540281106246066198),(1531,1540281106246066246),(1532,14905419600110645796898),(1533,563016479780864056),(1534,3394610784962370650134),(1535,15938563409164618137660),(1536,1666400589724794962),(1537,1085463729074946190),(1538,932356186829086859),(1539,8486322025257252274310),(1540,896312544523829383),(1541,13872528070710125060121),(1542,9187564045425740382425),(1543,1044962122311000233),(1544,114363102445743),(1546,1040428282691272873),(1550,122407096840672632358789126),(1551,134702389682322),(1552,1053944579802652841),(1553,8634008563437687357575),(1554,1950085030084952078),(1555,13577348635934797389872),(1557,6789226069126523469958),(1559,1026938926433427591),(1560,1040432681274695830),(1561,788210208669253766),(1563,7933036814229268979851),(1564,4722614207239979999254),(1565,8523413684433464967302),(1566,1396148323836420134),(1568,118207634554904),(1569,1040455773166624934),(1570,69823804979453883109982342),(1571,69520097640890996886749318),(1572,2089335797133173826439968242941962),(1574,1080966169043017775),(1575,827014676888993628745944915982),(1576,1062978720112394410),(1578,125908511481958),(1579,1441222257086529583),(1580,29922832695026112912244742),(1581,1396146123604959254),(1582,1044962121573064870),(1584,614091105937177054076980560079),(1586,4722848418062922276878),(1588,16443482301),(1590,127008760782983),(1591,1441220604195102737),(1592,100615448510550),(1593,117659959222411),(1594,824243403734728790),(1595,101167352037514),(1596,96768768688143),(1598,9298244509316563935374),(1599,1121528813870399654),(1600,127008760193063),(1601,1085492869287575764),(1604,12765628834750780792858),(1607,69521204589671502350762184),(1608,1117024664621359272),(1609,131957033476281),(1610,13355929156955920621615),(1611,1121523315976298665),(1612,1508732266602610702),(1613,9187528014429429596364),(1616,1117010367546597430),(1618,1117024664621293736),(1619,623996742093032377855321178280),(1620,828762946549137542),(1621,576949579437753854169768378502),(1622,837770698043023529),(1623,131955691233486),(1624,1080984871345234126),(1625,9298212923638247186507),(1626,1103483076057931942),(1627,8597218685024632193230),(1628,96768768655499),(1629,16443400338),(1632,128104850071694),(1633,1053941280395296874),(1634,968376736503939206),(1635,9298280541963685331113),(1639,136903627759817),(1640,1053956125547159690),(1643,1612347497450889254),(1644,153825742750172195952898288667683769876514),(1645,128106460790951),(1646,8744810635517526139046),(1647,131955556991122),(1648,13208337187767973437478),(1649,1058457524674879630),(1650,9298244509314483322985),(1651,103916131229846),(1652,69520097645399546329940136),(1653,16175112368),(1654,9298194954321929101383),(1655,828762948562706598),(1656,614091105974070521880817033383),(1657,579425459516324627911827079302),(1658,579425459516324614717687545990),(1664,14462490573459618586630),(1665,1121530463808970936),(1666,828762948495360138),(1667,824254949210833034),(1668,56221839838157080735432850),(1669,1121523862846480534),(1670,111230326070596805665177648),(1671,9150639029324163661929),(1673,828762948696924295),(1674,1116991675178483832),(1675,837770147146121351),(1677,100615649910926),(1679,72846414748457077996708015),(1680,13355924648408021327914),(1681,1117027412192166038),(1682,1666395640378908759),(1683,977399330868134008),(1684,138555109974133),(1685,124806650757288),(1686,8412557571359201657000),(1687,1026919682631073959),(1688,138554908500148),(1690,136347831435357),(1691,247606446115881703097323814922),(1692,73752297262757529670533266),(1693,13208413754460539248710),(1695,113643749955257346237980728),(1696,1026919682966642856),(1698,68915671629080378624761991),(1700,12618117932005862875158),(1701,101167351849095),(1702,9298262511619103187123),(1703,13208350699117684908079),(1704,6936818046012461760659),(1705,2028374673607142817089751238328326),(1706,7626800101776696917023053826572344),(1707,32342603061380007271784527),(1709,1040432681274720431),(1710,1135044010865787060),(1711,1040449723772100783),(1712,9150639005135377129515),(1713,1121521114201645228),(1714,1540348726412509251),(1715,927840490828922958),(1717,8486430115490425069607),(1718,7342512083313423121744144143638577),(1719,75264524642109965081100456),(1720,126451018653786),(1721,1950091627960131610),(1722,113262180548635),(1723,1035926881885814886),(1725,1666385741552508947),(1727,747786514375139103323181146126),(1728,16644964481),(1730,1010195646232350740450671951938),(1731,10847144907794660253719),(1732,74962256293718159898493070),(1733,1914089222441812010),(1734,932341891634380939),(1735,8523413693231168536719),(1736,1950089428668399654),(1737,132506990518448),(1738,1445688469694636058),(1739,623997044324487282614945054891),(1740,8855491099955487432747),(1741,8855473044873370263623),(1744,13872496542763753201720),(1745,10067492891),(1746,70729023460506727251017897),(1748,117653516001335),(1749,112443752373287389384572978),(1751,132506722099376),(1752,891425031574052344718489354278),(1753,1139547609419407541),(1754,2213875032013178011674),(1755,503638508511075218679651362702857299361826),(1757,67133518578305132504567109716080394274),(1758,11142099159290017587238),(1760,123324084749819051956928562),(1763,487304290122605574901487157182466651111458),(1764,103916131229862),(1765,9298240005716868702286),(1766,1053900593028358171),(1768,1117005965338992655),(1770,1040450275608486038),(1772,69823878775441777262977166),(1774,72846414748457629229113520),(1775,1139540462862303349),(1776,1067478468093370536),(1778,1040432681274458250),(1779,8523422700980246069387),(1780,113809789468811),(1781,1053939631262097546),(1783,100949475365900790123339790),(1785,126450682781723),(1786,842273747645841542),(1787,74962256293718160435437736),(1788,1035945570160394329),(1789,138546586230808),(1790,8671005660219421614219),(1791,118209849516210),(1792,584378731421040985658298343599),(1794,968376736571383955),(1795,68915671633582329186009230),(1796,1085468127255666827),(1798,69521167570066619963170950),(1799,594267742928275589939755794544),(1801,950361788238839958),(1802,102814740168732),(1803,1080966725309087856),(1804,968374536943911051),(1806,1116995522328051832),(1807,24830951459),(1808,96217603334167),(1809,11142887295272121204750),(1810,74962293200719307437891782),(1811,626472622171585122908306514120),(1812,1085468127255675049),(1813,8486466158036507517062),(1814,13355924651156800397354),(1816,118211594076249),(1818,131953811923116),(1819,70729798237272470224715911),(1820,916151798998420677817390448690),(1821,1139536064547520712),(1826,16980295766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521491 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac039c3e70895 0x104c163806908ea 0x41430987a480d7 0x69e2ef803480ef) (w 0x2a41fc80771291 0xf2c19181a70086 0x36041b1805907ce 0xc6c23a80510716)) (q (w 0xdc4034845b009e 0x2842c24051814a 0x36042c08507006a 0x1a402784788143) (w 0x30ea209c051058e 0x71c11789371522 0x177425b85df0286 0x12e636b8dcc8897))) (q (q (w 0x218a26dc6151041 0x240c36b82c50972 0x282c11881f90cb2 0x47408f82790172) (w 0x7740f080c9126e 0x181416c844b0026 0x324c285814b025a 0x31b427084e90b9a)) (q (w 0x177425b80710782 0xe8c0278051080a 0x28d44ca84db070a 0x104c03580a500d2) (w 0x1e8a08ec0350bbe 0x4144a4444b8c2a 0x185443244b987f2 0x142c25c844a8a17)))) (q (q (q (w 0x136c08e88c90646 0x1a422d8a35132a 0x14403580a506e2 0xd42ef80430826) (w 0x28fc2ad404f809e 0x13c0a38141028a 0x1441638072809f 0x127c51f80ee80d7)) (q (w 0x1ac027803517a6 0x1a416380a500a2 0x14630a8782809f 0x142a034c61510ad) (w 0x1b34644406b87f2 0x14fc4e886be80e7 0x12d41958b4f0d1a 0x47651a814e814b))) (q (q (w 0xb1e0278a350695 0x104e3098a351105 0x374410a8c99076d 0x203225cc6130ec6) (w 0x1446309878501aa 0x122c03b85df0151 0xb1c1bb86bb0d8e 0x11ac4a883f9023a)) (q (w 0xc6c18f85dd06c6 0x45a2adc475006a 0x197c4f381f51366 0x69424586cf0d96) (w 0x9e42ef80a900ee 0xc8c274814b02de 0x2fd45fb84130a22 0x12dc1fc855b0d1a))))) (q (q (q (q (w 0x254408e836306ee 0x11ac23a82c70bba 0x116c01a831f0636 0x7b40504117895e) (w 0x9ac65a40a1895e 0x4760b78dc90c0a 0x1e9440682df1b69 0xc8c1dd42c78c26)) (q (w 0x2a432082c68ab7 0x4742578585041e 0x28413c822503b6 0x177c2c28581032a) (w 0x2e5a050c4af006a 0x4761908a2f06da 0x127c2ae80770141 0x28fc08b804f023a))) (q (q (w 0xd8c2ef80a9095e 0x2944a840a1806a 0x2c0418a846f0826 0x53c25b83630142) (w 0x116c01a85dd147e 0x13c1a58117095e 0x5040a281da8143 0x184c4064117828e)) (q (w 0x76e51a80a0823b 0x1dfc403829b05f5 0x1b2434586bd0d3e 0x98c6f9848b0d9e) (w 0x21fc40e896306ee 0x13c4218d7710c2 0x250c40442c785b2 0x4140a5862b1b92)))) (q (q (q (w 0x207c3d089070d86 0xb6405283f90d1a 0xa3c40044138656 0xbec223829b0196) (w 0x1b94371868b0d82 0x218c3bc84b509ae 0x98c16c832b0826 0x13644ab8bf48827)) (q (w 0x3724147814b0196 0x8f4314458984c6 0x16243fe80d50536 0x1dd440983f9096a) (w 0x13c209883d108a 0x330c05282f48827 0x277c16384131ace 0x6542e685d10c0a))) (q (q (w 0x16142c0820f09d6 0x76c465849f0aba 0x177451f8043096e 0xd405084710bbe) (w 0x286257845b009e 0x220a052c2150ec5 0x69419b41db8c26 0x2841bb81a709b6)) (q (w 0x30c42e888f8858f 0xcde30a88811016 0x2fd434680cb01aa 0xfe424186c90d7a) (w 0x11c4034845b096e 0x9e40508d8100a2 0xb1e1bb851d058e 0x104e2ef810509b5)))))) (q (q (q (q (q (w 0x162605080350896 0x122a2d5c6151101 0x111435d86c70b12 0x1a41bb83f908b6) (w 0x16260508d8108e2 0x2bfc58180711b45 0x162406580d5066e 0x11c4034845b096e)) (q (w 0x14740508d8100a2 0x1d0c245433786ee 0xf5432c86c70896 0x282c1c7865d03ee) (w 0x360423a813701de 0x1d841cd807b0142 0x18543e9883510e6 0xd402880cf01a6))) (q (q (w 0x9e416383770a3a 0x11c403483f9066e 0x136a077c0a11b02 0xcdc13c81a5034e) (w 0xa843b041378142 0x197c09b86151416 0xfe407784450d86 0x3604238806908b6)) (q (w 0x142c19b82790142 0x185442340ef8142 0x17744434137809e 0x3bc01a86150543) (w 0x1122050c0a1026e 0x1cb424140ef87f2 0xb1e19583f9076a 0xd419bc3770541)))) (q (q (q (w 0x202a1cdc50b0c2a 0x122c0b786cf1ae6 0x12dc16f83f909d2 0xd42ee85df09b6) (w 0x18c1f845898c2a 0x1b1c049848b00ce 0xedc35686a50c66 0x162413c8a0700f6)) (q (w 0xf3c43987d30736 0xcb4191850b0962 0x1d8419585ab064a 0x18e050844b0c2a) (w 0x18a033c5df09b5 0x142c01a844b0826 0x24e28282a080c7 0x120c08184951351))) (q (q (w 0x118c22f83730916 0x112422180cf01a6 0x1a9c36386bd00d6 0x18c22580930d4a) (w 0x21cc41a87d3006a 0x28425883cf0c2a 0x122a031c0510a16 0x177c26d8105066e)) (q (w 0x24c22586a50d8e 0x28425883cf006a 0x11541f786150a16 0x28430a806310ae) (w 0xa6c4e4806680d7 0x394356880b0ce6 0xd403580cb0126 0x142c05084b1079e))))) (q (q (q (q (w 0x1854031885700a2 0x18c42b8caf0fc2 0x2842588615009e 0x14242ee8b6280c7) (w 0x3604191832b0b56 0x18c30a8875121e 0xdca033c069006a 0x117c04e806b81a6)) (q (w 0x1442cb84830892 0x174c2cd843717ee 0x123443987d30142 0x185443a890f06a2) (w 0x1a401a80630a16 0x3fc035409d9b02 0xb1c242844908be 0x21cc3e9843717ee))) (q (q (w 0x21d44878351091a 0x18c225850b0c2a 0x16ac0288069006a 0x1c3435e809d0a12) (w 0x24c35286a70d8e 0x142c4878d8100ce 0x185401a887500c6 0x13ac53482a080cf)) (q (w 0x18c285848d0c2a 0x10dc45885ab006a 0x18c0508d8100d2 0x1ec13c4093806a) (w 0x202c35488f90776 0x2ff424180d50d96 0x177444384b706ee 0x360421b80930a12)))) (q (q (q (w 0x1d84034850b091a 0xd4031890f00a2 0xf2028c61510ea 0xdbc2738197004e) (w 0xcac2d585090bb2 0x19c1e780510646 0x18c4878d810142 0x1a430a8875006a)) (q (w 0x21d40318d810fa2 0x9e01a80a10c2a 0x174a028c6010459 0x19e5728063996e) (w 0x19c2d885f71905 0x284027803506d6 0x14145e18c8880d3 0x19bc33886a90d9a))) (q (q (w 0x2a40a786411392 0x32c0728069023a 0x10c22884550646 0x28401a85df0bba) (w 0x24e1fc83ef004e 0x27603b81a70151 0x299464185cf00a1 0x16cc050836b129a)) (q (w 0x25344d580350b62 0xd2028c0a1006a 0x24c04e80691c8a 0x1a61f7802707f2) (w 0x233426b86df0119 0xcac17a81dd096a 0x13ac2bf884d10c6 0x177443082690c0a))))))) (q (q (q (q (q (q (w 0x2acc2e98a8f00ce 0x16c44f4842b079e 0x25341b58c830962 0x243c28688b08127) (w 0xdac3ac8093013b 0xd8c01a80a1009e 0x1a601383ef00d2 0x38ea049cc8f0809)) (q (w 0x65e265850d0af6 0x132c0cb83751905 0x3d401a80a1004e 0xd40508027032e) (w 0x3d45328580832f 0x2840138197099a 0x69e05085d3006a 0x8b657a84cd14c9))) (q (q (w 0x10aa134c5cf1299 0x3161c080c50812 0x1cac04688cd0eb1 0xcac26b86e30d56) (w 0x28c462742a1896a 0x218408288cd06ee 0xa843cf875d103a 0x122c03584488543)) (q (w 0x1a9c23186c70d7a 0x2334046892d0d4a 0x1e0440f81050656 0x1e84431887f0ebe) (w 0x10c150886f0f9e 0xff40628099134e 0x177c133805105e6 0x18141e7857f0816)))) (q (q (q (w 0x243c2588c830bba 0x1324275804f0bae 0x69c13485030a1a 0x2840138069032e) (w 0x29a44a84051806a 0x16040ed8b6109d6 0x243c25689f916ce 0x1a4246849d0bf6)) (q (w 0x17740a780a1022e 0x9c01a805106c6 0x1904288827e80d7 0x12e413c408d823a) (w 0x13a40a5808d1a3e 0x13c4a8832b03b6 0xc8c3678673096e 0x1ac25883cf0a0a))) (q (q (w 0xddc24586cb0d52 0xd8c2ef80a900ee 0x53c03480a1004e 0x9e02880350bba) (w 0x39408e86411391 0xc8c01384570196 0x1ac25883cf0a0a 0x1b3c36586730d52)) (q (w 0xd8c03b83770916 0x177c2ee80a9029e 0x28401a806900a2 0x2b6c5da84b6804f) (w 0x2b944f4822c80a3 0x12ac133894c80d3 0x9e2035c5b30962 0x20fc3fe89590cd6))))) (q (q (q (q (w 0x48a03bc843104e 0x2c0458a5b0166 0x224a046c0db001e 0xb145cf821f046e) (w 0x1a2c315870d05f6 0x52c26c86e50dba 0x10c1fc808d040e 0x230403b80c5134e)) (q (w 0x204c0e483fd052a 0x20f42ef8d67129a 0x3d4275850f0afe 0x184c3dc883f0bca) (w 0x102c1f5806b0c2a 0x12c425582d90eaa 0x16c42ee8845096a 0x210464189e91086))) (q (q (w 0x13c1a580a1006a 0x28404e8027026e 0x13c1a580351082 0x1a2013c027026e) (w 0x16cc0288d670abe 0x2e543e4403595ca 0x4c008800d0aba 0x27544f88af51a56)) (q (w 0x14426685b3006a 0x2dda01acae513d2 0x1ae14a804f806e 0x161c2ec8077841e) (w 0x1ea4293408d804e 0x19f450f86f109ae 0x330c6bb84b50cae 0x9c29f855f0aae)))) (q (q (q (w 0x276046850f09d6 0x56421a8b8f1951 0x195c3418a1f09b2 0x13ac0138b29006e) (w 0x12d400680110026 0x135c1918c108143 0x13ac0138657143e 0x3436a80a1096a)) (q (w 0x143c00880130bba 0x143c6bb856b147e 0x2742c2820f011a 0x16c415985d6801b) (w 0x2d041c288e50642 0x4e403f8aa70792 0x234287850d147e 0x2f6c25940a1801a))) (q (q (w 0x2ab42ef8a970c4e 0x1dc2c240a98b0a 0x2d40914077804e 0x3165b084550782) (w 0x35fc40e865b0ff1 0x25c06e80c4822f 0x17dc19083af0796 0x28fc03b85d70b62)) (q (w 0x45c038850d03c6 0x2a413c8609122e 0x177404682250142 0x1614107800d13be) (w 0x362ef8027013a 0x1de28686691401 0x3446285dd011a 0x2765538de8801b)))))) (q (q (q (q (q (w 0x175c133803f0965 0xd4046800d0b66 0xfe01b89a2801b 0x9c17f408d804e) (w 0x2a616c808c8143 0x2df401980090181 0x3160058d168183 0x1152006c3e70019)) (q (w 0xfbc1fc883b01ca 0x204c01b83a4823b 0x175c14a87950bbe 0x53e3878656826f) (w 0x20f425a811d0e51 0x4dc2cd85dd108a 0xd40068843004e 0xfbc033883a823b))) (q (q (w 0x16542cc8b530b36 0x8f425a86570e1e 0x17744098845107a 0x4743fe88430bbe) (w 0xd6013800d006a 0x19e2bc80370e01 0x138208ec2ab0ee9 0x238a09bcae106c2)) (q (w 0x65e304804f12fa 0x13a0d3c6c10891 0x25ac1db41db842e 0x9a6311867c845b) (w 0x1822150c0270e71 0x88c39c42c78d52 0xcb6529860885f7 0x176219bc2670fd9)))) (q (q (q (w 0x18221a5c5d31326 0xdc558435193ce 0x76a1b1c5410c1a 0x9c01b43758c2a) (w 0xe6e27589248703 0x169a1d2cda90ffd 0x2a643cb43af82e2 0xf6442d80370d06)) (q (w 0xa821d2c027074a 0x15f427143c185b2 0xfc60c38b4c87b3 0x23ca13ac2751b61) (w 0x1c821fecd030fd6 0xddc1964413806e 0x10ae6c88646865b 0xfe421ac3770915))) (q (q (w 0x10de40087fd1012 0xf0a17ec2fd0be5 0x86462643a18742 0x2a8210cc1f903f6) (w 0x1a621e1c6830e42 0x20021e8c3d307a2 0xb7c37043d397ea 0xb7c150444b820a)) (q (w 0x12ce2ce8630895b 0x12e619588cf0d0d 0xbf226dc2230e11 0x167439e42fd85c2) (w 0x14461bb88648a17 0x155e56784710841 0xf2c0c780250079 0xce42ec836f09ce))))) (q (q (q (q (w 0x2fba012c4770a12 0xa5414782311382 0x191c387868b05fe 0x9c2f082d90cae) (w 0x383a01ec5df02de 0x5b40d882d70506 0x80c0914283807a 0x21d41418d2d05ae)) (q (w 0x5b470b803d02ca 0x10f40f08b3a807b 0x381a141c267040e 0xa4c34d82450106) (w 0xf443a8291175a 0x83c027403d927e 0x3844b8869a8673 0x64c1b7c03d01b6))) (q (q (w 0x8bc65c44779676 0x15ee06d803c89cf 0x4ec0dc805505ad 0xf414280290af6) (w 0x4fc273405584ce 0x4ec5d3820c8277 0xf4143847700aa 0xa0c09082d680ab)) (q (w 0xa1414388751c0e 0x1540d88143007a 0xa2470b82d680ab 0x1f401e85a9041a) (w 0x16a402a8d510d36 0x7841174121807a 0xb2c146816506de 0x2e9a02ac0550242)))) (q (q (q (w 0xf601e80550372 0x287c22d8a4509ad 0xcac25a86570972 0x222c24b87a080ab) (w 0x4ee1a8852c8243 0x822141c29d1045 0x227c510857f00be 0xd4603e80e5186e)) (q (w 0x25d21b7cac70c8d 0x1a2223bc13d0abe 0x85c0fa44e7847a 0x15ee2ee838a83eb) (w 0xc2418685271065 0x109e2ac84268b13 0x145c18b836d1465 0x1f1a2d4c2451aba))) (q (q (w 0x38a410385ab844a 0x32c46a645bb848a 0x268423885d70c5e 0x16ec12287c70b52) (w 0xa240dc828512f2 0x210c55f883a8b53 0x28722edc83d108a 0xcac07745f7842e)) (q (w 0x246c35c8b648bfb 0x189e24f838a8c47 0x16ea314c0e11be9 0x14c431462d8372) (w 0x1fbc25187e88c67 0x1d5a32cc7e70fe2 0x1112334c75d0972 0x181a25cc4b912c6)))))))) (q (q (q (q (q (q (q (w 0x19ae42d8797042a 0x1c3c2ed86690972 0xea432c86570d7a 0x11d422d80270642) (w 0x18b428680cb0462 0x39400480970512 0x25e46ae86290bc2 0xea6142824507fa)) (q (w 0x18ca25cc9630b2d 0x3be25c832b01de 0x3bc4aa805310a9 0x195c35e870f0bb6) (w 0x175c2cd862f1402 0xff401385e10752 0x32c12282311aba 0x177c07282850ad6))) (q (q (w 0x1fc25783ca80a7 0x39431480090072 0xea603f896881df 0x22b21fec0970bb1) (w 0x17642ef84eb0af2 0xf2c1e78a0b0e72 0x9c01b870107fa 0x14c03f8009050a)) (q (w 0xea4072865901de 0x8c406582890c52 0xff6013868681df 0x1e8a25cc07f0795) (w 0x18b62bc888f0c0e 0x25c25c83cf0c46 0x25e42ec8a0b09d6 0xa1401380370e02)))) (q (q (q (w 0x39402986290012 0xea413c80ef08b6 0x18b204bc2890c52 0xf3c01380370e02) (w 0x18bc5dc84b11416 0x14c14285d71a9a 0x1fc048802709d6 0x138c26485df0752)) (q (w 0x18a41448097096e 0x25e46783fc8123 0x1d745fa8a0f1249 0x1d7a077c8611086) (w 0x22e449284d7096a 0x22a419586bf12fa 0x20f425188448973 0x18ca251c0ef0972))) (q (q (w 0x20f225cc59707f2 0x1b04316cbf51152 0x19662ef8d5c8c5f 0x1c042eb870b17e1) (w 0x258c077892508b6 0x3be44088430eba 0x8140ca85df0b51 0x16a631482890372)) (q (w 0x9c2cd814f0971 0x116c251414f8462 0x13ac077814f0bae 0x14c04882450cb2) (w 0x53e11880cb050a 0x53c4438055108d 0x196427580ef004e 0xa140298091048a))))) (q (q (q (q (w 0x1ce202ac2310196 0x152077c027140e 0x24425b80090876 0x156144862901ca) (w 0x1c403d85a90fcd 0xf5c3808947076e 0x21343ab8377124a 0x15442a88571076)) (q (w 0x914048865909d6 0x17840728053050a 0x29b465d85d680a7 0x24623a898480ab) (w 0x1d220a7ca0b009d 0xf5c1dc428585de 0x16a61ad8a028947 0x10ec0048c6d09f5))) (q (q (w 0x108c53244fb82de 0x33ac68188f3153e 0x37f40de895e8c53 0x196604480e51a0e) (w 0x38aa334ca350bb1 0x113401c466f8012 0xd7e6d2835e8d13 0xe7e1e6839f0795)) (q (w 0x2ba45eb83150715 0x1a7e08288668d1b 0x2192352c0530521 0x1a9e4438881157e) (w 0x48a352c6a50519 0x143c2c346ad810a 0x5a415886a48d73 0xec45c9800c82d3)))) (q (q (q (w 0x1aee2658de0801b 0x349a347c31b0d1d 0xf8c01246bf88d6 0x1b760058e0c804b) (w 0x315a36fc60f1741 0x6cc0d146e38c2a 0x1b9600588bc8347 0x284a07ac47501e9)) (q (w 0x182c52046f38c2a 0x75e2ef81d68deb 0x12ca254c6130951 0x28fc55144b38c16) (w 0x1bde51f8a2c8c27 0x318237fc36b1731 0xc5408d470b87ce 0x126e306849a8237))) (q (q (w 0x11520d6c1270359 0x13041f84711816e 0x1c560448cf487e3 0x2d6a306c60d1141) (w 0x184400b47178c2a 0x185630a899a802f 0xc02395c36b1781 0xc4344472d804e)) (q (w 0x1d0e308882e8d13 0x1c4208dc31d0235 0x182c2854711815e 0xbf630782fc8a17) (w 0x3552307c2af1669 0x37c4ff4407880e 0x1ea649b82788f2f 0x142a3e3c21107e1)))))) (q (q (q (q (q (w 0x124434947c98a7e 0x8b44c04491892a 0x21946f78860845b 0x13a23e8c84d0eb2) (w 0x1ec3b047e18a72 0xa3c4e082908ec3 0x1fa61638dee8fcf 0x9a438684b912c5)) (q (w 0x1dc415588228973 0x5d40c684bc8fdb 0x141c46d84e282eb 0x303c0ca8c14831b) (w 0x1fbe6598868897b 0x1fe23f8c223032d 0xa7444642838506 0x56421547ff9016))) (q (q (w 0x2092215c77f0ede 0x20be4b2879105de 0x20ee3c383c3111d 0x110a2d5c2270b55) (w 0x2894106485b8656 0x224e1f38bca90f7 0x228637b846f0961 0x303401284e50961)) (q (w 0x140c1f3868f14d6 0x13966cd8846804b 0x111440380d50efd 0x89c35c48b590b6) (w 0x15862ac85608d73 0x17cc5b981d30c35 0xbfe18082ff030a 0xb0c02581cb0359)))) (q (q (q (w 0xa546ff41ad858a 0x67416e8960916f 0x16741b1419d8422 0x16042fd86129177) (w 0x19f459e86068c27 0x3c422448bd85de 0x145a467c3f917ee 0x8ba46bc3690afe)) (q (w 0x208246dc503032a 0x15e446fc7a3095a 0x13ac013860912fa 0x357c27d48e38696) (w 0x13ee09e88d70b9e 0x238c27d806b0bb1 0x4f410780270456 0x16e41e784b70bbe))) (q (q (w 0xf7c0a186050636 0x7840f285dd0962 0xda45e28ca489f7 0x114a2e7c145027a) (w 0x191c471c68b004e 0x23c610788eb804e 0x181427d85cf01ea 0x23fe0f081e50962)) (q (w 0x2222482c0091311 0x19a233ac8090cea 0x50c47f85b90566 0x13ec2e78145027a) (w 0x7840f286050962 0x16e4035866891ff 0x1ae01381450286 0x22222dcc027009d))))) (q (q (q (q (w 0x13bc3eb883719b2 0x15dc26084ed09e2 0x150c6c249078af2 0x1f2c43f88830c42) (w 0x241c26081891062 0x96446f85790aee 0x18244be85b90e72 0x23e4035840b01ea)) (q (w 0x173c47f80270456 0x177c0e4820f09f6 0xf3c2ee84b70c0a 0x1ae0f081e50962) (w 0x1a2c15c8ce908a5 0x9c09e81430c8e 0x2e240728d2289f7 0xf9c07a84fb15c2))) (q (q (w 0x320c2bf822507d6 0x4f40a1820f00d6 0x12dc2ef8605028a 0x7840f284b10bba) (w 0x12740a28c9a80d7 0x35d207ac06b093e 0x9c53085df160e 0x796035849f091a)) (q (w 0x9c10780bb0eb9 0x120c365897d1102 0x13ac0f283771aae 0x243c1b2850d11ae) (w 0x1ac09e848d01ea 0x207a0f2c3f9028a 0x29821f5c1050bbe 0x1e841f584fb804e)))) (q (q (q (w 0x796035848d03ca 0x304438080bb1079 0x1d64013822b006e 0xd9446b84eb041e) (w 0x4f4487850d10ca 0x1ac0f280f5028a 0x3d45b08e4481eb 0x12740a2890f06ca)) (q (w 0x1aa07ac5dd00d6 0x28e407ac0f51162 0x114c1a7870283cb 0x2f241b286470d16) (w 0x177c5b08b15067a 0x243c0f2813d041e 0x127407a8027028a 0xeda035c14300d6))) (q (q (w 0xcac69d41e586ee 0xd3e3ce890e8457 0x21121f5c2df0f29 0xcac56b450d834a) (w 0x12b22e7c86110ce 0x11941e146cb842a 0xc4e1c783128787 0x22c6013823d0c49)) (q (w 0xa6c3bc48d79396 0x23fe058840891bf 0x218a489c22b0d2d 0x173e42685cf1ae2) (w 0x21344338c0b0ef1 0x279c293484d804e 0x247e1eb8b0e923b 0x4ca353c6a710ad))))))) (q (q (q (q (q (q (w 0x231448683cb00b2 0x4ce34e84d680b3 0x21640a5832b0e4d 0x9c14a88b70516) (w 0xaac3b3469d81b6 0x22de0d88c0290af 0xa645bf8dbd0c35 0x35c11d48c5852e)) (q (w 0xe441cc85268477 0x6240c084d88723 0x23dc1d38a9e8303 0x109e18d84269243) (w 0x248e40f84b51039 0x2412494ca291011 0x2241068c070066 0x24ae0d288d2920b))) (q (q (w 0x26a2496c64104fd 0xfd4690804b065e 0xeec1c8835307fe 0x79454384b51912) (w 0x18244f386a906ee 0x282a497c6870d9a 0xe1c602493987ce 0x251e07086ac928b)) (q (w 0x1e7a4a4c0871431 0x2c1a4a7c88505de 0x145c18a833b06d2 0x25441f3807692a3) (w 0x26940cc85d10bc2 0x17462f0838a80ef 0x145428c8ac5062a 0x6644d2800900ee)))) (q (q (q (w 0x1a942f0868c80ef 0xf2a28ac00902d2 0x144c19d8369010a 0xe7c060433b8a2a) (w 0x17846a5816d0066 0x349442740c18d4a 0xda626284bf10ba 0x226c28c81951165)) (q (w 0x244d2833b0182 0x1d5a03bc08500ee 0x181c3cc40c18cd6 0x1da19dca6310d2) (w 0x9c0a740778bc2 0x38d2289c295029f 0x5b42d3820b0362 0x144e2898279010e))) (q (q (w 0x251a25cc4b90cf9 0x2624018828b059e 0x21c0b685a71292 0x30228ac5130012) (w 0x30628a82790bbe 0x5c2f485d51121 0xdc456083cf0aee 0x3f433b833b129e)) (q (w 0x12e42cd85df128e 0x9e428980770182 0x1c0434386cd140e 0x19f438686a7006e) (w 0x3064d280270a2a 0x2401480311315 0xa2c0158c228a2b 0x2406082310a2a))))) (q (q (q (q (w 0xf9c060c5e10a26 0x16041d185d08517 0x1dc004828b1582 0x38414940778182) (w 0xa2e00587aa8183 0x251a289c471135d 0x43e0058009021e 0x43a28ac2230959)) (q (w 0x144e28985d180ee 0xb4a014c0291379 0x9c32342d381ce 0x19ae0048e368bd3) (w 0xe3600480810719 0x146a346c13f1455 0x23a20ccc4e30332 0x170e15182a90b86))) (q (q (w 0x36ea3d5c8ef0c8d 0x9546dd425384a6 0x171c69f84f9168e 0x170c2a6859d0c22) (w 0x1cbc387854b0d26 0x195c398850b0e02 0x1e4c3c4879b006e 0x9562ce860d0c22)) (q (w 0x52439483f50f31 0x15345a386210db2 0x1e6c398850b04b2 0x183430887930f12) (w 0x17242e281890b3a 0x104c2ce873f0c22 0x15e20a4c7a50c22 0x13dc1ac85c705f2)))) (q (q (q (w 0x119c3b343598c22 0x1c04390835904aa 0x18440a480370e62 0x1d220a4c7a50b3a) (w 0x12c41e786110fe2 0x187c22d8149091a 0x23e20a4c7a510ae 0x1bd43b34255896e)) (q (w 0x414531435990ae 0x1de43b8846786ee 0x152e1e78ace89f3 0x31fa2e1c2230ebd) (w 0x2cba306cd2f1a56 0x310c6228bd1005e 0x143c5f185d8805f 0x1d603a8ac88db3))) (q (q (w 0x1e2648487bd0d35 0xc45c582d10525 0x14e43f0843b0016 0xc4524874c8fc3) (w 0x5bc51e843b005a 0x45407684488e9b 0x1b3c364863d0d7a 0x3b61fc894b090a)) (q (w 0x256208ac6a30175 0x1f3a0eec1dd03ce 0x1216093812b1a42 0x1504294858d0221) (w 0xb841b1878b13ce 0x18f41ad8b2a8c7b 0x1e342ba8299072e 0x1a2c3c5897d0976)))))) (q (q (q (q (q (w 0xb841b184150c8e 0x10a1adc54105fa 0xed4221884917da 0x1b0435585250b16) (w 0xee400c8446872f 0x28c1bf84010c3a 0xe5c2cc8a9d08fa 0xd5c1ae84ef1106)) (q (w 0x21dc41b87d70d32 0x279c34386c10d56 0x33433e870d0f16 0xb841b184150ad6) (w 0x208c0d4854105fa 0x13fa00cc6b50d42 0x641888393096a 0xbf43c589e70ae2))) (q (q (w 0x4d44118541179e 0x21dc11087d7043a 0xf4449b88488033 0x250c25b80190e46) (w 0x2f3c13c819b047a 0xd6c10782170c7a 0x18ac43b88370fae 0x10542b580cd0c8e)) (q (w 0x150417e82e106c6 0x1b7a00cc8231112 0x191c3458019052e 0x66411856b019a) (w 0x194c393832b0085 0x36c01f869d016e 0x5b403e88830da2 0x81c104814b02de)))) (q (q (q (w 0x208c15f8889004e 0x66c10789371092 0x190413d40a3939e 0x203410782070296) (w 0x1e92066c6470ce6 0x28c06642fd8d3e 0x273c0cd80270e72 0x28e41182bf0582)) (q (w 0x93a066c0810da1 0x5dc38882650d4a 0x93e4798ad10bae 0x106215fc3990aa5) (w 0x64415642c183fa 0x140c09b4311827a 0x984499435b93e2 0xf3402f898886c7))) (q (q (w 0xe4e2818d9686ff 0x13821cbc16f1759 0xe6654f8503077e 0x2fb423880f511b5) (w 0x32421dfc4b7113e 0x36bc09b43d188e2 0x1bda20ac503153e 0x153a23ec3150aba)) (q (w 0x12ee7028457122a 0x128a27fca39038d 0xfdc2cc4115822a 0x1bec30b86910472) (w 0x8e62aa8b390df2 0x740e981870ade 0x7ec3e683570092 0x22e4323865f19ae))))) (q (q (q (q (w 0xe5433e870d0c12 0x1cfa024c4b50276 0x7ee3c285dd1bf6 0x116c1c1890d0efe) (w 0x1dd4238877d145e 0x22e438f8ad6872b 0x1dd448d86110c12 0x11c43c2846b0efa)) (q (w 0x9640e684f287ef 0x279c2e285ef0a52 0x182420687210e5e 0x187c2858729006e) (w 0x1e1c29f859d0c16 0x1dcc3b48e270dee 0x12d43c2838f0efa 0x7bc234440d8efe))) (q (q (w 0x52c1a98907041e 0x2b5c293819b039e 0x279c099813b09b2 0x167c1b887011172) (w 0xfdc01b86090b42 0x1e0c30884ed0e7e 0x1dec3bf84b5081a 0x1e14237845b085a)) (q (w 0x246c517838f08e2 0x1e04235877d0eea 0x9e401387aa8267 0x2fcc10080df041e) (w 0x2fb4621876b1bba 0xe1423884b7130e 0x4cc4868dd900e2 0x28bc3ba846b1236)))) (q (q (q (w 0x46c38540df8efa 0x4cc1ca87828267 0x246c06f8383121a 0x1df451784710eea) (w 0x116c0fd40df88d6 0x2282099c4710efe 0x1e0c532811b0ab2 0x1df451784710266)) (q (w 0x104c2e2411b88d6 0x17743c3859d0c16 0x13ac238878508b6 0x4ce3be8a2f0d1e) (w 0x186c1fa86551709 0x7ee2ce81d5168e 0x142c2478b130d31 0x1dcc3b4825903f6))) (q (q (w 0x184432b870f0ef6 0x94a0fdc4f70312 0x123c2a68b470d26 0x1da40fd85f10bde) (w 0x1cbc2ce877b0ee6 0x184432b870f006e 0x17143bc84f70312 0x167430f80370e42)) (q (w 0x1df4517838f08b6 0x184408d84cf0a3a 0x4cc3c184710f0a 0x46c2ee87868237) (w 0x4ce2f087708237 0x1d1a0fdc3770ef1 0x23e4320425380f6 0xc8c382825304f2))))))))) (q (q (q (q (q (q (q (q (w 0x1c842e284eb09c2 0x187c3058377006e 0x12dc3c387790b3a 0x11c43c2845b0bbe) (w 0x94e06f811b0f02 0x182419186a90a09 0x15ac30883d71186 0x171416c8dde872b)) (q (w 0x160410784eb0602 0xc06532855d0b0a 0xc043c183950e8d 0x191c01b868b0e42) (w 0x11ac517845b096e 0x37c3bc84710f0a 0x1df4487811b0f02 0x178a180c02708de))) (q (q (w 0x94e180811b04a6 0x1cfc2ce85df0f0d 0x11c43c2878308b6 0x14a2180c2530efe) (w 0x1a6431085450342 0x167c4f38ad7064e 0x182450f825b0302 0x1dc432b88ab0e7e)) (q (w 0x184427684b50602 0x1dec3b987690f06 0x1df4517838f08b6 0x1dfc06f811b0f02) (w 0x96e238878504a6 0x299423882530fe5 0xc063be846b04b6 0x14fc25a83771239)))) (q (q (q (w 0x1dfc37b87790c12 0x1e143c3860b0f02 0x299412980df08de 0x46c3be846b04b6) (w 0x1e1206fc4710602 0xf742f8411b8b3a 0x96e3c3860b091a 0xa5432080e50975)) (q (w 0x96c50087671532 0x191c01b868b0e5e 0x1e14305811b01be 0x1cc43c2411b8f0e) (w 0x46c3b8878705c2 0x15442f7425b891a 0x124c39782a3096a 0xfc10d821f0e52))) (q (q (w 0x167401b87310e72 0x1d43a383ef0ef2 0xb8412d8a010962 0x1e14305811b0ee2) (w 0x1e1c2b580df0ed2 0x125c3b3411b8efe 0x178436f877084b7 0x1a2c12d8a870f02)) (q (w 0x26ec3bc82950c8e 0xfa403a802707de 0x1e1c06f877d159e 0x108203ac7750236) (w 0x46c06f8075173a 0x280424688bc80eb 0x1d9c06f83e7004e 0x16203ac78700ea))))) (q (q (q (q (w 0x1cca02cc3e7067e 0x1f242c2411b841e 0x1de45cd87850236 0x1df4258848d0ece) (w 0x46e06f80750f0e 0x96e24b82ef0e61 0xc063b387850f0e 0x4ca163c2c70a09)) (q (w 0x125c55d8bff05ca 0x1e02099c7870ece 0x9c1918133058e 0x263414a859b08a2) (w 0x1dd418088f315ca 0xf3c06f807500b2 0x184a03ac7790236 0x243c2ee8b6106ca))) (q (q (w 0x1df406f8c8314ca 0xc5c564411b80ea 0x1d408d849d1402 0x73c11c413381be) (w 0x125402384a90a4e 0x1c3c4f38327065e 0xb1c5438c650d16 0x4ec32386570c12)) (q (w 0x2e7a11cc377096a 0x1c3c19384910e36 0x195c1638a870472 0x1e0425a813307de) (w 0x1d9c01387790bba 0x12c43ba83cf0e8e 0x46c205849d1402 0x1dec3b987690efe)))) (q (q (q (w 0x37c03a85e50ad6 0x52c496876e8237 0x115c27480cb01ca 0x12dc32383230ce6) (w 0x4ce013851d058e 0x27a409985dd0f01 0x1d419e890f1906 0x46c02c87750efa)) (q (w 0x12c41e7877901be 0x1d43be833d121e 0x16e202cc11b01be 0x88c51d8075852a) (w 0x24fc02c87830e8e 0x114a08dc76f01ca 0xf3c27584b10dfe 0x4ce2a0878d0aea))) (q (q (w 0x4cc11cc2230e8d 0x191c01b868b0e02 0x177c2f087870f02 0x9c02c878301be) (w 0x1baa08dc11b04e6 0xf5c01386870d56 0x1541bc41338eea 0x9c02782950c82)) (q (w 0x15602c8783042e 0x1544fb829503b5 0x1db401380590f06 0x42c3b5810b0236) (w 0x2fac36e40559882 0x76e05f86490116 0x22c5f5865b0efd 0x1db410b80270016)))))) (q (q (q (q (q (w 0x1dbc03880590f06 0x310402a812303b6 0x1daa0edc0df0236 0x15409181db017e) (w 0x4ca02acc4101be 0x2fe086811f00fe 0x175c12685b30f0d 0x1ce414a82d905de)) (q (w 0x1d2c3c28027009e 0x85c00780df0ede 0x4ce3b380590f06 0xf5c03d81fb0cb9) (w 0x1f320edc0590f06 0x1dd4510877f02b2 0x17c0df878103b6 0x33143b781330336))) (q (q (w 0x240868747017e 0x46c3b6821700aa 0x9c02c878301be 0x1d9c111873a80ab) (w 0x9c02c87830e8e 0xfa02ac0550ee2 0x7a201fc0270c82 0x119443340bf896a)) (q (w 0x111c22483f90ef2 0x46e50a812281bf 0x3892099c3e70791 0x6fe28c836507ca) (w 0x206a0edc6c101bd 0x19ec27141e98bbe 0xb8c11b82c483f7 0x11c45fa83a485c7)))) (q (q (q (w 0x17460242e588b6 0xc9e1d78e1c8603 0xc8c39385e11111 0x1741068c050296) (w 0xcf601388830102 0xb640448a050411 0xdc452a4365804e 0xc8c0c08d370a5a)) (q (w 0x17844448727096a 0x279c6a886d10082 0x182414a82591172 0x5b4441804f0e72) (w 0x8344af820f0296 0x7b415d88770412 0xb5a027c02706ca 0x21c368810b0496))) (q (q (w 0x13e1b2804f0102 0xd9416b80af1281 0x21ec0a5836e815f 0x8c4027880d015e) (w 0x2be013836505ae 0x6060438a4b0b4d 0xeac10085e11311 0x2bc01980090216)) (q (w 0x13c1008327180e 0x13e057810b0756 0x13c2d380cd0419 0x27b2027c0af0216) (w 0x32c02740af8112 0x13e08580890246 0xcf2066c1810da1 0x13c2f080cd064e))))) (q (q (q (q (w 0xdc454e888c8303 0x279c60283cb07ce 0x12d439386090646 0x82601380811106) (w 0x13841e5857f1949 0x22340f1806e864f 0xf3c1de878d00c2 0x12dc6c68327041e)) (q (w 0x52c0c08209015e 0x13c0668081041a 0x177c44885e11112 0x110c327848280df) (w 0xdc434386c10d9a 0x21641fc806f0792 0x8241938323067e 0x2046c6820d0296))) (q (q (w 0x219c44484b7019a 0x13c2ef85e11122 0x219a027c027015e 0x1be013888918ca) (w 0x1ca2057c89d1119 0x279c2938a870bce 0x33601383770c12 0xcbc3488be7058d)) (q (w 0x4ec0d581190ca2 0x9c32b8a1f06ee 0x12341e788a08303 0x12c0238c8900de) (w 0xfe41fa88590302 0x151c2a480cd07fe 0x2fc293888d0a7e 0x182409d86cd13ce)))) (q (q (q (w 0x224443383770d0e 0x178444485df096a 0xaec43b88371106 0x9c027884903da) (w 0xeec1a983348303 0x20dc000804700de 0x219c1bb851d10ee 0xb1c1ea87628003)) (q (w 0x46432886910652 0x20dc2a380010356 0x1a1c35581ed10ee 0x34841bb8527039e) (w 0x9c433860913ce 0xb6469a85f08003 0xf3c03741ab804e 0x16ac601858500e2))) (q (q (w 0x2d7c39e888d0a7e 0x1cbc43c8d151a6a 0x9c25e851d006e 0x16141078452839f) (w 0x826013806f079e 0x31640a5829904f5 0x8240388079041a 0x15042a4888d0ec6)) (q (w 0x944448851d0a7e 0x1cf203cc041101a 0x92436880791a6a 0x6ac16b81cf048a) (w 0x2244000858b0b22 0x147425b83450bbe 0x1a2c02788490576 0xdc39786470ce6))))))) (q (q (q (q (q (q (w 0xfe442c83f507fe 0x9c0c084cf10ce 0x469a8a868003 0x13c42485e11112) (w 0x3872027c02710ce 0xf5c1ce40798106 0x219c037832d079e 0x66c42480271112)) (q (w 0x1784044807103fe 0x34d444841ab8ec6 0x219c0008a870bbe 0x212403c88890356) (w 0x601385e10112 0x2d2a03cc49f0839 0xdc369853d0e5e 0x9c1f64037804e))) (q (q (w 0x73e25b8d8e8357 0x221a033c02700cd 0x167439442099a1e 0x6b2193c02707f2) (w 0xca60c2823d052e 0x35aa0dac2250369 0x211a197c4a500f6 0x9c18143358ec2)) (q (w 0xc1601383048607 0x172a19ec0270b91 0x9c2e24365804e 0xe5601385c686df) (w 0x15ca1cec0270aed 0x9c2f643bd804e 0xf9601385f287bb 0x17ba1f6c0270ae9)))) (q (q (q (w 0x9c2f843f5804e 0xffe013857887ef 0x18c2205c0270c49 0x9c31b440d804e) (w 0x107601386568827 0x1822210c0270cf9 0x9c5434447804e 0x11ae01386ae88a7)) (q (w 0x2eea237c0270b45 0x9c61c448f804e 0x125601387268927 0x2ea24fc0270e51) (w 0x9c36940bb804e 0x13ce01387048977 0x1f1207cc02701f1 0x9c3e644f7804e))) (q (q (w 0xade01382b68a0b 0x1b8228cc0270cb5 0x9c2534525804e 0x14f601387f6894f) (w 0x22aa2a6c0271145 0x9c31a4551804e 0x128601384a08aa7 0x5322aac02711dd)) (q (w 0x9c08b414d804e 0x139e01384e6822f 0x21422b7c0270fa9 0x9c0cb4573804e) (w 0x4ee013813a832f 0x9a2196c0270659 0x9c3f44269804e 0x15de01388d48aeb))))) (q (q (q (q (w 0xbea225c0270895 0x9c21542fb804e 0x15e6013891e8857 0xbfa2c8c0271419) (w 0x9c33a42ff804e 0xce601383388b47 0x12e22d3c027125d 0x9c08a44b9804e)) (q (w 0x1260138048822b 0x2082013c027058d 0x6940fa42c791b2 0x16ae40b886510c6) (w 0x231a2e2c2df0119 0x19b420e45c78112 0x2c4ad8a488b93 0xff22e5c08301c6))) (q (q (w 0x232039c49700e6 0x1cc48445ed8536 0x24ec70a80fd0bbe 0x27ec2f086d50f76) (w 0x17be085810d0b96 0x9ea2f8c0730d6d 0x2ea408c829902a6 0x16942c5858f0276)) (q (w 0xf9422983f70a92 0xbbc24b810301fe 0x177c48485f10d6e 0x1a5434082bb03da) (w 0x107433683810e5e 0x172c4fd87bb06ee 0x1b5207fc5cb0f86 0x3fe2e580ff0bc2)))) (q (q (q (w 0x2e4212826d0191 0x2fec02740c988aa 0x116c3c0829b08e2 0x1d14398804e8233) (w 0x81c08c8af919b6 0x17bc1398cc303c2 0x48416682d91116 0x13e2f085df10c6)) (q (w 0x175a08cc29d082d 0x222468185d507a2 0x1e8402782670232 0x2ebc44588630242) (w 0x37416580c90806 0x12dc25e85df0bde 0x221a027c2cd0bc2 0x170c444847f198e))) (q (q (w 0x234150829d041e 0x9cc16c82cd009e 0x13e2f085df01fe 0x21c46638a8d1599) (w 0x101c67283948193 0x222c000829d0b3a 0x4fc69880c88233 0x2ec26884a28193)) (q (w 0x2d820a9c75f0b86 0x221c20c8ab50b9a 0x21142cd849f02a6 0x1aac1c0870110fe) (w 0x25b4046415387fa 0x19e40a98271052a 0x6c40ff81190192 0x2ac05b872105ae)))))) (q (q (q (q (q (w 0x46c1c083ef0806 0x21c409180710b96 0x3262f780dd1282 0xa7408cc59d0729) (w 0x24944438c7f0002 0x12dc3af8a7b09d6 0x1c042f085df1116 0x175444441538e42)) (q (w 0xa5466d88e70fd6 0x2dc13d845908aa 0x80c16b82310492 0x107433681530296) (w 0x211409182730702 0x3242f780dd1282 0x3fc02785e10bbe 0x21943778798809f))) (q (q (w 0xeec2a58377091a 0xc8c09180710dd6 0x11ec2f640c988ae 0xeec06487ee82a7) (w 0x15422b832302a6 0x1474091807108e2 0x1aac1c0872f0bbe 0x11c45b040c987fa)) (q (w 0x140c08d8ab50806 0xe52064c0dd0192 0x115a08dcaa90ada 0x167422d87ef0ab6) (w 0xe0439083950aa2 0x54e28e83fd0d56 0x46c1e8c3810e41 0x324000829d02a6)))) (q (q (q (w 0x1c44a085cb09d6 0x9cc06e85df0246 0x12d41f840c98bde 0x127c10d822305d2) (w 0x11541f7874b011a 0x46c19e845b06ba 0x1d54425856d07a2 0x3742ef89410f72)) (q (w 0x46e2de85ef04e6 0x15c41dd85870a21 0x115c3758323079e 0xba6107812300e2) (w 0x282411184af1075 0xba422d84130c3e 0xe041fe874b0d56 0x48c038811b02a6))) (q (q (w 0x3242f780dd0bbe 0x11542018a668237 0x46c0a9c00108e2 0x17bc06e85df0246) (w 0xa740a9411b8192 0x48c2ef80c90236 0x3fc02785ef01ba 0x3264db87ae809f)) (q (w 0x203a07fc47109f9 0x1e3c24b811b8bbe 0xddc03880ff1002 0x17bc09181ed11fa) (w 0xbbc04640ff9002 0x202407f86410f1e 0x3742ef880f0bc2 0x80c05482d681ff))))) (q (q (q (q (w 0x38141258bad052a 0x32406e812301fe 0x13e2f785cb009e 0x25c407fc20f0541) (w 0x102c5904153809e 0x32c3468d030c82 0x177c2e58c07127e 0x307c118807d12e2)) (q (w 0x3c70c824d04c2 0x6e40a982d905ae 0x30f20a9c5ef009e 0x17c49b42618b92) (w 0xba60448a2113f6 0x32c19ec5c904fd 0x16e410789dd127a 0xe1c1df435d8296))) (q (q (w 0x28846f382e906a2 0x3c00484cf18aa 0xce465c435180fa 0xa6c02a435d86ba) (w 0xd1414d876b06ba 0x22c43d943bf81ba 0x32c1a283bf06ba 0x1ff21a2c15301ba)) (q (w 0x5bc3f0435d865a 0x111c25a8d8a877f 0xf96421884507a3 0x279c1968d710a51) (w 0x66c29f83f1888e 0x14fc0cd853307ca 0x104e090850a880f 0x222c29f85571112)))) (q (q (q (w 0x222a20bc5df10c6 0x104e43185df0826 0xe9c18a8407082d 0x14cc0ef85df133e) (w 0x11bc22d8ad2882f 0x267c431841710aa 0x66c1f281df0bbe 0x14cc203887f0a7e)) (q (w 0x218c71085fc882f 0x71c02d81c30086 0x14cc1fe86c103be 0x1e0414d89c8884b) (w 0x153c0658e191012 0x16c2f48673084a 0x70c40f8009001e 0x101c43f8417038e))) (q (q (w 0x14cc0cd853f07ca 0xd14404440783be 0x101c25b893d1c32 0x177c0ef81c300b6) (w 0x31cc49e43458a66 0x16c2038345077e 0x14cc0ef85df0386 0x7642098888868b)) (q (w 0x331421d4413896e 0x197c2f44417896e 0x2fe4383836e884b 0x1074282859d114a) (w 0x2c24570888909d6 0x105c0a58cc510aa 0x104c55586bb04a2 0x6e418a838f04f2)))))))) (q (q (q (q (q (q (w 0x178c4cf85631116 0x14fc0048057068a 0x101c25b81df0336 0x14cc3e7883310de) (w 0x5bc2ff83be868b 0x29dc027843a877f 0x158c25b84e30afa 0x77c0e281c70bbe)) (q (w 0x13e2998407068a 0x1cd4452829d0729 0x13ac2ce812107ba 0x7f41c984191112) (w 0x222c1df8809009e 0x7142ef82d10ac6 0x14fc4318345038e 0x13e299840703be))) (q (q (w 0xd1663f81fd0725 0x178a160c2c109c5 0xf6466e43938a66 0xf7614e8c3c87b3) (w 0x17a443388010ce6 0x98220bc32d0827 0x98620b87fd1552 0x105e409832d102d)) (q (w 0x66c29f826184c2 0xf640b7814b009e 0x14cc0ef81c3096e 0x2e4c09b44bd880e) (w 0x12f42818a9f15ca 0x132c2ae83d903fa 0x77c0e18407096e 0x7f61c985f50a66)))) (q (q (q (w 0x12f611e8e210501 0x19cc25e835d1001 0x52c0b784170bd2 0x13c203819b0a7e) (w 0x14cc0ef81c300b6 0x113403a85d686bb 0x13a421d820f127a 0x101c25b835d19ba)) (q (w 0x77c0e1805b0012 0xd761c985330bea 0x36240a5816f04c1 0x66c29f81fd06ba) (w 0x15c0278407096e 0x13e29981df0386 0x177c2db82b51a71 0x5d427185070d76))) (q (q (w 0x2420384b703b2 0x6e416882cd001e 0x177c2b1899f0636 0x70e0ef8533009e) (w 0x12dc21d82870245 0x177c2db8271198a 0x93c5458d0a83fb 0x140c3328b09055e)) (q (w 0x31c0fe424f9556 0xb44166805700b6 0x1aec127800f0636 0x267c18a81c31556) (w 0x6e40ef85df0ac6 0x12dc2038009009e 0x38c41b2404f8a66 0x48c10180010876))))) (q (q (q (q (w 0x190413880ab014e 0xb3453b82d1056a 0x16dc20e88a505aa 0xb441df83450636) (w 0x15f453b812f09d6 0x71416085070d76 0x267c2b18407096e 0x14cc02781c70bbe)) (q (w 0x115c021404f83be 0xf2404481c480af 0x267c1f083a31796 0x16e02781df0a66) (w 0x2ae3d084950f3d 0x31e40f84951039 0x16c2ef8893038d 0x16e02781df0a66))) (q (q (w 0x15942b183a70201 0x14cc0ef804f00b6 0x16e4f38446809f 0x8dc36b825d04d1) (w 0xab2080c5e90c56 0x102a0e1c5dd0bbe 0x219c400823d053a 0x10a0efc5df102e)) (q (w 0xd9422d843108a2 0x167c1f78b910552 0x94411886330b32 0x12d42ef8a97051a) (w 0x1d419185dd10c6 0x335c1ff83530296 0x13b42a2854315ae 0x37dc4308d0d096a)))) (q (q (q (w 0x218c25b820f1386 0x111c45c897d10ca 0x107445284210e1a 0x1d62ee85df10ce) (w 0xa1c65c84ff040d 0x30aa0fec5dd0bbe 0x13b466b814b1972 0x2c440fe893110c2)) (q (w 0x22e4432886300ea 0x77c2ee8867088e 0x35ec62440758196 0x16444308045096a) (w 0xb6c09f82310a36 0x6744b08a97051a 0x1c3442e882b096e 0x7dc2d5814b0842))) (q (q (w 0x219406581df042e 0x218c03a8279034a 0x177c40b85e90cbe 0x167c5c8419d8bba) (w 0x36842a18ad706a6 0xb6c25a801702a2 0x6ac4308d0d05ba 0x52c0ce82950332)) (q (w 0x1d413c85ab042e 0x1a2c4328863096e 0x22e44be85e90cbe 0x219c20e88a5088e) (w 0x5e2ee85df102e 0x10e42cc8a3703bd 0xc8c22b80430862 0x12d43a18ad708b6)))))) (q (q (q (q (w 0x218c25b819910c2 0x1c3422388b910ca 0x177c2ee88670842 0x335a03ac295002e) (w 0x37dc430819989da 0x30f440085ab04f2 0xa5403a814b031e 0x197c4328863096e)) (q (w 0x111c45c85e90ce6 0x177c40b85dd10ce 0x5bc2d5827880eb 0xf74400419d8296) (w 0x52c0cc8861033a 0x19cc32f886510c6 0x219c22388b90bd2 0x6ae2ef88170bba))) (q (q (w 0x5c0d582910825 0x7f62ef881700ea 0x116c219832300ad 0x12d43a18ad70b32) (w 0x2f1c0a640578bbe 0x1b5c04d82dd042e 0xe5413c85a10b22 0x5f427581950622)) (q (w 0x15c430851b09c6 0x8f40fe801f04ee 0x6ac148880103be 0x1c34452801700ea) (w 0x108420e862b1172 0x12dc43385e9088e 0x218c42e87c11056 0x177c40b85dd10ca)))) (w 0x2f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116995523670302840),(3,14499438098204019736582),(6,76473745654666871608828108),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(11,139104865878106),(12,74962034730071763123576887),(18,9187564045425673273551),(19,481935193277063238),(20,114363102060679),(23,571997215260460429914624344232),(26,1139547611097399374),(27,4612100399624912068634),(28,1035947225669755014),(29,16616688715103144019930474951534026758),(30,1080966727188471920),(31,16644489276),(33,14362820694),(36,168798166894700920821188868643951332343842),(38,247610677356250354299502420008),(39,1941675),(40,9335174030110903435433),(41,1121499123834839191),(42,1761304),(44,16174997528),(45,363),(49,75264635318065312367788238),(50,1121528814205788361),(51,62129386946608),(52,9335174030111239102680),(53,1139529467410391213),(55,9150638968848809320462),(57,4612167953620597448730),(59,963884132261617799),(60,76473192207308664451236047),(70,491576),(72,139104932765880),(73,8486475167988299972808),(74,1080966172666945587),(75,48384350666774),(78,114363102052491),(80,21475328056),(81,9150639005135377096731),(82,136347495309359),(84,1548344),(85,1053968761339822108),(87,136355548954673),(93,13577312602188029493265),(95,109412398870107956376723535),(96,100617260679303),(97,37783101309053563033591825),(98,102266863665287),(99,8634112156669644849190),(100,968354193495605302),(102,4612167957469693886543),(111,1540367417841598486),(118,227808473500954957181836541977),(119,16107552828),(121,8671005660219421343883),(122,1139547609419358381),(123,1135025867581948108),(124,481918149437308975),(125,69521204589668203077492890),(127,1450044),(128,481930244065239087),(135,113811937222791),(136,68723436568618),(138,34155991682703462462791694),(139,747786514375157185341655736334),(140,1693422187489067064),(141,102816552026166),(142,113257818472505),(144,1135035756072116315),(150,91819019944070),(151,94018043199622),(152,98416089710726),(153,132505044336782),(154,14905419600110310195234),(155,8560329705974331482318),(156,95117554827398),(157,58830449360938),(164,136347831377948),(167,16106586159),(169,14429937839),(175,10846928735012546469894),(176,10847144907794660253702),(177,411078048925822023393198867443441444667426),(180,1121499123834757255),(186,623994626214580098034163835014),(187,1035923583082487942),(188,1035927981128999046),(189,1035927981531652230),(192,9150620991290315456632),(197,1121528812863414441),(198,1085497268072366249),(203,544997683292143664),(204,13208413754460539248678),(206,747788327911663224066409816154),(209,132502896615563),(211,1932092074401251350),(214,52174349017582079009859655311515041832),(215,2150183023526277184971203076702218),(218,1085496714558021798),(223,74962293200720958181728424),(224,9187577558973267247304),(225,1139507474493440166),(226,1053937981860438154),(227,1053944578930204810),(231,8634116675671562698895),(235,1121528813870080169),(236,623997044324487282064853745838),(237,1932180585422831638),(238,616566985941785177053134708909),(242,12322906976431257542670),(243,1121528813870096557),(244,16980418618),(249,3288653839),(250,1360149213027319846),(253,8560329705972183736494),(260,9150666053128802877545),(268,91282754872004453815599118),(277,108203325476540737525571663),(278,100953940049993599566864398),(284,7583703064),(285,11437373171306787553299),(289,11289668611578937106450),(291,968375087236817043),(294,56826413423925238221193362),(297,127008157392920),(298,1053969871657164975),(301,68727597654045),(303,126034796609696959604080660),(314,59822521210098784730594229708680224808),(316,1425454),(321,1116994974383554617),(322,8389107728),(325,837770147750133895),(335,13577348635934461648913),(336,491568),(338,1360130521329647633),(342,8633913992795529773222),(346,16644513974),(347,175925618925585),(351,2515288693821595278891962281033762),(355,131953878499389),(361,118211393020039),(369,1414162722144362522),(370,12618694462033774731286),(372,69823399115038421580660870),(376,2515266397298923014271456770277404),(378,98967590600794),(381,7583793169),(382,136347495391259),(383,960756330244797695202607726626),(384,932353986262163595),(385,21475295280),(386,175925887434800),(392,8634125667475641458857),(393,14795212040019890470978),(403,563016480452206679),(404,6368939089060312379136007819632686),(406,486447589735653418),(407,8486430115488344629263),(409,12027664488512367419398),(410,1080977167783157775),(411,136904768463029),(412,1450040),(413,12766281853946829340698),(414,30790016876566),(416,118761685901447),(418,623997044324487282064853688491),(419,8412526041763293757582),(420,75264155630656302175609001),(421,1121523865061081256),(423,139103053611036),(424,76473081504319076291698827),(428,1693422187488927772),(429,75264524642109967228846253),(431,579424854020289055635369484460),(433,8523229028602338467990),(434,1693419987324829752),(435,138555176919241),(436,24832032869),(437,16711983320),(439,1693419988130267224),(441,2028466290842674116885172300431366),(442,7583760431),(444,136903627784342),(447,8634008580482332450958),(448,413),(452,8633995072432229269654),(454,8486434621845811880075),(456,1630361895557537869),(458,1693419988130267192),(459,8523238035801190350995),(460,75264524642109966758838415),(461,1657452763560927249),(462,1657386792527724592),(463,113813212414094),(464,995409880751382726),(466,14362787926),(468,932347938948300939),(469,792729753094414482),(470,1135039612953878729),(471,1040445325121503367),(474,1504246261309063238),(475,1504246261309063182),(476,1504246261309030414),(477,1504245711217672206),(478,1657386792527921232),(480,1548336),(481,15201202598604196995097),(482,842269349062525062),(488,59380809392170),(489,12618392649933865271318),(492,596758736424482141547269578918),(498,8634112167667311427626),(501,113254932652091),(502,1657386792527921200),(504,1035887295104409642),(506,1711436585663037500),(507,1711436585662906428),(509,132505110650929),(510,428),(511,1657386792259289136),(512,12470404365078758055954),(517,30790016974870),(518,4612208486017445355549),(522,9187564043226314358960),(524,9298244509318241452204),(526,420),(528,416),(530,303),(531,75264524660125465249964237),(532,72846451628415734097707150),(533,8486321959828256579608),(535,99517547561103),(538,12765628834200420999194),(539,104580717400733504317603866),(541,8523413693231168536710),(542,101716571013289),(544,127008760971335),(545,1540279456911474758),(546,1540279456911474710),(547,424),(548,1540278906820018198),(549,50031738830877),(553,481935743771099215),(563,104576031409772597604737053),(564,96768433111086),(565,114860719424487787185266717),(567,463920795304517711),(571,9335169526511208628397),(573,138552290164797),(574,9335169526511208890573),(575,8486322025807343861928),(577,1558296054712647754),(578,1630431714076123171),(579,76473745654659174557671600),(580,188022327369750),(581,1558295504352788506),(583,175925820301337),(584,122407429003680743806222365),(585,247724370334785558),(586,58830784872486),(588,1040455771220271273),(589,4612194984015327363119),(591,7785431122),(592,500915584819723041118006952914951292125218),(593,12322933991431280402446),(594,1035927973007777808),(595,3948067150369521066031),(596,175929980952593),(597,626472924513770026206316077244),(598,3959816221),(601,4612231004015582208029),(603,1917155),(604,1053968764427231282),(605,32989308665882),(621,68727060520977),(626,8855473096552094556231),(627,32439284351002),(633,409871001766641678),(635,58830784905258),(636,104578946067393837751574552),(637,50583642497050),(640,13282196226605859799080),(642,26391433527334),(646,8634004010904221769771),(649,136903090692231),(650,62126366629905),(651,1080992019110232232),(652,463901001410535438),(653,9150666051479267508390),(655,8523359645636318511238),(658,32989308600346),(661,9335169526511208620205),(666,8855473083357954695207),(668,1859755),(670,32989308706842),(678,508963937799495697),(679,8486470661086043586694),(680,66527433523256),(681,3758481425),(682,15975704609030874193934),(683,9187514494833112236232),(688,9187564045424129581225),(691,76171219020328988810018988),(692,13651113082135461191735),(695,175925820325917),(697,1441288232414707759),(698,4169428079254035374094),(699,1441290435330244655),(700,1657386792527716369),(701,139101912785034),(708,199027308986435),(712,481917599077490714),(721,11807033228536776048688),(723,2170472873465361624845278261821454),(724,297137347494756763937762803746),(725,91282754872004456701354022),(727,13724936103172250435636),(731,138555110105300),(732,458800),(733,596756014607177867081553363110),(738,3959881757),(739,8523422700980246274198),(743,886440030163260555902298308687),(744,117661637206151),(749,111834272426525270594928690),(756,432),(758,4026982425),(763,13577366650333239574575),(764,9187564032779745624237),(766,12618036867212570648598),(771,8389001245),(774,75264524642111064458494120),(775,76473745650164369345388712),(778,1441278886633414716),(779,14351864145614343323654),(780,8486466158039661658246),(781,14315123789751604543522),(783,68727597629496),(784,15089887040847405711394),(785,76473745650164372365517007),(787,1139539363417907338),(788,1121528813870055600),(789,3547451),(790,12618608887587232473110),(791,15828342356412694454294),(793,13651644520636460253234),(797,12214280208),(799,14499591230488700059682),(800,16644489273),(801,14794739135668052885538),(802,14499591248083033849922),(804,824241204979908742),(805,10884029392041627942946),(812,1058459724167897239),(815,3547439),(816,3219763),(817,9150634525731381903510),(819,3187015),(820,1121523865866567864),(821,8634008573885799587975),(822,3449143),(823,1035945575932190859),(825,3547447),(827,7583793199),(828,1026919682631098536),(831,1540350382927732823),(836,126458401448087),(837,3547457),(838,16107610289),(841,14942313105852063088706),(843,1035908187906162790),(845,1080944184179867760),(850,1121499123901980838),(851,111834493805477350249201714),(852,3481935),(853,3514703),(854,113809789468807),(856,837770698042949779),(860,1121528812326477993),(862,3449175),(863,119311441690744),(864,3514711),(866,3383643),(867,3416411),(869,32438747373585),(870,3514715),(874,1053922586415644778),(876,1121528812863619241),(877,1504253408134668358),(878,8486470650642897944723),(879,175930249535544),(881,175929444237359),(882,8486344547653704138899),(883,9335137971074227364009),(884,64685206127272410331078795),(888,3416427),(889,1441220607818981405),(890,13872514559909296537625),(897,569517405434975541838115930262),(900,8389091376),(902,3416435),(903,3449203),(906,70730646913613844569997446),(907,508963937866678320),(914,113812742193233),(917,76171514195260714266558664),(918,21475328048),(920,68727597662268),(921,563016479982092317),(928,623996742093032377856596467912),(929,544997684231733304),(933,8120623152),(934,8523413693231168676015),(949,80273610948632),(964,76171181730478439482744879),(971,8486470661088258408595),(980,113811266027566),(983,819735405792378934),(985,837749804301860922),(987,8486326530506415587471),(989,927821796849270862),(990,68727060521007),(991,963869287847886934),(993,80273610948698),(995,277330306866150144393750110242),(1000,100954161410922484752572430),(1004,66528037232687),(1006,1135006073687965820),(1007,16711983286),(1010,13761568335255637671942),(1011,76171514195260712118837398),(1014,136351924568121),(1018,13577857542692556046415),(1023,1117024661197946937),(1034,136351656124432),(1047,16912957501),(1062,1693489813695397978),(1067,8120639516),(1069,12618036865563303231567),(1078,13577884615422711234614),(1098,196819561537603),(1099,196819561537571),(1100,125359158403281),(1103,1044962122311327951),(1106,3449209),(1107,3088705),(1108,12618608822715979259926),(1110,138554572144701),(1111,188030850195478),(1113,72846414743953479778762928),(1114,103371643899028217363316815),(1115,1085470326278955150),(1116,3481959),(1117,563016481458970684),(1119,96768432914478),(1120,113254932635675),(1122,7870322672225898957079418149060642),(1124,8412692695292820635790),(1125,75264524642109967430238414),(1126,792726998207307791),(1127,12617982821816877916185),(1128,1058448728514674830),(1129,11142297321521979711530),(1131,136343401717782),(1132,131948912025659),(1134,100617260548135),(1135,6040264759),(1136,11142315338119512449038),(1137,238060911902768),(1138,118209782169742),(1139,1396182408629731366),(1141,16644489264),(1142,132506722082992),(1144,16644489393),(1145,1121528813870317752),(1146,1139543211440201929),(1147,1121528814205984944),(1148,1044962122311065775),(1149,963850593868234838),(1150,819733752497750062),(1151,14363025559),(1152,129206576603275),(1153,3416379),(1154,8634112168222034092202),(1156,1134987379708313724),(1157,2028448957264014187371642338213922),(1159,139103523545288),(1160,78621121822766),(1161,59487618127104029553023028231072833615),(1163,3481903),(1164,98967590600720),(1165,125358554357967),(1168,1121528813870227632),(1169,1053968769124950074),(1170,1657386792259280913),(1171,96217066496016),(1172,1053968768856514614),(1173,91277847448039477437923375),(1177,1040432131183337622),(1178,3416445),(1180,114912857038895),(1181,102814740168794),(1183,102816082477195),(1184,113811198787734),(1186,1058459725174530187),(1190,1139547611097399480),(1191,138553900974141),(1196,8597218666330316988586),(1198,1044962120432017583),(1199,1040432130981970062),(1201,126450683011155),(1203,126456320278589),(1206,138554169442365),(1207,13208413754460270542886),(1208,102816149790859),(1209,972895731307430035),(1211,9039742366815723110542),(1212,16711983288),(1213,102816686727315),(1214,3481969),(1215,76171182131349388753494155),(1217,127007553347719),(1220,8634008580482332213386),(1221,1053956125546889354),(1222,9298280541963484332243),(1223,12483518599),(1224,101716705263788),(1226,1139547611097522381),(1227,1035927975893524519),(1228,1040432123062132782),(1230,1121515066753458342),(1235,972895731307700371),(1236,2028448957264014187361744988487686),(1238,2170465435547780508135207559380998),(1240,3088755),(1242,1117021357562339383),(1243,968374534997622918),(1244,100059182407727),(1245,75264524628593670587252920),(1247,8855486620552029077654),(1249,837770147884556457),(1251,8633913992245169733770),(1252,1396148323836420118),(1253,16643465271),(1254,9187564043223428407462),(1259,75264155684704447117074579),(1260,13208332681418425950255),(1261,8633913996085943459883),(1264,1666385743700254775),(1266,8412683685344585105555),(1267,3481963),(1269,103915594293390),(1271,8633913992245169840270),(1272,1121528813870252205),(1273,70729023428980979902242951),(1274,132505044328583),(1275,7932942225992777425031),(1277,932341339932147846),(1278,118210855911559),(1280,132505916866767),(1283,16107552817),(1284,138546586230800),(1285,16106528815),(1291,8486470663288824971398),(1293,8412683685344585539734),(1295,3449191),(1297,56826413423925238221193367),(1306,136904500256972),(1308,16644513965),(1313,13208332681419566997542),(1315,136903694032953),(1318,9187559531376926834827),(1319,129204361674891),(1320,114363102445719),(1322,113813011087535),(1323,132505044336838),(1324,1121528813870244013),(1325,8486326530506415587462),(1326,64685353579615713494220947),(1327,842269348727054478),(1329,1558295504688332826),(1330,132506453704913),(1331,1135044010866049236),(1335,127008962691278),(1336,118210788769938),(1342,927808049665204302),(1349,119310837670039),(1355,837770698043064486),(1356,175930249510941),(1357,916185040805901156987932467227),(1358,13356005721448725102666),(1359,1121528813870252208),(1362,8412692696942356586638),(1365,1085494518957400233),(1375,13651072556336153288754),(1377,9150404814659709632569),(1378,132505044336775),(1380,8486475169637500305608),(1382,75264635363109006095343816),(1383,136903963369680),(1384,8486331036855090659496),(1385,15906570445),(1387,13208413754460270772294),(1388,116010826260627),(1391,1121523315976364201),(1392,8560329705974331457736),(1393,1040455772629491847),(1394,1121530463808970968),(1397,203426094538802),(1399,9187514494833246453960),(1401,1040450275608510671),(1402,1121528814205984976),(1406,1441214006856900633),(1411,1053956675907190982),(1412,75264524642109967228846280),(1416,96768768532615),(1419,124806851911818),(1427,8892393607397393498168),(1430,100615380738099),(1431,8412683685340961161351),(1433,1121515068766748853),(1439,9187577558973266985127),(1449,13651032017342168522807),(1460,132506990485680),(1463,118761685434439),(1464,13318999609771288756258),(1466,127008761258150),(1468,101167351947411),(1470,9187564044322335940742),(1472,136904768422005),(1473,16913244361),(1477,837770147146154130),(1478,13429788193594314154028),(1480,27203930336646697224339496),(1481,1121521666105204940),(1482,1121523315976560841),(1486,1135044011470029001),(1489,175930249535536),(1490,1139547610493149365),(1491,100616790794378),(1494,842273746773524627),(1495,138554908508349),(1499,97318457401512),(1502,10335993871),(1503,136903627743435),(1509,114363102224523),(1510,1040449725517127863),(1511,15089945614031377539106),(1519,9187564043225576104141),(1522,9187564043226314367183),(1524,13355924648406880313355),(1526,9150666051479267893455),(1530,1540281106246066198),(1531,1540281106246066246),(1536,1666400589724794962),(1537,1085463729074946190),(1539,8486322025257252274310),(1540,896312544523829383),(1542,9187564045425740382425),(1543,1044962122311000233),(1544,114363102445743),(1550,122407096840672632358789126),(1551,134702389682322),(1552,1053944579802652841),(1554,1950085030084952078),(1555,13577348635934797389872),(1559,1026938926433427591),(1560,1040432681274695830),(1561,788210208669253766),(1566,1396148323836420134),(1569,1040455773166624934),(1570,69823804979453883109982342),(1571,69520097640890996886749318),(1572,2089335797133173826439968242941962),(1576,1062978720112394410),(1580,29922832695026112912244742),(1581,1396146123604959254),(1582,1044962121573064870),(1588,16443482301),(1591,1441220604195102737),(1592,100615448510550),(1593,117659959222411),(1594,824243403734728790),(1595,101167352037514),(1596,96768768688143),(1598,9298244509316563935374),(1599,1121528813870399654),(1600,127008760193063),(1604,12765628834750780792858),(1609,131957033476281),(1610,13355929156955920621615),(1611,1121523315976298665),(1616,1117010367546597430),(1619,623996742093032377855321178280),(1620,828762946549137542),(1621,576949579437753854169768378502),(1622,837770698043023529),(1623,131955691233486),(1627,8597218685024632193230),(1628,96768768655499),(1632,128104850071694),(1639,136903627759817),(1640,1053956125547159690),(1643,1612347497450889254),(1647,131955556991122),(1648,13208337187767973437478),(1649,1058457524674879630),(1651,103916131229846),(1652,69520097645399546329940136),(1653,16175112368),(1654,9298194954321929101383),(1655,828762948562706598),(1656,614091105974070521880817033383),(1657,579425459516324627911827079302),(1664,14462490573459618586630),(1666,828762948495360138),(1668,56221839838157080735432850),(1673,828762948696924295),(1677,100615649910926),(1679,72846414748457077996708015),(1680,13355924648408021327914),(1684,138555109974133),(1685,124806650757288),(1687,1026919682631073959),(1688,138554908500148),(1696,1026919682966642856),(1698,68915671629080378624761991),(1700,12618117932005862875158),(1703,13208350699117684908079),(1705,2028374673607142817089751238328326),(1709,1040432681274720431),(1710,1135044010865787060),(1711,1040449723772100783),(1712,9150639005135377129515),(1713,1121521114201645228),(1714,1540348726412509251),(1718,7342512083313423121744144143638577),(1719,75264524642109965081100456),(1723,1035926881885814886),(1731,10847144907794660253719),(1734,932341891634380939),(1737,132506990518448),(1738,1445688469694636058),(1740,8855491099955487432747),(1749,112443752373287389384572978),(1753,1139547609419407541),(1755,503638508511075218679651362702857299361826),(1760,123324084749819051956928562),(1763,487304290122605574901487157182466651111458),(1764,103916131229862),(1765,9298240005716868702286),(1770,1040450275608486038),(1774,72846414748457629229113520),(1778,1040432681274458250),(1780,113809789468811),(1781,1053939631262097546),(1785,126450682781723),(1786,842273747645841542),(1787,74962256293718160435437736),(1788,1035945570160394329),(1792,584378731421040985658298343599),(1794,968376736571383955),(1796,1085468127255666827),(1801,950361788238839958),(1802,102814740168732),(1803,1080966725309087856),(1806,1116995522328051832),(1807,24830951459),(1809,11142887295272121204750),(1812,1085468127255675049),(1814,13355924651156800397354),(1820,916151798998420677817390448690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521491 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f402bc0cb1779 0xb0c16d863e80eb 0x5840e4819b0c9a 0x83c0bf81c3040e) (w 0x18ac11e885d0f82 0x9e40a584cf0bd2 0x1d6204dc5df102e 0x1d40918911022a)) (q (w 0x219419180cb01fa 0x27c3f285ae80eb 0x16542cc840f04ba 0x139c29e85210352) (w 0xdd404d83ed00ea 0x7c27184e909d6 0x179461e827d0296 0x218c3e0882b096e))) (q (q (w 0x8f400b85bd10ca 0x111c4be85e90ce6 0x205c2ee84210e1a 0x16a41f640758bbe) (w 0x237c03a409b873a 0x4560ca831080eb 0xdb46a7851704f2 0x218c2ea85d709d6)) (q (w 0x166c22388b9002e 0x8f403a88610c66 0x205c2ee84210e1a 0x10fc021414d8bbe) (w 0x32c27589bf09ae 0x10fc22c804282c3 0x6a606583ef0646 0x10045c983130d65)))) (q (q (q (w 0x3543bc41ab8086 0x6a426b84ef0356 0x9e461081610ba6 0x30f413e8997013e) (w 0x166c207814d052a 0x218425a86330b32 0x19cc45c870d00ea 0x8f42f484470842)) (q (w 0x2174415885f04e6 0x205c2ee886510c6 0x370203ac0170bbe 0x1de4181848f179e) (w 0x18cc2cd85d5052a 0x205c42e87c10bca 0x218c25a85bd0bbe 0x35b4046414d8bba))) (q (q (w 0x58622389e70606 0xe3c02183f30d25 0x72409a866908e2 0x16ac13c8cad05ea) (w 0x2a5c2cd814b093e 0x58414a85d90baa 0x13bc5d2814d046e 0x20ac42f84eb09e2)) (q (w 0x5c432885d0f82 0x218c25a80751002 0x17a432f83810d06 0x205c2ee84210e1a) (w 0x4fc307414d8bbe 0xdd40bf8d5282c3 0x1de40e4848f0606 0x2a5c14a82b105ea))))) (q (q (q (q (w 0x135c0a5802302c2 0x1a0c45c814d19ae 0x133c1c084b5088e 0x2194431885d0f82) (w 0x5c2ef88170bba 0x1e620a6c0751002 0x177c40b808d05be 0x10940ce41a9852a)) (q (w 0x1d440085df0bba 0x10a0cec14d10c2 0x267422d844d012e 0xa4454b83230196) (w 0x21840d4819d09d2 0x5c03a8801029a 0x5e2ee84b70bbe 0xff203ac8990c09))) (q (q (w 0xc8c5fb814d8d82 0x116c2ee84b709d2 0x67600b85df0086 0x177c1b681150a2d) (w 0x248c24f41158bba 0x8f449441a987f2 0x6a454b849f0972 0x17742ef859b0b66)) (q (w 0xfe445a41a987f2 0x6ae22d83fd0d82 0x45c03380710e49 0x176c10b85dd0bbe) (w 0x24a411e86a70356 0x17a432f841d0e1e 0xff43608bf70646 0x10c22d80170bba)))) (q (q (q (w 0xdf462441178bbe 0x325427b85450357 0x276c120823719ae 0x1664404880b100e) (w 0x287c1fc811716a6 0x1b046b2844713ce 0xda422d801707fa 0x10c2ee841d0e1e)) (q (w 0x353c3fc41178bbe 0x45c0e1c81f103a 0x4fc54b841d143e 0xdb408a851704f2) (w 0x6740d485d509d6 0x177c02180170bba 0x8f406a842a822b 0xff43608445052a))) (q (q (w 0x6aa08bc27908b6 0x2afc27b85450482 0x276c0808cd7192a 0x202440588071252) (w 0x287c1fc81c3022e 0x1b046b2844713ce 0xda422d801707fa 0x10c2ee841d0e1e)) (q (w 0x1220cec5df04f2 0x24a44ed8c9509a6 0x45c40487ad100e 0x111c4f385dd0bca) (w 0xf4208bc5df04f2 0x35c11989ad0092 0x1fe455f815909e2 0x207c3d88821103a)))))) (q (q (q (q (q (w 0x179413c819d022e 0x107438783691aca 0x1b042228bf70042 0x5c1fc85dd07fa) (w 0x1262ef804308b6 0x204c4a0830119a1 0x2fdc191881d08de 0x35e1fc84450196)) (q (w 0x35461e84d50efd 0x1c3c336829516a6 0x1b042228bf7083a 0x10c22d83f907fa) (w 0xdfc48241178bbe 0x1ff40f685dd11fa 0x2fdc191880708de 0x35c08b83fd0d82))) (q (q (w 0x5c1fe86c10092 0x177c02185dd08b6 0x1d7411183028093 0x11bc4a0884481af) (w 0x2cc2ee80d7096a 0x8c42cc85df1716 0xfe422280cb0526 0x35c1ba827881af)) (q (w 0x12414982310d4e 0x1c3c34584450196 0xff420e85e90d82 0x177c02183f908b6) (w 0x324c2718295002e 0x1262ee84b7022a 0x12206bc7191b55 0x8f42c8404988e2)))) (q (q (q (w 0x45e08284fa822b 0x203422d86410c3d 0x200208dc4710236 0x11c401f419d8896) (w 0x46c3fc878f05be 0x3ac01d81128237 0x4142b7848f054e 0x200c2ef87f905be)) (q (w 0x18e434187fb0f5a 0x1e3c5fb80210702 0x1b045fa876f019e 0xe9422d880107fa) (w 0xf4a010c74f0236 0xe941fe86c108b6 0xbbc17f403b8236 0x125c27d81030c2e))) (q (q (w 0x1dbc06780d31002 0x1fec3d688030076 0xe0439786830f1e 0x46c1d28021101e) (w 0xee0a68bf48043 0xc14067c3810d05 0x3ae354844681a7 0x44e275850310d9)) (q (w 0x46e342893507e9 0x1462051c0a30585 0xd3c30241a980e2 0x23dc1128d6e8357) (w 0x8540fb41df827a 0x1e542e2881283ef 0x81e13988f083fb 0x9fa127c4f90ecd))))) (q (q (q (q (w 0x93c06a80df1902 0x11dc2c283e703fa 0x19cc35e86c7040e 0xe942f4841d0842) (w 0x177425b85df0abe 0x792127c2730c82 0x9fc40b85b903e6 0x1aa42f486731392)) (q (w 0x7cc47541e5888e 0x52c27483230772 0x2dba0f9c4470d52 0x30f440b8027095e) (w 0x12dc0f280cb03e6 0x17a433982730c82 0xf9c0fe41e5879e 0x81c23b858503ca))) (q (q (w 0x19042ee85df0abe 0x36520f2c24f04e6 0x207c082856f05be 0x7940f9c8630f42) (w 0x17742ef82730c82 0x81e0d98d8c83cb 0x414127c2df0a79 0x177c43187a1103e)) (q (w 0x157c6c9425d8bba 0xb7c690879884c3 0x279c6f982c3096a 0x17a422384e70c56) (w 0x173403a4269847a 0x7740cd8269006a 0x77c0a2813d08fe 0x9cc2ee84b703ca)))) (q (q (q (w 0x157c2c1858504ba 0x37cc50f8d4e80eb 0x1d413c8115083a 0x7940ef858309d6) (w 0x9cc2af85dd096e 0x564282407584ba 0x9e408a81a51be6 0x77c03a820f044a)) (q (w 0x157c2ee84b703ca 0x36aa03ac25d04e6 0x188438c86ed04ea 0x77614b82990c86) (w 0x16c424e8a350955 0x161416c82610642 0x77419c808d16d2 0x248c20e8a1f0e1e))) (q (q (w 0x1d440c87b1103a 0x12dc0f285bd03be 0x17942b585df0bba 0x157c0e4814504e6) (w 0x7261098dc680eb 0x77e09e81b108fd 0x9ea0f2c20f11ed 0xd1a12ec27d1b0e)) (q (w 0x106c20242619982 0x9d6387841c84d3 0x12da0ddc1bb096d 0xb746db427791a2) (w 0x20c0b8820c84fb 0xb3636384208583 0x154a168c2ab0aa5 0x9ac30642f58536))))))) (q (q (q (q (q (q (w 0x89c11288f315ca 0x146028834a844f 0x298c36a83770f75 0x3f4085893b04d7) (w 0xa7405042cd859a 0x38741a18cd085ff 0x112447186c28603 0x3344433832307f2)) (q (w 0xc0618081230196 0x3344191814d01bd 0x8bc2818300829b 0x82c271820f032a) (w 0x65625b80890752 0x190413f81db0ce1 0x203470e81230196 0x116c04b41db8112))) (q (q (w 0xff204bc1670696 0x32c04b41a7834e 0xc8c044810b0246 0x31cc49f409789be) (w 0x25c182c9fb0603 0x12dc571832303b6 0x1a3204bc1950296 0x262460889710afe)) (q (w 0x25c27084c904c2 0x25e2f08089096e 0xea45d383970789 0x2240b7807712be) (w 0x32c2de814c832b 0x42c091800f0bc2 0x6541d280970112 0xebc0dd8ae2812f)))) (q (q (q (w 0x25e0ca8097060a 0x147a0a6c2cd0245 0x4b20ddc083012e 0x178416682d70492) (w 0xe94101807d0106 0xec46f41db82de 0x4b405c80cb04fe 0x175c089845b04d2)) (q (w 0x111c336897d066e 0xe940a582cd083a 0x99c137826304da 0x1cc424b83588173) (w 0x203a089c41d114a 0x44c426426185fe 0x229434582610b3a 0x41d2841d0bd2))) (q (q (w 0x76c16c85e10172 0x59c0b78a6f1a5e 0x25c041807d0376 0xb6401f40b98bbe) (w 0xe5413f880c8227 0x13ac20e88a50cda 0x166c2db831715c2 0x92405382b504e2)) (q (w 0x53432080cb025a 0x52c2f084b7074a 0x37a053c30102e2 0xe9420e86bd0882) (w 0x219a0b3c5e1096e 0x1d2c19d847b06ee 0x48c07e84370b46 0x17a434584210d8e))))) (q (q (q (q (w 0x6ec06581668377 0x82c10785e1074a 0xbbc3ce40a7814e 0x303a0b3c7dd068e) (w 0xfc05381671982 0x25c08985e1096e 0x8ba01fc5df0172 0x12dc64b820b18fe)) (q (w 0x5c449f814c814f 0xcb42f584528227 0x200446f827e829b 0x203c62d878682cf) (w 0x11ec0a6896c8377 0x19b40b381bb07f2 0x32c0a583a5083a 0x1eba0a6c3a50226))) (q (q (w 0xb5c11882490502 0x19b4166814d0336 0x32c0b8814b083a 0x2e720a6c3a50226) (w 0x242a0b8cb091196 0x74c20883550252 0xfd41fb84490b2e 0x59c0dd83f90076)) (q (w 0x1af43368321071e 0x108449a841d0e1e 0x175c2cd85b50296 0xa840468295030a) (w 0xec0b3412984a2 0x32c20e866d08b6 0x53616c814c82cf 0x4a418b850914cd)))) (q (q (q (w 0x31cc1b48167029a 0x52c08980cb115e 0x1af43878347014e 0xe9425b841d192e) (w 0xfc2f0809714de 0x1d32053c0b90bbe 0x2e4053816f04ee 0x217a04bc279012e)) (q (w 0x15041e840a78076 0x17406583888173 0x116c30c8715014e 0x2104533808900ee) (w 0x177c3ee8d29019a 0x35dc25a83f9093e 0x54c47c88710f7e 0x5140a081470bc2))) (q (q (w 0x217c264831f063a 0x32c053405d898e 0x299c03b845b14b6 0x33411888791082) (w 0x35dc25a8abf064e 0xfe43ee84c9063e 0x1efc20e870f10be 0x1de0a08147028a)) (q (w 0xdac43c84650ef9 0x13841918bf708b6 0x1af403b84c9098e 0x1efc42f805d083a) (w 0x1760a08147028a 0x17602e85e110e1 0xc7443c86bf14cd 0xbbc39884c9063e)))))) (q (q (q (q (q (w 0x1f7402e879d092e 0x217c0a281470282 0xa54046405d8bbe 0x21f2053c97900ef) (w 0xb6417082df0356 0x33626584cd0632 0x29e02e881b014e 0xbcc08b848d0c09)) (q (w 0x132c26685e30f3a 0x5040a287bf10be 0x147402e881b028e 0x1f74259879c8227) (w 0xfe408988710bba 0x17440d80a710f2 0x5040a381450f7e 0xbec3ad40a790be))) (q (q (w 0xa540694113819a 0x33ac1f3820f0e06 0x132426388f90b02 0x51c40d80cd0996) (w 0x51c10a8918822f 0xa84094c1450282 0x53408b8278829b 0x206c066811310ea)) (q (w 0x17602e80a701ca 0x51c14a89791585 0x232053c1450282 0x44e02e80a7019a) (w 0x21f208bc6f50ef9 0x29c15d811703d2 0x1f7c43c841d114a 0x51c0a287bf00ba)))) (q (q (q (w 0x72c62c41178282 0x5fc16180d90b42 0x2d4c06981070212 0x30f411e89c90ad2) (w 0x45c40d80cd0a7a 0x504053885f0f7e 0x18ac3398145028e 0x21e420e870f0bd2)) (q (w 0x29e02e88050fbe 0x1d2a066c1131035 0x3340a982790252 0x1743ef8879100a) (w 0x39c145405d814e 0x3361ba8820814f 0x832069ca070e59 0xd442f1410786fe))) (q (q (w 0x251402f84b7180e 0x54c2278c3314aa 0x102404480b101c6 0x70447541098162) (w 0x12dc05880e9188a 0x44c07184088227 0xf8c2f081138162 0x106c49c841f07ce)) (q (w 0x17408482791236 0x1ecc56688d6822f 0x14dc1c38c450192 0x1024071844f079a) (w 0xf9c1f180b10196 0x45c48d8109083e 0xf8c089805d023e 0x106c49c841f07ce))))) (q (q (q (q (w 0x17408482791236 0x2c605880e88193 0xa4058844f14a1 0x39447f40b18192) (w 0x4264e1822e8193 0xa32058c0c90161 0x301c13c40c9852a 0x1b540ac84948227)) (q (w 0x309208bc7af0d2e 0x4a628285e9065e 0x243a0a0c05d0641 0x17450d414580ba) (w 0x53602e891a828f 0x23220b3c05d14c9 0x17451a41ab80ba 0x4e02e80128377))) (q (q (w 0x2e4a008c05d0021 0x17460641c180ba 0x7a602e8c2e83b7 0x2a92130c05d165d) (w 0x174678426380ba 0x9a602e8d4484cf 0x2792136c05d0cf1 0x174214426f80ba)) (q (w 0x9de02e834684e3 0x3502145c05d1375 0x1741af428d80ba 0xb3602e8d2e856b) (w 0x188a179c05d0b75 0x174006430180ba 0xc1602e8668801b 0x109a012c05d0049)))) (q (q (q (w 0x174017431180ba 0xc4e02e860c805f 0x171a03cc05d00f1 0x174113431980ba) (w 0xabc13486a480bb 0x16c54e42278286 0xc2c1868c0080b7 0xc7620e870f04d3)) (q (w 0xc2413c81a50275 0x375218fc811061a 0xba2190caf30162 0xeea174c31901ba) (w 0x4ec355819b18f2 0xc34184830707fa 0x1d2c57a8836864f 0x1624196c3cf0a7e))) (q (q (w 0x108435586f1076a 0x1474184830707fa 0xcb2193c327041e 0xeec1da858903e2) (w 0x108409d86ab0de2 0xc34184830707fa 0x209c19382790a3a 0x2f7c0e08320864f)) (q (w 0x22445b8096865b 0xcbe0f68327085a 0xa7413489b106c9 0x2f9422d84eb106e) (w 0xcbc4148321113e 0x12dc19385df1072 0x63401742698a3a 0xcbe06a8772831b)))))))) (q (q (q (q (q (q (q (w 0x14fc0c68829115e 0x108436086f10b12 0x9cc25b826907fa 0x12220c6c3270a3a) (w 0x166438986c1065e 0x2044185830d047a 0x52c2494269831a 0x15fc0658c5d0ee6)) (q (w 0xba418c8c11041e 0x9a4414833f03d2 0x636193818d063e 0xb8436f83291745) (w 0xc2c18689e084d3 0x178440842e984ea 0x634419831985d2 0xba61748810831b))) (q (q (w 0x1dca18fc8b9088d 0x17a434583030536 0x135c2758583041e 0x14fc183841d143e) (w 0xc3422389e70a4e 0x63441883191066 0x177c41c418d8612 0xc2422389e7153a)) (q (w 0x6360c68835061a 0x6360c685e11065 0xba20d7c1cd035d 0x11c4190418d831a) (w 0xc6613a859885d3 0xc2424581050f25 0x1e425843278616 0xc2c186831880f3)))) (q (q (q (w 0x20e42ef88108633 0xcbe04682ef05be 0x69e1858307034d 0xc2418380eb0775) (w 0x3ac03d875281d7 0xcbe197879281d7 0x110c19780f10ee5 0xc1c0d383fd0d82)) (q (w 0x95c3e341a78616 0x127c2dc83750aa2 0x20dc3b982ab0632 0x20a4190845b08e2) (w 0xc340758827034e 0x133c187830b0f6a 0x39446e40eb8fc6 0x10741188a1f09ba))) (q (q (w 0x20c418683070632 0x69e0c687fb01d6 0x16fc27585d3106d 0x287c221889508b6) (w 0x127c20e86c10b36 0xc2c186830707fa 0x69c41480eb1062 0x90c16e808c81d7)) (q (w 0x170432686610c7e 0x137444a818302be 0x127c20e8257143e 0x20b418683070632) (w 0xc2c00280030f6a 0x20c407581ed031a 0x12dc3a64003906e 0x1fec0a985e1032a))))) (q (q (q (q (w 0x1600180eb031a 0x18146ad8dc90571 0x164c2cc859b0462 0x5146fb83d904ea) (w 0x177425b8b750932 0x5bc002831d1072 0xc2c18688370006 0xe0c687fb01d6)) (q (w 0xa5438b82230ea5 0x12c44ce83cf152e 0x13ac0a288350092 0x12dc47c8b7518fe) (w 0x6343fd816f0bba 0x16c41a400581d6 0xc2441984b718fe 0x1fec075816f061a))) (q (q (w 0x1b141934049831a 0x6343fd86150d06 0x27346b18d5c80b7 0x20d463f81b50a06) (w 0xb84024882b00b6 0x204400180051072 0x3ac0c687fb02de 0x32c23888ae800b)) (q (w 0x52c27582930ba6 0x166c50f84dd112a 0x127c20e86c10462 0x1441883fd0632) (w 0xc185830d060e 0x1622001c18d0ff6 0x1b1c37884830bce 0xc341848421093e)))) (q (q (q (w 0x177c41c882b0616 0x9b2001c0030bc2 0x12c2002c22702d2 0xf441040498c02) (w 0x1b8c3ff808c80b7 0x32b2075c3810d06 0x23c18141698562 0x1aa41bb80270776)) (q (w 0x23e2f4868b088e 0x122c02286db1351 0x11741b984f30906 0x11600183f908c2) (w 0x4940958a430f95 0x221c21288e08257 0x63614d82b68307 0x4142b78b2d0975))) (q (q (w 0xaec3d182c7032b 0x15ba0d3c3810d06 0x36c0d342438536 0x1a0c12141a790ca) (w 0x202c3d187830702 0x177c41041a7834e 0x16c0694243834e 0xe042f686831016)) (q (w 0x69c3c18243115a 0x69e00189ac80b7 0x185a121c0030c89 0xc00342578006) (w 0x9d60018c48800f 0x124215dc0031839 0xc2d343078006 0x9e429a833c8007)))))) (q (q (q (q (q (w 0x27cc15643099016 0xc061f383008617 0xfa0bac17502f5 0x9042c8403f82a6) (w 0x90609e817882f7 0xa8405082231029 0x182186c5e90d16 0x1d72030c1b303c6)) (q (w 0x78e3af84a5092a 0x335a187c16f1399 0xb6c2504319863e 0x16e415087010312) (w 0x1d92033c38100ce 0x2c5c541898dbe 0xc760b6808311a2 0xc7e3c382ab1121))) (q (q (w 0x98218ec0e10639 0xdec5f440e781ce 0x2f411a825e864f 0x18fc16d82a30b5a) (w 0x57c32680070486 0xb0c02582c4800f 0x22e438781dc8097 0x10742dc84b505ba)) (q (w 0x1d2c38482a1088e 0x2f63e98873110e 0x271a0afc2570c35 0x202a11ac1c70482) (w 0x30c413c4095812a 0x24840e08ae48483 0x97e1b18c308487 0x1e8a162c95d04f1)))) (q (q (q (w 0x9e20a4c7a70292 0x64c146432f938e 0x25ca0c9c20b041a 0x64448428d81ba) (w 0x83c10282788033 0x115c1318458840b 0x180c1fb888a84c7 0xcde16c848d0b36)) (q (w 0x6e00d801d0929 0x9e200ec22504f1 0xb842f641b18362 0x200423788068677) (w 0xb740b1433d8ffa 0x35435e862c82c7 0x9e219ec33d083a 0x1ae413c43439806))) (q (q (w 0xca617c8328868f 0x77a1a5c4991bed 0x25435341df844a 0x9a204ac4210e1a) (w 0x108448183810d06 0x1032134c7bd044b 0x64c618434f87f2 0x976325825c86a3)) (q (w 0xd460b7825f06a1 0x2c1a1a9c2ab0add 0x116c593435d8742 0x295c5838a010746) (w 0xdba1aec3e706ba 0x83c2758ba3114e 0xd7e2ce85850b02 0x22945d183fb06dd))))) (q (q (q (q (w 0xfd439b87350d16 0x1674170835f0a7e 0x130426183ec86bf 0xd962e2878e86c7) (w 0x9721a5c34b04f1 0xdae16e82db0442 0x1e3c40582df0619 0x257c02f89c686db)) (q (w 0xdae1b582fe86df 0x32a21b9c1a10585 0x1f4a1c4c16f0d62 0x1e1a1c7c12503ea) (w 0x22ec41243938c3e 0xe56411881f1042 0x663ff829d0031 0x9e21cbc3f107c9))) (q (q (w 0x1f641b54107820e 0x201c11e874b053a 0x1a0c440886b0f96 0xdae20e866d0702) (w 0xaf42948b8d0275 0x188437e871d1b56 0x107438782db05ba 0x6840e985288277)) (q (w 0x61c0bf83188343 0x12d404685b90276 0xf440268526830f 0x99c66b853f09ea) (w 0x207c40c82ad0296 0x13615a825103da 0x309c1ff81d5057d 0x13b415182a905f2)))) (q (q (q (w 0x2b5c0118d0083a7 0x6640d082170c7e 0x1dec3b4877f096a 0xef2011c7810f06) (w 0x282128c3910a86 0x9e208dc53f0236 0x1d0409942678cd6 0x219a154c3e718fa)) (q (w 0x264215fc8830bfa 0x232c54f88f300ba 0x4de281813706b6 0xc0a12ac5dd04a9) (w 0x91a110c2990442 0x13c2c24247855e 0x704698845486b7 0x4da121c9210486))) (q (q (w 0x2e721c8c5dd096e 0x84028439d88e6 0x46c47b43a18a06 0x17417082950b36) (w 0x8440788f315ca 0x61c0d081dc80bb 0x894445411b896a 0x44444241a190de)) (q (w 0x2f608d80bc8747 0x212208dc1a50f41 0x302460343a794fa 0x17f440943a9879a) (w 0xb221d7c81d102e 0x18ac11b81010902 0xaec0bd41018bd2 0xdf4080813504ea))))))) (q (q (q (q (q (q (w 0x24a41e8852d0a8a 0x108437887ad1006 0x406403815b02a2 0x5464218e391091) (w 0x56e3b3846b0ef1 0xeba0bdc3590f49 0x219a11bc77101aa 0x9d6411889108d6)) (q (w 0x33b443483d7004d 0xb2644787651096 0x9e20b2c16504f1 0x5b413c41bd837a) (w 0x21e043827882db 0x22a041c08304f1 0x82c13c408b83da 0x7160f681c48417))) (q (q (w 0x9e2114c1ed0451 0x6e413c420d841a 0x5be0b782788373 0x9e203ec07d04f1) (w 0x80413c42038406 0x20604082788403 0x9e2044c08904f1 0x6cc13c41ff83fe)) (q (w 0x5de0f681768367 0x26421acc6e904f1 0x27ac13c43b583da 0xeee52782788773) (w 0x311a1deca4d04f1 0x7b452d43bf83da 0x7a60f4827887a3 0x9e21e9ccd104f1)))) (q (q (q (w 0x7b462243d99866 0xf8e295827887bb 0x9e21f6ca5f04f1 0x10f413c43ab8756) (w 0xfce493827887e3 0x9e21faccb904f1 0x341413c43fb9282 0x10160f68b7c8803)) (q (w 0x9e2203cd1304f1 0x304413c44099622 0x103e2178278881b 0x9e2208c97104f1) (w 0x1c5413c441392be 0x106e6558278882f 0x9e220fcd1f04f1 0x357c13c442591f2))) (q (q (w 0x10a66778278884f 0x2b42185c30b04f1 0x7b46b7442b83da 0x10c63738278885f) (w 0x9e2219c1ed19d1 0x7b436e44399c02 0x11067148278887b 0x1b92221c97f04f1)) (q (w 0x338c13c444583da 0x113670482788893 0x762227c93f04f1 0x7b45db41d983da) (w 0xd261a4827888a7 0x9e2138c27104f1 0x7b43db445592b2 0x11760f6879688b3))))) (q (q (q (q (w 0x9e213bc27704f1 0x68c13c44619312 0x11ae49982788347 0x9e201ec03d04f1) (w 0x7b46f5447388fe 0xad615a827888ef 0x9e2179c2f304f1 0x7b4077447f8cb2)) (q (w 0x5d60f6817481df 0x9e2017c1ed005d 0xe3413c4481920a 0x7ee0f681fa871b) (w 0x9e21bfc37f04f1 0x413c41818302 0x6d60da82788003 0x34a1e2c3c504f1))) (q (q (w 0x77c13c40d383da 0x81e103827883bf 0x9e21a2c34504f1 0x27ec13c42c18582) (w 0x54e0a982788907 0x9e201fc03f04f1 0xab413c448993de 0x4260848278855b)) (q (w 0x9e20f6c1ed0611 0x18413c4309861e 0x64e0c9827880c3 0x9e211ac23504f1) (w 0xc7413c425f84be 0x95612a8278861f 0x9e20b4c16904f1 0xdbc13c404d809a)))) (q (q (q (w 0xd461a88278863b 0x9e21b7c38904f1 0x29c13c43898752 0x17602e8278814f) (w 0xda079c07f01e5 0x56c3c34037820a 0xde24b803684f3 0x1d221d4c2230ea1)) (q (w 0x20bc046448b8446 0x12462ee829d091b 0x208c3d282fd049d 0x32da248c491049f) (w 0x124e2ec85d715d6 0x6ba1d4c3a90b71 0x207428c88d3008e 0x12fc2ca40478f62))) (q (q (w 0x36412b41af898a 0xa6c3b840d98476 0x11a1d4c3a90477 0x85c33b8221052e) (w 0x1a0c40c8821019a 0x11e2f4865f0702 0x1d9224cc4710925 0x1e1a24ec5b90446)) (q (w 0xe0434187bd15fa 0x129617080ee8943 0x11c2ee84a1111e 0xc6c13740478a3a) (w 0x333c241872b01ba 0x1521a0c4710682 0x2082250c82f0bda 0xa6c3c343a98752)))))) (q (q (q (q (q (w 0x894447849d0957 0x8f420e870f035e 0x11c2ee851d0752 0x4d415d8996808f) (w 0x12ac61e449d82ae 0x17a4339888502b2 0x2040de83888957 0x10e42c24081870e)) (q (w 0xe262ac83e10706 0x704241828d0281 0x1ab20f4c1e9073a 0xd32014c029131e) (w 0x10345c1802903d2 0x17741f382730102 0x12441c481bb1402 0x8543a84081808e))) (q (q (w 0x7a641287910c0e 0x18ac366833b02b5 0xe042f483fd0e5e 0x2042ee81e90956) (w 0x231406c82808103 0xa5441780a081b3 0x155c57783e90516 0x28623885dd073a)) (q (w 0xe920adc82f0bd9 0x11c13980a1046e 0x1b041c086830102 0x1e1a023c49107fa) (w 0x6bc2ee822502b6 0x10743878047047a 0x154c0c440a18a3a 0x1a0c24c829502b7)))) (q (q (q (w 0x62620e870f0702 0x12c09381ef01b1 0xb8438481110dbe 0x6bc0c483a50956) (w 0x18ac3878047047a 0x1074341865f0ce6 0x2842ee83810bd2 0x11e040849104e6)) (q (w 0x972025c2230b71 0xb7416d817f024a 0x19cc04685b9187a 0x107438781af0bd2) (w 0xb7c2b94081847a 0xa545c0849e8143 0x208440b837507f2 0x5160a284b081b3))) (q (q (w 0x19dc110829704f9 0x1f6c447817f86ea 0x19da0c4c23d035e 0xca20f4c821105e) (w 0xa84315870f035e 0x8f42f4841d0102 0xa6c1708786844b 0x89628e8081044a)) (q (w 0x1a0c38784a50311 0xea41128381083a 0x11c2de84cf0a3a 0x12320c4c4910bba) (w 0x140c0ed88f3052a 0x12442ee80470312 0x52c1de8640808f 0xc44e48281046a))))) (q (q (q (q (w 0x3f41fd80cb0d12 0x12040cd837f09ce 0x17a433982730112 0x220a0c4c23d008e) (w 0xb6c0af41db86d6 0x4940ae809f043a 0x30f44e485b9011a 0x8f40d785e90ce6)) (q (w 0x1a0c110841d0e1e 0x57e193809f8702 0x287c3e980bd1101 0x8f40d784210de2) (w 0x1dfa05ec41d0e1e 0x136c3ae421d8536 0x640af4225910a 0x1084378827302a2))) (q (q (w 0x107438784b50b32 0xea200cc23d008e 0x11c403141518312 0x11c4da81f280c7) (w 0x124c14a81f282bf 0x1e020c4c04708e2 0x6241d285fd01aa 0x211443f886302be)) (q (w 0x8f41fe86c104e6 0x356023841d0e1e 0x5741aa83270665 0x66456b8743013e) (w 0x199c38c8dab053a 0x1bc450f861b0c86 0x1a0c11081af0842 0x1c3c25a85990702)))) (q (q (q (w 0xb7416d823d083a 0x1f0471687b882bb 0x28c29e415f824e 0x18ac1c0868305fe) (w 0x28e11e80470bd2 0x10b455f85cf0bb5 0x76c0af80a302ba 0x10743878a1f04e6)) (q (w 0x8f402384210de2 0xc9c46f809e82bb 0x18c1d285db157e 0x16642ca83ef0b36) (w 0x10743878273096a 0x18e11e84210de2 0x574031821d0101 0xea40a885e501aa))) (q (q (w 0xb1c17f409f808e 0x179404f8887017a 0xea402383810d06 0x9cc00c81da813f) (w 0x6403182248033 0x11c04f81510342 0x128404a40198752 0x11c139809f0032)) (q (w 0x21fc2ba875e8033 0x8fc06b4063908a 0x73400d81a70c86 0x1b8c14b821903ea) (w 0x3340ac84ed09e2 0x248c0e1881f1042 0x9cc3d88819103a 0x17a432f83810d06))))))))) (q (q (q (q (q (q (q (q (w 0x11c20e870f143e 0x11c3c0401b8032 0xe04341888715fa 0x30f204ac0470032) (w 0x3e40ac892b05f2 0x12740fa409f847a 0xb7404f88810442 0x45407c838f05b6)) (q (w 0x8f40d78095034a 0xe0434182730036 0x1c3c2f486730cbe 0x6e2f28019083a) (w 0xf3c03883c71025 0x86419183710766 0x5644ec8a9d0bee 0x248c40f8821104a))) (q (q (w 0x197c1c08701103a 0x1bc420e8a1f0bd2 0x6c00c80470842 0x69404f83a2817b) (w 0x6c05e8095047a 0x17a432f86730032 0x133c4e580808033 0xe7c33f80788037)) (q (w 0x2240a68141074a 0x25625b8b9505d2 0x1e0c3ba89250e8d 0x15a42cd85d509d6) (w 0x5c04a8055074a 0xa5414d801b0122 0x1b0438783a90102 0xe041fe841d0e02)))) (q (q (q (w 0x64267804704e6 0x20402385e28103 0x256093838e8103 0x26e2a082ed0135) (w 0x2f644382170b45 0xe04341817f110d 0x1074387823d035e 0x3562f4865f012a)) (q (w 0x4d40ab82bb002d 0xe04341822103ea 0x25420e870f035e 0x4540d285e90cbe) (w 0x8f407c82dd05b6 0x2f406bc2df0f46 0xe04341827301d6 0x35406b80f8817b))) (q (q (w 0x133c2f280bd0b7a 0x8f402380810032 0x9a444540198752 0x1c3c11e81af110e) (w 0xaec43440bd883a 0x8840fa813502ae 0x44416d82dd111e 0x2f40d2811501f2)) (q (w 0x8f40d78019012a 0x197c1c086830752 0x20420e870f0bd2 0x148c1db4019808e) (w 0xa942bc807b07ae 0x22424483fa8103 0xf541838c88817b 0xdec40b83b70206))))) (q (q (q (q (w 0x22fc3d480711026 0x34412b8041038e 0xbc430d81350ee2 0x8fc1198751043e) (w 0xab40a5827b04fe 0x1aac366820f03a2 0xff43a5808d0ce6 0x6403a85e50bd2)) (q (w 0x11c40f88190f62 0x10613982831046 0x3460a5820f0559 0x35602388e70e96) (w 0x220c25a81dd030d 0xb7406a88890fae 0x1d42f2856b0146 0x1bc450f85e90ce6))) (q (q (w 0x107438781af0842 0x640238041047a 0x1e6200dc0410036 0x7bc09a84e70576) (w 0x30f40d7812502ae 0x1c3c2f48673047a 0x1d442b782db083a 0x23434182110426)) (q (w 0x6c1c0874b0aa6 0xbc200dc24f053a 0x9ec0be80418466 0xab4185814b02f2) (w 0x2342dc820f03a2 0x1d42f2804704e6 0x19cc00c88190f62 0x2dc428040a38bd2)))) (q (q (q (w 0x31c66b817d06ae 0xab4185814b02f2 0x16e417582e7041e 0x16f403a856b011a) (w 0x207440f88190f62 0x6c023841d143e 0x102063c2730032 0x16e413d81d10426)) (q (w 0x1062f48673011a 0x3560cf821111a5 0x16e402082e70391 0x15ac49181dd011a) (w 0x1ec42de85e50032 0x1c3c50f81591032 0x17a432f80d5083a 0x11c40f881d0036))) (q (q (w 0x7ec0c786288083 0x35628184e3085e 0x16e206bc37303b9 0x1d40238c3d01a2) (w 0x1d600c85e90ce6 0x18ac25a813b01ad 0x10843788a1f0bd2 0x1074387823d035e)) (q (w 0x17942b5877f0532 0xa6c00c801b0b7a 0x27c3c040d180ea 0xa6c2f486730cbe) (w 0x10406380a2813f 0x1d603a80418476 0x1d415b81590eb9 0x19cc1c08683187a)))))) (q (q (q (q (q (w 0x253203ac0410bd2 0xa6c3c040a388e2 0x125421f8280818f 0x3440928e1f0f96) (w 0x9cc05183a5018e 0x1c3c2f486730032 0x8f403a8295083a 0x28e023801b0082)) (q (w 0x21fc3cf82df01f1 0x8f403a80a3013e 0x142020c0470082 0x10428189950376) (w 0x6600d801904e6 0x11ca00dc01d0bf1 0x178a020c34706b6 0xd4200cc0470032))) (q (q (w 0x2a6c531404788fe 0x107438783fd0d9a 0x1461fc84210de2 0x203a03ac2070569) (w 0xb7c2ee8801006e 0xde00c87f90f1e 0x20843a887ed0095 0x5241a982748097)) (q (w 0x1e6204fc0550bba 0x298c433877906a6 0x27c021861906e2 0x1a2c31586cd0e5e) (w 0xc3c2f483fd0702 0x11fc02583fb01fa 0x112204fc0370112 0x20bc1a0861901fe)))) (q (q (q (w 0xc3c04f85dd0886 0x1d3a01bc0370112 0x1e3c256809f8446 0x643fc880b0147) (w 0x15ec07a8074818f 0x2efc1a640758376 0xf2c1e48075062a 0x99c0b0830104ee)) (q (w 0x5a401b85e3006e 0x333c180814480eb 0x2bc15040d188e2 0xc8c05582df06a6) (w 0x2f4131804b0296 0x17a434580e500aa 0x31c01b808900ea 0xbf40cb88d88157))) (q (q (w 0x298c01d83cf0542 0x37c1918017081a 0x1ea402580cb041e 0xdc4337805f07f6) (w 0x2ac0218619082e 0xff436686c104ce 0xdc063808900ea 0xa8c15580228077)) (q (w 0x23413a82a1030a 0xec4178149072a 0x1b343978a1f0de2 0xe0420e84210c56) (w 0x22403a85e907fa 0x8e01b80c70032 0xd9201bccf308c1 0xee00c87f90c82))))) (q (q (q (q (w 0x1d6405809f0541 0x8c023c089008d 0x12dc1a5409f818e 0x82c0d981088157) (w 0x27c044820d065e 0x8e01180c702de 0x4cc014853b0225 0xa6011808907ce)) (q (w 0x1fe401185dd00b9 0xd7a04fc0290032 0x8419083e71942 0x27c40685dd101e) (w 0x643fc80230052 0xec01a85e28053 0xa401183b10042 0x2ccc0a040298032))) (q (q (w 0x50204fc39d0382 0x2be1ce81c1134e 0x17542ec84230281 0x14ec298841b00ca) (w 0x9c4157809f0c32 0x1961c485dd0a26 0xd0c20d8ba50599 0xdc01c805f020e)) (q (w 0x17e01182670c32 0x9dc1c282470c91 0xe7c00d83c90d12 0x17c006846d07c2) (w 0x2802006c2670046 0x6fc34485810bf6 0x11f41c5844d013a 0x17741f38133081a)))) (q (q (q (w 0x17e04480290046 0xe41a6831701ed 0x4cc2068383028e 0x8c23f83e7061e) (w 0x178c02f80890052 0x3401a405f80be 0x17c0b480650bc6 0xa401183b10112)) (q (w 0x340238028801b 0xfd42bf8358808f 0x17c044832e80bf 0x12dc2128c4316ea) (w 0x340b78023008e 0x2cc1df400d8052 0x8e07288e507a2 0x282c0a784ad10ad))) (q (q (w 0x1e92014c00d0096 0x223410b8047895a 0x17e00680291046 0x643fc80a10f1d) (w 0x19600683810d06 0x343a887ed0aa5 0x23415582788143 0x1cbc1fe86cd105e)) (q (w 0xe0405085dd0c56 0x31bc44840b38bd2 0x2842ee80b30ec6 0x2f600683810d06) (w 0x189c06f80cb0139 0x8c02180391402 0xaa409983cb0646 0xff4360805f07ce))))))) (q (q (q (q (q (q (w 0x17e0068065017a 0xaac1a985530e91 0x1d8a04ec3810d06 0x388a06bcd6103ee) (w 0x17c03880d7013a 0x2f42f4865f0142 0x43c032405f801a 0xb6c0b1405f80be)) (q (w 0x17a433b83750cbe 0xaac1ae4065842e 0x1de204ec33f04a6 0xe0436083c317ee) (w 0xc6c583832307fa 0x23d404e804308f2 0xf9c2f1807908b6 0xa6059805f0052))) (q (q (w 0x35843d2844b10cd 0x340148823017a 0x17e3de880e8053 0x1e63c782df0ced) (w 0x8425b803503b1 0x26e12c809a813b 0x85c28281011001 0x6440589db1012)) (q (w 0x8c02140a1801a 0x166c15e80710972 0x52c59f81f50432 0xdd433b8295152e) (w 0x197c05081610a26 0x8e014800d0bd2 0x643fc805f1015 0x214071826080bf)))) (q (q (q (w 0x1c45bc8d1a8167 0x2f61ba8555052a 0x36c02d85e9042e 0x36c05e85e881af) (w 0x275c56c40bd842e 0x3142075cbcd096e 0xf842b0858508a6 0xefc05783830ab2)) (q (w 0x144c006832d01ca 0x32057c0290bba 0x3de2ee80f583d2 0xefc07280f30f11) (w 0x342ee805f0a26 0x17c06b80f70052 0x1fe202fc00d0bba 0x28602f80190142))) (q (q (w 0x64407280d90085 0x2f454b8433077e 0x20840668923052a 0x284289805f001a) (w 0x112c3d140cd8052 0x3401188651b32 0x2840b080cd00be 0x20bc06940238052)) (q (w 0x8c00683810d06 0xb7c4dc82a08047 0x17e00c87f90f1e 0x1dc63b40a1801a) (w 0xc440dd818b02ee 0x177448080af105e 0x28428983e7001a 0x1552057c0230052))))) (q (q (q (q (w 0x121c038811f041e 0x34423a80390356 0x2bc2f185e9006a 0xec428983e7001a) (w 0x8e01180290142 0x643fc80791015 0xc8c1e64035801a 0x125c03f838701da)) (q (w 0x21943d1869b020a 0x19dc02d8783111e 0x3d4289800d105e 0xba402180350bba) (w 0xf2a01cc0290046 0x1fc467814d0646 0xa543d987710122 0x3d41ba80bd002e))) (q (q (w 0x1b0401a85131042 0xba4021800d07fa 0x19200bc0290046 0x236401ac2df0236) (w 0x254267801901de 0xda400b85e90cbe 0x3401c841d0e1e 0x5e014802305d2)) (q (w 0x12dc04e8adf0451 0x9452c800d0032 0x8c1f38a9f0762 0x153a006c0170052) (w 0x29c0728b8b02de 0x6f445f4017801a 0x83c14a840100fa 0x223c38486df0047)))) (q (q (q (w 0x204a012c05b0bba 0x4c2014c00d0a1a 0xd44235808300fa 0x6401480648073) (w 0x3441f87b91026 0x641b687f880cb 0xa840e985b880f3 0x15bc24540918e12)) (q (w 0x2b6414a804b0b72 0x29c0728a170a9e 0x342f4868b00f2 0x207414f87508097) (w 0x27600688231026 0x13b444b897d0121 0x52048c4471172 0x52c02283bb0132))) (q (q (w 0x17f4237896f003e 0x88c3aa87590656 0x1aa428e830f0122 0x225c1fe86cd0d82) (w 0x7e22388b909da 0xf6c1be8331000d 0x14456b825103aa 0x66461382a107fe)) (q (w 0x20f411184a9096a 0x3400c8755108a 0x1a2c4f3897d0842 0x22e427688970bd2) (w 0x8ac3fa4007888e 0x34276801f000e 0x1e22388b912fa 0x1c3b18223008d)))))) (q (q (q (q (q (w 0x88c4b382a0800f 0x274003875d003f 0x2fd2003c44712fa 0x22a2022c83d074e) (w 0x11419582bf1bf2 0xda4003404581be 0x1074387804b0086 0x20c34d400780f2)) (q (w 0x12e02d83f50416 0x1a342dc82951a11 0x14602d804b041e 0x10c23784650f05) (w 0x22044468865002e 0x1e4003805b108e 0x28c3fc4007801a 0x17f43dd40918032))) (q (q (w 0xcdc0f540998f86 0x12424a820300da 0x52c4728315159e 0xc8c1b085dd00d6) (w 0x384c05a80930ba6 0xde44df845714ce 0x3c1238013134e 0x1cbc238801701ca)) (q (w 0x1260b4800d0702 0x249422d8a470b71 0x205c3a8846f0446 0xe04380800d1026) (w 0x1d541f582fa80d7 0xb7c0ca406d801a 0x1752049c7590e92 0x1c4275829512ee)))) (q (q (q (w 0x88c2ba89250b72 0xe0438086830126 0x1d6204ec06b00da 0x32c2fe87990a2a) (w 0x10c035806d013a 0xff436080910092 0x7c0494049800e 0x207400c880701ca)) (q (w 0x9a00fc5e90d16 0x1774033887f064a 0x1d74112822307ae 0x20742de801f0086) (w 0x218400688430f96 0x2192003c0070092 0x52c02880cb0bfa 0x942728887092a))) (q (q (w 0xff434180430d82 0x211c4408381002e 0x1c405882100b6 0x2e2a003c00d0032) (w 0x1174538854f0066 0x153200fc00d01ca 0x134c0fc402589a6 0x1d44492807b0946)) (q (w 0x9e0068813103a 0x128c0fc802512cd 0xb7c3a4806d00f6 0x3bc505897d004e) (w 0x1c22389170d52 0x1e00380ef058e 0x97c15c853907e1 0x2ac1dd836f162e))))) (q (q (q (q (w 0x1c0b780c50696 0x2a2c120402580f2 0x13ac14a82c50bb2 0x1d4411180bb0b72) (w 0x111c4be800d1026 0x1d241cd8254804f 0x111c4be806d105e 0xe04341861505be)) (q (w 0x1c0638025004e 0xc74030822e804f 0xd2403e83bb0912 0xe407080e50d36) (w 0x5bc013805b0096 0x1c0068025018e 0x223c2ee8182804b 0x3450583350e12))) (q (q (w 0xd433b40279042 0x111c4be821706c6 0x1d44040881e806b 0x20bc2ee8065006a) (w 0x133c00c80950cee 0x25f41fe86ab000e 0x9c0128447122e 0x26641504007804a)) (q (w 0x9e16f8025811a 0x344098ce11039 0xe64768304806b 0xe82024c1b51a55) (w 0x1c281801904aa 0x5a402484b68097 0x126212830902de 0x1c00c805d0ff1)))) (q (q (q (w 0x1c28180490096 0x1a42af83128093 0x2e944ca81bb0316 0x71c106404b8a06) (w 0x146004816d0106 0x207c3d083530f01 0x1d7c36587a080bb 0x1d54365879480c3)) (q (w 0x15bc59682c280cb 0x194152874905be 0xe043418061034a 0x342f4862b0cbe) (w 0x23041f5852480cf 0x1fb2014c00d0052 0x20bc04682ab04f2 0x1b342f4862b0bba))) (q (q (w 0x1a61c0872f07fa 0x16e4107821b0099 0x1d443f6881d1246 0x111c4f388b9000e) (w 0x8043318586809b 0x2d463a843102ce 0x3c56c84031c26 0x10b40728017142e)) (q (w 0x7f2035c007001a 0x11ba036c00d023a 0x259c3b3879908ca 0xe04341808d0ade) (w 0x119c3bc407980da 0x10c03c82ab10ae 0xf8c028804d00d6 0x1b4341806900ba)))))))) (q (q (q (q (q (q (w 0x1c1c083fd0d9a 0x13603485e30076 0x394213825f0571 0x177412a841f0a0e) (w 0x1c0268025105e 0xf5418340258076 0x4d4444806f0006 0x83c0c285dd119a)) (q (w 0x15bc13a819b0396 0x1b34171844b095a 0x1e94341872f0c56 0xe042f483fd05fa) (w 0x1f5c43b88231106 0x1d8c433800d1092 0x9c3d24003804a 0xec01288230006))) (q (q (w 0x1d443f682b68007 0xe04341815a804b 0x1d241a78764804f 0x8543a887591412) (w 0x1d2201dc82f0542 0x197c15287590896 0xaac02c404d8bd2 0x177401d80270086)) (q (w 0x19402681a500c2 0x341c08683004a 0x11a012c003000e 0x944118763042a) (w 0x17f43bf40038006 0xff2012c7750ef2 0x66c0ce40278c5e 0x83c14a85d908aa)))) (q (q (q (w 0x12416f82a1011a 0x643fc80210f1e 0x4c0b3801a8077 0x5c2388247134e) (w 0xc01d8169000e 0x20f424b83f6802f 0x6b42ee858d1096 0x13ac66b84d9108a)) (q (w 0x83c21480390296 0x123c1508295054e 0x1e541f5877503fa 0x34409883f1086) (w 0x1cbc34180070076 0x22e42f4862b0702 0x37ca00dc003088e 0x8c401a84bb19c2))) (q (q (w 0xe4147814b09d6 0x23410782950852 0x1c01d882f0542 0xc22388b90086) (w 0x23a01cc01b002e 0x207c237832b01e2 0x205c40e83af0ee2 0xff4360800d0ea2)) (q (w 0x1360c387a0808f 0x279c1c086830ade 0x162c42d4051888e 0x8c422d84dd0972) (w 0xa44147894d0296 0x15ac1958051052a 0x4ac1fe86c10b7a 0x1462f284471172))))) (q (q (q (q (w 0x37cc4b1843510fd 0x1774023805110c2 0x10c01d80070072 0xda400d83fd0d9a) (w 0x5c001841d0e1e 0xa84011808c8073 0xe406d85dd105e 0x64a011c0030076)) (q (w 0x36cc4a68287023e 0x22a422d80230bc6 0x1b0400d80390196 0xc003803b07fa) (w 0xc02480170086 0x10ca00dc05f002f 0x62c2eb842b04ca 0x1343cf4023800e))) (q (q (w 0xe04341856f0f36 0x9a01cc44713ce 0x8c148845b0196 0xa4409403b801a) (w 0x19c0234029801a 0x10c22d80270196 0x1774014801b003e 0x11a024c017001a)) (q (w 0x12401182950072 0x17942ee80290256 0x22e42de80070ad6 0x6c00f8043088e) (w 0x1612014c003002e 0x19c01a40398ab2 0x12e42cd85d509d6 0x32c14782310072)))) (q (q (q (w 0x6ec0a5802702ce 0x8c01d845b08ea 0xa84046820f052a 0x7c0218029105e) (w 0x5c00384471172 0x5e00d8003001a 0x1e3c16f807711e5 0x1c00c87f90042)) (q (w 0xa8429781e48033 0xe4441785e302e2 0x2632006c007001a 0x394025837908e2) (w 0x5c00c8007001a 0x113400840038006 0x26d408c40078346 0x2024444888b0412))) (q (q (w 0xa006c3810e42 0x9240014011848a 0x662f08002802f 0xa00dc10d0005) (w 0xb54001401f859e 0x8e08580028043 0xa014c5df0005 0x6c4001403585ae)) (q (w 0xee0dc80028073 0xa021c24b0005 0x6dc00140478596 0x12e49d80028093) (w 0xa026cbad0005 0x288c001405187da 0x17e126800280bb 0xa030c4110005)))))) (q (q (q (q (w 0x38140014065887a 0x1a6222800280cf 0xa035c44f0005 0x3874001406d92f6) (w 0x1de70a800280df 0xa03cce170005 0x27dc001407b83ae 0xf601e80028103)) (q (w 0xa047c6a50005 0xbcc001405380a6 0x24e1c680028123 0xa04ac1810005) (w 0xf1400140018002 0x2860ef8002813b 0xa051c1530005 0x25c001403f807e))) (q (q (w 0x29e1138002812f 0xa055cdf50005 0x21c0734003800a 0x59404740058ba2) (w 0x38b43fe40878562 0xf92057c8071002 0x115420c40b59b96 0xabc04740bb8142)) (q (w 0x21c01c820304da 0xe4001809c810f 0xc402883fa8007 0x24c1e980370066) (w 0x28c00c80338112 0x12c03987ba80a3 0x8c00d80fd00ee 0x384041812280e7)))) (q (q (q (w 0xf4c0188036817b 0x22404983fb0032 0x26434b40378146 0x14c03580aa8127) (w 0x21c5d381228133 0x1b420040878076 0x3161e0803480db 0x1ac0308053041e)) (q (w 0x21a405c886280c3 0x1cb205cc86510c2 0x31e3c7880f05de 0x31a057c0af1011) (w 0xa6c18140cd819e 0xce0518032819f 0x341648a990291 0xcc1d286410052))) (q (q (w 0x28c00c85e90d16 0x1b5448987ba801b 0x1c4116847a81a3 0x1aac0658123011a) (w 0x159c25840d387fa 0x34c47583cf041e 0x2841d28641008a 0xcc1fe86c10052)) (q (w 0x2ea022c0a30032 0xa400c802111e2 0x432083928043 0xcf401380cb0246) (w 0xa4010804508b6 0x641d28033001a 0xd8146 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136349039394862),(1,1121496924006006830),(2,113811735502894),(3,1085468127590965294),(6,136354878373934),(8,12282405043),(9,98967590600851),(10,80273610948624),(11,12148170899),(12,235),(13,1269899),(14,132503030833198),(15,12013887643),(17,1269907),(18,12618608887587164848150),(19,1035941169899167766),(20,253),(23,69823804979453883109933103),(26,103366039781530),(27,1035941725963763758),(28,11611234350),(29,11476754478),(30,131953677172782),(31,1117019713396113454),(32,75264524637596469849096238),(33,12282388627),(35,1548467),(36,11611234443),(37,10402971738),(38,100616455241875),(39,1941675),(40,126457730220078),(41,136901480046743),(42,1761304),(43,10334953487),(44,16174997528),(45,16107331696),(46,6936795525814429106327),(47,6936795525814429106322),(48,9187302800907989770286),(49,70730646877533365873598478),(50,1035946124077326383),(51,118209849516179),(52,1035928529676689455),(53,10067468334),(54,101167351808046),(55,136349844815992),(57,927826744383086699),(58,131953609637942),(59,10402971676),(60,131951798304880),(61,136905372786857),(62,9597706286),(64,968375087236604039),(65,9597673518),(67,1121496924006072366),(68,13892706350),(69,927820147581829167),(70,491576),(71,136901547188390),(72,8892154900677513232430),(73,846820507706544108997773549590),(74,1117019162834567214),(75,127007955714094),(76,1121496924542779438),(77,61147023404446352143336129904047947810),(78,94018043166766),(79,76171514199756066751185077),(80,1085493966248714286),(81,1761326),(82,136347495309359),(83,136901480063111),(84,1548344),(85,100617327558790),(87,109416420787291612588195882),(88,14161666199),(89,14430101639),(90,76171182126845789058220074),(92,9298240005718479159338),(94,100615649812526),(95,109412398870107956376723535),(96,100617260679303),(97,37783101309053563033591825),(98,97867944640560),(99,1441290431437914160),(100,100617260679225),(102,138550679355440),(103,175925551824921),(104,59487699464736922941380489407607218263),(106,9187564043226314096687),(111,1540367417841598486),(117,75264266387686887511220371),(119,16106618927),(125,69521204589668203077492890),(137,8486322022506594091054),(139,579425458335458254081504100399),(144,1135035756072116315),(148,8486430115488411803690),(150,91819019944070),(151,94018043199622),(152,98416089710726),(155,9187564043226314358990),(156,95117554827398),(164,138555110064156),(182,100616522227758),(183,127005875298350),(184,76171514199764864320848078),(186,76171219020307545581469743),(187,1035920284480225327),(189,1693489807722471452),(198,1441182120482643985),(212,644071375254192175),(226,1053936882281431087),(231,8634116675671562698895),(236,623997044324487282064853745711),(241,8634112154470621503504),(243,1121528813870096557),(246,72544035498868365467181078),(255,97318255845422),(257,94019452526638),(258,765703205647949870),(261,96768164479022),(262,93469629595694),(270,126450682765367),(276,97318323159087),(278,100953940049993599566864398),(284,7583703064),(289,623997044324473762466791555222),(301,68727597654045),(309,7018293141066930305647749385347098),(310,98967590625448),(311,968387733029568659),(322,8389107728),(325,9187564034978970435768),(336,491568),(340,76171477306278366437564558),(352,127005002620974),(356,76171182108818190906515543),(360,66523607801873),(361,118211393020039),(370,12618694462033774731286),(378,30239724085265),(383,175929981108279),(390,136351656583228),(393,9187564043223227007144),(396,58830852251686),(399,138555109113913),(412,1450040),(417,1085462629361762350),(418,623997044324487282064853655598),(419,1121528812326428718),(435,138555176919241),(442,7583760431),(444,136903627784342),(448,413),(459,8634112167667311665194),(460,75264524642109966758838415),(462,1135044011470020809),(466,14362787926),(469,792727003308638254),(470,1135039612953878729),(474,101716705247279),(476,103915459821614),(480,1548336),(492,657603620183785518),(494,69823804979453883109654575),(505,80273945772048),(509,113809789468718),(510,428),(514,9187564044321865908271),(515,828762948696596526),(516,96767157788718),(517,30790016974870),(519,99515601379374),(521,1040432130646196270),(522,9187564043226314358960),(523,70730646913613842086936622),(526,420),(528,416),(539,104580717400733504317603866),(541,8523413693231168536710),(544,1085468126920122414),(547,424),(556,8486326530504804917295),(564,96768433111086),(571,1053939631060500527),(573,138552290164797),(578,1630431714076123171),(589,4612194984015327363119),(595,3948067150369521066031),(603,1917155),(637,50583642497050),(642,26391433527334),(649,136903090692231),(652,463901001410535438),(653,9150666051479267508390),(680,66527433523256),(681,3758481425),(682,15975704609030874193934),(683,9187514494833112236232),(698,4169428079254035374094),(699,1441290435330244655),(732,458800),(744,117661637206151),(749,111834272426525270594928690),(756,432),(758,4026982425),(766,12618036867212570648598),(771,8389001245),(797,12214280208),(800,16644489273),(804,824241204979908742),(815,3547439),(822,3449143),(825,3547447),(836,126458401448087),(837,3547457),(843,1035908187906162790),(845,1080944184179867760),(853,3514703),(854,113809789468807),(864,3514711),(870,3514715),(874,1053922586415644778),(876,1121528812863619241),(888,3416427),(889,1441220607818981405),(903,3449203),(917,76171514195260714266558664),(918,21475328048),(921,563016479982092317),(949,80273610948632),(983,819735405792378934),(989,927821796849270862),(1000,100954161410922484752572430),(1011,76171514195260712118837398),(1103,1044962122311327951),(1113,72846414743953479778762928),(1116,3481959),(1135,6040264759),(1138,118209782169742),(1149,963850593868234838),(1150,819733752497750062),(1156,1134987379708313724),(1191,138553900974141),(1206,138554169442365),(1217,127007553347719),(1221,1053956125546889354),(1222,9298280541963484332243),(1243,968374534997622918),(1267,3481963),(1272,1121528813870252205),(1274,132505044328583),(1278,118210855911559),(1285,16106528815),(1308,16644513965),(1324,1121528813870244013),(1326,64685353579615713494220947),(1329,1558295504688332826),(1336,118210788769938),(1356,175930249510941),(1365,1085494518957400233),(1378,132505044336775),(1380,8486475169637500305608),(1385,15906570445),(1392,8560329705974331457736),(1412,75264524642109967228846280),(1480,27203930336646697224339496),(1486,1135044011470029001),(1491,100616790794378),(1495,138554908508349),(1509,114363102224523),(1526,9150666051479267893455),(1551,134702389682322),(1569,1040455773166624934),(1588,16443482301),(1592,100615448510550),(1593,117659959222411),(1598,9298244509316563935374),(1599,1121528813870399654),(1616,1117010367546597430),(1619,623996742093032377855321178280),(1623,131955691233486),(1639,136903627759817),(1647,131955556991122),(1651,103916131229846),(1677,100615649910926),(1700,12618117932005862875158),(1710,1135044010865787060),(1774,72846414748457629229113520),(1778,1040432681274458250),(1780,113809789468811),(1814,13355924651156800397354)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521491 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1eec34b85750d35 0x86038808307e6 0xce0518c7300d5 0x9410780cf0199) (w 0x48c1ec80cb0812 0x1a2c1fe86c1074a 0xcc05180370bd2 0xe940198021008b)) (q (w 0x8601480370146 0x2d42f685fd129d 0x66c01280af0172 0x1b0409181130196) (w 0xe9422389e707fa 0x8e439640338146 0x2d62f4868b0bda 0x253c23d80bf0fa1))) (q (q (w 0x2d605a80748173 0x1c403182c90172 0x84005805b0066 0x279c1fe86ab0052) (w 0xe9401b8019088e 0xbdc02f40218146 0xa40224033813a 0x20c2078032808b)) (q (w 0xa401080a1008a 0x21a42a38b908067 0xe5c119815503a2 0x102c13f85b91c5a) (w 0xa6c4b6894f08f6 0x2bc231845f0bda 0x32c0cd8027004a 0x1b041d281230226)))) (q (q (q (w 0x279c2f4867307fa 0x1dd2013c0a3088e 0x312022c47b0bda 0x4c10781ff002e) (w 0x4e05083470082 0xf3c116804511f9 0x2c01380710026 0x1aac01080290066)) (q (w 0x34051803707fa 0xddc090400d8032 0x2a62009c4fb14c6 0x5e434879911be) (w 0xff436680450026 0xa4010c5e90d16 0x1b3407e83a5086e 0x64006805107fa))) (q (q (w 0x5b4096400d8146 0xa841078ca6804f 0x80c026403385b2 0xec5d3809d0246) (w 0x8e201bc00d017a 0xb64046872d0556 0x17a4345803d006a 0xee01b8095001a)) (q (w 0x1ac03e82890419 0x2f401b803b0156 0xce4105403b801a 0x2742038083052a) (w 0x6c0118027003e 0x106006803b003f 0x6c0518005082d 0x1bc06888fa800b))))) (q (q (q (q (w 0x832022c0230036 0x22e400280450106 0xf40518019088e 0x6c01180270082) (w 0xd201dc00d0076 0x110401480190066 0xce006803b006e 0xcc00880070155)) (q (w 0x1e01d800d017a 0x23ea008c00d003e 0x244060804b04d6 0x141fe86cd0022) (w 0x6c0118019004e 0x3401d800701fa 0xa5403640078146 0xd416c808d00c2))) (q (q (w 0x460068007010e 0x4400380990019 0x31c2008c00d017a 0x7e06580e10126) (w 0x2ac2dc80830409 0xff4360801f0526 0x1b40018027052a 0x4400d8023000a)) (q (w 0xe00680070032 0x1640582ff1119 0x20043a782230e65 0x2b41d54007901e) (w 0xe64584824300ba 0x79c00e834306ce 0xd1403d831313e2 0xc00c8029096e)))) (q (q (q (w 0xc01c803e801b 0x7e0a1803e8023 0x2241fd83b900b9 0x1a0c1868004804f) (w 0x9ec00340058702 0x16c09186410002 0xd402f805d0462 0x146c0a5800505b2)) (q (w 0x6425b841d0cda 0x25c0148149027a 0x7c00180110146 0xb0409c40058006) (w 0x8c00d80030072 0xc002803f000f 0x175c63484b0800b 0x237a008ccaf08ea))) (q (q (w 0x175c065827f05ca 0xacc0088baf14ba 0xee403a807d0272 0x10ec0a582d9008e) (w 0x19b41fe86c1096e 0xb040138019083a 0xe400380050052 0x28c04b8143027a)) (q (w 0x9ec3a740118006 0x1e1a00fc2f90446 0x5c14d84850136 0x11ec00f80c70b72) (w 0x8c402d80b512da 0x19b4008803500be 0x52c341870113ce 0x10ec1c08447083a)))))) (q (q (q (q (q (w 0x16f42678019096e 0x9c16080050052 0x25c0a18039000e 0x1542002c0030146) (w 0x2b8413d84eb1942 0x190405480350462 0xa42f48673075a 0x50c0138019096e)) (q (w 0x11a40a583430002 0x28c04b8039003a 0x25c0a18007001a 0x600280a30006) (w 0x104c00c8089039d 0x5bc05180970072 0x1e1a000c0030002 0xe43488911a92))) (q (q (w 0x310c44f8191005d 0x5dc09f8d5c800b 0x1742003c08f080a 0xbbc24d400d85a6) (w 0x1e0c37987668023 0x762bb829b0f0e 0x7e09781310069 0x3aa013c0191315)) (q (w 0x37a44db80650032 0xbe289800101ca 0x19041ee837503d9 0x37a400c80cb096e) (w 0xde06a80008067 0x1d543ae84a70ebd 0xe60578129042a 0xee01481750875)))) (q (q (q (w 0x2c07189fd14e1 0xfe6738034807b 0x2f2c13683e1013d 0x307c28780350092) (w 0xa5416c85d70bb2 0x78c10a85530542 0xf741918689022e 0x10606e8001096e)) (q (w 0x11663e834d004d 0x11e11481e10069 0x5400f82150781 0x11dc2c2401f8002) (w 0xc40134049809e 0xc60458122804f 0x17a4066868b0039 0x125c008404f9416))) (q (q (w 0x14602780008023 0x154c04682850ec9 0xa2c02ec29500b7 0x2e742ab8ac907d2) (w 0x11c4028817518fe 0xa40008019096e 0x17e320805a80a3 0x146014800100a2)) (q (w 0x76505801d018d 0x85406385190439 0x17a4345805b0c76 0xee01d801c80c3) (w 0x1c4345802900c2 0x14407481230bd2 0x1460008019096e 0xc600780dd0061))))) (q (q (q (q (w 0x16c0f8829b018d 0x1b0403080250072 0x1bc42f4868b07fa 0xec012c3a50842) (w 0x22c09180290196 0x3c01885e90d16 0x400c84b700a2 0x26341ce80fa8073)) (q (w 0x394238837919be 0x155415580a48077 0xa401d85e900b6 0x394472803100e2) (w 0xb443bb403180aa 0xd201dc8590eae 0x1c40cd812300a6 0x23c0a581f90a0a))) (q (q (w 0x16e432f82d9052a 0xd650585e901de 0x5c4003c05d000d 0x14600084b7006a) (w 0x8543a382ab0ec5 0x1c840bd805b0c0e 0x16c029c31f0702 0xa402880558076)) (q (w 0x400c80390062 0x1144020804e8063 0x2c400c800108e2 0xaa401940398062) (w 0x37a403f80290072 0x12dc0008005003e 0x7a019c0310032 0xc401980e91bd2)))) (q (q (q (w 0x12402385848067 0xf7c569872b0db2 0x333c1378403016e 0x17c007847106f2) (w 0x406e80050052 0xcc0188019096e 0x1140d4894e800b 0x18ec10a80c70542)) (q (w 0x400e805b03b2 0xcc0078031096e 0x642f4868b0052 0xa4000805f000a) (w 0x28e41da8ddc800b 0x1a403383df17da 0xbc6f4864904de 0xbe25b800101ca))) (q (q (w 0x105452c8aab0451 0xa425b8035000e 0xc01d40078002 0x1b0450581490c0e) (w 0xf9c1e5400387fa 0x32c06f80030646 0x1b0400f8de900fe 0x1c01d802907fa)) (q (w 0x640188005005e 0x71401f40038002 0x11640b58a390572 0x346c06d804d051e) (w 0x1c001800f0086 0x640188005005e 0x1601e80038002 0x4dc03080570049))))))) (q (q (q (q (w 0x1ab2003c4b7009e 0xa40038085004e 0xc00480010032 0xa402f4005800a) (w 0x172002c0050002 0x48c015808f0052 0xa402a400781c2 0x48c016800b14e2)) (q (w 0xc002800701c2 0x1cc48440038002 0x1641d240058daa 0x8540668021031a) (w 0xa402d801d0c76 0x6407e85e90d16 0x154a003c0030002 0x2609680150192))) (q (q (w 0x242403c84970185 0x1dc36a87bb002a 0x2e011801b0096 0x8c00d8de50fcd) (w 0x2c070805d0006 0x12005c0010006 0xc01480230036 0x5cc63f40058032)) (q (w 0x215418c8852801f 0x218c18c8860803b 0x13ac2ed801d0026 0xa3c6ae814b0462) (w 0x1c3c14a808f0102 0xff420e805b0d9a 0x3c07e80a701c2 0x1c014800b000a)))) (q (q (q (w 0x400c84b70006 0x1e0988008800b 0xc011801b0002 0x204029803a8013) (w 0x2402f805b052a 0x4002802900be 0xbd400a40058006 0x8c00d876b0f5e)) (q (w 0x2600680088017 0x1b54484801100f1 0x13c289804b00ee 0x8c00d80010032) (w 0x3600180050052 0x1a2c0668a63002d 0xff42f4820f0d9a 0x2cc4598371074a))) (q (q (w 0x2c01b89f5158a 0xc01480fd0002 0x6425b8005001a 0x2c28980068017) (w 0x14011801b0002 0x2402740078006 0x601480050002 0xf9c04289830551)) (q (w 0x242412d806e8013 0x64004804b00ee 0xc011801b0002 0x38029000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h112 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have good : Claims4 f s2521491 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4040 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1161,Z2086,Z3220⟩,⟨⟨Z342,Z4154,Z342,Z342⟩,(R (R Z1367 u31 31) u59 59),Z2294,Z3613⟩,⟨Z626,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2673,Z3826⟩,⟨(R u18 Z972 18),Z1875,(R (R Z2906 u119 119) u128 128),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1200 32),(R u98 Z2154 98),Z3328⟩,⟨(R u1 Z423 1),(R u32 Z1406 32),(R (R Z2380 u78 78) u109 109),Z3670⟩,⟨(R u79 Z761 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2707,Z3858⟩,⟨Z1032,(R u98 Z1936 98),(R u57 Z2969 57),(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z194,Z4107,Z194,Z194⟩,(R u57 Z1254 57),Z2188,Z3489⟩,⟨Z472,Z1464,(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨(R u82 Z909 82),Z1790,Z2755,Z3884⟩,⟨Z1070,Z1997,Z3086,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z244,(R Z4127 u109 109),Z244,Z244⟩,(R u82 Z1316 82),Z2231,Z3555⟩,⟨(R u79 Z555 79),(R u32 Z1504 32),(R (R Z2641 u119 119) u123 123),Z3789⟩,⟨Z940,(R u98 Z1826 98),Z2795,(R Z3914 u72 72)⟩,⟨(R u82 Z1113 82),Z2040,(R u127 (R u125 Z3165 125) 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1381,(R Z2301 u61 61),Z3617⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2681,Z3832⟩,⟨(R u18 Z985 18),(R Z1901 u97 97),(R Z2911 u128 128),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1229 u72 72) u96 96),(R u98 Z2163 98),Z3337⟩,⟨(R u65 Z440 65),(R u32 Z1412 32),(R u112 Z2472 112),Z3684⟩,⟨(R u18 (R u1 Z838 1) 18),Z1753,(R (R Z2722 u55 55) u61 61),Z3864⟩,⟨Z1043,(R u98 Z1948 98),Z2977,Z3981⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4112,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1267,(R Z2196 u59 59),Z3496⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3737⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1794 u97 97),Z2762,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1076,(R (R Z2008 u111 111) u119 119),(R Z3094 u59 59),Z4004⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4132 u109 109),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1328 82),Z2243,Z3572⟩,⟨(R Z562 u76 76),(R u32 Z1513 32),(R (R Z2646 u119 119) u123 123),Z3795⟩,⟨Z951,(R u98 Z1837 98),Z2805,(R Z3920 u76 76)⟩,⟨(R u82 Z1121 82),(R u112 Z2051 112),Z3195,(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4051,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1184 32),(R u34 Z2128 34),(R u63 Z3269 63)⟩,⟨⟨Z366,Z4167,Z366,Z366⟩,(R (R Z1392 u95 95) u123 123),Z2336,Z3633⟩,⟨Z689,(R u34 Z1719 34),Z2693,Z3839⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),(R u57 Z2932 57),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,Z2172,Z3395⟩,⟨(R u65 Z447 65),Z1429,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3697⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,(R u125 Z2734 125),Z3874⟩,⟨Z1051,Z1958,Z3003,Z3985⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4117,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3521⟩,⟨Z520,(R u125 Z1491 125),Z2597,Z3756⟩,⟨Z924,Z1799,Z2776,(R Z3902 u72 72)⟩,⟨(R u18 Z1087 18),Z2014,Z3117,Z4008⟩⟩,⟨⟨⟨Z300,Z4144,Z300,Z300⟩,Z1337,(R u112 Z2255 112),Z3578⟩,⟨Z575,Z1525,Z2654,Z3803⟩,⟨Z962,Z1852,Z2878,(R Z3924 u76 76)⟩,⟨Z1132,Z2065,(R Z3200 u61 61),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,Z2140,Z3318⟩,⟨Z406,(R u32 Z1399 32),Z2348,Z3641⟩,⟨(R Z697 u16 16),(R u98 Z1737 98),Z2697,Z3847⟩,⟨(R u82 Z1011 82),(R u34 Z1917 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z3951 u78 78) u109 109)⟩⟩,⟨⟨⟨Z158,Z4101,Z158,Z158⟩,(R u57 Z1245 57),Z2179,Z3451⟩,⟨Z455,(R (R Z1446 u76 76) u96 96),(R (R Z2538 u97 97) u121 121),Z3716⟩,⟨(R u82 Z902 82),Z1778,(R u125 Z2744 125),Z3880⟩,⟨Z1063,(R Z1983 u55 55),(R Z3015 u121 121),Z3993⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1299 18),(R (R Z2222 u111 111) u123 123),Z3538⟩,⟨Z532,Z1500,(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨Z935,(R u34 Z1810 34),Z2782,(R (R Z3908 u72 72) u109 109)⟩,⟨Z1100,Z2027,(R (R Z3122 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨Z307,Z4150,Z307,Z307⟩,Z1355,(R Z2273 u76 76),Z3594⟩,⟨(R Z590 u16 16),(R u32 Z1617 32),Z2665,Z3810⟩,⟨Z967,Z1867,(R Z2884 u55 55),(R (R Z3930 u76 76) u109 109)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u57 Z2076 57),(R u125 Z3210 125),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4042,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1167,Z2094,Z3222⟩,⟨⟨(R u79 Z343 79),Z4156,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1369,(R Z2297 u61 61),Z3614⟩,⟨Z627,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2678,Z3827⟩,⟨(R u18 Z974 18),Z1881,(R (R Z2907 u119 119) u128 128),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1202 32),(R u98 Z2157 98),Z3331⟩,⟨(R u1 Z424 1),(R u32 Z1407 32),(R u63 Z2394 63),Z3680⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1746,Z2710,Z3859⟩,⟨Z1037,(R u98 Z1937 98),(R u57 Z2971 57),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4108,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1256,(R Z2191 u59 59),Z3491⟩,⟨(R Z483 u2 2),(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨(R u82 Z910 82),Z1791,Z2756,Z3885⟩,⟨Z1071,(R (R Z2005 u111 111) u119 119),Z3091,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z249,(R Z4128 u109 109),Z249,Z249⟩,(R u82 Z1319 82),Z2232,Z3560⟩,⟨(R u79 Z556 79),Z1506,(R (R Z2642 u119 119) u123 123),Z3791⟩,⟨Z941,(R u98 Z1827 98),Z2801,(R Z3916 u72 72)⟩,⟨(R u82 Z1114 82),(R u112 Z2042 112),(R u125 (R (R Z3175 u109 109) u121 121) 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1180 u95 95) u119 119),Z2117,(R u63 Z3265 63)⟩,⟨⟨(R Z349 u72 72),Z4161,(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1388 u95 95),(R Z2302 u61 61),Z3619⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1668 1) 34),Z2682,Z3833⟩,⟨(R u18 Z986 18),(R (R Z1903 u97 97) u109 109),(R u57 Z2920 57),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4083 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1232 u72 72) u96 96),Z2166,Z3339⟩,⟨(R u65 Z441 65),(R u32 Z1413 32),(R u112 (R u80 Z2474 80) 112),Z3686⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,(R (R Z2724 u55 55) u61 61),Z3866⟩,⟨Z1044,(R u98 Z1949 98),Z2978,Z3982⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4113,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1273,Z2198,Z3498⟩,⟨Z512,(R u125 Z1480 125),(R u98 (R u82 Z2586 82) 98),Z3738⟩,⟨Z917,(R Z1795 u97 97),Z2767,(R Z3899 u72 72)⟩,⟨(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R Z3096 u59 59),Z4005⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4141,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R u82 Z1329 82),(R u112 Z2250 112),Z3574⟩,⟨Z568,(R u32 Z1514 32),Z2647,Z3799⟩,⟨Z952,(R u98 Z1838 98),Z2859,(R Z3921 u76 76)⟩,⟨Z1126,(R u112 Z2054 112),Z3197,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1187 32),(R u34 Z2131 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R Z377 u16 16),(R (R Z1393 u95 95) u123 123),Z2337,Z3635⟩,⟨(R Z692 u16 16),(R u34 (R Z1729 u2 2) 34),Z2694,Z3840⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1239 57),Z2174,Z3399⟩,⟨(R u65 Z449 65),(R (R Z1441 u76 76) u96 96),Z2488,Z3703⟩,⟨(R u82 (R u65 Z866 65) 82),Z1768,(R u125 Z2735 125),Z3875⟩,⟨Z1052,Z1971,Z3004,Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1290 18),(R Z2218 u111 111),Z3524⟩,⟨Z521,(R u125 Z1492 125),Z2604,Z3763⟩,⟨Z925,(R u34 Z1800 34),Z2778,(R Z3904 u72 72)⟩,⟨(R u18 Z1089 18),Z2017,(R (R Z3118 u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨Z303,Z4145,Z303,Z303⟩,Z1341,Z2257,Z3579⟩,⟨Z580,(R (R Z1547 u78 78) u96 96),Z2655,Z3805⟩,⟨Z963,Z1854,(R Z2880 u55 55),(R Z3926 u76 76)⟩,⟨Z1135,(R u57 Z2067 57),(R Z3201 u61 61),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4058,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1196 32),(R u98 Z2145 98),Z3319⟩,⟨(R u1 Z417 1),(R u32 Z1400 32),Z2349,Z3642⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1739 98),Z2699,Z3848⟩,⟨Z1023,(R u34 Z1922 34),Z2965,(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,Z1247,Z2181,Z3452⟩,⟨Z460,Z1447,(R (R Z2539 u97 97) u121 121),Z3718⟩,⟨(R u82 Z903 82),Z1779,(R u125 Z2746 125),Z3881⟩,⟨Z1064,(R Z1984 u55 55),(R Z3016 u121 121),Z3994⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1303 18),Z2223,Z3540⟩,⟨(R u79 Z550 79),(R u32 Z1501 32),(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨Z936,(R u34 Z1811 34),Z2783,(R Z3911 u72 72)⟩,⟨(R u82 Z1103 82),Z2030,(R Z3123 u128 128),Z4015⟩⟩,⟨⟨⟨Z310,Z4151,Z310,Z310⟩,(R (R Z1363 u31 31) u59 59),Z2277,Z3595⟩,⟨(R Z591 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2666,Z3813⟩,⟨Z969,Z1868,Z2897,(R Z3932 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2077,(R u125 Z3211 125),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4043,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1176 u95 95),(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3229 u128 128)⟩,⟨⟨(R u79 Z344 79),Z4157,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1370,(R Z2299 u61 61),Z3615⟩,⟨Z628,(R u32 (R Z1632 u16 16) 32),Z2679,Z3829⟩,⟨(R u18 Z981 18),Z1882,(R (R Z2909 u119 119) u128 128),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1212,(R u98 Z2158 98),Z3333⟩,⟨(R u1 Z426 1),Z1410,(R u63 Z2396 63),Z3682⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,Z2719,Z3860⟩,⟨Z1038,(R u98 Z1942 98),(R u57 Z2972 57),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4109,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1262,(R Z2193 u59 59),Z3493⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨(R u82 Z912 82),Z1792,Z2757,Z3886⟩,⟨Z1072,(R Z2006 u111 111),(R Z3092 u59 59),Z4002⟩⟩,⟨⟨⟨Z261,(R Z4129 u109 109),Z261,Z261⟩,(R u82 Z1323 82),Z2233,Z3561⟩,⟨(R u79 Z557 79),Z1510,(R Z2644 u123 123),Z3792⟩,⟨Z948,(R u98 Z1828 98),Z2802,(R Z3917 u72 72)⟩,⟨(R u82 Z1115 82),Z2043,Z3177,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),(R u63 Z3266 63)⟩,⟨⟨Z357,Z4163,Z357,Z357⟩,(R (R Z1389 u95 95) u123 123),Z2329,Z3620⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),Z2690,Z3835⟩,⟨(R u82 Z997 82),(R (R Z1904 u97 97) u109 109),(R u57 Z2921 57),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1233 u72 72) u96 96),Z2170,Z3341⟩,⟨(R u65 Z443 65),Z1414,(R u112 (R u80 Z2476 80) 112),Z3688⟩,⟨(R u82 (R u65 Z859 65) 82),Z1764,(R (R Z2726 u55 55) u61 61),Z3868⟩,⟨Z1046,(R u98 Z1950 98),Z2981,Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4114 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1285 u121 121),Z2205,Z3500⟩,⟨Z515,(R u125 Z1482 125),(R u98 (R u82 Z2587 82) 98),Z3739⟩,⟨Z922,(R Z1796 u97 97),Z2768,(R Z3900 u72 72)⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3111,Z4006⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4142,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u82 Z1331 82),Z2252,Z3575⟩,⟨Z569,(R u32 Z1515 32),Z2652,Z3800⟩,⟨Z960,(R u98 Z1839 98),Z2871,(R Z3922 u76 76)⟩,⟨Z1129,(R Z2060 u72 72),(R Z3198 u61 61),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4054,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z1190 32),(R u34 Z2134 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R Z378 u16 16),Z1394,Z2338,Z3637⟩,⟨(R Z694 u16 16),(R u98 Z1735 98),Z2695,Z3841⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,Z1241,Z2175,Z3415⟩,⟨(R u65 Z450 65),(R (R Z1443 u76 76) u96 96),(R u57 Z2499 57),Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),Z1770,Z2736,Z3876⟩,⟨Z1053,(R Z1979 u55 55),Z3007,Z3989⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3528⟩,⟨Z522,(R u125 Z1493 125),Z2610,Z3765⟩,⟨Z926,(R u34 Z1801 34),Z2779,(R Z3906 u72 72)⟩,⟨(R u18 Z1094 18),Z2018,(R (R Z3119 u123 123) u128 128),Z4010⟩⟩,⟨⟨⟨Z304,Z4146,Z304,Z304⟩,Z1343,(R u112 Z2261 112),Z3589⟩,⟨(R Z586 u16 16),(R (R Z1549 u78 78) u96 96),Z2656,Z3806⟩,⟨Z964,Z1860,(R Z2881 u55 55),(R Z3928 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u57 Z2070 57),(R u125 Z3208 125),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1197 32),(R u98 Z2148 98),Z3325⟩,⟨(R u1 Z420 1),(R u32 Z1401 32),(R u112 Z2367 112),Z3644⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1740 98),Z2700,Z3849⟩,⟨Z1025,(R u34 Z1924 34),(R u57 Z2966 57),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z4104 u109 109),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u57 Z1248 57),Z2183,Z3458⟩,⟨Z469,Z1452,Z2541,Z3719⟩,⟨(R u82 Z906 82),Z1780,(R Z2749 u119 119),Z3882⟩,⟨Z1065,Z1985,Z3071,Z3995⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4125 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1306 18),Z2226,Z3542⟩,⟨(R u79 Z551 79),(R u32 Z1502 32),(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨Z937,(R u34 Z1813 34),Z2793,(R Z3912 u72 72)⟩,⟨(R u82 Z1107 82),(R Z2032 u48 48),(R u127 (R u125 Z3152 125) 127),Z4016⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4152,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1364 u31 31) u59 59),Z2281,Z3596⟩,⟨Z618,(R u32 (R Z1628 u31 31) 32),Z2670,Z3817⟩,⟨Z970,Z1872,Z2898,(R Z3933 u76 76)⟩,⟨Z1156,(R u57 Z2080 57),(R u125 Z3212 125),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4044,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3235 63)⟩,⟨⟨Z345,Z4158,Z345,Z345⟩,Z1375,(R Z2300 u61 61),Z3616⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2680,Z3830⟩,⟨(R u18 Z983 18),Z1894,(R (R Z2910 u119 119) u128 128),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,(R u98 Z2160 98),Z3335⟩,⟨(R u65 Z434 65),(R u32 Z1411 32),(R u63 Z2399 63),Z3683⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,(R (R Z2721 u55 55) u61 61),Z3861⟩,⟨Z1039,(R u98 Z1943 98),(R u57 Z2975 57),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4110,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1264,(R Z2195 u59 59),Z3495⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3735⟩,⟨(R u82 Z914 82),(R Z1793 u97 97),Z2761,(R (R Z3895 u72 72) u76 76)⟩,⟨Z1074,(R Z2007 u119 119),(R Z3093 u59 59),Z4003⟩⟩,⟨⟨⟨Z262,(R Z4131 u109 109),Z262,Z262⟩,(R u82 Z1325 82),Z2239,Z3564⟩,⟨Z558,(R u32 Z1512 32),(R (R Z2645 u119 119) u123 123),Z3794⟩,⟨Z950,(R u98 Z1836 98),Z2804,(R (R Z3918 u76 76) u78 78)⟩,⟨(R u82 Z1120 82),(R u112 Z2045 112),Z3194,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4049,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,(R u34 Z2125 34),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z363,Z4164,Z363,Z363⟩,(R (R Z1390 u95 95) u123 123),Z2335,Z3632⟩,⟨(R (R Z669 u78 78) u109 109),(R u34 Z1714 34),Z2691,Z3837⟩,⟨(R u82 Z998 82),Z1905,(R u57 Z2922 57),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1234 u72 72) u96 96),Z2171,Z3380⟩,⟨(R u65 Z446 65),Z1424,(R u112 (R u80 Z2479 80) 112),Z3690⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,(R u125 Z2731 125),Z3873⟩,⟨Z1048,Z1955,Z2991,Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1286 u121 121),Z2211,Z3517⟩,⟨Z516,Z1490,Z2594,Z3741⟩,⟨Z923,(R Z1798 u97 97),Z2769,(R Z3901 u72 72)⟩,⟨(R u18 Z1083 18),Z2011,Z3112,Z4007⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4143,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R u82 Z1332 82),(R u112 Z2254 112),Z3577⟩,⟨Z574,(R u32 Z1516 32),Z2653,Z3801⟩,⟨Z961,Z1850,Z2872,(R Z3923 u76 76)⟩,⟨Z1130,Z2064,(R Z3199 u61 61),Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4055 u109 109),Z88,Z88⟩,(R u32 Z1191 32),(R u34 Z2137 34),Z3317⟩,⟨(R Z379 u16 16),(R u32 Z1395 32),Z2339,Z3639⟩,⟨(R Z695 u16 16),(R u98 Z1736 98),Z2696,Z3842⟩,⟨(R u82 Z1010 82),(R u34 Z1916 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z146,Z4099,Z146,Z146⟩,(R u57 Z1242 57),Z2177,Z3434⟩,⟨(R u65 Z452 65),(R (R Z1445 u76 76) u96 96),Z2511,Z3708⟩,⟨(R u82 Z901 82),Z1777,(R u125 Z2743 125),Z3879⟩,⟨Z1057,(R Z1982 u55 55),(R Z3012 u121 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1297 18),(R (R Z2221 u111 111) u123 123),Z3536⟩,⟨Z528,(R Z1494 u95 95),(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨Z934,(R u34 Z1802 34),Z2781,(R Z3907 u72 72)⟩,⟨(R u18 Z1095 18),Z2021,(R (R Z3120 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨Z306,Z4149,Z306,Z306⟩,Z1349,(R u112 Z2266 112),Z3591⟩,⟨(R Z588 u16 16),(R (R Z1552 u78 78) u96 96),Z2664,Z3809⟩,⟨Z966,Z1866,(R Z2883 u55 55),(R Z3929 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u57 Z2074 57),(R u125 Z3209 125),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1199 32),(R u98 Z2151 98),Z3327⟩,⟨(R u1 Z421 1),Z1404,(R u112 Z2369 112),Z3665⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1742 98),Z2706,Z3854⟩,⟨Z1027,(R u98 Z1932 98),(R u57 Z2968 57),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4106,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u57 Z1251 57),Z2185,Z3488⟩,⟨Z471,Z1455,(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨(R u82 Z907 82),Z1789,Z2753,Z3883⟩,⟨Z1069,Z1991,Z3085,Z3996⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4126 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1311,Z2227,Z3543⟩,⟨Z554,(R u32 Z1503 32),Z2630,Z3787⟩,⟨Z938,(R u34 Z1815 34),Z2794,(R Z3913 u72 72)⟩,⟨(R u82 Z1109 82),(R u112 Z2039 112),(R u127 (R u125 Z3154 125) 127),Z4017⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4153,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1366 u31 31) u59 59),Z2289,Z3602⟩,⟨Z625,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2671,Z3823⟩,⟨(R u18 Z971 18),Z1874,Z2904,(R Z3934 u76 76)⟩,⟨Z1158,(R u57 Z2083 57),(R u125 Z3213 125),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
