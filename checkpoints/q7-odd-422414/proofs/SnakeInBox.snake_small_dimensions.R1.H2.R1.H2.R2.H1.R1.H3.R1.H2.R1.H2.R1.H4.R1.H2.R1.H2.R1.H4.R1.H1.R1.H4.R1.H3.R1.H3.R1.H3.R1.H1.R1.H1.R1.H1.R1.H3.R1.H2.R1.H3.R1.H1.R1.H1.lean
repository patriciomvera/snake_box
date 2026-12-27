import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2260841 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10469818396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 14295916691) (lf 16712114393)) (node (node (lf 81605370723237347941498886) (lf 15369420854) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 16443187381) (lf 136904298930389) (lf 3522845)) (node (node (lf 31337759301653) (lf 136355146301546) (lf 31337759301653) (lf 31337759301653)) (lf 581699) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 1876141) (lf 6241787981) (lf 130307900154029) (lf 3187075))) (node (node (node (lf 10134610055) (lf 835614) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 16443449557) (lf 14020102025498287898684)) (node (node (lf 14026940559) (lf 16912449594) (lf 14026940559) (lf 14026940559)) (lf 31339772813337) (lf 14765670602) (lf 3260715)) (node (lf 10404224881745549475850) (lf 56630687899719) (lf 1612345848116297766) (lf 3408225)) (node (lf 819747502366670982) (lf 44535523106831) (lf 13577380161132188794928) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 15033720928) (lf 2885804043) (lf 2885804043)) (lf 132503030849681) (lf 12617996332616565440534) (lf 8658034785)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (lf 16711622825) (lf 16980386013) (lf 3473719)) (node (lf 1288046537603203086) (lf 5973352521) (lf 1117024664621449384) (lf 3391851)) (node (lf 15637881001) (lf 53331750412361) (lf 203416228479026) (lf 136349106503696))) (node (node (node (lf 918820095555379338) (lf 113261375242286) (lf 918820095555379338) (lf 918820095555379338)) (lf 3691405331) (lf 66526963769429) (lf 3326217)) (node (node (lf 47830433718279) (lf 138553498501216) (lf 47830433718279) (lf 47830433718279)) (lf 68723570860061) (lf 53332690051161) (lf 3178821)) (node (lf 319523) (lf 58829174300683) (lf 68727060930667) (lf 3359091)) (node (lf 129204361715851) (lf 114912858284177) (lf 1761463) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 5973385299) (lf 136905641238745)) (node (node (lf 113811198697611) (lf 136351656640566) (lf 113811198697611) (lf 113811198697611)) (lf 31339772796967) (lf 123709622395033) (lf 3473695)) (node (node (lf 10330573028832560988180) (lf 138555109113976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 630857) (lf 860261) (lf 3293523)) (node (lf 30239724216359) (lf 7315496973) (lf 8855504637150434525356) (lf 3416479))) (node (node (node (lf 13356032135) (lf 16912449566) (lf 13356032135) (lf 13356032135)) (lf 26941189365777) (lf 52232775721043) (lf 139104664395965)) (node (node (lf 1812127763) (lf 835651) (lf 1812127763) (lf 1812127763)) (lf 66524279136281) (lf 14094516378) (lf 3408175)) (node (lf 1286173) (lf 56630687883271) (lf 66528037642343) (lf 3539297)) (node (lf 3825541159) (lf 12322848423588720590862) (lf 132507057660081) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 1335398) (lf 5033517067) (lf 5033517067)) (lf 11879653521) (lf 14430134471) (lf 3195139)) (node (node (lf 15944596496403) (lf 15369683030) (lf 15944596496403) (lf 15944596496403)) (lf 33539064487963) (lf 16980353229) (lf 3211577)) (node (lf 1288081172555022350) (lf 14564270279) (lf 59930565173291) (lf 3539307)) (node (lf 32438747504683) (lf 62128917192781) (lf 8121131061) (lf 10200834072))) (node (node (node (lf 17043571204107) (lf 15369355310) (lf 17043571204107) (lf 17043571204107)) (lf 1482805) (lf 53332287234073) (lf 3375377)) (node (node (lf 30238650327047) (lf 15705350250) (lf 30238650327047) (lf 30238650327047)) (lf 11658900734476825231388) (lf 12986944728738600517712) (lf 3293509)) (node (lf 1368227) (lf 129206509478091) (lf 68726792478765) (lf 3539315)) (node (lf 1417261) (lf 132506252353741) (lf 70926621122649) (lf 10469228572)))) (node (node (node (node (lf 1105927) (lf 12214255646) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 7852466261) (lf 70926889558077)) (node (node (lf 1187857) (lf 14362001466) (lf 1187857) (lf 1187857)) (lf 1396146674501828646) (lf 8265118743802991411352) (lf 3195173)) (node (lf 1269787) (lf 1876169) (lf 1908965) (lf 3424599)) (node (lf 56628540203047) (lf 13758980237) (lf 62129722695761) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 52232775720983) (lf 139104597278908)) (node (node (lf 5570256915) (lf 16912449603) (lf 5570256915) (lf 5570256915)) (lf 11511308765289616048152) (lf 68725987057741) (lf 3522863)) (node (lf 10478164998020038606868) (lf 113812943986823) (lf 66527500754985) (lf 3359079)) (node (lf 7046897705) (lf 113813078204559) (lf 132506990543024) (lf 113259361976336))) (node (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (lf 8855234388183685070992) (lf 53332287348821) (lf 3326211)) (node (node (lf 954862087519248530) (lf 136353804124246) (lf 954862087519248530) (lf 954862087519248530)) (lf 1414163272303001626) (lf 139103322218701) (lf 3391803)) (node (lf 1286289) (lf 15638077641) (lf 1630361895557480490) (lf 3342701)) (node (lf 58827831894059) (lf 53331750363153) (lf 139104933028021) (lf 10201022488))) (node (node (node (lf 43432789811215) (lf 136351119769646) (lf 43432789811215) (lf 43432789811215)) (lf 4094107701) (lf 136903762043093) (lf 3424531)) (node (node (lf 84023517546404981246148614) (lf 16644874360) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16980091053) (lf 12987084341976316444752) (lf 3342663)) (node (lf 434221) (lf 129206509461643) (lf 110016382146554406048989228) (lf 3342709)) (node (lf 4094042157) (lf 8855378520966094717072) (lf 66528305946681) (lf 100066027552796)))) (node (node (node (node (lf 4764917767) (lf 14362001438) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 14564368595) (lf 68726792364093)) (node (node (lf 10035389090457605750796) (lf 835642) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12416639143) (lf 9150593986187708924056) (lf 3326245)) (node (lf 32437539397651) (lf 125358554317000) (lf 57731273482279) (lf 3244381)) (node (lf 100617059377319) (lf 15906480269) (lf 70926083956785) (lf 3473791))) (node (node (node (lf 1138699) (lf 13825761358) (lf 1138699) (lf 1138699)) (lf 11879702697) (lf 47834326425623) (lf 8658067577)) (node (node (lf 12013707411) (lf 15369617486) (lf 12013707411) (lf 12013707411)) (lf 16711622839) (lf 68725718491165) (lf 3309875)) (node (lf 14832345229) (lf 1646665) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 15637749927) (lf 113813011087502) (lf 6644457523) (lf 15369109520))) (node (node (node (lf 15944059559947) (lf 16912769148) (lf 15944059559947) (lf 15944059559947)) (lf 3959857203) (lf 66526963769431) (lf 3482023)) (node (node (lf 47830433718291) (lf 15033221216) (lf 47830433718291) (lf 47830433718291)) (lf 33539064504349) (lf 6376054863) (lf 3522875)) (node (lf 15100747921) (lf 15638012041) (lf 1062978719843958954) (lf 3457393)) (node (lf 90068884478223274941366282) (lf 132505178595533) (lf 1117027413064843444) (lf 123155503644696))) (node (node (node (lf 25840603750407) (lf 113261912113206) (lf 25840603750407) (lf 25840603750407)) (lf 12685058227) (lf 123709622509721) (lf 3244315)) (node (node (lf 819738705199775878) (lf 16107044966) (lf 819738705199775878) (lf 819738705199775878)) (lf 1548473) (lf 15101272273) (lf 3359055)) (node (lf 1417385) (lf 5436448843) (lf 132507057873101) (lf 3424633)) (node (lf 11879686315) (lf 5704933395) (lf 13872528070710125199416) (lf 117658213859356))))) (node (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 14430134419) (lf 16712114361)) (node (node (lf 113809185431691) (lf 12214648886) (lf 113809185431691) (lf 113809185431691)) (lf 12685058197) (lf 123709622493337) (lf 3359007)) (node (node (lf 31337759301641) (lf 138554169589866) (lf 31337759301641) (lf 31337759301641)) (lf 614467) (lf 15302680738) (lf 3539279)) (node (lf 1876149) (lf 7315529805) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 11208351879) (lf 15704342558) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 16443482325) (lf 14020088509751603462204)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279136309) (lf 120960373571738) (lf 3309867)) (node (lf 10537361555) (lf 56630687948871) (lf 1612345848116068390) (lf 3440993)) (node (lf 819750800901554310) (lf 12322848423588720623686) (lf 13577380161131920359472) (lf 9663922192))) (node (node (node (lf 5033287691) (lf 1876003) (lf 5033287691) (lf 5033287691)) (lf 11879686289) (lf 119311441748167) (lf 8657969249)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (lf 16711622809) (lf 15101304989) (lf 3506487)) (node (lf 10551960965571011592206) (lf 7047094345) (lf 1080992018976014504) (lf 3441003)) (node (lf 15637749897) (lf 62128917192783) (lf 2007157) (lf 138548129792016))) (node (node (node (lf 918828891648401546) (lf 117659421818926) (lf 918828891648401546) (lf 918828891648401546)) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3244301)) (node (node (lf 47832447000599) (lf 835685) (lf 47832447000599) (lf 47832447000599)) (lf 68723570810909) (lf 53332690051153) (lf 3195205)) (node (lf 352291) (lf 12175202411205714526218) (lf 62129722712141) (lf 3391859)) (node (lf 783720904639398026) (lf 132506252353743) (lf 16644751542) (lf 131951596797976)))) (node (node (node (node (lf 1335435) (lf 286750) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 6241820755) (lf 136905641107641)) (node (node (lf 113811198697607) (lf 138550679928886) (lf 113811198697607) (lf 113811198697607)) (lf 31339772796951) (lf 136904298930329) (lf 3490079)) (node (lf 10268893333) (lf 11953940565911115726914) (lf 893029) (lf 3342675)) (node (lf 56628003282983) (lf 14027432139) (lf 9298226494919463764140) (lf 3441021))) (node (node (node (lf 7305658333200028598407) (lf 11677319203) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688749) (lf 48934106587207) (lf 139104127525053)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 66524279119897) (lf 1810525) (lf 3440943)) (node (lf 33537051025429) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3162467)) (node (lf 7046766631) (lf 12322848423038629232654) (lf 132506789224625) (lf 100065222246416))) (node (node (node (lf 13624254603) (lf 15704342563) (lf 13624254603) (lf 13624254603)) (lf 16174686377) (lf 14430134423) (lf 3227907)) (node (node (lf 46731190542357) (lf 14362132566) (lf 46731190542357) (lf 46731190542357)) (lf 33539064422427) (lf 14832738461) (lf 3277113)) (node (lf 10551960965571011592206) (lf 15638012103) (lf 1630362445917470794) (lf 3178861)) (node (lf 58827026571307) (lf 53331750395921) (lf 8389566517) (lf 10939990040))) (node (node (node (lf 25839664226315) (lf 11677777966) (lf 25839664226315) (lf 25839664226315)) (lf 3825639475) (lf 66526963769369) (lf 3457297)) (node (node (lf 47830836371463) (lf 16107044965) (lf 47830836371463) (lf 47830836371463)) (lf 12685058205) (lf 12987084341976450695256) (lf 3342661)) (node (lf 1400995) (lf 15772262603) (lf 59930564993069) (lf 3178869)) (node (lf 3288703019) (lf 132506252353737) (lf 70926621122617) (lf 10469269532)))) (node (node (node (node (lf 1543626759) (lf 475166) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417102) (lf 5973385237) (lf 68727329366109)) (node (node (lf 10035244958226898321416) (lf 15033172026) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1396146674501828630) (lf 9150593986187843240088) (lf 3227941)) (node (lf 17044376608787) (lf 1745101) (lf 1941733) (lf 3473751)) (node (lf 56628003266567) (lf 14832771277) (lf 62129722695729) (lf 3383707))) (node (node (node (lf 756688309946753158) (lf 475171) (lf 756688309946753158) (lf 756688309946753158)) (lf 11216124826914660876304) (lf 48934106488855) (lf 139104060407996)) (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (lf 12416639157) (lf 53332555702301) (lf 3178801)) (node (lf 10478164998020038606860) (lf 118211393151111) (lf 66528037642313) (lf 3408231)) (node (lf 11879653543) (lf 114363102478534) (lf 132506722107568) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 16643981347) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 66526426882133) (lf 3350935)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 1414163272302936090) (lf 6510338135) (lf 3440955)) (node (lf 15100780689) (lf 14027399305) (lf 130307900137643) (lf 3285391)) (node (lf 58827026554891) (lf 62127843385361) (lf 136905641074869) (lf 10201096216))) (node (node (node (lf 43433863553039) (lf 138550143057966) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 119311441764505) (lf 3211543)) (node (node (lf 100615582834835) (lf 16912449637) (lf 100615582834835) (lf 100615582834835)) (lf 16980091037) (lf 123709890961617) (lf 3162443)) (node (lf 10773348927599370633250) (lf 15772246155) (lf 110016824868412175078228012) (lf 3252619)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 70926621024345) (lf 10469457948)))) (node (node (node (node (lf 4765048839) (lf 15033171998) (lf 4765048839) (lf 4765048839)) (lf 96218744414351) (lf 14832804051) (lf 14020102025498824900700)) (node (node (lf 10035389090457605750792) (lf 15704342586) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282290327) (lf 14832787659) (lf 3211559)) (node (lf 32437539397643) (lf 1630279) (lf 57731273252903) (lf 3342685)) (node (lf 100617059360903) (lf 1695823) (lf 13577380161132188991568) (lf 3506559))) (node (node (node (lf 1006739467) (lf 14362001443) (lf 1006739467) (lf 1006739467)) (lf 132503030849705) (lf 12617996333166656897094) (lf 8658067569)) (node (node (lf 14161191059) (lf 13825261646) (lf 14161191059) (lf 14161191059)) (lf 12416622745) (lf 12839492372788570325020) (lf 3359031)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 136905372803273) (lf 3309929)) (node (lf 12416589993) (lf 1712209) (lf 203417436569682) (lf 9664512016))) (node (node (node (lf 24740957921293) (lf 100067235512366) (lf 24740957921293) (lf 24740957921293)) (lf 3557187603) (lf 53332287348761) (lf 3514795)) (node (node (lf 17044108140551) (lf 128657893703776) (lf 17044108140551) (lf 17044108140551)) (lf 68723570860085) (lf 6376054815) (lf 3277117)) (node (lf 1843353) (lf 8560262142083443769480) (lf 129758144315562) (lf 3482023)) (node (lf 90068884532266470469812234) (lf 114912858316945) (lf 1135041811574325428) (lf 10201374744))) (node (node (node (lf 43432789794823) (lf 117659958689846) (lf 43432789794823) (lf 43432789794823)) (lf 12148170901) (lf 136903762043081) (lf 3375389)) (node (node (lf 963870386017198226) (lf 16643981414) (lf 963870386017198226) (lf 963870386017198226)) (lf 1548465) (lf 123709823844560) (lf 3408207)) (node (lf 1482921) (lf 6241755211) (lf 132507057873069) (lf 3449251)) (node (lf 12684992683) (lf 5839151123) (lf 13872528070710125068344) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 117661972979858) (lf 16712016089)) (node (node (lf 113809185431687) (lf 128655075131446) (lf 113809185431687) (lf 113809185431687)) (lf 16443220149) (lf 136903762026649) (lf 3408159)) (node (node (lf 48929945346057) (lf 136355548954736) (lf 48929945346057) (lf 48929945346057)) (lf 680003) (lf 1876069) (lf 3162451)) (node (lf 1026919682631073954) (lf 5436448781) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 13355835527) (lf 16107044894) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 9003002018649834406036) (lf 139104664527069)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 31339772715033) (lf 14765670554) (lf 3326251)) (node (lf 10537361547) (lf 47834057990151) (lf 1612345298024710182) (lf 3490145)) (node (lf 1384489) (lf 100948774286038799349235726) (lf 132507057856721) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 1876131) (lf 2885902347) (lf 2885902347)) (lf 16174686381) (lf 14564384979) (lf 3162371)) (node (node (lf 14161436819) (lf 123159664394326) (lf 14161436819) (lf 14161436819)) (lf 9150418326558640242840) (lf 16980353237) (lf 3522871)) (node (lf 1288081172555055126) (lf 7047159881) (lf 1117020815994978472) (lf 3457387)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 8389599349) (lf 85772107743256))) (node (node (node (lf 918828892453707914) (lf 123156980039726) (lf 918828892453707914) (lf 918828892453707914)) (lf 100067639189666) (lf 66526426865689) (lf 3244303)) (node (node (lf 30238650327059) (lf 1876070) (lf 30238650327059) (lf 30238650327059)) (lf 68723570745373) (lf 53332555800657) (lf 3227973)) (node (lf 417827) (lf 12175328511995280900106) (lf 62129722712109) (lf 3424627)) (node (lf 1053937981860438178) (lf 123709085573265) (lf 2039929) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 1335326) (lf 1335443) (lf 1335443)) (lf 26941189316623) (lf 7852433491) (lf 1121530463204868280)) (node (node (lf 783705509597364358) (lf 548922) (lf 783705509597364358) (lf 783705509597364358)) (lf 31339772698647) (lf 136903761928345) (lf 3522847)) (node (lf 10268893321) (lf 1679561) (lf 958565) (lf 3359063)) (node (lf 56628540153895) (lf 14832738507) (lf 9298240007367613317292) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 11678277678) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688721) (lf 48934106587159) (lf 139104597410012)) (node (node (lf 5570224147) (lf 16107044931) (lf 5570224147) (lf 5570224147)) (lf 66524279021593) (lf 68725987057749) (lf 3457327)) (node (lf 10478020865789331144716) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3309923)) (node (lf 3825606697) (lf 114912858300615) (lf 132506990739664) (lf 9664151568))) (node (node (node (lf 10403045515) (lf 15704809578) (lf 10403045515) (lf 10403045515)) (lf 132503030800529) (lf 972895731106496662) (lf 3260675)) (node (node (lf 86321931657363) (lf 128657222615126) (lf 86321931657363) (lf 86321931657363)) (lf 32439015923739) (lf 16980353181) (lf 3326265)) (node (lf 10537345169) (lf 13490512009) (lf 1630362445917470762) (lf 3244397)) (node (lf 58827831877675) (lf 62127843418129) (lf 112434676557187076642734132) (lf 95667712540696))) (node (node (node (lf 17043571204103) (lf 128654538260526) (lf 17043571204103) (lf 17043571204103)) (lf 4094074931) (lf 66526426767385) (lf 3490065)) (node (node (lf 47832447049751) (lf 16108003440) (lf 47832447049751) (lf 47832447049751)) (lf 16980091061) (lf 12987084341976450695248) (lf 3162439)) (node (lf 1466531) (lf 15772278987) (lf 68727060930637) (lf 3277173)) (node (lf 4094009387) (lf 132506252353681) (lf 66528306077785) (lf 10940022812)))) (node (node (node (node (lf 2617368583) (lf 548894) (lf 2617368583) (lf 2617368583)) (lf 1360113478899384334) (lf 7852499029) (lf 68727329366077)) (node (node (lf 10035389073414974177288) (lf 827450) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1396146674501730326) (lf 9150562459341049888920) (lf 3260709)) (node (lf 17044376608779) (lf 1876173) (lf 2007269) (lf 3490135)) (node (lf 56628540137479) (lf 15906513101) (lf 70926084153425) (lf 3408255))) (node (node (node (lf 900803498022609030) (lf 1335354) (lf 900803498022609030) (lf 900803498022609030)) (lf 11879702701) (lf 52232641470535) (lf 1056863)) (node (node (lf 82814444134824463330082835) (lf 123159127523406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12416639145) (lf 68725987057693) (lf 3244337)) (node (lf 12684861595) (lf 113263121064070) (lf 66528037642281) (lf 3424615)) (node (lf 12416524455) (lf 114363102478478) (lf 1085497268139327664) (lf 123154966773776))) (node (node (node (lf 13624369291) (lf 16644333688) (lf 13624369291) (lf 13624369291)) (lf 32439284441139) (lf 48934106603545) (lf 3416479)) (node (node (lf 17044108140563) (lf 15033213024) (lf 17044108140563) (lf 17044108140563)) (lf 1414162721943142426) (lf 6510338127) (lf 3473723)) (node (lf 1843357) (lf 15638143177) (lf 129758144512202) (lf 3375473)) (node (lf 58827831861259) (lf 62128917192721) (lf 139104664330421) (lf 113259898847256))) (node (node (node (lf 25840603750411) (lf 12214288438) (lf 25840603750411) (lf 25840603750411)) (lf 7852236853) (lf 123709622509769) (lf 3293463)) (node (node (lf 118207768879251) (lf 16913309820) (lf 118207768879251) (lf 118207768879251)) (lf 1135011022027194524) (lf 15101305049) (lf 3244363)) (node (lf 1384611) (lf 1053955576194228362) (lf 110016824881924623227781164) (lf 3375481)) (node (lf 7315365933) (lf 1728595) (lf 70926621024313) (lf 10469531676)))) (node (node (node (node (lf 9597689991) (lf 827422) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 16443416787) (lf 14020102025498824900668)) (node (node (lf 9731956877) (lf 16107044922) (lf 9731956877) (lf 9731956877)) (lf 828762948696850582) (lf 14832722075) (lf 3309863)) (node (lf 32437673615379) (lf 56630151028807) (lf 56631493189671) (lf 3318163)) (node (lf 819750800968704162) (lf 44535523139655) (lf 13577380161132188991536) (lf 3539327))) (node (node (node (lf 2885787659) (lf 14362632278) (lf 2885787659) (lf 2885787659)) (lf 11879702673) (lf 12617996333166656897046) (lf 8658067553)) (node (node (lf 10403111059) (lf 128656685744206) (lf 10403111059) (lf 10403111059)) (lf 16711622837) (lf 15101305045) (lf 3408183)) (node (lf 17044242358287) (lf 5973286983) (lf 136905372803241) (lf 3342697)) (node (lf 15637815465) (lf 53331750412365) (lf 203417436569650) (lf 128652524994576))) (node (node (node (lf 42333143965709) (lf 11677417518) (lf 42333143965709) (lf 42333143965709)) (lf 32439284424723) (lf 66526426882121) (lf 3547567)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 33539064438813) (lf 6375989279) (lf 3350935)) (node (lf 1843345) (lf 1663051) (lf 129207784521898) (lf 3506545)) (node (lf 96218878664843) (lf 123709085573321) (lf 2040023) (lf 15369175064))) (node (node (node (lf 43433863667727) (lf 123157516910646) (lf 43433863667727) (lf 43433863667727)) (lf 16443154611) (lf 119311441666201) (lf 3391773)) (node (node (lf 963870386017198214) (lf 16912449638) (lf 963870386017198214) (lf 963870386017198214)) (lf 1515697) (lf 1859683) (lf 3440975)) (node (lf 1876137) (lf 7315497035) (lf 139104127639757) (lf 3473785)) (node (lf 15906218155) (lf 12470386349580669698066) (lf 13872528070709319761976) (lf 10469810204))))) (node (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 1744981) (lf 16712016057)) (node (node (lf 113811198713999) (lf 131953610063926) (lf 113811198713999) (lf 113811198713999)) (lf 1499191) (lf 136904298930377) (lf 3440927)) (node (node (lf 48932092846103) (lf 138554572243056) (lf 48932092846103) (lf 48932092846103)) (lf 811075) (lf 827491) (lf 3277139)) (node (lf 1368103) (lf 7315628109) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 11208417415) (lf 16643981342) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 1761367) (lf 139104664527037)) (node (node (lf 1543675923) (lf 1876035) (lf 1543675923) (lf 1543675923)) (lf 66524279136297) (lf 14765605018) (lf 3359023)) (node (lf 85772310036618) (lf 56630151012359) (lf 1908841) (lf 3514795)) (node (lf 3288670247) (lf 12322848423588720623630) (lf 132507057856689) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 835619) (lf 5033385995) (lf 5033385995)) (lf 132503030833297) (lf 14564384967) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 14362124374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064487979) (lf 14832803997) (lf 3178809)) (node (lf 1288081172555055118) (lf 14027399367) (lf 1925227) (lf 3506539)) (node (lf 1400875) (lf 62127843434513) (lf 8121131093) (lf 10200793112))) (node (node (node (lf 1171471) (lf 11677769774) (lf 1171471) (lf 1171471)) (lf 98968060313746) (lf 66526963769417) (lf 3326223)) (node (node (lf 47830836371475) (lf 15704342629) (lf 47830836371475) (lf 47830836371475)) (lf 11658900734477227950124) (lf 106390194929471084095537232) (lf 3260741)) (node (lf 811043) (lf 13893214411) (lf 68726792478797) (lf 3473779)) (node (lf 1053936882281627786) (lf 132505178595473) (lf 70926621122665) (lf 138548666662936)))) (node (node (node (node (lf 89070240874630) (lf 11677319198) (lf 89070240874630) (lf 89070240874630)) (lf 25841409253391) (lf 6241853525) (lf 2072701)) (node (node (lf 927820697673220230) (lf 13825065018) (lf 927820697673220230) (lf 927820697673220230)) (lf 30239992635415) (lf 9150593986187843240136) (lf 3178789)) (node (lf 7969822186296669536392) (lf 1745097) (lf 1876195) (lf 3408215)) (node (lf 30239724199943) (lf 15906480331) (lf 1974385) (lf 3539325))) (node (node (node (lf 9740205152083657170950) (lf 12214255651) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62125695672337) (lf 52232775721031) (lf 139104597409980)) (node (node (lf 3422773267) (lf 16643981379) (lf 3422773267) (lf 3422773267)) (lf 11511025036863824265240) (lf 53332555767837) (lf 3506479)) (node (lf 10478164980977407000588) (lf 118211393167559) (lf 66527500755017) (lf 3342691)) (node (lf 7046832169) (lf 114912858300559) (lf 132506990739632) (lf 9664225296))) (node (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (lf 16174686353) (lf 1777753) (lf 3293443)) (node (node (lf 99516339626131) (lf 131955757547606) (lf 99516339626131) (lf 99516339626131)) (lf 1414163272303001642) (lf 139103322218709) (lf 3359035)) (node (lf 1286297) (lf 14564335817) (lf 1630362445917274154) (lf 3309933)) (node (lf 32438747488267) (lf 62128917192777) (lf 139104933028053) (lf 100065759117336))) (node (node (node (lf 25840603766799) (lf 131953073193006) (lf 25840603766799) (lf 25840603766799)) (lf 7852171315) (lf 123709622509781) (lf 3522833)) (node (node (lf 84023517438318590189256710) (lf 16643981413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12684992669) (lf 12987084341976450662480) (lf 3211591)) (node (lf 1859747) (lf 13893197963) (lf 68727060930605) (lf 3309941)) (node (lf 7315234859) (lf 8265082710607389065360) (lf 66528306077753) (lf 95667980976156)))) (node (node (node (node (lf 4764852231) (lf 13825064990) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 7852433429) (lf 68727329235005)) (node (node (lf 82209907429028706310520840) (lf 1876026) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1396146124410372118) (lf 9150593986187843141784) (lf 3309861)) (node (lf 32437673631771) (lf 1876181) (lf 57731273482311) (lf 3539287)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 70926084153393) (lf 3441023))) (node (node (node (lf 900812294115631238) (lf 13825064995) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849709) (lf 52232641470487) (lf 25636634718)) (node (node (lf 10403094675) (lf 13825253454) (lf 10403094675) (lf 10403094675)) (lf 12416639129) (lf 68725718556701) (lf 3277107)) (node (lf 12684861589) (lf 117661167575174) (lf 108807751456828358694338600) (lf 3457383)) (node (lf 11342766217) (lf 114363102445710) (lf 7852548147) (lf 9664503824))) (node (node (node (lf 13624500363) (lf 16912449571) (lf 13624500363) (lf 13624500363)) (lf 3691421747) (lf 53332287348809) (lf 3449251)) (node (node (lf 30238247673875) (lf 15369764960) (lf 30238247673875) (lf 30238247673875)) (lf 1548349) (lf 6510338079) (lf 3506491)) (node (lf 1253521) (lf 14564270217) (lf 129758144512170) (lf 3441009)) (node (lf 90067113590792198824411146) (lf 123709085573325) (lf 1135043461982748852) (lf 117657945423896))) (node (node (node (lf 43432789794827) (lf 12214362166) (lf 43432789794827) (lf 43432789794827)) (lf 12416622771) (lf 136904298930391) (lf 3490073)) (node (node (lf 118207768879239) (lf 15704342630) (lf 118207768879239) (lf 118207768879239)) (lf 12685090993) (lf 15101305041) (lf 3342667)) (node (lf 1482915) (lf 1679437) (lf 139104396091627) (lf 3408249)) (node (lf 7315234829) (lf 5839167571) (lf 13872528070710125199448) (lf 113260167282716)))) (node (node (node (node (lf 11208302727) (lf 1875998) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 14832836821) (lf 14020102025498824769596)) (node (node (lf 11879456911) (lf 16643981370) (lf 11879456911) (lf 11879456911)) (lf 1515577) (lf 14161633435) (lf 3244331)) (node (lf 32437673615371) (lf 43435608825863) (lf 1612345848116297798) (lf 3375457)) (node (lf 783718705347707014) (lf 44535523139599) (lf 13577312604388730732592) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 15033172003) (lf 1812062219) (lf 1812062219)) (lf 16174686383) (lf 12617996333166656798742) (lf 8658034801)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (lf 12416524441) (lf 15101305037) (lf 3424567)) (node (lf 52228882915351) (lf 7047028807) (lf 132506789159081) (lf 3359083)) (node (lf 12416524425) (lf 44535523155985) (lf 203417436438578) (lf 131951059927056))) (node (node (node (lf 9887797121270329483274) (lf 11677491246) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3959873587) (lf 66526426882073) (lf 3383707)) (node (node (lf 47830836387863) (lf 136354475212896) (lf 47830836387863) (lf 47830836387863)) (lf 68723570860077) (lf 1843297) (lf 3547567)) (node (lf 123155772539024) (lf 58829174317131) (lf 1941613) (lf 3539313)) (node (lf 129204361732267) (lf 132505178595529) (lf 2039991) (lf 10201382936))) (node (node (node (lf 81605370651179753903570950) (lf 12214640694) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12685090997) (lf 136903762043033) (lf 3490077)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 12617973936) (lf 7181492323) (lf 3457359)) (node (lf 1482925) (lf 5167996941) (lf 139104127639725) (lf 3539321)) (node (lf 12685025453) (lf 14430150867) (lf 16712114409) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242e3da822d10c9 0xe8a486c50b0ae5 0x147a487c3c309aa 0x1482488c301060e) (w 0xc62489c16102ce 0xd1c1da4915869e 0x1bc10949178772 0x1cc63c987309233)) (q (w 0x1aaa48dc7930d05 0x14a446f491d8ef6 0x11ac3f1491f91b2 0x232490c90511ba) (w 0xf6c1da4923809e 0x1dec3bc43db810e 0x1de43bd8756924b 0x11f623e8318924f))) (q (q (w 0x1c8a494c7930d4d 0x17da495c7790ef6 0x246c38f492d8a52 0x197c3c88636925f) (w 0x24ce3c987749263 0x1c7c49ac7930f21 0x24e627789378c6e 0x24b428f87310ee9)) (q (w 0x1e4c367493b8a52 0x23e41ea87ba927b 0x20941ea87a2927f 0x250e32c87369283) (w 0x1bc3dd49458a4a 0x24d649a8774928f 0x24cc35d49498c6e 0x252e1b684a09267)))) (q (q (q (w 0x1d524a6c38b1229 0x1e463c8894f8f26 0xae1d783530055 0x1d324a8c65d0d19) (w 0xc2c2b986e50ee6 0x19b6393866c8ae7 0x1d524a9c1910421 0x1e6c31b49559252)) (q (w 0x18dc32e879c92af 0x1d6c344468d8d1a 0xc6c1db49598d5a 0x25761ea84ee92b7) (w 0x15124afc1d10425 0xf6418c49618696 0x156a4b1c347066a 0x51a4b2c22100a2))) (q (q (w 0x3740a4496792b2 0x7ec0fe862e92d3 0x25b62bb85ac92d7 0x25be3fb836d1005) (w 0x6124b8c5770aa9 0x1e2439049738576 0x20f400749758f0e 0x25e632f878492ef)) (q (w 0x1c924bdc2f31051 0x1d6c37f497d8e4e 0x18dc1d487990dff 0x1c06393870092ff) (w 0x195c35f49818d5e 0x13b24c2c2951307 0x4940074987925e 0x1e2436849898246))))) (q (q (q (q (w 0x3a4c6c6851317 0x2104007498f90b2 0x20d641a800e9323 0x1a6418586530dd5) (w 0x12fc1ee83189327 0x1e5e3cb8636932b 0x134626884cf0631 0x129a4b9c2bf12e5)) (q (w 0x11f24cbc4c906ce 0x1964356447388e6 0x26661eb831888fb 0x266e41484db11a5) (w 0x267640b84db1165 0x267426e84d91031 0xc64422800e933b 0x267e4998294908b))) (q (q (w 0xa544d0c65b0d85 0x26960a089a38d16 0x269e28985150c59 0x1a1c388c77b0e21) (w 0x1c324d5c43f1353 0x253c341470d8f26 0x26b64c186868d07 0x268634589a1052d)) (q (w 0x20c400749af84be 0x26c63ad87989063 0x854356c6370d5a 0x1ac632e86b09367) (w 0xc624dac717042a 0x97c14b49b78992 0x26ee386871e9373 0x1e243c349bd887e)))) (q (q (q (w 0x1a2e32d868a937f 0x196e32d872509d9 0x6124e0c4bd0631 0x23d442c8873046a) (w 0x50e4d581429387 0x270e4e1823910e5 0x20f6464883d0309 0x18ba4e2c6e10615)) (q (w 0x6124e3c5130a2a 0x1a6242cc8f510b2 0x16fa329c1730ca6 0x129a34cc6550ec6) (w 0x134c40d49c986de 0x8fc17f49cb89b6 0x273e4c586bc939b 0xb424e8c29705a2))) (q (q (w 0x130425249d384be 0x1c7c3c986f893ab 0x275e1f584d08df3 0x5024ecc6391051) (w 0x275c44349db935a 0x1a224ebc8811116 0x277e1d489dd8dfe 0x278631e863911bd)) (q (w 0x278e40d8641104d 0x279631f864311bd 0x279e43e86411111 0x1afa4f4c9430e25) (w 0x18ec3f1491d923a 0x277c0a449eb8fce 0x218a4f6c80f10c2 0x2324f7c80f09b6)))))) (q (q (q (q (q (w 0x27c61db83b300a2 0x27ce40f84db1191 0x218c4fac9ab0291 0x137440749f7901e) (w 0xdbc25049f990c2 0x16c40fe821e93f7 0x148a4fec3e3046e 0x137446049ff8a52)) (q (w 0x136c4684a01904e 0x20b40074a03904e 0x20e641c800e905b 0x272c46284d71031) (w 0x236426b8820940b 0x282627f8822940f 0x135c505c4ff11b5 0x12d42784a0d9412))) (q (q (w 0x283e40d87e91052 0x235a068c27b01a1 0x203213dc81f09ae 0x23ea508c84109ae) (w 0x522509c8d90c82 0x16ca50ac21512b2 0x5a40cf496392c6 0x16bc1a88544833f)) (q (w 0x8e41114a178b62 0x45c4004a198332 0x1e6a50dc8991042 0x1a340a4479b8e4e) (w 0x23743208904943b 0xd542d949e593ca 0x19643ac4a1f869e 0x218c22c88708eb3)))) (q (q (q (w 0x7ec101855a9443 0x144c1ca858c9447 0x289e3c9873e944b 0x7441694a298eea) (w 0x97c4494a2b85c2 0x5e40bf82c4945b 0xd741fa84a8945f 0xc6c1fa844c9463)) (q (w 0x25564aa859c9467 0x1b4c51ac77b0ec9 0x97c16885bd146f 0x7f42c54a3985c2) (w 0x16cc2d7821f072a 0x61c0c888dd10ca 0x17e41488527123e 0x197c32a87750d7a))) (q (q (w 0x18d42de87610ec6 0x236c46c84ff11ae 0x28b446f88e10b8a 0x178443e829f05fa) (w 0x1cfa4e5c9cb118a 0x28ee2ce894f929e 0x157c2b085af11b9 0x1e4e3c98760947b)) (q (w 0x162a51fc55f0b5d 0x7042d985af072a 0x11241dc4a4182fa 0x135c26a88170952) (w 0x29162e2861e9487 0xd9c1d884730899 0x291e20180f50952 0x29262b085290b35))))) (q (q (q (q (w 0xf7c32f88250eaa 0xffc2dd83190ec2 0xedc22683bb07ea 0x171431a833301ee) (w 0x97c4094a4b88e6 0x1d84527c5bd149b 0x11ac2fd87750cbe 0xd9c5258a518f8e)) (q (w 0x205c31a83330772 0x17142f0881109aa 0x289c3c24a4b89ae 0x158430d8a538a96) (w 0xcbc1db83df104a 0x129425584c70632 0xdbc1b3800f0806 0x292c4c48a4306ba))) (q (q (w 0x205c508827b0c6a 0x28142e28a0709aa 0x291c5284a4b89ae 0x205c31a836f001e) (w 0x135c2f0881109aa 0xf7c524882494a3 0x18d41c983bb0632 0x292422489f09493)) (q (w 0x20c044865f0eaa 0xffc2dd800f0ec2 0x12a425383f50806 0x135440b898914a2) (w 0x1d52524c4d70b8a 0x16c44124a518f26 0x152c113822d0abe 0x1cfe353873f042a)))) (q (q (q (w 0x11341ad83ff0631 0x17ec2fc844f0a4e 0xebc39f865f0eea 0x19c31a835d06ce) (w 0x1d8c3c486bc8e7f 0x97c2de829114ab 0x203c0c8881314af 0x9ec5258a490116)) (q (w 0x204426a88171422 0x28142e28a070bc2 0x25e43b04a4989ae 0x97c17085bd0c3e) (w 0xccc1dc49798c6a 0x29664bc88129497 0x178440885c50fd2 0x1cfa52dc829140a))) (q (q (w 0x12d452c473f8322 0x17145248a598fd2 0x17844088a071412 0x209c50288291046) (w 0x272e4e584d7053e 0x17f252ec41f0899 0x253c2a74a5f8eea 0x298e289858a94c3)) (q (w 0x2242532c9bf0eed 0x24741484a6784be 0x247612f81d1042e 0x272c534c5dd1409) (w 0x29ae3c086449397 0x29b60b980010d1e 0x17ea0e9c1cb03a6 0x11ac2fd4a6f8b8e))))))) (q (q (q (q (q (q (w 0x29ce2e2882694e3 0x29243f484b514b5 0x135c4148823104e 0x1d8a52dca050bba) (w 0x295c4494a758f12 0x296c47088df0b8a 0x295e50285dd141a 0x29de2de8a550525)) (q (w 0x291c3ec80dd145a 0x177446f85c504f6 0x224045899111c2 0x219440d84dd116a) (w 0x6445028a0d14b6 0x28e44494a7994ae 0x44451cc9890ff6 0x171445a808b14f2))) (q (q (w 0x219440d88df09ba 0x17745068a5b11c2 0x295c0c88a051422 0x17ec218829294af) (w 0x197c32a87750d7a 0x10c631a87610ec6 0x10a414989330bf5 0x18d421885bf086e)) (q (w 0x10de52b8a068863 0x10dc499c5e11021 0x74410b4a5789ae 0x295e52b8a0494b7) (w 0x295c43e85e11409 0xaa43ec4437886e 0x16f452a829694af 0x1d8c3c4873294ab)))) (q (q (q (w 0x29ee354821694f3 0x394074865503a6 0x28b42de8a550ec6 0x2354452883f00ce) (w 0x4444208a3894ab 0x21940c88a549473 0x22d427f8a390116 0xb5c30e4a3989ba)) (q (w 0x89c29382ff147a 0x1aa439982150a42 0x1d8c32f86550f0a 0x16f251ec6350ec2) (w 0x21940c88a3d145a 0x28b646d84ff00ce 0x28b404580891321 0x137445a8a39148e))) (q (q (w 0xa8c15487d91036 0x237c46c85c5054e 0x28142f085dd10fa 0x272c46b88e111b6) (w 0x291c0074a2d886e 0x22413d8a110f8e 0x1f1c0a78a589473 0xaa451684ff09ae)) (q (w 0x28b426b8829086e 0x17744654437940e 0x209a523c8fb147b 0x28b426b8a050bba) (w 0x29cc4144437886e 0x29661ae854a94ab 0x208c21b8a6914a9 0x281221bca2d09ae))))) (q (q (q (q (w 0x28b426b84371266 0x191c3228000886f 0xed41a383368c8b 0x262c39946478772) (w 0x13fc12f8521059e 0x89411a81e69267 0x8fc2d94a2d8446 0x21f40c888d894d3)) (q (w 0x29f62e285be94e7 0x1b4453fc25f059d 0x273c14b4a818caa 0x2612541c25f059e) (w 0x13fc2a849858552 0x2a1e3c486a8950b 0x97c1494a898da2 0x5a40b582249517))) (q (q (w 0x5a40ce4a2d945a 0x2a3617a82fe833b 0x5e40bd8a8f8496 0x227c0e888709523) (w 0x152c2b088dc9527 0x195c18c874307be 0xedc3b2835d06ce 0x11241ff85bb0772)) (q (w 0x177446f85c507ea 0x11cc52b85fa952b 0x9c2264a57889e 0x26240928a2d0666) (w 0xb840e887fb10ca 0x236c08882d105aa 0x178443e889304be 0x23744e68864952f)))) (q (q (q (w 0x154416b856103a2 0x12ac1ae861f0c36 0x2a6631a84a50952 0x295c54dc3670771) (w 0x1d0c54c8a97088e 0x195c3ba87850da6 0x16f43b087650cbe 0x22d454a889304be)) (q (w 0x237c40d85c509ba 0x18d447088db10fa 0x17742f084371396 0x281c5068a1104f6) (w 0x1c8c27849cb940a 0x1de43f48657096a 0x1f1c15485fb1492 0xedc1b383bb08e6))) (q (q (w 0x18d422784470772 0x204426a881704f6 0x177441385c50bc2 0x135c52644f189ae) (w 0x644112880e9493 0xc6c2264a4d830e 0x1ccc14b852501a6 0x1d8c32a8a4d0d7a)) (q (w 0x17844088a490b7a 0x135c2ee88270b8a 0x1fa417088128e67 0xccc25589890c3e) (w 0xd741dc8a430942 0x1e2c39981c70aa2 0x281c50886350e86 0x209c2e284d5102e)))))) (q (q (q (q (q (w 0x13c627884d70bba 0x13c432b8765149d 0x209c2e285e11022 0x2092278c4d70bba) (w 0x1d0c1ef854b0ac2 0xd741b386570632 0x16ec1dc83b70eca 0x13c41fa844907fe)) (q (w 0x20a441188270b8a 0x272c26a84d7102e 0x177413d8a07141a 0x78a21bc437140a) (w 0x283c278c9890116 0x12ac27184e1094e 0x18d438f87850c36 0x20a42ee88270b8a))) (q (q (w 0x13c2aa81fd0abe 0x135440b836d0aba 0x9ec50884d70a06 0x13c2270c437140a) (w 0xf7c18c44e3809e 0xe5c1d9858d09e3 0x12a4253844907fe 0x8405e800e8e67)) (q (w 0x283e12f82d49397 0x204a524c191042d 0x197c3678a4d941e 0x71c2f0881109c2) (w 0x15740fe87330222 0xdb450885030aaa 0x135c26a8817086e 0x1b62270ca0504f6)))) (q (q (q (w 0x1e3c507865d8cba 0x12ac30d88130db3 0x13841dc84490942 0x7f40e387330222) (w 0x15542ae85c50abe 0xdb42818811104e 0x205c41485e10bba 0x18d4502827b1422)) (q (w 0x138626b84d5086e 0x1492527c2a914e1 0x143c2814a578322 0x24f43c24a7182de) (w 0x14c02a855c952b 0x2a662af861c952f 0x237a54ec36d0771 0x186a54fc5dd0b8a))) (q (q (w 0x128425588930db2 0x2a7c08886350892 0x71c2f0887d11c2 0xdb42aa855f0aba) (w 0x29c440d84dd116a 0x1b6621b8a0509c2 0xc641ff8a5d0941 0x272c1ca8a2507be)) (q (w 0x7f436c83b90766 0x2a5c1b6855d0aaa 0x206c26e8a71116a 0x235c4208437140a) (w 0x7f439946d989c2 0x29c41b6855d0aaa 0x16c41a883ee8e67 0x137440d48418b5e))))) (q (q (q (q (w 0x1b6439989cb916a 0x10de270843711ae 0x138602780510ab9 0x1b6612f85c50861) (w 0x168a21bc4371409 0x155a512c3d5045a 0xb5c1674a5d8aee 0x135426b8816953f)) (q (w 0xdb44e5c9cb1543 0x2a962e1862c9547 0x168a553c6d1141d 0xa42554c52907aa) (w 0x15dc3164aab939e 0x1f1c26b87d8955b 0x89c109880e955f 0x13c00782ff0116))) (q (q (w 0x290c201862b00ce 0x281421b84a9094e 0x71c26b8aa11422 0x290c0888a4c9487) (w 0x1d5432f86a70d9e 0x209429483d50b36 0x15540e3855f0aee 0x135c3d18a710aba)) (q (w 0x281c55184370c6a 0x1b3c50788929487 0x18ac2504a4d838e 0x89c1d982ff0892) (w 0x18d42cd859d0776 0x45c4494aa18abe 0x1d5432f8a4d1563 0x15dc46e891f1542)))) (q (q (q (w 0x13742ae8555116a 0x290c40d87fb14e2 0x28142ee8aa3086e 0xaa4557814f02ae) (w 0x135c46f4a43853e 0x28142ee8a43104e 0x21f42ef88de9487 0x177c2ee887a949b)) (q (w 0x21f426b88109543 0x290c50285e11567 0x2ad612f85c09487 0x1572281c16f0a05) (w 0x13144db4ab794e2 0x84a55cc4a1136f 0x18d4432890b12aa 0x57c4b982fe92ab))) (q (q (w 0x12a425084e30c56 0x22c10c800f0806 0x157c0e38a1112aa 0x13c03389cb0afe) (w 0x15dc46e891f0aba 0x2a8c13d85030aaa 0x138e50285dd086e 0x138c4aac08703c5)) (q (w 0x10dc2aa857f1422 0x140c2ae804f1396 0x2552271caa304f6 0x44451c4955809e) (w 0x203c409808b141e 0x1de42fe846b1492 0x197c32b86a70d9e 0xf542cd87550eae)))))))) (q (q (q (q (q (q (q (w 0x209429489550f46 0x138c26b8811104e 0x2844521863500ce 0x71c50385dd0bc2) (w 0x15dc2bf855f0aba 0x281413d85030aaa 0x138e4e584371546 0xcbc25084c50631)) (q (w 0x272c27183b90892 0x9ec28185550afa 0x138e5518437140a 0x1132353ca11001d) (w 0xc6419783b3069e 0x5fc2ec896a8ef3 0x25ce21085d892ab 0x262626689890949))) (q (q (w 0xaa406e89db0525 0x11cc07a844c93b7 0x290e08b89da9473 0x2a8e17685890c65) (w 0x224c3fd825f1485 0x290e43e88df1036 0x26244e5808702bd 0x247255dc4371422)) (q (w 0x2aec407491d8322 0x209c40982a9123a 0x290c26b88231022 0xd9c1d88a39155e) (w 0x17844e5827b09c6 0x26240338a070bba 0x28443538a050806 0x13243bc4989886e)))) (q (q (q (w 0x12a425080bd098a 0x10dc35384031312 0x1de64e5827b140a 0xecc26284c91229) (w 0xaa448e49898942 0x20444138813101e 0x133452184d71046 0x17742f084e3086e)) (q (w 0x276a48eca05140e 0x21f446f889304be 0xaa439f4a4389ae 0x204441387a3101e) (w 0x18c42e18a431046 0x281c50685dd0bc2 0x74010808509c6 0x2abc48e84a50222))) (q (q (w 0xccc4c4836708e6 0x272c045843704f6 0x281422280670ef2 0x2474252812705e6) (w 0x26241b38473155e 0x19c13d8437088a 0x22c5028333000a 0x1d8a00ec9cb0ef2)) (q (w 0x1704524873f950e 0x203c3b1c25f03a2 0x247641188111026 0x21f4449876310c9) (w 0x283448e84d711b6 0x16ec2af8aa48ec7 0x1d8e1fa8762923b 0x22c010801d089a))))) (q (q (q (q (w 0x272c27187790666 0x19c5028a070bc2 0x1443b184a8803b 0x19c00e804d0112) (w 0x281c2f089cb09c6 0xf7c2c4401d940a 0x1462ec83190c5a 0x1d8e43284d7101d)) (q (w 0x1de625585c30c61 0x28e422680f70d4d 0x28141b383ad08e6 0x27ea4c4c9cb04f6) (w 0xee4224832f136e 0xcbc4db4a4386de 0x208a524c3b90942 0x57a557c8db09ae))) (q (q (w 0xcbc1db898907c2 0x290c26284cd0632 0x9ec00e8a4906ce 0xf864e58437140a) (w 0x1b544c4c75b0e89 0x283c55ec5511577 0x2b064498abf83a2 0x2b0426b8abf1025)) (q (w 0xd741f084a50222 0x272c13d84371492 0x2acc00e8a07141a 0x138c5578a050bc2) (w 0x5ec02843e18ec6 0xc64015819d02f2 0xedc35383670936 0x112420183ff0772)))) (q (q (q (w 0x178427183e10896 0x272c00e8a430bba 0xae21b8a0504f6 0x67631982850c59) (w 0xc641ef8aa300a1 0x884100862c80a3 0x1440bf89550bb2 0xffc24d8051876e)) (q (w 0xf861b385dd0892 0x177418c832f00a1 0x7f4100822080a3 0x7ec0ff82208897) (w 0x112e22586330ec7 0x2f435380271459 0x138c3168421089a 0x9ec4e5801d1486))) (q (q (w 0x12940158437140a 0x16a40f382208d4f 0x28441d686a70b12 0xd9c02883e11486) (w 0x138c502827b1396 0x10dc00e802b0896 0x1a9e0d9822080a3 0xccc51681e70342)) (q (w 0x28442258051076e 0x740158a430bc2 0x138c502827b1396 0x9c0d04051886e) (w 0x112e11082250366 0x1134225895503cd 0xc6419783b7129a 0xd9c1f08051098a)))))) (q (q (q (q (q (w 0x17742f08a1109c6 0x9ec4e5801d1486 0xae0158437140a 0xac1dc84491491) (w 0x281413d89cb003a 0x14c112401d886e 0xa142ec402b945a 0x18c2028c6330c5a)) (q (w 0x2aec169427b85da 0x157c31643e18a9e 0x112e3c48740886f 0x107420244e38d7a) (w 0x255615a82fe929b 0x16224e5c3df076d 0x13fc5234a058b52 0x28362af8632940f))) (q (q (w 0x1d963b2877b0e85 0x1542508c5bb0a96 0xb3a3b2c5bb0eca 0x2a1c3a04aa38cba) (w 0x2a1e2a882130e83 0x2a9e3548655154d 0x1c12557c4230c65 0x2ace37087058f02)) (q (w 0x1b84379c7810de5 0x230a55fc30b06c6 0x12f44ca4ac18b8a 0x2b0e1f184fa932b) (w 0xdb42544ac58982 0xed427b84a6958f 0x2b2e11385a09593 0xd361a6834b0389)))) (q (q (q (w 0x1882566c45f0bf9 0xd9c18c4acf8ac2 0x1682568c46f08ea 0x1dec39a4ad38ac2) (w 0x2b5625f83188e6b 0x17e256bc4bf0941 0xcbc1d9499f933e 0x14842a4859c95b3)) (q (w 0x6f42a24adb8422 0xc6256ec5ad0b62 0xc621abc42106ae 0x16c256fc46f08ea) (w 0x121c18c4ae187c6 0x2b9656f844c95c7 0x16ea573c38d0936 0x1d8627f865f0ec2))) (q (q (w 0x1532574c4bf15bd 0x1d142ce82110a32 0x195432c87550d52 0x1b3c36886d50cbe) (w 0x18d4170856105a6 0x12f456a465583a2 0x1d1622f85fa8d9f 0x1b4636887890df5)) (q (w 0x2b6a48ec91d0a95 0x19643aa86ab0e6e 0x1afc360865f0cae 0xaa429482950d76) (w 0x195e11681910c6a 0xeca32cc5c30bf1 0x294c310465f86da 0xf744cc46bb8c6a))))) (q (q (q (q (w 0x26661f183b28d7f 0x1b823e5c7cb001d 0x1b86185800114d6 0x29ae12a825d14d9) (w 0xc620bac175001d 0x264c0b94ad587d6 0x2b6e210862c9327 0xcda575c4190941)) (q (w 0xc418c434d869a 0x1c9c3ae403182fa 0x2bb626086308ebb 0x2bbe42d806f0f55) (w 0x2bc626d80df0289 0x24d631b89350bf5 0x24dc2754af38b8a 0x2bd64c682d2926f))) (q (q (w 0xdd257bc11715e2 0x2be625284a100aa 0x2bee14989ad0291 0x16ba2c5c3970b15) (w 0x15842a54afd8496 0x1224241831895ff 0x2b8e2408ae28913 0x162a56ac3e915a9)) (q (w 0x2c062d985ad0402 0x512497c92f09dd 0x116c4d54b03822e 0x892582caf101be) (w 0x8c4f846a78d4e 0x1341da4b07876e 0x15f42aa4b0980aa 0x1c963ae87249617)))) (q (q (q (w 0x1d7629583cf0b35 0x514586c9ad0525 0x10f44d48148961f 0x24be49781449353) (w 0x512588c3c30b35 0xf0427749ab9356 0x13bc1e1886e9627 0x6ce0d9819e962b)) (q (w 0x10fc31b879b0e29 0x2c5e3ca86368f37 0x1e5258cc4b5126d 0x18dc3c3c7870f12) (w 0xc2a58dc61b0f2b 0x1e1430e4b1d8dd6 0x18dc4d88736963f 0x1cde43785290a3e))) (q (q (w 0x188238ac7270e29 0x1e6a3c3c6370f0e 0xd40e2479b81da 0x26c632e879c806b) (w 0x166a590c63705aa 0x1b12591c92d124e 0xa4c3ce86c58dbe 0x38c1548b258c6e)) (q (w 0xed401283b2964f 0xbfa594c3e3004b 0x1b1414b4b2b8496 0xecc0128336965b) (w 0x2cc623b84fa965f 0x5124a4c9491259 0xe5427d4b3381da 0x1e4431b4b35872e))))))) (q (q (q (q (q (q (w 0x2cde294851e8f23 0x1c8e39187110879 0xc2a59cc35d0ab9 0x56c3e646e58dca) (w 0x1afc1b48b2e9677 0xdac56b4b3d8632 0x1ba6374830a95af 0x14e22b9c1f30ae5)) (q (w 0x6ae28f85250356 0x1ea2559cab30615 0x26c431b4b3f849e 0x2d0607682929363) (w 0x21aa5a1c94910dd 0x2d0c43547378e6e 0x2cee22f8b3a9687 0x21ca5a2c9b105a1))) (q (q (w 0x15b41854b478c5a 0xb5c17f46eb8dd6 0x2d2e25e894a9693 0x243a5a6c5270b5d) (w 0x2a5430f4b4f8646 0x1c40ae87a896a3 0x2d56038814696a7 0x277e03889df028d)) (q (w 0x3425abc0710f51 0x5b413340b98172 0x68e0b481a281a3 0x176a133c5150bb1) (w 0x5ac0f145d98a2a 0x7960b581e483c7 0x6820f3c16b03cd 0x14444b041a182d2)))) (q (q (q (w 0x175e28a85d68bb7 0x16220b6c16d04c9 0x14442a042658a26 0x150e28885428a83) (w 0x15122c4c5130b19 0x14541ab45458a22 0x163628a897286af 0x24b20ecc16303b1)) (q (w 0xc0c1b2492d8c7e 0xd8e181836286cb 0x14da0edc16303b5 0x142429c45378a12) (w 0x173628685cc8a73 0x15d2131c16504c5 0x142c2b845758a16 0xff618283fc8ae3))) (q (q (w 0x65a0ebc16303ad 0xc04196419782c2 0xcae180832a865b 0x25a2280c1670a01) (w 0x1904527496189ae 0x25ce2898a0492d3 0x24ea4aec64312b9 0x58c0e9493b8c7e)) (q (w 0x281626b8b0483a7 0x277a497c4d7125d 0x27e44f649df89ba 0x27de4f789f693db) (w 0x2327c64f0001 0x192400046518ca2 0x192e32580008c93 0x2d2000c64d0001))))) (q (q (q (q (w 0x1a3c0b940b58ce2 0x19c634881728c9b 0x5ca347c69302e5 0x1a5c0b946918d2a) (w 0x1a4e371830a82e7 0x18da185c6e70615 0x1e6431b46958f3a 0x19f63c4867c8c6f)) (q (w 0x19aa05ac77b0169 0x1c9c33b466b8eb6 0x19fe393867e8cef 0x1a02337c6df0cdd) (w 0x1e0439546818dbe 0x1b7e3c086ec8d2f 0x19c2324c7830c91 0x1e0c34946718f06))) (q (q (w 0x192e3b9864a8d27 0x1b92347c7730d1d 0x1d4c35046e38ee6 0x63a980008d43) (w 0xc2a348c7530d21 0x1c7433a430b8ea6 0x1b9638e87088ceb 0x1ba2327c71d0c9d)) (q (w 0x1b7433046e78e3a 0x199e36e86668cc3 0x1b32352c6dd0d49 0x1b7432846cd8dba) (w 0x5a60b4800e8ca3 0x3a0bbc177001d 0x5ac007416f82de 0x1b76406800e82d7)))) (q (q (q (w 0x3a374c849001d 0x1fb400746ed90a2 0x1c7642a800e8e13 0x3a393c84d001d) (w 0x1c0c2400f8f4e 0x2e0058184800f 0x1402006c00d0309 0x176a0c2c507060e)) (q (w 0xe544b945018372 0x1d4e26d8b328e57 0x147a3adc4db0f35 0xc6c1d9477393d2) (w 0x5e42a285b28ef7 0x2b743c0ca630402 0x1e261cb85b08f07 0x264a3ccc3411325))) (q (q (w 0x16823cdc52f0a62 0xd9c597479d8f22 0x1fb62c18adc8f4f 0x203a406c9dd028d) (w 0x8045314849828e 0x18da426c5ad0b66 0x21b44378aff1312 0x18c4101826490a3)) (q (w 0x3ac073865090ab 0x2d5c1d349738292 0x20b24f4c3bb07da 0x293e005800d000e) (w 0x1c41e3880d074d 0x21bc2b08786901b 0xa7c5a44b0590da 0x1e762b0879c9667)))))) (q (q (q (q (q (w 0x4445abc3f50949 0x12825adc43d16b3 0x1a345784b5d8716 0x255c345814496bf) (w 0x293a5b1c0dd16c3 0x2d9643482bd0582 0x2d9417e857b0b61 0x270643489c096cf)) (q (w 0x2c3a565c55f1595 0x7f42c44b0f84be 0x2dae2aa855d16d3 0x216a5b6c29f05fd) (w 0x1c5421e4b6396c6 0x16ea5b7c0df12ae 0x1b9c39d4b718b86 0x117c06f89a896e7))) (q (q (w 0x2dd653a85ba9353 0x2bfa5bbc0710291 0x171427f892d1452 0xc8c03881429453) (w 0x10fc033895a8287 0x1f342f08b6292b7 0x13ec1f88159101e 0x2d844074b639382)) (q (w 0x2d8c1d68ae501a6 0xffc25084a50222 0x270427d88690632 0x2de6578880e96c7) (w 0x1a544a8815b0f9a 0x2a725bdc4a50222 0x2dbc4074b7d8636 0x2dec1fa815b0f9a)))) (q (q (q (w 0x27045b188631676 0x2c24012882c9677 0x2cec438449f893e 0x37c0a1886a9677) (w 0x56c3e6880f08be 0x1a2437f89e896c7 0x4445b149e996aa 0x1ea45618861094a)) (q (w 0x2d8e4e084fb07da 0x1f3440780711351 0x1a345aa4b6f82b6 0x2dfe1fa8b6e96f7) (w 0x1ea4561886116c6 0x2d8e4e084fb07da 0x203c1f689e90f51 0x1284252835d0222))) (q (q (w 0x21845b1886307fe 0xc6459d8ac309f6 0x27a643889c110d2 0x2de259dc5c51685) (w 0x1294088869512a2 0x106424188630f9a 0x21a418c89e908de 0x2f409344839382)) (q (w 0x21a40aa89ef15ca 0x13ec25083ad00aa 0x20b24f4c4a513f2 0x27ba572ca3901ee) (w 0x27ba4f4c9e907fe 0xc6424189e908de 0x264a241c9c110d2 0x168a4f4c56f0ada))))) (q (q (q (q (w 0xc8c4bf4b63844e 0x1e463c8859a92ff 0xcb25bcc0df1439 0x18b2196c6510de2) (w 0x2e062e7885590aa 0x18b25c1c1110949 0xd742504b858b9e 0x11041d183f5170f)) (q (w 0x1e5c4ab87110e02 0xc8c0ad87cd01c6 0x120427d83bb10c2 0x218c2ef885b10d6) (w 0xdb45b54b898bba 0x203c088875296d7 0x13fc428835d094e 0x1a544a88b6b10da))) (q (q (w 0x2a5c0f14b8b8c1e 0xdb45c6c4a70aba 0x18c4316820304ca 0x2b0c5c588730b9e) (w 0x21ac42d88631712 0x27042ef85dd0a06 0x21a418c84830902 0x2e262bd85ae9383)) (q (w 0x27ba5c5c25f1649 0x120e24189c10bba 0x27062e185c5168d 0x99a5a3c2850c65) (w 0x2e3e3168633050a 0x1b82527c869149d 0x13fc2a54b9180f6 0x2e5632886f09727)))) (q (q (q (w 0x2b6a3a8c6530ea1 0x91c5274adb883e 0x2b6c5c74247849a 0x168c0d685f8972f) (w 0x158430d4b998a6a 0x187c0fa85709737 0xd1c2d645718c36 0xd442d74b9d8696)) (q (w 0x93c2d94b9f8b62 0x10fc00983aa9743 0x160c57c4325864a 0x2e961cd8ba38aee) (w 0x53c3e680df101d 0x2e9443984b50fde 0x10ec21f83f50956 0x2e9619187970e22))) (q (q (w 0x2e9e1c0837b0745 0x16b42d7824707dd 0x149c5c7830f0626 0x18b42e182850bee) (w 0x16d2123c8710c66 0x2cfe1dd83c5167e 0xe8c02180130ca1 0x2b459f8ba98752)) (q (w 0xc8c510843f0876 0x2c7442f882b10c6 0x17142fb85270a5e 0x2e945d3824710e6) (w 0x2494380843b0816 0xc8c3cb89570e22 0x21c41cd885f10ce 0x288443184ab09be))))))))) (q (q (q (q (q (q (q (q (w 0xa2c1314b3f90d6 0x2e961e189388517 0x2cfe5108b3f10de 0x1c6637187190975) (w 0x16f42dd80b307f9 0x15e41b585549757 0xf140a887a8975b 0xd925d7c4b50fde)) (q (w 0x2ec61d483a30086 0x2ebc5d5851709fe 0x1b8c4e286f50e0a 0x219c2e285f70a5e) (w 0x1e5c4928a3510be 0x12b425889570e02 0x2cfc213887110d6 0x13bc1cf8848975f))) (q (q (w 0x152c1ae84a70222 0x15dc436886b09fe 0x137c1cd82470abe 0x249434a89510956) (w 0x25f458b844b0f2e 0x2c545d7887312ae 0x1f32123c95712fa 0x12d43f7846b029e)) (q (w 0x168c1c38572962b 0x78a2b9c5290b36 0x15542ab81fb06e6 0x15cc43785770c66) (w 0x21c442f88670a8e 0x2ebe53888730956 0x15340b981cd10b9 0x2704290855f031a)))) (q (q (q (w 0x1c145d585c90bda 0x217c43386e7138a 0x152a4e0c4ff1056 0x216a1c3c38706f6) (w 0x21c44e08bb38bc2 0x1e5c51a8735084e 0xe1c4368b170896 0x21ac5d7886d09fe)) (q (w 0x2c5c31b844b0eb2 0x119c59f84ab162a 0x21c412384e508c2 0x13aa4e0c937048f) (w 0x15c258ac61f12ea 0x13b22b8c6e70e9e 0x219c2a38571077a 0x163c230846710be))) (q (q (w 0x2acc5d545718b8a 0x21b427f85670e9f 0x26fc4be861b0ae2 0x1e5c58b8957146a) (w 0x217c43385c510d6 0x91c230845908ce 0x78a2b8c8711382 0x2ebe3198b3f83f6)) (q (w 0x26dc5ce8ae50899 0x2e3a572c869175e 0xdcc57283ff0936 0x29c42aa855706d6) (w 0x15ac2a54ae58aee 0x75a5dac64d06be 0x152c2a8856b0082 0xc2c1de835f074e))))) (q (q (q (q (w 0x2eac12f87070d42 0x1a8642f88670b7a 0x19125dacbb51389 0x2c9441682610072) (w 0x217c06980f501ee 0x97c42e482d9056 0x11341fa85c1176f 0xc9c0c68bb5105a)) (q (w 0x172428f85210636 0x216c35085ed0be2 0x1c0443584ff0bc2 0x255c39a8a350896) (w 0x2b944368797162e 0x113c415885f10ce 0x2884230845908ce 0x21c44e0846b0f9a))) (q (q (w 0x2e6a193c57110e6 0x196c4ab45718b8a 0x21bc1e182470be3 0xd741d34247864e) (w 0x15dc5d78556864f 0x1a8639184ea8cb7 0x25b2391c0770dc1 0x1012416c34f06aa)) (q (w 0x21324e0c4a70186 0x37c5bb4ae586aa 0x57440787cd0f52 0x91c432886302b6) (w 0x2d0a5bbc69512a2 0x2d0e2e284fb089e 0x56c3e6845f1675 0x15b42cd4b3b90e6)))) (q (q (q (w 0x2ebe1fa85be9737 0x1c450e80dd1765 0x57440787cd0f52 0x91c4328b7702b6) (w 0x2dde1ae84a6848f 0x240618375094d 0x2bb25d9caf9080a 0x13b25dac5c305ae)) (q (w 0x131c18c4bb9896a 0xe5c5b444c78996 0x762265c5550aba 0x27125b4c68f0d3e) (w 0x218a5ddcbb10de6 0x25d43104bbd8bba 0x12d417084ed12eb 0xfd41ae891c977f))) (q (q (w 0x1f3248ec4a5094e 0x39c2204bc18586 0xef43914bc387f6 0xe8c1d583f70782) (w 0xc8c1928bc30876 0x11ec2388318864b 0x160402981e288e3 0xc622c0c5550aba)) (q (w 0x1d4a242c48d090a 0x3b422083f51706 0x91c19185df10b6 0x255c34587970e22) (w 0x21ac4078247177a 0x114403b8b908e47 0xc8c5e183250756 0x2452192c3bd0782)))))) (q (q (q (q (q (w 0x287248ac41f0726 0x218c0768325073e 0x219c2ef85dd10b6 0x1c44123882b10be) (w 0x21ac31b86ff0f2e 0x255c4be84ab09da 0xc96407872310ca 0x18ca1cfc9c10941)) (q (w 0x522391c57f1446 0x18ca082c09b020a 0xdac58549c185e6 0x2c2e32886f69447) (w 0xea45d8807700f6 0x28725c8c3231786 0x216c43180ed16a6 0xc9440785df0bba))) (q (q (w 0x28d42dd4247848e 0x17745d943258f2e 0x2ec614285d896a7 0x120a5dec5d1149d) (w 0x16ca5e2c30f0626 0xeec2d84bc78776 0x2f2e2af862e9793 0x12825e6c0dd0289)) (q (w 0xc625e7c397071e 0x16143174bd18726 0x1dee1ae877a97a7 0x2dac2658313073d) (w 0x252c20c839e97ab 0x113c49b886497af 0x2afe0248abe97b3 0x2f6e1d98349165d)))) (q (q (q (w 0x21225eec4191295 0xd9c1cf4bdf80ce 0x12a4088884897c3 0xc6c033843b07ea) (w 0x78a424c3b3076a 0x9bc2e64be383fa 0xc62137c5bb0b82 0x15fc3174be58b9e)) (q (w 0x108c20e894a97cf 0x2e065c0831897d3 0xc625f5c31317c1 0x2f025c2c9b7170a) (w 0x13b25e0c93708b6 0x4544b94bed8776 0x5244074bef828e 0xdb45ea4bf1885a))) (q (q (w 0x2fce02781e297ab 0x15542ae83b50af6 0x7f45f983b497eb 0x2fce1b6855d0aaa) (w 0x16825fbc3bb0be1 0x131c2534bf98e4a 0x2fee5b2860c898f 0x91c4308bf717e5)) (q (w 0x2fde43288690a06 0x2f045f88b710c19 0x1e5c51a87111092 0xed4033869512a2) (w 0xecc1a5824710c2 0x218c1238861165e 0x10ac3b6826e96e3 0x1644228851f0616))))) (q (q (q (q (w 0x2e1419c84ed09d6 0x152c439855f0ac6 0x2dc41ae836710a2 0x218442f886710d2) (w 0x13fc43185e5048e 0x112c3cb8a350e6a 0x21ac498871f162e 0x2fea5b8c86f10da)) (q (w 0x258c42686250402 0xc3c29d8b9d073e 0x2cbc1d98025061a 0x95c2de496390d2) (w 0x159c37381730b96 0x634190840710e6 0x148428f8319170a 0x7bc2d685270a76))) (q (q (w 0xd9c2a585510abe 0x21a45b8896306ba 0x2184415885f10ce 0x1cd427f8863048e) (w 0x2c5c2258797146a 0x1c7c5f6886d10d6 0x177442d8bf71262 0x172e4328bd90bbe)) (q (w 0x258e18c857d171d 0xdc42ae804f0769 0x20b456d848e96e3 0x107c5ee448f8aee) (w 0x127e061849e973b 0x1a4a495c92b09d5 0x1bba5e0c6ef0792 0x2f041954bd98d26)))) (q (q (q (w 0xbb45274bc189da 0xeec5f94bdd85e2 0x148400d8bc097db 0x219c43787370a52) (w 0x13fc213824710be 0x1e5c39a89310e3e 0x21ac49b846108ce 0x14c40c685208e6f)) (q (w 0x28d45db85bc9783 0x216c43584ff0f2e 0x25c3d44bb78bc2 0xecc1dc83e700ce) (w 0xd741bc837f03d6 0x15ac017854b0a9a 0x1bc434986710cc2 0xc6c00d832b0dde))) (q (q (w 0x17242f6851f0a42 0x11ac39b8bc1176e 0x112c49b846708c2 0x1e5c58b86690e6a) (w 0x2fdc43684ff1262 0x109c2f0885b10d6 0x2184415885f10ce 0x172c4388865048e)) (q (w 0x25e0768148805f 0x172c0178a21126d 0x2f74318402f90ca 0x148400d832a86ff) (w 0x172e1c785ac8ad7 0x2132278c3d909e1 0x198618c83df0a76 0x191239bc3df15b1))))))) (q (q (q (q (q (q (w 0x2b6c18c4bb7815e 0x1e0256dc577105a 0x172c4264781871e 0x1e063c08adc8b97) (w 0x2afa3b7c6e70edd 0x112c3ac854d0eba 0x13fc58b863710a2 0x1584123885f10ce)) (q (w 0x13ba3aec86d10de 0x149c426485188b2 0xc6c1b3851f157f 0x21aa5f8c3b7076a) (w 0x16045b5475d8eba 0x1d741b684a714e2 0x21cc25884ad0956 0x91c4308865005e))) (q (q (w 0x1d765388bd48b03 0x15542ae857b03c5 0xdb4253812514e2 0xbc25a87ef0956) (w 0x2fde123886110ca 0x12941b383ff0cc1 0x19c0a38111094e 0xd0c5594bf197e2)) (q (w 0x21c42e285f71756 0x1cd427783bb17e2 0x1c7c3ba868b14ea 0x24c44ab8b170f2e) (w 0x219c434886b09fe 0x12c425684ab10be 0x21b44398865005e 0x2ace123886110c6)))) (q (q (q (w 0x21c42e284670e9d 0x13fc58b8a750bba 0x219c4318ab310d6 0xbc25884ad10be) (w 0x1d3e436887310ca 0x147c32283431389 0x51c07584390082 0xfd4252811116c2)) (q (w 0x184c2de85bb0166 0x21241ae85510a96 0x29d439a84ef0776 0x1c7c34587150896) (w 0x24c44ab8b170f2e 0x217c433886b09fe 0x12c425684ab1056 0x91c4308865005e))) (q (q (w 0x21cc5fb874f10da 0xfc5db40b38b02 0xca42e08a1d16c2 0x1cd40d5842b0866) (w 0x13fc58b879714ea 0x2714373873b10d6 0x1d3c059845908ae 0x16042c78bf710da)) (q (w 0x12b4415885f10ce 0x21cc432802f0962 0x16062eb84248167 0x203a309c1d50aa1) (w 0x1dd42fb40b38166 0xc4c2c18b8e8e9f 0x2ace0888bde9093 0x149c2c885ad10dd))))) (q (q (q (q (w 0xedc2af831b0a3e 0x13bc559854b0776 0x1c7c345844b0e6a 0x24c44ab8b170f2e) (w 0x252c1ae886d09fe 0x12ac43284a1094a 0x21ac1238861005e 0x24741dd849e976f)) (q (w 0x1c7c2258a7509de 0x21b427f8931162e 0xdb43918b8c97bf 0x91c430802f0956) (w 0x2f7c391ca710166 0xbc2558865176e 0x21ac12388610166 0x17b42b5851e971b))) (q (q (w 0x271436f87051756 0x218c2ee887108ce 0x203a2b5c85f10ce 0x28842ef885b0ea6) (w 0x2474088856b084e 0x112c53a8735070e 0x255c58b87970d16 0x2194391886d09fe)) (q (w 0x21ac05982470956 0xbe0178b8d081e 0xd9c4cb849f0941 0x257439285a28167) (w 0xc6c4fb449f87aa 0xd9c43183b301be 0x113c4348ae308ee 0x554017456b901e)))) (q (q (q (w 0x128c3468ab28bdb 0xd9c1d983b50886 0x2f1435f8adf097e 0x21a41238861005e) (w 0x2b8c59d88708e47 0x218c434802f097e 0x19c2b54ab38e46 0x122c1b387cd076a)) (q (w 0x2f1435f856b95c6 0x21a41238861005e 0x2cec5a188709677 0xbc5e286bf1566) (w 0x21cc434824710c2 0xd2432f884c9567 0x2f1435f848306aa 0x12fc5f04b3b90d2))) (q (q (w 0x2f143918ab31676 0x1c8e1238861005e 0x19c0698a1d101d 0xcbc1db83b315ce) (w 0x91c4308bc50d7e 0xbc25f848310d2 0x2c14170885c9567 0x17b43f78a7117aa)) (q (w 0x1afc27d8ab30956 0x91c4308869178a 0x17b64398723005e 0x1984538836d17e9) (w 0x248a582c86915cf 0x29c42d9855d013e 0x941d983b50696 0x21a45e286bf06da)))))) (q (q (q (q (q (w 0x16ec21585f69247 0x1cd451a89250a3e 0x21ac29384ff0f2e 0x1714491886d1602) (w 0x2acc4318b0510e2 0x13ec25f84830bda 0xbc5e286bf0e46 0x21cc434824710c2)) (q (w 0x203c06f81488bdb 0x248e06f89f68e47 0x2b8c23b84bf073d 0x258e26889629567) (w 0x2b7c4318b79101d 0xedc03384890f9a 0x13ec05984830692 0x2f1435f85ed0982))) (q (q (w 0xbc123886110d2 0x18245ee862e805f 0x91e4b685770a7a 0xdfe29e860906fd) (w 0x293c5ee85d10c61 0x16b42d985850496 0xe5c317437f86fe 0x14f4304831917ba)) (q (w 0x122620f886906aa 0x18cc318858317c9 0x21a429d853d17ba 0x293c2e8860c8bdb) (w 0x16cc2c2824b16ca 0x9145de4b058b5a 0x2cee5ee85b10c5e 0x16142d38b6505fd)))) (q (q (q (w 0x2c1429e8bdd1676 0x18cc57e8bdc960b 0x18bc21183189677 0x14f42f68bdd0726) (w 0x17b643483510b4a 0x2f7452785d10c5d 0x2d0e2d78afd048a 0x2bea5c6c62705fd)) (q (w 0x18945fd4bb781ba 0x1c3e5ba870e977b 0xa525bac65d05a5 0xb045ee4bc58d8a) (w 0x2f762f686310c1a 0x26f25efc25f13a1 0x216c274832301c6 0x1ea42ef83c510d6))) (q (q (w 0x11ec431844f1742 0x1904438848d0f9a 0x26dc244864310de 0x21c4434837f0956) (w 0x21cc321886f0c82 0x106457c49bd8c7a 0x160c2bb831917cb 0x24542f68b4317e3)) (q (w 0x21bc43989bd069e 0x1904321863d10e2 0x26f6430802f10d2 0x37c4fb832310d5) (w 0x1f343d4880f00e2 0x11dc245815d10c6 0x27de227863910e2 0x21bc42e81171019))))) (q (q (q (q (w 0xdfc40787ef0f52 0x248a5fac15502ba 0x248e431880f00e2 0x12041cf835d17e9) (w 0x27dc43984c108ee 0x26f4432802f10c2 0x21a45f88b9697eb 0x2dfc4314bf18982)) (q (w 0xc3423a882d15f2 0x21bc0ae87a917e2 0x13045fa88710c7e 0x26f443289f710e6) (w 0xe7a416c02f10c2 0x2b8c23b84810716 0x2fc431f886e96ff 0x20b41a78b7f10e2))) (q (q (w 0x21944fb88730982 0xbc4348861137a 0x18f42b58864905b 0xf2c3b7456b90d2) (w 0x16f427483f70b9a 0x1c4451a897d087a 0x97c2a587430e8e 0x9a442e84ff01c6)) (q (w 0x177c527886b10b6 0x92c2af87a906ba 0xecc3e688630402 0x11ec50f85ad1742) (w 0x122419c8349091a 0xdfc43684ab136e 0x21a4321886f048e 0x1794227885f10ce)))) (q (q (q (w 0x13045f0424790e6 0x219457184770902 0x21a42b58873048e 0x2b8a123c82d005e) (w 0x2aec168437f87ae 0x216c27f825f0a96 0x4442ef886b10ba 0x128425282d706ba)) (q (w 0x21b421084190c62 0x2e1456d83190abe 0x18f4437887307b2 0x24541bf88650c86) (w 0xbc4348247069e 0xcdc4f84247905a 0x27ec2528127000a 0x5740aa83190832))) (q (q (w 0x13041f180b315be 0x49c252447b90d2 0xdbc0028aed129a 0x287c4cc89f105f6) (w 0x57456f847b0692 0x13041f180b302aa 0x18fc432887310de 0x91c43886410c72)) (q (w 0x2ce0178869105a 0x21c44378b0510e5 0x91e32086430c7a 0x194c2dc82a515f5) (w 0x110439c82e50356 0x1cd43498b1d0c46 0x9a41df89bf0e22 0x1a1434384550b86)))))))) (q (q (q (q (q (q (q (w 0x248c3068a4f13da 0x157c12580df0e46 0x216c1918b670af6 0x2c042d685b310c6) (w 0x21a42ee85df10d6 0x12ac415885f10ce 0x18ec437853b0672 0x56c3e6863910e2)) (q (w 0x1ea4430880f00e2 0x91c432887302ba 0x12fc18c87ef005e 0x13ec26084bd0986) (w 0xbc434824710ca 0xc8c4f6447b8166 0x21ac407886101be 0x122603885dd10c6))) (q (q (w 0x1ea40ad880f0f9a 0x18ec432886f07da 0x218401788730c7a 0x2d4a2b5c47b0776) (w 0x173c59d85830aee 0x2ef23a3c5ed17ba 0x17b43a38b430b0a 0xbc432864310de)) (q (w 0x15ae2b5847b0166 0x203c3e684890f51 0xeec430815b02ba 0xc9a244c56b08f6) (w 0xfd434484a10dfe 0x1f341dd8b6f0e46 0x1304407807102b6 0x1ea4430863910e6)))) (q (q (q (w 0x11ec31f886f07da 0x1224438864110ca 0xdcc32d4327805e 0xffc2818af90942) (w 0x2b541f4832710c6 0x2194439886f0982 0x21c432086390c7e 0xbc434847b0912)) (q (w 0xc642e78bdc864f 0x21cc1ec83df136e 0x190c31e824710de 0x2b9c437424790d2) (w 0x12f425f88730c76 0x219443484fb0982 0x2a5c093447b848e 0xdb420084a70a06))) (q (q (w 0x21cc0aa8b811696 0xf8c25e886f0c76 0x11ec1eb86bf07ba 0x91e434824710ca) (w 0x21944398ac510dd 0x21c432086390c7e 0xbc0598327048e 0x2ce100862e805f)) (q (w 0x13aa123c22705fd 0x2fe44ae432792ea 0x12d458a447b87aa 0x140e17086208913) (w 0x27a22b5c1c70441 0x22222f6c5330a6a 0x47c328465b8b8a 0x2c4184723823a))))) (q (q (q (q (w 0x87a3a3c881001a 0x1c3a3476f847e 0x1fbe12082208e8f 0x892415caf70fe1) (w 0x892416c6a70342 0xdb45eb485d8052 0x129c06184a090bf 0x219e0f3821e8187)) (q (w 0x88a434c0df13e9 0x157c5e442418482 0x107c20c84a490e7 0x124c1878496883f) (w 0x125e44087468927 0x116c3a3caa11111 0x21c111492388d6 0x2cbc2ee854492eb))) (q (q (w 0x80431949bd8696 0x6e40d049ed83fe 0xaec15f849693eb 0x2aee20e826693ef) (w 0x892573c23f0b61 0x2a545674b05830e 0x129254ac2e11456 0x138c14a4b15936e)) (q (w 0x2d0e39a85209677 0x166a572cae50f01 0x29e42dd4a5194a2 0x2d2e2af85a094f3) (w 0x253e2a8894f0b45 0x8de0bc8237142d 0x1674290820b0a99 0x18d43ac89431312)))) (q (q (q (w 0xfba3c6c78d0417 0x106c5e84b538716 0xd1c5b3c4a9094e 0x2dbe2b4861c868f) (w 0x29b25bfc9250bf1 0x5a41124b8583da 0x97c1484bbd82d6 0x2f4654482d29793)) (q (w 0x2f5e44981d111b5 0xb3a555caab05a1 0x2f761098a899512 0x1552553caa70425) (w 0x153a5f0c55d17c6 0xd1c1da4be38e82 0xdb42ae43478772 0x64c0c58a6c97e3))) (q (q (w 0x2fde27f85ba97eb 0x15625fcc22d0f59 0x2f64195455994e2 0xe4c1f943018602) (w 0x2fee358821097b3 0x2ff6183850714d9 0x17a585cb0b06c5 0x17e202fc64b0cc6)) (q (w 0x198e2e28a4514ca 0x1702314c6291761 0x112c53a85511462 0x2a2654482169463) (w 0x12a4253841b0809 0x18bc10082649763 0x299430e4bff85fe 0x272e19889ca9803)))))) (q (q (q (q (q (w 0xf7c426834b076d 0x95416d82ce9807 0x2b3631a8acc980b 0x1872603c34b066d) (w 0x9e40684c098ac2 0x302e1a4833681a3 0x16602c805b14d9 0x16b202dc4ff0b79)) (q (w 0xe3c2ae4c0d8a76 0x1f43d14c0f8aae 0x1bc3d84c1180e6 0xba609cc11102e) (w 0xc8c1d449f993f2 0x305e1e385a2982b 0x10f260cc07d1439 0x45c3fb4c1b81da))) (q (q (w 0x201260ec88f102e 0x307e44e8825022e 0xe9a610c57b0aad 0x190c5884c238786) (w 0x2a8e55186949623 0x75e0eb864f0d45 0x309611c8235000d 0x225c00580071069)) (q (w 0x5ac0b4821e984f 0x309a614c00b000e 0x346144c27801a 0x1c00586dc9853) (w 0x30ae40f800d103e 0x18cc317842304cd 0x1e2c2948b7e985b 0x16cc1ca8a6296ff)))) (q (q (q (w 0x24ac2fd4c2f8b5e 0x6ec0da821e9257 0x2abe55782669863 0x30ce11281df1459) (w 0x175a61ac585046d 0xf5445f45d7955e 0x2b542d94aaf878a 0x30e62bb85ae986f)) (q (w 0x220a61dc5c50f85 0xe5c1324c3d89fe 0x31062b08822987f 0x30fe3178c3f0c61) (w 0x1e62621c9b70c65 0x7c40d682710702 0x167430e861b0b36 0xc4c1f747998c76))) (q (q (w 0x20c04286dc988b 0x31261e184ec988f 0x30c4111804f03cd 0x6ee0dd81b502f2) (w 0xa2a625c5290b39 0x2ab2145c26b0156 0x57a5a3c577168e 0x19c1104c4d899a)) (q (w 0x314602a8126989f 0x169448a82bd0c19 0x2e846264c53903e 0x207c15e860d090a) (w 0x16ca62ac4df0ba2 0x207c48a8c578496 0xb043064c598a7a 0x92c2d7862518b7))))) (q (q (q (q (w 0x13ea312c53d18b2 0xb045c64c5995aa 0x316c29e8afd0496 0x2bb440d4b8d8a7a) (w 0x18c42c18c5318aa 0x1744306827f0c5e 0x9ec40f89b684ff 0x30ac2e8827f0a76)) (q (w 0x182413d427f971a 0x14f429d8c2b136e 0x16b2304c27f103e 0x2b8c40d4b8d8c56) (w 0x1744317858318aa 0x245640f8915171a 0x9fc48a86251855 0xf9c57c46258c12))) (q (q (w 0x1064318897b02be 0x121457183190b9e 0x92c2d78c390b06 0x315c1a7860f103e) (w 0x1894304827f1856 0x9ee2e8827a84ff 0x208213fc62504fe 0x29e428f46099412)) (q (w 0x18ec2b087908c4b 0x24560e8854c8f23 0x209a4c0c9810429 0xdb41da4a798bbe) (w 0x12f406186dc971b 0xee435f80890116 0x314e1b6881f0cbe 0x278447086411211)))) (q (q (q (w 0x13fc4a2863693c3 0x28865108864928b 0x315644f845f0fa1 0x1784438845f10c5) (w 0x315e42d87cd0bbe 0x316e3e785e10fad 0x31760c08203142d 0x317e22c845f0fb1)) (q (w 0x317c3f2845b11bd 0x231423587d698c3 0x319623587c698c7 0x319e187831307e1) (w 0x23421c5c38b1765 0x1f82634cc6118c6 0xbfa635c8db08b6 0x87a636c23505e2))) (q (q (w 0xeec27d404f809e 0x209c22c881898df 0x2ee2638c5df0bc2 0x53c3d187e907aa) (w 0xbac6154bb982ae 0x9545924c7385de 0x7844b242558546 0x13e027822292cb)) (q (w 0x31d61f183ed1825 0x31de16082bd1855 0x31e60de81b90445 0x30ba601c30d1805) (w 0x146c10a4c7b8a7a 0x31f625584a48a37 0x31fe1258245092d 0x320644383c310f1))))))) (q (q (q (q (q (q (w 0x125a641c04b00c9 0x21e2121c2430492 0x8043954c8580fa 0x108e21186288e57) (w 0x27da2c5c5130b15 0x317c6314629856e 0x2b4e31d8ad293ef 0x2912606c3df1819)) (q (w 0x18ec5674a458c72 0x306e26d8c1a959f 0x2d5261ac1811869 0x136c5e14b5589ba) (w 0x317e00e802e9787 0x2ff204bc4db012d 0x190c6244bfd82ce 0x2a5631d8a949893))) (q (q (w 0x31ea0ebc16303ad 0x18fc4a44c6382f2 0x2bce31c8af29293 0x20323d3c30d0f4d) (w 0x18fc5cc480d89ba 0x26a626d89a89733 0x11ea4f4c50b13d1 0x14242f6447b8c86)) (q (w 0x122631e84888bdb 0x1e6a5fac16117e9 0x136c434479b8a12 0x25ce26d897290d3) (w 0x2aca0a1c4d90285 0x190c5dc4ab38902 0x2e4626e8b909773 0x3ee07d800501f9)))) (q (q (q (w 0x312207ec4d51845 0x18fc2b84c2389aa 0x8de0c082368ae3 0x15ca5dfc63d177d) (w 0x7f413245738c7e 0xf1403983a89893 0x20263dc4d30646 0xbfa643c64b0cca)) (q (w 0x225c6134c898502 0xc0028126984f 0x323627f85209917 0x27d2647c36d068d) (w 0xbb417f4c918052 0x32566148c938566 0x325e46183c50f85 0x32663d083c50fed))) (q (q (w 0x15c64dc1fd03cd 0xfd42514c9d8aa6 0x32861ae85c1193f 0x326e10f804f1935) (w 0x30a4651c2b305fd 0x298e1868a62994b 0x88a653c3230a45 0x293a654c067030e)) (q (w 0x1222655c2b50566 0x144c2d744898b8a 0xc8c47e4cad8a22 0xa6464d4caf9186) (w 0x8de11b857b1963 0x1401080d10539 0x32ce270808e81a3 0x191a531ca630a89))))) (q (q (q (q (w 0xd346294cb580ae 0x206c0ae87a298a7 0x32e61e183c7196f 0x242265dc4c10c65) (w 0x13ea65ec8fd0a52 0xc3c189841b07e2 0x32fe04383b68837 0x155c2aa805703c5)) (q (w 0x78e17b862e80af 0xbde3da83c71169 0x245a660c2e11489 0x303c2c44cc386da) (w 0x345de4cc58aae 0x8d411c8c250016 0x2c006871c977b 0x191a612c8f1000e))) (q (q (w 0x234a1b8c00306e2 0x13343184cc78b8a 0x332e55d8af89993 0x26dc3184ccd8502) (w 0xf9c1f1815e999f 0x1961cc806499a3 0x15521ccc0870145 0x264a669c5b1075e)) (q (w 0x67c14e4cd5855a 0x25520cfc005017a 0x56c51049558496 0x56c3e34a2198ae) (w 0x16142eb8bd298af 0x33660ae825099af 0x336e47885c511e9 0x3438e85c5131d)))) (q (q (q (w 0x337666d80070016 0x5ba66fc299043d 0x143c003800b001a 0x338e2e2890699c3) (w 0xbfa672c5270c19 0x2f6a673c2c10472 0x14a42fc4ce989f2 0x454089865099d7)) (q (w 0x33be06d865099db 0x1f1a678c5df14a9 0x33d63f48cf3829e 0x16f2392c72515a5) (w 0x8b43d146098c12 0x298e5318c2e99ef 0x291263ec3f518f9 0x16ca3cac6390f2a))) (q (q (w 0x92c5704cf999a2 0x13841d7808e99f7 0xc8c40b4cfd8aba 0x34061b68b2e99ff) (w 0x1714294878d0c39 0x18323c6c5610c76 0x1f1a211c42309ea 0x1f42681c7d709b6)) (q (w 0x17743f285c512f2 0x130c3e284ab18b6 0x13fc21384c10fce 0xcbc32f87e10fbe) (w 0x1f7425e83191a06 0x1f744ca801d097e 0x13743e34d03803a 0x340e6818d058faa)))))) (q (q (q (q (w 0x1f74005800d0f95 0x1c9a3e5c7dd000e 0x23a4006800b000e 0x34003816a8e4f) (w 0x2c00388389a0f 0xfba684c8b9001a 0x342e2d785b30b06 0x343645d819110f1)) (q (w 0x257a687c2dd17e9 0x18c25f1c1d117c6 0x18342428ae3189a 0x18bc28985830b4e) (w 0x842626c2ff049e 0x64439fc5bd0e7e 0x125c374825f09fe 0x1c9c41a81d10bbe))) (q (q (w 0x1c527816b14ba 0x1744670800d0016 0x273462685c30a2a 0xbfc12282271656) (w 0xa5c21c85c09657 0x260c51a8c4d8a4a 0xb3c36a86d31286 0x1dbc52781d10322)) (q (w 0x1ba452e872709fe 0x338416b816902d6 0xbb41788c2704be 0x344617d8cac949f) (w 0x2cac17882ed000e 0x293c688800a9a27 0x177c24b85dd107a 0x344c59582f105da)))) (q (q (q (w 0x293c688800c949f 0x293e59582ed05e2 0x16f4688ca350d0d 0x18342468d0a9a27) (w 0x34563138afc9a17 0x92c29e815f1a16 0x342e59582f3149e 0x16bc31384850c19)) (q (w 0x57c68585b307b2 0x92c595817d05e6 0xf82685ca4f0a7a 0x345459543e183a2) (w 0x124268aca4f0a7a 0x33e42c1862b17ca 0x18342ee85af143e 0x342c0ab8c3905e6))) (w 0x2cac527824b0a7a 0xbe59a2a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,1835103),(18,114363102478471),(21,1053938531213467790),(23,11677712430),(24,954875282531164297),(26,4706014259679983407852216439144582),(39,96768768655499),(40,9335169523762295701716),(43,1062978719843729580),(44,16616688715103144019930474951534026758),(45,1666395640982986802),(47,1541626551262151097847801211600902),(50,1067447680156934282),(75,1288077325875011598),(89,1139544858761240749),(90,127242468005662085500534803),(92,116560246309013),(97,14765605011),(104,6973698022810101866631),(125,117659959230615),(126,12322934001327489499150),(130,47525417897482564647499574857294815246),(161,255042247670909128711262617617),(180,91819019944070),(181,94018043199622),(182,12215287987),(183,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,99515601338502),(194,194620672491619),(203,10847144907794660253702),(206,139104060407989),(207,55617340012340322191499411),(208,100066833784966),(209,100067236438150),(213,7302553858654636807934968194465862),(217,97318457368710),(221,128655277023401),(233,2170465435547780508135207559380998),(235,163425616307353245215308726278),(236,10994736874783114616842),(237,10994736881380184383498),(241,1139544861982531761),(242,128654538801323),(243,128654404575370),(261,8620303888645783627377463232553007),(283,74962292980017085025738925),(288,1085463728604979342),(289,819754100107386934),(291,12617973809),(298,38690090763104775559356438),(305,11289668611578937106450),(306,1080994218401956012),(307,136355885252788),(311,112443752373287389384835154),(317,139104932823221),(319,1139547611097038878),(325,1378133375638200343),(379,8265069165717538734161),(384,247614002861602096447494873094),(389,14794739153262386675778),(402,576524530555273298),(403,316950432973853928304224698428),(405,12027664488512367419398),(406,2068998919981883390543564107759622),(419,1026934528051200142),(422,64684873982283097050497158),(427,134704738697353),(433,1486230763086635018),(434,1486246156249423882),(440,1058463574068936843),(447,9187505493132019638479),(451,1630361895557636173),(453,70730277978735121440293067),(460,62871780364736984255660168),(463,120960642089162),(493,932357836364963985),(496,32644945066126123295170586),(510,1522263958689046546),(525,72543851184605551442641040),(527,14564368538),(529,9187523507530797392056),(536,36574286115857430265389106),(539,139104597278829),(549,3416427),(568,1121521666105204940),(569,1026940026482163865),(573,34156139337734042256015377),(574,3481903),(577,8301953677456122576942),(578,1121521666105114777),(580,37783396411923846228574237),(583,76473708761182573084483798),(585,1117015867454570648),(587,819754099772031030),(591,316946806048821131826755403793),(611,1026931779137937562),(613,9298240006267967611082),(616,1139536065151606984),(624,129207784038539),(625,2974007),(632,1085492868750647503),(640,136355079839911),(641,114852675792881974466011165),(653,91277773661069779199713294),(667,13282196222757367775272),(668,13282196226605859799080),(672,136355549880488),(673,131957033337000),(674,136355079848104),(684,129758144315562),(693,96768768458795),(696,14020088512500718198876),(697,4103505916690493054526937070523963172245274690),(698,13429788193594314162220),(704,623996741318188052621787824276),(708,1135039063399170220),(709,1135037413930541228),(710,136355885293748),(741,9298244509318241714379),(742,13724936103172250435636),(747,1117027413601517748),(748,138554908508340),(749,136355079839912),(758,2535600816102142132265419658395682),(760,576514084926357584),(772,1666460512772571166),(777,13355924648406880313355),(786,4280113056093288677446),(788,101716369547318),(795,28455207006),(802,14351864145614343323654),(803,963884133267914886),(804,14499438098204019736582),(805,14647012050793696149510),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,20771479611374824904953459660200058906),(811,20106865613482366968483541180318138385),(812,13873054995715153788984),(813,1116992771535577142),(814,3547451),(815,129206576603334),(816,623997044324487280414646984908),(817,38690238458679296669483064),(819,3350799),(821,3481873),(822,3514641),(823,3547409),(824,14499591230488700059682),(826,3318039),(827,3514649),(830,3416349),(831,3514653),(832,3547421),(833,3023135),(837,3514655),(838,19261292638),(839,14647165183078376472610),(840,14794739135668052885538),(841,14499591248083033849922),(842,28992077918),(843,3187043),(844,229255959691314),(848,316941969976585270539126980630),(850,3350827),(851,96218677321870),(854,20335034462),(856,3547439),(861,309517654766519300482801418300),(863,1026944424327389391),(866,3547447),(870,3350841),(871,125359426871496),(872,2744635),(876,37783396402912796736946231),(878,80273610948638),(879,3187015),(880,2028448957264014187361744988487686),(881,14647165200672710262850),(882,3318099),(883,14942313105852063088706),(884,80273610948710),(885,1010196855158188369478356107330),(886,1080944184179867760),(889,3187019),(892,2892111),(895,3481935),(896,3514703),(898,3187027),(900,702641815480746012),(902,3383639),(903,188574029594706),(904,3449175),(906,3514711),(908,307039356319737415769300418588),(910,1116972981198831736),(913,123615100291544634567647238),(914,13023964328121953026096),(915,1053941280395296874),(917,130307833077937),(920,3383655),(921,9298217484420801749146),(922,3449191),(923,1085485721589465289),(927,35062464555869065940647974),(928,2973999),(930,113643749955257344492765209),(931,100063611895862),(935,15200693644017212915800),(936,13466573562360965169186),(937,1288077325875011610),(940,3481969),(941,4722762847470307696671),(942,1135039063265034447),(944,1860050424959918162),(945,103915594293390),(946,4280126564142317912106),(951,132502896591014),(953,1544791853705740358),(956,139100838338653),(957,114363101438023),(960,623996742093032376757084840136),(961,623996742093032376757084848328),(963,4722929492203003412540),(964,1085489020191482032),(966,2535600816102068336289624093065263),(968,4612194984016132948048),(969,3383667),(970,563016480183779388),(971,28186771550),(972,34714767393885933500583382057903757640672481845282),(973,2454431560583041301546289728946210),(974,38690238422652149052342320),(979,117661704511693),(997,810742502202212376),(1014,76473708761178723719946440),(1015,1085463728873414798),(1030,4169319985712931749905),(1045,3691784811453211507453265604501529),(1046,819751350858530950),(1048,819735405792378934),(1050,80273610948666),(1052,927821796849270862),(1054,963869287847886934),(1056,72846488503903778604712080),(1058,7822338331537795268742),(1060,1139547061341618381),(1062,9298244509318241714380),(1064,106390195037559124554080336),(1066,9335151511563212128460),(1068,1135006073687965820),(1070,896312544523829383),(1071,1058466873275498703),(1075,8633868956249298878602),(1076,3247018808625449869326),(1081,132502963200081),(1157,8264925050529462878257),(1158,13429788191944845393964),(1159,12322934001327489499206),(1160,196819561537603),(1161,196819561537571),(1162,13355929156955920621615),(1163,113813011112078),(1164,11142049619144025038865),(1165,3383583),(1166,111838994896594226715123810),(1167,1117015860474355808),(1168,9150666047626010296409),(1169,819708464468508697),(1170,3449209),(1171,3088753),(1172,3383599),(1173,316949224343182218854402818104),(1174,13872496542763753201752),(1175,38689205292379182997913622),(1176,27717009502),(1177,264950604278680886788049158182),(1178,4722911482202540408888),(1179,576514084926357592),(1180,576514084926324816),(1181,36574286196931022469922886),(1182,3383611),(1183,1080943082252017745),(1184,1080943081916342302),(1185,3481959),(1186,4722848424660931493926),(1187,648574424588738575),(1188,4464634545523806421080),(1189,129207381934287),(1190,134704537428114),(1191,2596428236058895349062786290679850),(1192,3547423),(1193,11142297321521979711530),(1194,132503769112745),(1195,28723642462),(1196,2482463),(1197,846813858651195502013163159567),(1198,12987016787982040104977),(1199,11142315338119512449038),(1200,10551974489564368805902),(1201,76473708734157127096631496),(1202,1062978716488294539),(1203,1364642366220353550),(1204,13872496542762679066649),(1205,139104596893867),(1206,1139543212648366288),(1207,914316493377355804),(1208,1139543212648317130),(1209,1012721393541574235948121702410),(1210,932341891634348177),(1211,963850593868234838),(1212,309520072286103623964014600221),(1213,103914385932318),(1214,3514721),(1215,38689426680333516856221710),(1216,1508732266602610702),(1217,3449143),(1218,15532703475857474396182),(1219,10589007612394208985168),(1220,3481963),(1221,3416379),(1222,2580767),(1223,1134987379708313724),(1224,1008886590141939808),(1225,2028448957264014187371642338213922),(1226,1026944424931369167),(1227,139102114128026),(1228,1085491219147604166),(1229,138552827412575),(1230,14362984543),(1231,316949224343213723158590046230),(1232,1292563332980850710),(1233,1292563883072208918),(1234,16926990787606746511884302),(1235,16980418780),(1236,4464503924087350042638),(1237,28413003779752411055472662),(1238,2547999),(1239,1292565532339650582),(1240,21140340830),(1241,4722789847626051534862),(1242,1544761063621574670),(1243,139103523545288),(1244,1396148323769171990),(1245,2892119),(1246,8597119600884155211944),(1247,3416445),(1248,139104060407965),(1249,1135006074023149614),(1250,14315123807345938333762),(1251,16980418748),(1252,120960171851915),(1253,1085481323139809415),(1254,132503769120943),(1255,2580791),(1256,18136064257745605194104854),(1257,1414163272303042586),(1258,139103322128538),(1259,68010231755555856700014646),(1260,138547123134494),(1261,36572035410387666129330190),(1262,2744607),(1263,2951834874649078087697),(1264,138555109933185),(1265,136354475286558),(1266,136355549806721),(1267,1117015865105063990),(1268,2535581007851665260734022372622370),(1269,1135039057694302232),(1270,139102986313901),(1271,117659421892654),(1272,7674777888649368436870),(1273,15369683039),(1274,128105319817350),(1275,1008923974476701785),(1276,13825851438),(1277,120960373612683),(1278,8892344067255361183910),(1279,13208413754460270542886),(1280,136353267253343),(1281,136353804124255),(1282,3579060201952221806617),(1283,65977879126102),(1284,128649773473822),(1285,1053965465020031072),(1286,139102986403949),(1287,1414162722278686746),(1288,4280131072690821414986),(1289,136354475286630),(1290,28411527860064937010446350),(1291,9150670557827808231592),(1292,100617059377294),(1293,10469818395),(1294,576512431430483982),(1295,132505715417264),(1296,9150548926543679635502),(1297,139103993348301),(1298,111225898279992692725637137),(1299,3383659),(1300,37783396483988588098945098),(1301,94905289007684416478355482),(1302,1053938531213361290),(1303,1116994424628682904),(1304,15385278170646830268458),(1305,972895727079022663),(1306,3449203),(1307,3039547),(1308,68916704763853643288092819),(1309,13392912720395093475376),(1310,16710942806),(1311,132506721845357),(1312,76171219020309195453202601),(1313,9335079440223466274955),(1314,1711436585998450748),(1315,8053899350),(1316,76472970774312289354465422),(1317,968387732895285383),(1318,123153356161078),(1319,1139547611097137320),(1320,13688060625574446301264),(1321,1715930838837510218),(1322,138555109056542),(1323,13208332681418425950255),(1324,1630414672786972770),(1325,11142315338119445266446),(1326,1139543212648317098),(1327,15200693644016407478328),(1328,1661887643308867626),(1329,623996742093045890852354097320),(1330,3121529),(1331,117653515984947),(1332,132506722107567),(1333,16616688732438838669006218255830958086),(1334,2028404384168011861222355525255174),(1335,13872528070708245995576),(1336,227),(1337,1008906378531954727),(1338,3416435),(1339,4280086008654115258390),(1340,12281905182),(1341,1873523286328262670),(1342,1666400589724663858),(1343,1414163272303042602),(1344,1878034033922203690),(1345,2213875031462549700630),(1346,1630361895893024810),(1347,32342381569822541354450958),(1348,18136064235225958058344462),(1349,1396148323836420118),(1350,9297987774448909254812),(1351,76171218795126465037148316),(1352,1135039609597927580),(1353,1116988373153439787),(1354,309519165923766777377276010522),(1355,129207784136843),(1356,14020592919508079771708),(1357,113813212414094),(1358,129206509420686),(1359,1414234190802993194),(1360,16710811702),(1361,4722789854223926706218),(1362,139104060407925),(1363,17833685197362511833415694),(1364,911162559004888579686309167121),(1365,18136064262251954405949466),(1366,1139544862318485724),(1367,1080977166776803345),(1368,1008859095169736731),(1369,1121521666642092234),(1370,1666385743700254775),(1371,15772237994),(1372,1139536064144818376),(1373,136355885244596),(1374,1418692713071067178),(1375,9298244509316631068777),(1376,1135020363916157006),(1377,1085491220020134095),(1378,1139543211977146575),(1379,129206710821018),(1380,1013423729169088654),(1381,13577871088677286715472),(1382,113643491624267574021652505),(1383,14020088508102268911676),(1384,8412728726839155613899),(1385,13577366650333239574576),(1386,1085492869623087313),(1387,129207717478605),(1388,968388282987135177),(1389,9335137998015148269772),(1390,9150670557827808493768),(1391,1026944424662982860),(1392,1085497267669557424),(1393,1121521666642092236),(1394,5111781311226121230398987148296395),(1395,132506990543023),(1396,1026944424931434711),(1397,120960843423946),(1398,139104597319868),(1399,6715398548333900587023),(1400,1288077324264357913),(1401,563016480183746616),(1402,1292566082363932698),(1403,26296350451642499535708185),(1404,1053963273178300620),(1405,28411823044005510452002830),(1406,132506990739625),(1407,13356005721448725102666),(1408,76171219020335037466517712),(1409,10551960980964509982742),(1410,96218677100583),(1411,7674777888649368625296),(1412,114363102093451),(1413,193141618486400868163327705094),(1414,1292563883072307222),(1415,28411933728976301115785238),(1416,13577312604388730871887),(1417,106390194929471083827028041),(1418,1139536064144801946),(1419,27918336094),(1420,4722929486155689426973),(1421,4722929496601989464156),(1422,15052993570294320398402),(1423,15200693646216236204092),(1424,4722789853673566847002),(1425,2596448045819939095722619451408464),(1426,4722789852024635015190),(1427,38690090763120168722120729),(1428,1085491219147604103),(1429,1139547611097170104),(1430,1950088878576943126),(1431,963884683359764680),(1432,1121520017039089872),(1433,11811659833),(1434,130307229155533),(1435,13208413754460270772294),(1436,129207784259659),(1437,1634837454752366614),(1438,71032804631084653700833480),(1439,103915527168138),(1440,11437373169657520209951),(1441,1896072624640639014),(1442,4722789854223926706202),(1443,1139543212648267957),(1444,12349472829),(1445,13577871061738244931632),(1446,132506990280809),(1447,100949475365906288218857546),(1448,11622025295916583059516),(1449,8265082710607321956496),(1450,1288072926217846801),(1451,14765211731),(1452,14764630043),(1453,103371274567829975963230230),(1454,120960373629133),(1455,4722789869065454436377),(1456,576512431430516758),(1457,13577600845760602898512),(1458,1121498023719174190),(1459,1026935627563204762),(1460,2150183021712667094620374800023562),(1461,9298240006267967496396),(1462,12617908281),(1463,114852675792886373519163437),(1464,1058470171206344843),(1465,13318999627365622546498),(1466,1950091627960025114),(1467,14765211723),(1468,4722789869065454428174),(1469,4722789864667407925265),(1470,129206508961863),(1471,115154907229775632706363448),(1472,626472924366164552817562976456),(1473,14765670427),(1474,16616688737389691836617105506075492358),(1475,14765670475),(1476,1085496718383251629),(1477,4722789853673969606678),(1478,129206576603278),(1479,1139547061006074068),(1480,465561775366858298187848461682597985271839),(1481,1630362445917511754),(1482,12064467880474358923270),(1483,1139547061006074073),(1484,113652604392412726822567977),(1485,111225898334040836526440525),(1486,129207180632271),(1487,132506990485680),(1488,132506722107537),(1489,9335137999114122969294),(1490,4722875442960160981071),(1491,12322848430735546228806),(1492,67963555842068352477073370509482319890),(1493,13652112894997371207764),(1494,132506923581645),(1495,203423812059186),(1496,117661301424274),(1497,8634067136076064604364),(1498,139103321366589),(1499,28411823044005510452027406),(1500,106391117392786004835549214),(1501,454634856505791655805331191643960242651202),(1502,1026919682966675598),(1503,37782916796577929243353117),(1504,13208413748962376736809),(1505,1540278906014392339),(1506,1950089428668301334),(1507,132506721845329),(1508,1396148323836420134),(1509,139104597016685),(1510,10551960978765486702617),(1511,15906521293),(1512,1364623676401860634),(1513,1139544862318100653),(1514,9298240006267967553743),(1515,1053965464549842987),(1516,8855446083207178027152),(1517,977398780843909322),(1518,18136064235226508149735438),(1519,2213875031462281166870),(1520,1058470170803421322),(1521,32644945066125572801159182),(1522,1139547611097465016),(1523,1139544861915447469),(1524,134705946730703),(1525,120960642048205),(1526,1058470171138965585),(1527,8296213658008971232580548327350286),(1528,129207784562858),(1529,1058470171206344878),(1530,2089335797133173826439968242941962),(1531,1666395640982986834),(1532,648580472641036335),(1533,1950085030084952102),(1534,29922832695026112912244742),(1535,76473561182725832682471608),(1536,13909421561056567590972),(1537,9298244509316563935374),(1538,11585118260682304167978),(1539,128107467563142),(1540,114852675792886373922201660),(1541,119311374540934),(1542,1121528814205788361),(1543,129207784546474),(1544,79170139185167),(1545,113259361722383),(1546,100949106390486919353589774),(1547,111225898279992691517685777),(1548,4722789864668481708054),(1549,12617969311018801094687),(1550,113260167282715),(1551,131951865233435),(1552,1085496717980573866),(1553,1585329197751697487),(1554,1116991675178483832),(1555,98967590600762),(1556,8412526042313250930856),(1557,98967590600734),(1558,1139547061005811892),(1559,9298244509318241452204),(1560,101716571013289),(1561,788225053686874250),(1562,1139547061341249709),(1563,8892375604000980631728),(1564,1139543212648366256),(1565,1134986279055695888),(1566,100062739587126),(1567,9335151511563211866284),(1568,1053911039865626654),(1569,1139540463399272636),(1570,8265100726655300206736),(1571,932325396946477086),(1572,1080994218401956011),(1573,111225898316026438285582384),(1574,7505378012114797879950851885645862),(1575,96768768688143),(1576,111610900471954),(1577,319902813784011824389300913127694978301982),(1578,1116976276444995642),(1579,15099740184),(1580,8892357587952868196564),(1581,83568655515672),(1582,9150670531985795293352),(1583,15033810990),(1584,1117015863091470423),(1585,9298280541963685331113),(1586,684613670324084766),(1587,1080981022584717456),(1588,1117015867252736089),(1589,8634085116382599127127),(1590,139100570378413),(1591,123709823844433),(1592,100611824230430),(1593,103915124400158),(1594,1085491219280551951),(1595,136901614207006),(1596,128104850071694),(1597,100949106403997718168330257),(1598,10335526995),(1599,1085467577835462710),(1600,8855364996965891448886),(1601,918845935957803149),(1602,7600878243190485016591),(1603,1582191371073917348503010435743750),(1604,134702792351920),(1605,10470252679),(1606,1612347497450889254),(1607,1058471270650429582),(1608,128106460790951),(1609,139100503318704),(1610,76472970630178407433207976),(1611,9298086833846011830353),(1612,7600761199081552486428),(1613,1067481766359851174),(1614,15906463915),(1615,120959836307539),(1616,13651581491132062326834),(1617,103366375415984),(1618,68915708518061078327165096),(1619,13208337187767973437478),(1620,96768767614991),(1621,833266548055834670),(1622,16175112368),(1623,1135020364117237831),(1624,8744810634968240095407),(1625,8670987641418637500550),(1626,7896138802688328556678),(1627,6442696720),(1628,62127843434526),(1629,139104060448956),(1630,1135043453861634153),(1631,936862535235526801),(1632,14020088512499308519453),(1633,129206509445262),(1634,9298240006267967209642),(1635,1135024761962668118),(1636,139104597016733),(1637,74962440774666399421923508),(1638,74962440774666399421923513),(1639,1139544861445783740),(1640,1085482423054205080),(1641,72846488553454369823391887),(1642,164713282643592123120496281013406914592793),(1643,9335169526508390088877),(1644,8855450562615200546984),(1645,138555109974133),(1646,9298276004824792498293),(1647,833266548190077098),(1648,124806650757288),(1649,1135039055613829232),(1650,1121530462130864233),(1651,136901815558313),(1652,1013429227532968138),(1653,113643749955257346237980728),(1654,123615100178952994481725446),(1655,1012654900665982928595003260938),(1656,138550746980382),(1657,10536337432),(1658,2013495320),(1659,648580472037040158),(1661,1085497267669557417),(1662,71032730772026571004960902),(1663,927798153926205470),(1664,1058463574136578248),(1665,121506236194840),(1666,113259898986520),(1667,8412526040113959207050),(1668,927840490828922958),(1670,927841584031326247),(1671,140212951860164038754699212614269315203082),(1672,3039519),(1673,157787704016946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2260841,get4 s2260841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2260841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc31384f90c19 0x92c29e8be50b5e 0x2cea527cb2b149e 0x2d9461389150322) (w 0x5ac071876f09fe 0x1f2c41e81690dd2 0x340038727092e 0x157c2bb85850016)) (q (w 0xae415e829f0a26 0x177452782c10586 0x2cac0f185ae9657 0x78e52786070c06) (w 0x64448a84e30521 0x2dca271c25f09fe 0x6bc29c837d081a 0x15442e085bd067e))) (q (q (w 0x138c10885210a4a 0x250c23e84ff03a2 0x1af453a86c11312 0x293e0c8825f0522) (w 0x87a595ccad1851 0x1f5a59dc187038e 0x22125b2c0ed01ba 0x17c25b9c87503a2)) (q (w 0x1c4c84be58c82 0x24e267cc00b001a 0x79c1104d0b8c82 0x68468ac0030046) (w 0x204c06f88909a2f 0x37c43d4d198fa2 0x3a68dcb650f9e 0x235c67c4d1d8016)))) (q (q (q (w 0x3400386e899f3 0x2852374c8e50016 0x204c06e806f0322 0x347e3e887ad1132) (w 0x34862af835d0a9d 0x16ca5fdcbfb0d29 0x18ec31b4d2387ce 0xc8c03e83aa9a4b)) (q (w 0x8440208b849a4f 0x45c5e64b85842a 0x2a412e82969a53 0x6a413981729a57) (w 0x1f445a4d2d8a1a 0x22140c888f69a5f 0x2452698c21512be 0x108424a4d338ac2))) (q (q (w 0x21ec68d8b0e9a6b 0x34de12f887a961f 0x1b9a69cc06f028d 0x171430e4d3b895a) (w 0x34fe5ea899c9a7b 0x2c725cdc3c91735 0x15726a0c4b1095a 0x119c5894d4386e6)) (q (w 0x34ee2588d3a9627 0x24326a2c5611a79 0x168c2ce83c903de 0xa9c1518652921b) (w 0x352630a85bc9a8f 0x13b26a5c0671719 0x153230cc5a10c32 0xdb40614d4d9312))))) (q (q (q (q (w 0x354666389489a9f 0xed26a9c36d0049 0x19126aac08306de 0xdb45944d57823e) (w 0x356e08b87f89ab3 0x35762b08d4d1a49 0x1a526afc3ed0b61 0x149c51f4b7596ea)) (q (w 0x35861a5865e947f 0x2626b1c36d1339 0xe7428f409980b2 0x12d41e285f09acb) (w 0xbbc41e4d678ff2 0x2aa655487b29ad3 0x51c16980670ad5 0x35ae0aa87f88ad7))) (q (q (w 0xf5c3d34d6d822e 0xb4c4e789b89adf 0x88411181c7030e 0x35c60c3821e939f) (w 0x15ae4a8865d0ad5 0x15bc58e86a503b1 0xb3c20784b1068a 0x17c456985a30b42)) (q (w 0x47c3ac865d1272 0x2d14692869507aa 0x231c451801d118a 0xdbc56446a58c76) (w 0x29c469f81e70056 0x5040c38067044a 0x260c0ad8d1b1372 0x1b5c369899d0d16)))) (q (q (q (w 0x1a946b682d1168a 0x8d446787b30c76 0x824113823f047a 0x21ec40c825f0c1e) (w 0x61c10e402b9122 0x346c4b0829700ce 0xb3c0a781c70fae 0x2544362865d0ff2)) (q (w 0x18f45a28695022e 0x21ec12f801d118a 0x273c0338140843b 0x1a2c0ad8d1b0d4b) (w 0x8746b682d10dae 0x21ec40c825f0056 0x25f430c402b9122 0x34944ab83d50eb2))) (q (q (w 0x55431d801d118a 0x8fc11e88cf0f66 0x87617087f9044e 0x74462863d1649) (w 0x87417f8155053e 0xb843fc814f1a36 0x97c40c802b05ae 0x35a2015c89110f6)) (q (w 0x26340a5421d85d6 0x12d42f8461985a6 0x18ec00e88c507aa 0x2b26571860c939f) (w 0x1b82692c0e90c89 0x105c05380130682 0x13b430f83850076 0x4c40a3814509d6)))))) (q (q (q (q (q (w 0x1a2c4be87850266 0xb4436b893d0cfe 0x135c1708117096a 0x9dc4e640a78c7a) (w 0xd4c2d9441784f2 0x15ac34a4d3f86b2 0x35a65cf89b68ad7 0x2c924fac02313e9)) (q (w 0x1afc27d4d738592 0x35de20685cc9aeb 0x1912533ca6710f5 0x51c07280e90076) (w 0x7201dc1171606 0x14ec61b4d798982 0x7463489349af7 0x35fe12f8b449afb))) (q (q (w 0x2f6648b8bd90769 0x2bb26c0c15b0fad 0xa043184d838502 0x70461c81ba9b0b) (w 0x36166c282fe9b0f 0x33aa587c117161d 0x9ec41e4d898c7e 0x15aa13dc239046a)) (q (w 0x233c4628643003a 0x1fe408b82d703c6 0x274a2b5c89105e6 0x15aa6c5c6851316) (w 0xac46985e304f6 0x346c5c5456b9032 0x15ac17f829f0586 0x224413d887b1032)))) (q (q (q (w 0x233c4628643003a 0xac46985e303c6 0x21ec4e988908ad7 0x1a2c3524b8b85ae) (w 0x45c43d8b8b0dae 0x346c16b81550ff2 0x9ec40c856b02b6 0x224401588d30bc6)) (q (w 0xbfc3018aec8d4b 0x178c13d856b0d4a 0x20f213dc02b11a6 0xdb45ff456b85e2) (w 0x22cc0338bd9071a 0x1fe408b8b55028e 0x13b43948951099a 0xf5417685d1057a))) (q (q (w 0x8f411a87b3107a 0x190c6bc84ab0472 0x206446281e3119e 0xe141a089c48d4b) (w 0x13ac27684130076 0x1a2c4be81310266 0x274a01dc1170cfe 0x1fe408b803b0dae)) (q (w 0x231c45182d705e6 0x35e4255887b1076 0x23140f188cf0c86 0x234c2f1827b1032) (w 0x1fe201dc8910056 0xa7c16184cd161e 0x2244352803b05fe 0x9ec6bc88190bc6))))) (q (q (q (q (w 0x234c260802b11a6 0x14e2015c27b0056 0xee2908525067e 0x1b1412e8d2b1689) (w 0x149c691425d8d2a 0x93c691427b849e 0xa9c0c48290870b 0x85c09e82968827)) (q (w 0x1f464788b28a73 0x19fe08888c900ce 0x1934352c11d1aad 0xb7c0c78189161f) (w 0x2c841678c050a72 0x1a5432e86c50d62 0x2f660a787f89717 0x1a5432e89d3022e))) (q (q (w 0x19fc4b087d71032 0x19744ab868b13a6 0x2e2c0e888cd0d2a 0x20ec40c863d04be) (w 0x1eca33fc8a3118e 0x1fe40a3806f02a2 0x2e2c33f82e10596 0x18f412f89570d16)) (q (w 0x231c451801d118a 0xac431887b1076 0x19fe40c889111a6 0x157c2b08ae1119d) (w 0x2ffe0728d2495c3 0x73c0c7818914d5 0x5743d94c058392 0x2332695c06f1a4b)))) (q (q (q (w 0xfd4255894b15c2 0x1e142df8a450c3a 0x89c369893d146a 0x18e412f8bdd059e) (w 0x2b861708d6a927b 0x2e2c4ce8d2b127a 0x231c4518639198e 0x97c40c88d31076)) (q (w 0x85c0c88a3c927b 0x34ac43d86d508fa 0x97c40c8d6d05aa 0x21ec49e88d110f6) (w 0x262c57082d0927b 0x234c6b681470d0a 0x206443d8d2b04be 0x358c55b4a3d90c6))) (q (q (w 0x71c0e888cd147a 0x218c448867f127a 0x744551467f8056 0x28f661c88ce927b) (w 0x2a8e2de8d770b81 0x1a5c570c771030a 0xff234bc64d0ca6 0x17042e38bdd815a)) (q (w 0x1b9458b8a750b7a 0x153c2668a0c9aaf 0x45c40c4d77808e 0x363617f82f30ff2) (w 0x28f26c7c295053e 0x148c11385270a52 0x28f60098019042a 0x363c6c8c13d1031))))))) (q (q (q (q (q (q (w 0xb4c1088217044e 0x28f45364d8f83a2 0xa5c0e781c90546 0x228c16784130522) (w 0x97c0c8883b118e 0x1b1439a8d8f119a 0x1e5c12e898b0d62 0x9760c88b170d2a)) (q (w 0x36322b5c2ed0ad5 0xa7c6c88215044e 0x28f612f8bc9052e 0x5cc0c285c90b79) (w 0x47440c4d8d8e5a 0x28f40c78d8d0c9e 0xb3c20981cf0392 0x1b1412f89d3127a))) (q (q (w 0x1a544c58a750d62 0x231c451825d162e 0x218c43d88911076 0x190400e867f0056) (w 0x22ca12ec8c511a2 0x28f61ae836d01fa 0x156c253862b05fd 0x71c10a8227147a)) (q (w 0x4446c8829f119a 0x2f2449e82cf052e 0x1ac4362825f13a6 0x2c5c34a87011316) (w 0x190c43d819112ae 0x224452381e3119e 0xac43185e5003a 0x976462867f04ba)))) (q (q (q (w 0x28f603c80750c9d 0x8460f881c90421 0x1ac45908d91042d 0x2ffc40c4d8f8d2a) (w 0xa8c3268d8f039e 0x8445e482970826 0x190434a86b10d8a 0x20ec46388a311a2)) (q (w 0x1b7c1954d9384be 0x24341e183cf0e96 0x1b7e32185230b46 0x2e1436580d70561) (w 0x4c36f852d0d22 0x91c1388191042a 0xa5c14f8d8f03a2 0x1cd43aa82111792))) (q (q (w 0x1e5c49886b10d8a 0x78c46786430d2a 0x64412f8d930bca 0x224441d88c71146) (w 0x183c015886310f6 0xb5c462801d0cfe 0x364c12e40d784ba 0xac431801d118a)) (q (w 0x1fe2123c89110f6 0xba208dc11b1aee 0x1914365c6db0232 0x25a236fc64d0d22) (w 0x1cbc077865304ea 0x355c3278185023e 0x84c0f88d8d0cea 0x231c4518d910152))))) (q (q (q (q (w 0x1ac458b8a751076 0x2c843cb89250d2a 0x2f62077c64104be 0x171c1fe467585ba) (w 0xba42de85c10232 0x1b9439786db030a 0x19d46c68d470d22 0x35cc12a82a90fae)) (q (w 0x20ec463854701de 0x2c8458b8a750c1e 0xff2077c64104be 0x9d449a85bf08c2) (w 0x19140f8870b0c9a 0x3644054895f0ca2 0x20ec46388a31516 0x1b143588b1714ea))) (q (q (w 0x2a612f86410d2a 0xa8c3eb86750dbd 0x233408d80a90552 0x231c4518b2101de) (w 0x112c16b860f1076 0x2a612f8641162e 0x16fc39785c90ca5 0x36346ab80ad030a)) (q (w 0x2062077cb1714ea 0x363432780ef0296 0x73c0e482cb041e 0x62412f80a903a2) (w 0x1a2c53a8247031e 0x23443208957162e 0x224441d88c71146 0x19fc015886310f6)))) (q (q (q (w 0x35c12e88c5003a 0x3be3978ae08153 0x1d2c0098bff00fd 0x168c48683c307aa) (w 0x194c0d681b1042a 0x7440e780ef0cce 0xa4414b82711b1e 0x20ec46388a30422)) (q (w 0x1b143588b1714ea 0x190c49887550d2a 0x20640ab8d1a80ff 0x3644109822d0f66) (w 0x228c39188188233 0xd0c29b42119076 0x7c40fa85a10b3a 0x1a443658bfc848f))) (q (q (w 0x3bc551811b048e 0x9c4108873d0ee2 0x231c59081191ae6 0xb5c307887b1076) (w 0x29d40f188cf0bca 0x24c43aa86950d62 0x3be58b844b1a6e 0x194413880ad1515)) (q (w 0x16f42df81850e5e 0x73c0e4869704ea 0x63c0c480ef03a2 0x29d43628d3700fe) (w 0x231c4518b170d2a 0x183c43d88911076 0x35c2f2825d003a 0x233c321802b10c6)))))) (q (q (q (q (q (w 0x231433f80a903c6 0x2a62bb85b080ff 0x50206bcd1b1031 0x1bc4ed40ef80de) (w 0x56c0ae87d70f66 0x21ec40c8d6d1032 0xf8c2d9411991a2 0x299c08c88628237)) (q (w 0x46603f802b1122 0x1b0c3458d2b0281 0x21ec0ad8d1b1516 0x1eca108c8191ada) (w 0x5743458d1b01de 0x21ec4e986d702b6 0x1a5a077c8191ada 0x7440e482970322))) (q (q (w 0x1a1c5538a751306 0x1bc11681410d0a 0x346c1528d2504be 0x3bc138815b0fae) (w 0x183c41d88c70422 0x21ec0f188cf0bca 0x224408c88191ada 0x1fc33f802b10c6)) (q (w 0x1fe4ac82128057 0x15742708053068d 0x4660e882ce81df 0xd9418e83c10745) (w 0x361a108c6f7163a 0x89c5e342478476 0x976255893684ab 0x1542174c7510ae9)))) (q (q (q (w 0x14de27f8b170896 0x2452016c02d0135 0x1964576409b8896 0x199e20e8af88cb3) (w 0x19d606183af09f5 0x257a33fcbb50bf1 0x17a365c1d117a2 0x36c1c4803d03ee)) (q (w 0x4cc169862101aa 0x1a0432e89bf1606 0xb84394872112a2 0x1714404405f822e) (w 0x11641e288c08267 0x4820fbc4eb09da 0x85a090c64b0cf2 0x88a1c4c14912b2))) (q (q (w 0x88c01746218116 0x89c0338187041a 0x13bc1e88d40841b 0x2c343a9467989d6) (w 0x224353468181da 0x1b961918a568dbf 0x1e82390c06f1439 0x11643e0472980de)) (q (w 0x21420fbc1f709d6 0x21423a8c8071932 0x1d4425a8909192e 0xf0c3df41f783ee) (w 0xea23a8caaf0f62 0x24e450e87010866 0x2ef4614485192ae 0xf5422c8904921b))))) (q (q (q (q (w 0x23724acc4ed09d6 0x9342d949db8c76 0x2042126c3e70a7a 0x38c3e3453d990a) (w 0x522533c4271a36 0x2abe06f8aa780fa 0x2c72570c00b1a0d 0x6444d94b8599da)) (q (w 0x1efc2bb87bc9367 0x2f1e5f78b1c976b 0x2f4625984af1639 0x30525ecc11716c1) (w 0x2d824c0c1911302 0x2dd2642cc19183a 0x14242fb4d0783a2 0x3468e4d258a1a))) (q (q (w 0x9943194d1d800e 0x2a4e54989009a57 0x85a078c67301e1 0x64465346738d5a) (w 0x1c00687088d5b 0x343764ca78016 0x264a69bc00b000e 0x264e42788eb115a)) (q (w 0x355e2d78203185d 0x20826b6c3f70dc1 0x30726b9c817182a 0x1d446b9814710a2) (w 0x25440a781571826 0x214631b86ff0d2a 0x335a6b9c1911919 0x45c0a34d7785e2)))) (q (q (q (w 0x1ecc6b388d29b0f 0x23fc0f189009acf 0x1f46c34d8f9206 0x226c45e88231006) (w 0x23fc67589009b23 0x33ac44f4d9391ee 0x30926cac899113a 0x30fa6cbc2f105da)) (q (w 0x20926ccc17f05da 0x45c5154cf799ee 0x227c4848807104e 0x190c31e89069b37) (w 0x223c4af88bc9b3b 0x22740e888fe9b3f 0x359e6b388b29b43 0x9460bd817f04a1))) (q (q (w 0x368e447807d1025 0x2272544c1d11511 0x8b43d84bf997f2 0x45c5aa4da5917e) (w 0x53c3fd881b1b4f 0x36ae17089d29b53 0x305a6d6c51300ad 0x273c3d94daf923e)) (q (w 0x273e46787f911a6 0x36c63d681170f41 0x22426d9cc1f045a 0x18ec4bf4d5b9ab6) (w 0x231447088d905ee 0xbfa4bfc8b511ba 0x1c843d94db5848a 0xbfc127815e9b6f)))))))) (q (q (q (q (q (q (q (w 0x34de4768d369b73 0x23026ddc32311f1 0x1e7a6dec7d508d6 0x36f41e287c108d6) (w 0x4126dfc4eb09da 0x3472082c9510cde 0x1bc3d6466f8f72 0x1f9c23589089a3b)) (q (w 0x1f5460e8af09b83 0x371625a88069b87 0x371e3fb84b51185 0x20126e4c06f0291) (w 0x24226e5c907096a 0x37c6e44dc59b8a 0x2bc4037879e9b93 0x34e440c4dcd828e))) (q (q (w 0x33442d84d398f66 0x36f41e189209b9f 0x248626f84eb09da 0x234c4688cc70c3d) (w 0x2d843888b5a9ba3 0x256a5adc0df0f2e 0x256e3cb8a1d0e22 0x256a6e9c36d17c1)) (q (w 0xb7c54c4dd581be 0x17dc293879b0b5a 0x24e41dd895a9baf 0x116c12e8b5a92b7) (w 0x35de0bf8d7684bb 0x29c46ecc57700ad 0x13841b84ddb9aee 0x377e1b68be11bbb)))) (q (q (q (w 0x12626f0c3bb0cbd 0x45c54a44998626 0x366c4804a95896a 0x128e1ae84a29b37) (w 0x35464678d511195 0x241a6f1c8d118d2 0xf0c6e34de595e6 0x32f26f3c4eb09de)) (q (w 0x24d42fe8133096a 0x20022fec797124a 0x240a6f4c133125a 0x37926f5c8a103a2) (w 0x17f62758dc50bfa 0x1e1415584ad1bad 0x24dc1dd83810eea 0x171449c8931126a))) (q (q (w 0x234463488cb1bc6 0x234c41d88a31122 0x3fc26f85e10bbe 0x177c4684ded84ba) (w 0x37c62358def8bc2 0xf146e281510f81 0x37ce4608939126e 0x37d669b8ba51a11)) (q (w 0x24fc3df8c3b1259 0xbc46da493f8f82 0x297e4988a5e9b6b 0x78c6bb85e11079) (w 0x2b741878b8e9bef 0x112c1dd854d0abe 0x24e40e884ff0956 0x22444668937162e))))) (q (q (q (q (w 0x35dc46488cb1bb2 0x97410485e114e2 0x9746f88ded03c6 0x2ce0598c3e9bdb) (w 0x297a5f3c2f117cd 0x2e944594df98a52 0x161c33348b3919e 0x199e318863304ce)) (q (w 0xbc42bf85d717cd 0x37c42f088b297cf 0xc026fdcded04ba 0x147c3fc8193095e) (w 0x1ecc2c881510a42 0x1cd41ea83c9122a 0x24dc27f83cf0896 0x233458b87971272))) (q (q (w 0x231c46588cf1122 0x2fb65f689389bfb 0x82453885e11bfa 0x9746fd8df10736) (w 0x29546eb425d9bda 0x1dd43c28af30556 0x24c41dd84b1095a 0x20544108d0b126e)) (q (w 0x11ac40988291016 0x375e12e85df104e 0x27a430e82df02e5 0xf3c25687851a76) (w 0x24dc49882ad0556 0x205452a8af31a16 0x11ac414881d1016 0x177c6eb8825104e)))) (q (q (q (w 0x30aa6ebc25d1026 0x16c26dacdb5033a 0x24542af8db50496 0x8246ed88231412) (w 0x312a6dac8211026 0x1b9c0b9822b086e 0x170c2e385c9055a 0x14a44a483cf14be)) (q (w 0x12ac1c08db5104a 0x205468589370776 0x11ac6eb881d1016 0x2c5c22589310eaa) (w 0x9742ef88271042 0xbc45e988248457 0x24d461585290b86 0xa7c15982b514be))) (q (q (w 0x209c23588210456 0x8ae12e8dd70bbe 0x34e212ec95b1909 0x26c46cd4bd39ab6) (w 0x375e2af855a9363 0x19e2512c5291449 0x178462d8c6912e6 0x1c7c3458147023e)) (q (w 0x1e7c037893112ae 0x1f243e987d10fce 0x8ac26f82870fb6 0x2f4c5f981f68cf3) (w 0x24e438f868b0776 0x2fce104893112ae 0x1f04403806f1b0d 0x361e5e98459113e)))))) (q (q (q (q (q (w 0x29c40a78bf30d1a 0x19e62ef86790bc2 0x31a449b84b50f89 0x55c26f87e702a2) (w 0x8ac2ef86790bc2 0x23dc54a88008cf3 0x1a3647c889911fa 0x2a5647f8ce300b5)) (q (w 0x23e447e8d4511ed 0x15a41fb879a97e7 0x16f42fb826b06fa 0x2bcc29b8915064a) (w 0x1f940e884ff0b8a 0x1f843ef8c5b18d2 0x1f243e987d10fce 0x29d422589310eea))) (q (q (w 0x2e414e4c5b962e 0xd541ac8b07021e 0x14443c1830f0696 0x307c0a340b9909a) (w 0x1a3449f806f144a 0x34c1dd87a70172 0x361c12e8d0b03ee 0x1d5438f820917a6)) (q (w 0x255c34589310eea 0x8ac62d814f1362 0x177c2f0828709be 0x177c62d81570cf2) (w 0x137c14386790bc2 0x8ac67940b98456 0x1e5453c425d8172 0x9743f484b505c2)))) (q (q (q (w 0x2e605c88131052 0xa7c26f85e11af9 0xadc3f287e70b8a 0x2e605c82b90456) (w 0x54411389190f3d 0x1f2a12ec2f305fe 0xd6615982b51aee 0x74434a86b104ba)) (q (w 0x1f1c3e88ddb0fc2 0x2e40f1822b0412 0x1f7c3aa8a2484bb 0x1e7c2ef87e51262) (w 0x53c12e87e302a2 0x341c3f0425d8456 0x8246dc82d71bb6 0x1f443e387c5022e))) (q (q (w 0x137c0f1835903c6 0xd66115825d0172 0xdb42f0837117c1 0x2ac12c8d0e86e3) (w 0x13fc5908b750a42 0x14a41b887e103a2 0x1d43ea87df14e2 0x1cd40a3806700fa)) (q (w 0x2d844ab87970d16 0x1f6c10485df0fca 0x9743e281170fa6 0xd643f187d10f8e) (w 0x21445e9422b8456 0xd664ab868b02ae 0x19e603781570f81 0x227c4038117028e))))) (q (q (q (q (w 0x9744ab868b0bbe 0x11645f6468d8456 0x21460ab8bd28f07 0x255c34583590f06) (w 0x376c2f0820914e2 0x8ac12e80b90412 0x24721acc68d0bca 0x44450d878389fe)) (q (w 0x24766c88c13028e 0x286c08b87831005 0x74454247838222 0xed43de87bb06ba) (w 0x51a4d8c06700de 0x2f1a3c1c9b10f06 0x1eb4257806f07a2 0x1e0c419888d0fe6))) (q (q (w 0xe041dd84ab123a 0x24dc49c8d2502ae 0x29d42f0885108b2 0x2c5c3ba868b0896) (w 0x1a341ac893112ae 0x976115825d0172 0x24e425583bb1b69 0x112c15b8c71126e)) (q (w 0x2e411585df162e 0x289441340b984ba 0x209449885df0eaa 0x55c3d180b91042) (w 0x24da05cc22b04ba 0x1c7c6f3822b9b96 0x158458d425d9262 0x1c7c0fb8d6686b3)))) (q (q (q (w 0x5ac2ae41f79262 0x1a364b3821282d7 0x372a3c1c7ff194d 0x24dc49c893f07aa) (w 0x273a428c9310eea 0x179426f885108b2 0xdac265839e90a3 0x94007491d8626)) (q (w 0x2a3a007c3bb07aa 0x157c02b496782f2 0x325c25a8c989363 0x233a4e7c9371272) (w 0x2012512c7e308b6 0x233253cc7a107aa 0x116c4484a8f98d6 0x1cc4604b078fa2))) (q (q (w 0x8140324bc78f82 0x8160b08d2c80cb 0x3052533c28714cd 0x135c5814be189b2) (w 0x2fb60f18d7689af 0x3425f3c17f17cd 0x136469340d18046 0x2e6e31d8b9a982b)) (q (w 0x312a589c4d51625 0x32b450b4c4b8c7e 0x316e0bf8cd6942f 0x67a20dc4190835) (w 0xc3c6bd419f8182 0x30160b28c0498d7 0x33da26cc4d9155d 0x142c1744aaf9b66))))))) (q (q (q (q (q (q (w 0x127e321849e85d3 0x29aa638c1550039 0x137460c4a6b82ca 0x134e26989589833) (w 0x2dea3c6c4ff0f19 0x136c5f7495989ba 0x2c4e3208b1296f7 0x36a23cec63b0f39)) (q (w 0x2eb448e4bef82b6 0x84626a8210923b 0x1c2438e8489131d 0x13561e283a68913) (w 0x24b24c7c30f1889 0x311645f88bb1582 0x2a564828a9511f1 0x1d1249fc3d5127d))) (q (q (w 0x1f8c48288cf19c6 0x325e0fe8ae08e8b 0x94617682511945 0x2334467822d12bd) (w 0x329e2b088da9933 0x12dc2fb85ed0c39 0x1e541558925137e 0xb845798797162e)) (q (w 0x15940b94cd78b8a 0xeec29385b499c7 0x257c5f0851f044e 0x35a24afc0730646) (w 0xfec1964cf385f6 0x10f421f807900ea 0x37c26c85330292 0x31843ec89490bee)))) (q (q (q (w 0x1dd441f88df114a 0x1c4434a89511262 0x117437540758f2e 0x2dec4a48c4b08a6) (w 0x242c3fd806f11b2 0x1d40ab814f0f6a 0x24c434a875512a2 0x235441f88a50412)) (q (w 0x1d605c88df0b8a 0x15a41fb82590f35 0x245419285bd0ace 0x18dc4c485c509fe) (w 0x224c196c797146a 0x17dc41f88a511b6 0x238449887750b8a 0x146410b44d98172))) (q (q (w 0xa2c0b885bd03b6 0x1b2434f86b7055e 0x454324864b0002 0x37c3ec814f0ff6) (w 0x28740a380e701d6 0x18dc23e883f114a 0x1e5c51a869512a2 0xe143da41718362)) (q (w 0xa2e03e806f116a 0x1f642b3c14f0ff5 0x5c4375c0df022e 0x151c1458a1d028e) (w 0x24d42fb852709b2 0x24c43ba85c5050e 0x2e4470869512a2 0xa2e171826282e3))))) (q (q (q (q (w 0x42df87950d6e 0x10b408a81170972 0x51c58e80e701d6 0x1fec0378b7b143a) (w 0x11740ab814f0f6a 0x28d40b88c6908a6 0x236434a879712a2 0x23842e2807511ba)) (q (w 0x20fc46a88c51036 0x2e414388a511be 0x1bc5bc87e680eb 0x5c652a8c3b0b8a) (w 0x1f8c3df8dc91049 0x13660378b78885b 0x1f7a485c7a10f8a 0x23425bdc7bb09b2))) (q (q (w 0x209c3e087e509b2 0x14a45bd882089b3 0x1dd44a885f7085a 0x1364498869502e2) (w 0x3152216c4d91aa2 0x1a544a88dcd022e 0x341e22f87c50f8e 0x36c1e68b851a71)) (q (w 0x1a546db810512a2 0x1194236806f045a 0x1fe440c87b3119e 0x1f5c41d88c71146) (w 0x41626c842d1a0e 0x202c411832d1025 0x197a196c829102a 0xc6c191881707c6)))) (q (q (q (w 0x95404a442d887e 0x2e3460940958126 0x16404a806718ea 0x10b406c80e10206) (w 0x1e8c1558821065a 0x202c40a87c70fd2 0x34943cb87110cd2 0x1dd42fb81b10a4e)) (q (w 0x287204ac9351262 0x1ae40008a3d01d6 0x59413582630d6e 0x28d419285bd060a) (w 0x8a40ed41658f2e 0x1e7c10b82150d46 0x3ac06f813d0c9e 0x13fc28b8519087e))) (q (q (w 0x2dec0b28167060e 0x37340898115022e 0x24d42fb80951216 0x1dd423e89510e22) (w 0x18dc34a879702e2 0x341c08282871262 0x8a408a8a6c812b 0x1a2c02c80931a72)) (q (w 0x36c06a81030cda 0x28744ab82ab055a 0x228c463883b15e6 0x24e40c87b300de) (w 0x12e42df828b1ba1 0x1c2c58e86b907fa 0x45408b8ced0c9e 0x28d4232846d1a72)))))) (q (q (q (q (q (w 0x36c06a868b0f0a 0x255c49887970126 0x20643d9806f143a 0x231c4518cc70ff2) (w 0x2543eb88d31076 0x5740ad84d9050e 0x208203ac07502aa 0x117c3f3409399fe)) (q (w 0x2c842dc8550812b 0x4441ae881303a2 0xfd426084a50942 0x1c5405c881b087a) (w 0x208c31b898912ae 0x373c4af88168207 0x4163d1822719ee 0x84c039806b1615))) (q (q (w 0x24542af837d020a 0x20544058a090a6e 0x255c38088190f46 0x26244a186950d62) (w 0x208441181d10c6e 0x3640ae81551026 0x209c22f810301c2 0x206c0ad87c700ea)) (q (w 0x205a035c8190172 0xc8c1fa84c11296 0x312a06cc43f087a 0x1d5453888211362) (w 0x376c67b88251262 0x1d4104806b17ce 0x209c05c881b02ba 0x53c55887fa80d7)))) (q (q (q (w 0x28740a380df0fb2 0x2bc203ac9570d16 0x5443ec87fb1562 0x1d403787b502ae) (w 0x2e446289570d16 0x346439087ac81c3 0x2f4c6e6890b022e 0x5740ad89570d16)) (q (w 0x1ae03580e102aa 0x1a2c50e86eb028d 0x177c03540e192ae 0x40e06f8b0280d7) (w 0x7446d0822d0f79 0x59662a8890820b 0x309441e845f1269 0x32f20b8c7cb19ba))) (q (q (w 0x5c212aca5f15e6 0x30920b8c29f056a 0x312a145c2eb05de 0xf1c5f0432d8ac2) (w 0x27dc48f8a5e885b 0x233422f87e08973 0x312c493892c89b3 0x17142b08a210a2f)) (q (w 0x21bc438886d10d6 0x5ec11382391386 0x19b602788668cd3 0x5e462f86b78332) (w 0x1bae143806b0cd2 0xbd2390cc011259 0xbfc375881582aa 0x5ec03582870cd2))))) (q (q (q (q (w 0x2182334c2b502f2 0x305c2d1831b1bc2 0x1df43868759087e 0x14a406f892d0eea) (w 0x1f34435880f08be 0x218c3d485c502b6 0x9244378c5f10e2 0x1ac11382391386)) (q (w 0x23a124c66902f6 0xbd4068815117aa 0x317c0cc8223009e 0xad417f817902f6) (w 0x5ec035881514e2 0x92417f866902f2 0xf543924249856a 0x241448087c109a6))) (q (q (w 0x19a646f88d11212 0x1bae2b085c50a2d 0x238446e88db11b2 0x20945ad87e28e4b) (w 0x1dd4255893f119e 0x1c9449889371272 0x1c9611e822718d2 0x236c46c87550659)) (q (w 0x214449888e111ba 0x8f41138725029e 0xcb60358c5f05fe 0x371423d814f18c1) (w 0x24043e086690ac2 0x237c4688909120a 0xbfc113823d065a 0x24fa196c06b18be)))) (q (q (q (w 0x24c449c8de50eea 0x17f223dcc69053e 0x11ec0a889310e3e 0x11ee15b8c69053e) (w 0x11ec2fecaf311c1 0x11ee15b8c69053e 0x1dd46e28151127d 0x241449889371272)) (q (w 0xadc634847b11be 0x53c4fb432d865a 0x7de3a881f71272 0x23743da8daf1169) (w 0x2f54498875503ee 0x11ee17f822714e2 0x17c4630814f1b89 0x24143e083d51272))) (q (q (w 0x8f423d88df11a2 0x2f540fb447b85fe 0x2f5412e466994e2 0x29c42fe866902a2) (w 0x11ec15b8c69053e 0x9760358c5f065a 0x97446f8bd51be5 0x29c423d82b718d2)) (q (w 0x976196806b18be 0x1f8a196ca6115a5 0x1f7a23dc8cf08be 0x1f9a392c8cb08be) (w 0x331c22f87a98b8a 0x95439285290bf2 0x117c37547458e8a 0x2244450889d1132))))))))) (q (q (q (q (q (q (q (q (w 0x2bc2375c89b0fa2 0x20a43f3880f822e 0x312c4a48561198e 0x23f41708bf2902b) (w 0x20542e2890290c3 0x20566f488611292 0x312c2b0809511a5 0x25640a84d90e4a)) (q (w 0x1f8c60f8af11049 0x1a2c04a8815919e 0x255c3aa87750f0a 0x1d1204ac6eb1262) (w 0xbfc14f89310eea 0x2f62375c095044e 0x1d16413880701be 0x218646887e5113e))) (q (q (w 0x9740ad81550dd6 0xc8c5ea888e8dd7 0x24b43ba870d087e 0x226468c845f0b8a) (w 0x1f4444888a1113a 0x3112386ca71113e 0x1d543ba8c1717aa 0x14a44a489311876)) (q (w 0x2f5445d486394e2 0x286c41087bb12b2 0x22fa431ca7110c6 0x209406f814317aa) (w 0x233c3df87e3183e 0x50e538886311f2 0x218e3e28cc10fcd 0x234c3fc82e11ba1)))) (q (q (q (w 0x13ec255886308be 0x1d543c285a30776 0x11ec22785291262 0x50e38681430e4a) (w 0xbfc0b881df19bd 0xbc0a182271946 0x1d143f2417180d6 0x1c340b8874591a2)) (q (w 0x5740ad81550dd6 0x335c449417184ba 0x238446e87d90ff6 0x228212ec8a5107e) (w 0x171452a87e7101e 0x2372375cde91292 0x31a46f186eb0456 0x2fcc4ab868b0eea))) (q (q (w 0x17e2115c9310f0a 0x12dc4a486eb8f32 0x247c3ca85c50ac2 0x238446e87fb11b6) (w 0x214446a88a5107e 0x1e145f9822b02ae 0x8ae49887550eea 0x1f2c6fa80df12b5)) (q (w 0xbbc63484b799f2 0x53c10e8c7305d6 0x1e1a10ec2d70456 0xa2c48488df1b8a) (w 0x242448289010ac2 0x97210ec2d7043a 0x1f62115cc690cd2 0x2c64452883f19ae))))) (q (q (q (q (w 0x20a408187e684bb 0x1dd43458de904ba 0x13aa12ec93112ae 0x209440284b500be) (w 0x213c45689070fc6 0x244386825d11ba 0x17e6348de30456 0x1ed440d80711169)) (q (w 0x55c5ea81f712fe 0x33e202fca7100be 0x54417582ef0cd2 0x2f54460405f80be) (w 0x1c7c4828dc51846 0x17c46f828b1262 0x5c41248a71043a 0x31542e2872080bf))) (q (q (w 0x228444e88990ac2 0x29520fbc89b1122 0x19c436482af0206 0x331c61d8273045e) (w 0x25246928de9035a 0x1a2c498877504aa 0x1cd4294891312ae 0x10cc59b421d8f2e)) (q (w 0x1f143e38b0309fe 0x3024469422b88be 0x87426c822b198e 0x1e5c39a89310f0a) (w 0x2012124c9570d16 0x9563f188250206 0x1a2c5f98249119e 0x7dc49889570f0a)))) (q (q (q (w 0x25643082d7012a 0x22a447e8cd70fbd 0x1dd46f4821d108e 0x2f546e141f79262) (w 0x1f143e3811712b2 0x27a210ec45f0f3e 0x8c4155846508da 0x1ecc3eb861d0bf2)) (q (w 0x244c4888cc711a6 0x7dc3928529043a 0x1dd43c287350d16 0x29c4498879712ae) (w 0x2d7c41241f78e1a 0x87646787e3183e 0x1c343a2814303ee 0x56c0ae82d7012a))) (q (q (w 0xa1c0b8805f02aa 0xadc4e6802e80bf 0xeec49c85fc812b 0x50e52f85270b66) (w 0x23443f28b79104d 0x7f411080670286 0xacc50b8cad1852 0xbc4e6823f053e)) (q (w 0x17c04a8c6912aa 0x298c50b409580d6 0x1e1469e88e08287 0xc9a0b8c931139e) (w 0x7de46f89091b8a 0x2c643c281330c39 0x2bdc44941339262 0x23143ec881b0ff6)))))) (q (q (q (q (q (w 0x157c11081c70266 0x231403a881a8463 0x157c11880670266 0xc6c32f8cae80eb) (w 0x45c4978a050776 0x20a43f388a101be 0x1d447088d31012 0x157c101814303ee)) (q (w 0xbc17d82d7142e 0xbe45488c6900d6 0xd203ac05f012a 0x154c1d985a507be) (w 0x23c0f3834d19a6 0x286410f804f01a2 0xbac1778c290332 0xbec656807502a2))) (q (q (w 0xbe4035802f14e2 0x264201ac05f012a 0xa7406880f30912 0x1d616b8223009e) (w 0x4ce11085530c8d 0x4cc10d8a7117e1 0x7dc03a819b02e2 0x80c0a1855f05ae)) (q (w 0x45c30c4075942e 0x3cc36e88350e12 0x71c03380d101a6 0x87c111804f053a) (w 0x34fc01b40f385ae 0xdc14d810e806f 0x1d422780f30336 0x80c17a84170506)))) (q (q (q (w 0x55c0a78a91142e 0xbe417d802f006a 0xd602f806b012a 0x273465182371851) (w 0xbc11f8cad12aa 0x16ca03ac05f00d6 0x23c4cc8cd1180e 0x88c027855301a2)) (q (w 0x140432f4095843e 0x34f2079ccd10b66 0x21a2099c9310f0a 0x1f9c4618caf00e2) (w 0x5c646988290f86 0x1f944138af7113d 0x5c20fbc8d1100e 0x8c646987e708be))) (q (q (w 0x157c0e381f70266 0x4cc65982208267 0x50c04a819b01e6 0x2a445388a170406) (w 0x8fc03a82d705f2 0x5540ad815d005e 0xd6035805f006a 0x1f7c40081031041)) (q (w 0x227202fc8cb1132 0x209a03ac8cf04aa 0x1f9444f88070206 0xf4c373409591a2) (w 0x224c4ae87ac81e7 0x2a4462e81428267 0xc020fbc23f139a 0x1eea00dc5210036))))) (q (q (q (q (w 0x1ba211bc8f9045a 0x34dc66e85f90a52 0xd62f080348493 0x3ca12ac6f10655) (w 0x9760b980f3879a 0x209460f8b550f7d 0x8d417f428b82ba 0x45c168429b85de)) (q (w 0xfd4251432785c2 0xad44b343d38222 0x30d465243df82f6 0x323220bc955047e) (w 0x237446c88db123e 0xbc2f0806a8913 0xbec5e58c4a80d7 0x71c16744a3844e))) (q (q (w 0x154e11c86b68a03 0x20f2099c1331139 0x1e7a25bcc2b096e 0x1d443d987a31baa) (w 0x25f449c895d0776 0x159412e45fd92ae 0xab42d185c704bb 0x1ed448f89491896)) (q (w 0x20fc46d87d90972 0x236446f88d5114a 0x31a431b87590bfa 0x37c4ad87508cd3) (w 0x237441287e31272 0x89c3348671919e 0x9a40af82f305fe 0x31b42a98c69096e)))) (q (q (q (w 0xbfa334c06b006a 0x12dc33482ed047a 0xd4636855318d2 0x1b345e8466980d6) (w 0x14840d482af079e 0x24e427585c91222 0x349449685291bf2 0x30943748cf909fe)) (q (w 0x25f43c187271a6e 0x1e5c39a892512ae 0x12ac3d38d2a855f 0x24e427583bb0ea2) (w 0x97235bc95712fa 0x312c2d185c70352 0x1d6448f89491bf2 0x235446f88d90c6e))) (q (q (w 0x1ed446e883f114a 0x89c35b88db0912 0xabc13482ed05fe 0x154c3cb8735050e) (w 0x976035803518da 0x20f4612845919f1 0x116455488ca855f 0x2f4403486508913)) (q (w 0x134c0a380eb01ce 0x1f0422b811709ae 0x23bc44f8807104e 0x134e4688853115e) (w 0x134c22c8489119d 0x2c0c219851e8913 0x1fec40d891f09fe 0x231446e88d911b6))))))) (q (q (q (q (q (q (w 0xbfc11384891126 0x53c12e82af05da 0x1a2c33480ff02ae 0x1e5c39a895712fa) (w 0x31b42a986370eb2 0x2bb212ec06b006a 0x1f2a157c5c305f6 0x30ac3c18c270206)) (q (w 0x24b2081c2ed0ad6 0xbfc3cb8925055e 0x1d463685530206 0x1a2c0ad815500be) (w 0x36c18042af92ae 0x2c0c60b8465166e 0x1fe43d987d709fe 0x13641a0822b1032))) (q (q (w 0x142c1c182af02ca 0xbfc1138c4b0b46 0x25402f85290206 0x5540ad815d00ea) (w 0xd4636855304ba 0x1cd44ab868b00d6 0x8ae31b87590f2e 0x1d404a8df900bd)) (q (w 0x37e44ae87ba84bb 0x31a44ab897d0972 0x24e41e58992855f 0x14bc2988a6f0b92) (w 0xabc47c88dd0f7e 0x1e5c4928d7d14be 0x25743e042af98d2 0x544157890511be)))) (q (q (q (w 0x31a425b81e904ba 0xabe4ab897d0d16 0x19621a0cb950655 0x1d404a805f0a52) (w 0xad417c82af02aa 0x8ac14f82b3056e 0x255c3cb868b124a 0x370c40b422b806a)) (q (w 0x2f844348cb8855f 0x23121e5c2af0646 0xf0c3ec44899166 0x122415783cb17c2) (w 0x1c044ba806700be 0x255c0cc8a190d16 0x57c11e8c69096e 0xabc3458074855f))) (q (q (w 0x8f417f82ed12ae 0x1ac1158be702be 0x170c2514075806a 0x17f446c88df1292) (w 0x19c431b875918d2 0x54417982ff18d2 0x1ba203ac03500ea 0xad469b8c251bf2)) (q (w 0x31a403a829f0566 0x1d601a822b17ce 0xdb46ee80c3001d 0x24e449b87510956) (w 0x2864614400f94e2 0x38417f806705da 0x25242e184a3118a 0x235c46f881b11b2))))) (q (q (q (q (w 0x1d6415b806b001e 0x255c4be81330c6e 0x55c01a822b17ce 0x352c3a8400f80ea) (w 0x209449c81470776 0x1a2c00788dd183e 0x1d40ab814f12ae 0x15cc5f2400f8456)) (q (w 0x231c46587b307aa 0x118423384591146 0x255c4be868b09a6 0x168a099c6370eb2) (w 0x27fc4e2820d079a 0x1a421980e70c8a 0x114c581820d8026 0x1ed448f80e108ba))) (q (q (w 0x229441f87fb1036 0x231446c88df11aa 0x255c34581331126 0x18dc3ac87970e6a) (w 0x233c22c88dc81c3 0x3c0708133920a 0x183c03a8157029e 0x3e11580350a8e)) (q (w 0x170c319855f0a2d 0x204c68c8a1c80eb 0x34c50e80d881c3 0x3841678253053a) (w 0x286410f8067038e 0xbfc16b81030332 0x24b414f85c30946 0x1d6412e809500be)))) (q (q (q (w 0x1a2c38a865d124a 0x255c34a87970c6e 0x2560ad815517ce 0x16417f82d70259) (w 0x36c06a81010946 0xab42e1867b0eaa 0x24c45b0829f04e6 0x1f5c6ad8df91292)) (q (w 0x232c40c87f90f66 0x20ec45188c711a2 0x5740ad8155012a 0x1ac0ad8155043a) (w 0x16600780350456 0x1d645b0820d028d 0x18dc08b868b0e6a 0x1f1c3cf89570f2e))) (q (q (w 0x1f6c3e487d30f8a 0x114c392845f0a52 0x328c41e409588ba 0x170c50c84a30206) (w 0x41c0a385f900ce 0x2d8434589250eb2 0x356c4ab87970c6e 0x25429488190fae)) (q (w 0x2560b288610e4a 0x16404a847b1209 0x3c0aa815b02ba 0x1ac01a822b17ce) (w 0x61c516400f8bc2 0x2560aa828a80b3 0x2a466980a1011d 0x154c02780d10aee)))))) (q (q (q (q (q (w 0x29c415a81991432 0x32b46498c29082e 0x3c035823f186a 0x664027400f806a) (w 0x1ae1e18be0806b 0xc6206cc125098d 0x1a8206dc32f132e 0x12a425383f50956)) (q (w 0x4060f08d4281c3 0x191a081c4cd0949 0x1fb418c410786da 0xd611d8034841b) (w 0x376452e81fb18b5 0xc4c1ec820c843b 0x8ec0cc821e8457 0x29740fd8dd88477))) (q (q (w 0xa2e3158d6884bb 0xabe5568b471575 0x16ca15bc4f10765 0x67c14e81b90366) (w 0x191a1e5c0bd0182 0x35b202ac055009a 0xd7454243cd87f6 0x114e1f38d5487b3)) (q (w 0x233222ec25917e9 0x2b8a23dc82309b6 0x2d9c32f448986ce 0x158451d44a386da) (w 0x18c225bc6351a66 0x2834625407580ea 0xb5c46987551af2 0x326436586551252)))) (q (q (q (w 0x233c23d806f045a 0x312a25cc819022e 0x33dc1288abb086e 0x35e43aa815d094a) (w 0x28a42a88829144e 0x27cc00e834706ba 0x27bc2ef8a03133a 0x946412882109fe)) (q (w 0x94421bc1551915 0x11ec4f7881303a2 0x1f1c22f8a7106e2 0x267400e815b09b6) (w 0x107a128c5df1406 0x35e40aa8ac31916 0xf8c4e58781041a 0x26744f9801d1652))) (q (q (w 0x12e625c8d6a898f 0x232c448815d0f66 0x177c50184c704a2 0x74538837113de) (w 0x25ec6454251933a 0xd746bc8075094e 0x14a425b8a871052 0x204c0e8882519ee)) (q (w 0xa7c06882fe86e3 0x24942d98527159a 0x15445438743044e 0xdc459483e306ba) (w 0x1f1c0e884ff08be 0x280c26d88131042 0x21403389ef0bbe 0x267400e815b04a2))))) (q (q (q (q (w 0x12de25c801c86e3 0x234c4aa8ca31bed 0x356c1f08a2b05ae 0x1d2432e88190ff2) (w 0x74446584ff0aa2 0x16c42af89ef1122 0x5544ce801d07c6 0x2ca41ae8a87044e)) (q (w 0x1ecc27f81d1096e 0x11ec1b888cb1122 0x27bc2ef8a03003a 0x9444ce808500ce) (w 0x29c44ce80031ba6 0x2fa409a8aec810b 0x1afc6458bd504a3 0xdb45c68c8f1652))) (q (q (w 0x2140cd808b145a 0x27cc001801d14e2 0x10bc3124085933a 0x137445c419b8852) (w 0x137445d4371903e 0x137445f44299042 0x1afc012442f904a 0x17840424025803a)) (q (w 0x143c0c08dac810b 0x1b7426e88388973 0x20a426e88c2898f 0x25dc26d86dc89a7) (w 0x232c26d88208a2f 0x233c26d88248a5f 0x13fc52985708a63 0x266c2b085df1406)))) (q (q (q (w 0x12941ae84ab0982 0x7405e80bf0952 0x21428b85310a5e 0x10d43b0456b88f6) (w 0x66c496893b0eea 0x99455285f6886b 0x1d43a182f1124a 0x33dc0e8845f0aa2)) (q (w 0x136c50488130f8e 0x1eca03ac5290c6a 0x57403a8891096e 0x744ce8d6f02b6) (w 0x177c501847b0a62 0x30c1ae8d7913de 0x1d604285171af2 0x82c0cd877d1259))) (q (q (w 0x14a426d8a0919e2 0xa740d982fe8337 0x17e402d829f04a6 0x82c16b877d0ece) (w 0x66c66384ff0f1a 0x27bc03a899b0ac2 0x280c294847b0c6a 0x14c4042856b0bbe)) (q (w 0x8d4658405b8a5e 0x3203ac26518da 0x2e3c2ea82f10aa6 0x177c03a862d0c66) (w 0x26746b789f31af2 0x16c0428517003a 0x2824678843480b7 0x1baa03ac52909b6)))))))) (q (q (q (q (q (q (w 0x289c49287550f0a 0x28a457f84650e86 0x13fc2b085290c6a 0xc6c3988b368337) (w 0x26542b883b30f0a 0x13fc00e80c30956 0xd740cd8d808367 0x228c4638cc70366)) (q (w 0x16c4cd80751076 0x27cc23d85df1406 0x14c4297801d133a 0x30a02dc0850a2e) (w 0x16c1b68bd51af2 0x267453880850a2e 0x27ec4a6885480b7 0x744ce8d6f1af2))) (q (q (w 0x12f420240758012 0x7425484a70367 0x241b780550417 0x1564ce808500b6) (w 0x15202dc44f18dd 0x80c33340558bc2 0xffc5c7826502fe 0x10d600e84c115f2)) (q (w 0xce2a0803306b5 0x1d5451384ff15fd 0x12de31a85610b36 0x15ae41184dd1179) (w 0x12843c983f517ed 0x12dc2cd835d0eaa 0x158431a85290b8a 0x61c02745fd8ad6)))) (q (q (q (w 0x28a43bd893a8cab 0x19664748cdb09fe 0x23d466d85611645 0x199e294863511d2) (w 0x18d42b08a5117ed 0x80c2c68aec8cd3 0x16362608b9702fe 0x2e5c2c6885f04c9)) (q (w 0x19c600e8d6f0982 0x19ee189838f073d 0x145c1b78b090415 0x15400e83e3010a) (w 0x107c0e083ca8417 0x348c50f820d0a8a 0xf2e1db89f1013e 0xbb428bc5531851))) (q (q (w 0x302c1e58417047e 0x2b0c5718adb0b1a 0x1e9c4f980850982 0x82c02a801d07c6) (w 0x33a46b18ae48797 0xf8c3d389f315c6 0x5740464417803a 0x2b0c25e83191806)) (q (w 0x741f187a7082e 0x27c61b455393e6 0x41c32f808d180e 0x27cc1f180850aa6) (w 0x2b0c25e820b0012 0x7402a83cb082e 0x7dc6588dce8417 0x2b0c261815b047e))))) (q (q (q (q (w 0x1542ef83cb082e 0x30da2a9c20b003a 0x197c2ae8c070432 0x29c42a98d63020e) (w 0x105c56184bd0416 0x741f180850796 0x83202ac9f300aa 0x1282042c46f08ea)) (q (w 0x41e00e89990886 0x82e3c085110b95 0x2161f184770109 0x172a02ac5e100a9) (w 0x2f6c1b6820b06aa 0x144428985ac841b 0x15602a899c8797 0x3074515898d0281))) (q (q (w 0x105e40b87f7111e 0x129a02ac5e100a9 0x204a2a9c36f1612 0x1282350c88f09ba) (w 0x2e5a35bcaf906e6 0xe5623b8adf072a 0x1b2644884db1025 0x15440884dd10f1)) (q (w 0xfd410584a089bb 0x17ec3ba879317ee 0x18d442484d30b8a 0xdc456f8475089e) (w 0x13ec23c8d050552 0x267400e8b311402 0x11e6214856b09ba 0x10d22fdcb5d15f1)))) (q (q (q (w 0x10d600e8b8f166a 0x74154815b1a09 0x2e1c51446cb89ba 0x11e42278445085e) (w 0x1774500801d09f6 0x11e62b5899d0852 0x17f41ff8ad5085d 0x7423c83bb0bf6)) (q (w 0x10a42ee8a0106e2 0x11145e74479933a 0x177400e8adf172e 0xffc56a84348bfb) (w 0x134c2fe84fb0bf6 0x17741b8801d08f2 0x111456b4435933a 0x2f4226444595be))) (q (q (w 0xcd64ce8335098e 0x1a21bc4370039 0x10dc19a4479838a 0x1adc25284fb07d6) (w 0x1a8221bc01d15ae 0x157c2ab81c7141e 0x1df432e87590b36 0x10bc29485f90efe)) (q (w 0x18d42528111086e 0x13ec1dd842909ba 0x10de2e2801d0d96 0x1e4c53e825f0d41) (w 0x10bc29485f90eea 0x10dc1fa83ff15aa 0xdc44ce86350b8a 0x1b2c27d842909ba)))))) (q (q (q (w 0x4d46454437803a 0xfac2bb83350c66 0x19fc4e94335803a 0x1d7c3ab865d124a) (w 0x319a2fdc01d0c6a 0x166c2af8b8f02ba 0x13ec1dd86350bf6 0x10bc29486a1003a)) (q (w 0x129435b8111066a 0x1b2c27d842909ba 0x111421b84d31446 0x1774500801d06e2) (w 0xcd621a899d14e2 0xbe417d8479098d 0x27e4318810105da 0x17e40c381910b86))) (q (q (w 0x1b1449286a11792 0x14a42cd875f0eae 0xd441a9855f0afe 0x2b544b18b8f085e) (w 0x134c19a840307fe 0x13ec1dd86cb086e 0x28042148435088a 0xdc426e8a710bba)) (w 0xcd600e8635133a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,136351723815006),(13,487301631484064890391735115939970007236679),(14,1835103),(18,8412670174545568653407),(21,14362787926),(22,82209907541635740163252238),(23,11677712430),(24,954875282531164297),(25,41210936182490236991306928409143279750),(26,1085468127255666827),(27,8892123369431062618246),(29,891425031574052344718489354278),(39,96768768655499),(40,9335169523762295701716),(42,1499231),(43,1062978719843729580),(44,1053938529602715687),(45,123709822804049),(47,10552501466254229160030),(50,130302598029450),(53,100949475365906288218857486),(58,9335133493864824922207),(63,1292559484488859662),(66,76473450448213247967027407),(73,113255536713758),(74,1288161449923706959),(75,1288077325875011598),(76,24846642980786600741089406530492738447876611489798),(77,15385071005063971299375),(83,2535548817783202240660741470543901),(84,1139543212648169648),(89,9335151511563211866289),(90,127242468005662085500534803),(92,824229107063308335),(97,14765605011),(104,851281496924872839),(107,963870386016665623),(108,1026931779137937547),(109,76472970774313388866068634),(112,500174324238152177998925324310),(119,8670996659617236861067),(120,118477903405421912725274630),(121,122407908650548009959440401),(125,117659959230615),(126,12322934001327489499150),(128,129207784300683),(129,139102315061402),(130,72544182901655031775617067),(131,72845898176573170511331423),(140,11585037196439035723823),(141,1085495068646301872),(144,163425615864559321056148537350),(153,9150666047630171045977),(161,76171477306278362813399208),(178,1117010365533331514),(180,91819019944070),(181,8670987639219748421766),(182,12215287987),(183,124804368777350),(184,76170222770010281481306200),(185,14905419600110310195234),(186,92918531571846),(187,99515601338502),(194,194620672491619),(203,10847144907794660253702),(205,1393961290849851796679093397916780905929916441),(206,139104060407989),(207,6789226073525710971027),(208,100066833784966),(209,100067236438150),(213,7302553858654636807934968194465862),(217,1013431426556256402),(221,128655277023401),(233,2170465435547780508135207559380998),(235,163425616307353245215308726278),(236,10994736874783114616842),(237,10994736881380184383498),(241,16980582641),(242,128654538801323),(243,128654404575370),(251,76171477306278363350294684),(258,1819518574713471015),(261,76171477306278364961136840),(262,76171477306269019514994895),(264,555396320233986056471815483610283811291146),(270,9335169526511544582318),(277,76473708761178723652837576),(280,76170222770010281481306233),(283,1080943082251624495),(285,1085468127255675049),(288,1085463728604979342),(289,819754100107386934),(291,1139543209292456105),(292,62478827583201967923753838679862222904),(294,1121528812259319953),(296,76473229073766966828966043),(298,15052930516600733884422),(302,9335137998015013822638),(305,11289668611578937106450),(306,1080994218401956012),(307,136355885252788),(311,112443752373287389384835154),(317,132505043869801),(319,1139547611097038878),(325,9335137994166387581104),(333,101166815223965),(343,9335169526511544533203),(347,8892357580805170086086),(372,307042983687456028022492430370),(379,8265069165717538734161),(384,247614002861602096447494873094),(389,14794739153262386675778),(402,576524530555273298),(403,11585118260681968443421),(405,12027664488512367419398),(406,309519165960727831065789857834),(410,14765637727),(416,1744480366323456663760408087183366),(419,1026934528051200142),(422,64684873982283097050497158),(427,134704738697353),(428,38690238436166247341867100),(433,1486230763086635018),(434,1486246156249423882),(440,15369617503),(447,9187505493132019638479),(450,132506722099345),(451,1630361895557636173),(452,28411490944058791454490638),(453,70730277978735121440293067),(458,76472970819353783857504465),(460,62871780364736984255660168),(463,120960642089162),(485,16175112400),(486,2028456387020017684960776139390982),(489,120951849705499),(492,1630414672719831082),(493,932357836364963985),(495,1135039609530818716),(496,32644945066126123295170586),(510,1522263958689046546),(521,11437526291494759424041),(523,510078448904709590267877048334),(525,8855450582408893153424),(527,14564368538),(529,9187523507530797392056),(532,13825261663),(534,100949475365900790123339790),(535,131955220676703),(536,36574286115857430265389106),(546,1058471271858905303),(549,3416427),(553,132505043869835),(558,17115838850117075753968011585983234058),(568,1121521666105204940),(569,1026940026482163865),(573,128657222615135),(574,3481903),(577,8301953677456122576942),(578,1121521666105114777),(580,9187505493132019622091),(583,76473708761182573084483798),(585,1117015867454570648),(587,819754099772031030),(588,9150593986187239162008),(591,34155991763781452579602449),(593,8670996649171406602394),(603,309519165923820844765281910858),(604,15772459182),(613,9298240006267967611082),(616,1139536065151606984),(617,138552290541663),(618,100948885029553636389298190),(619,10551974491763392094230),(620,8634040080387332194393),(622,13825204278),(624,129207784038539),(625,32644945196729962531840047),(632,1085492868750647503),(640,1414224295265525810),(641,114852675792881974466011165),(651,70730572987011117943742636),(653,91277773661069779199713294),(663,14362132575),(664,131955757547615),(667,4722848424660931526698),(668,6288294709540321106910483858055195),(670,927841582420713487),(672,136355549880488),(673,131957033337000),(674,136355079848104),(681,120960239394955),(684,129758144315562),(691,123155570753564),(693,128656685744223),(696,14020088512500718198876),(697,4103505916690493054526937070523963172245274690),(698,13429788193594314162220),(704,623996741318188052621787824276),(708,1135039063399170220),(709,1135037413930541228),(710,1139547060267851949),(741,9298244509318241714379),(742,13724936103172250435636),(747,1117027413601517748),(748,138554908508340),(749,136355079839912),(758,2535600816102142132265419658395682),(760,576514084926357584),(772,1666460512772571166),(777,13355924648406880313355),(780,232750863449850680044907839502),(784,932341891634348167),(786,4280113056093288677446),(788,101716369547318),(795,28455207006),(802,14351864145614343323654),(803,963884133267914886),(804,14499438098204019736582),(805,14647012050793696149510),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,96768768434215),(811,20106865613482366968483541180318138385),(812,343045836670826190227405340703365945679960),(813,1116992771535577142),(814,3547451),(815,129206576603334),(816,623997044324487280414646984908),(817,38690238458679296669483064),(819,41875712484231709464086996717021102160),(820,2535588436701675486993223508443216),(821,3481873),(822,1053939081573400742),(823,810742502202146832),(824,76473708756669077181292639),(825,4722789847075960176654),(826,8302025743848468275343),(827,3514649),(828,9150274177276777324559),(829,130306893594829),(830,3416349),(832,3209985700644520189978),(833,3023135),(837,3514655),(838,28411527860067136033734670),(839,14647165183078376472610),(840,14794739135668052885538),(841,14499591248083033849922),(842,28992077918),(843,503638508511075218679651362702857299361826),(844,229255959691314),(848,13825204282),(850,117570471193471488694116358),(851,96218677321870),(854,108202698242195238399959087),(856,3547439),(861,309517654766519300482801418300),(863,1026944424327389391),(866,3547447),(868,14362075194),(869,113257818611769),(871,125359426871496),(872,2744635),(876,37783396402912796736946231),(879,932341341543014539),(880,2028448957264014187361744988487686),(881,14647165200672710262850),(882,108202661326189092844003375),(883,14942313105852063088706),(884,98967590600806),(886,1080944184179867760),(889,3187019),(892,2892111),(895,3481935),(896,3514703),(898,3187027),(903,188574029594706),(904,3449175),(906,3514711),(908,307039356319737415769300418588),(910,1116972981198831736),(913,123615100291544634567647238),(914,963853891262005337),(916,5756032695184325312527),(917,130307833077937),(920,3383655),(921,9298217484420801749146),(922,3449191),(923,1085485721589465289),(927,35062464555869065940647974),(928,2973999),(931,100063611895862),(935,15200693644017212915800),(936,1080977169931051089),(937,1288077325875011610),(940,3481969),(941,4722762847470307696671),(942,1135039063265034447),(945,103915594293390),(946,4280126564142317912106),(951,132502896591014),(953,1544791853705740358),(956,139100838338653),(961,810742502202245148),(964,1085489020191482032),(968,4612194984016132948048),(969,3383667),(970,563016480183779388),(971,28186771550),(973,2454431560583041301546289728946210),(974,4612194984015461744688),(979,117661704511693),(980,1134990677102207000),(997,810742502202212376),(1015,1085463728873414798),(1030,4169319985712931749905),(1031,10551929455767118389273),(1034,10552618591730646843504),(1045,3691784811453211507453265604501529),(1046,819751350858530950),(1048,819735405792378934),(1050,80273610948666),(1054,963869287847886934),(1056,72846488503903778604712080),(1058,7822338331537795268742),(1060,1139547061341618381),(1062,9298244509318241714380),(1066,9335151511563212128460),(1068,1135006073687965820),(1070,896312544523829383),(1076,3247018808625449869326),(1081,132502963200081),(1158,8412526041763293757582),(1159,12322934001327489499206),(1161,196819561537571),(1162,13355929156955920621615),(1163,113813011112078),(1164,11142049619144025038865),(1165,3383583),(1166,1135036313881985229),(1167,1117015860474355808),(1168,7140022271288023457899419850752092),(1169,819708464468508697),(1170,3449209),(1173,316949224343182218854402818104),(1176,27717009502),(1177,264950604278680886788049158182),(1178,4722911482202540408888),(1179,576514084926357592),(1180,576514084926324816),(1182,38689574254271261716135983),(1184,1080943081916342302),(1185,3481959),(1186,4722848424660931493926),(1187,648574424588738575),(1188,4464634545523806421080),(1189,129207381934287),(1190,134704537428114),(1191,2596428236058895349062786290679850),(1192,3547423),(1193,11142297321521979711530),(1194,132503769112745),(1195,28723642462),(1196,576504185093308433),(1198,12987016787982040104977),(1200,10551974489564368805902),(1201,76473708734157127096631496),(1202,1062978716488294539),(1204,13872496542762679066649),(1205,139104596893867),(1206,1139543212648366288),(1207,914316493377355804),(1208,1139543212648317130),(1209,1012721393541574235948121702410),(1212,309520072286103623964014600221),(1214,3514721),(1216,2089320948200596116642836349575182),(1217,3449143),(1218,15532703475857474396182),(1219,10589007612394208985168),(1220,3481963),(1221,3416379),(1222,2580767),(1223,1008923428546789520),(1226,1026944424931369167),(1228,1085491219147604166),(1229,138552827412575),(1230,14362984543),(1231,316949224343213723158590046230),(1232,1292563332980850710),(1233,1292563883072208918),(1234,16926990787606746511884302),(1235,16980418780),(1236,4464503924087350042638),(1237,28413003779752411055472662),(1238,2547999),(1239,1292565532339650582),(1241,38689426680315922522431502),(1242,1544761063621574670),(1243,139103523545288),(1244,1396148323769171990),(1245,2892119),(1246,8597119600884155211944),(1247,3416445),(1248,139104060407965),(1250,14315123807345938333762),(1251,16980418748),(1252,120960171851915),(1254,132503769120943),(1256,18136064257745605194104854),(1257,1414163272303042586),(1258,139103322128538),(1259,68010231755555856700014646),(1260,138547123134494),(1261,1080987064529297504),(1262,2744607),(1263,2951834874649078087697),(1264,138555109933185),(1265,136354475286558),(1266,136355549806721),(1267,1117015865105063990),(1268,2535581007851665260734022372622370),(1269,1135039057694302232),(1270,139102986313901),(1271,117659421892654),(1272,7674777888649368436870),(1273,15369683039),(1274,128105319817359),(1276,13825851438),(1277,120960373612683),(1278,8892344067255361183910),(1279,13208413754460270542886),(1280,136353267253343),(1281,136353804124255),(1283,65977879126102),(1284,128649773473822),(1285,1053965465020031072),(1287,1414162722278686746),(1288,4280131072690821414986),(1289,136354475286630),(1290,28411527860064937010446350),(1291,1117025214578163880),(1292,100617059377294),(1293,10469818395),(1294,576512431430483982),(1295,132505715417264),(1297,139103993348301),(1298,8855401009271242760281),(1299,3383659),(1301,94905289007684416478355482),(1302,1053938531213361290),(1303,1116994424628682904),(1304,15385278170646830268458),(1305,972895727079022663),(1306,3449203),(1307,3039547),(1308,68916704763853643288092819),(1311,132502963200105),(1312,76171219020309195453202601),(1313,9335079440223466274955),(1314,1711436585998450748),(1315,8053899350),(1316,76472970774312289354465422),(1317,968387732895285383),(1318,123153356161078),(1319,19940691831599649017217128282678812719),(1322,138555109056542),(1323,13208332681418425950255),(1324,1630414672786972770),(1325,11142315338119445266446),(1326,1139543212648317098),(1327,4722911475605470642232),(1330,3121529),(1331,83568722632727),(1332,132506722107567),(1333,2028404386284037923462673126735878),(1334,2028404384168011861222355525255174),(1336,227),(1337,1008906378531954727),(1338,3416435),(1339,4280086008654115258390),(1340,8855139796093801996316),(1341,1873523286328262670),(1342,1666400589724663858),(1343,1414163272303042602),(1344,1878034033922203690),(1345,2213875031462549700630),(1346,1630361895893024810),(1348,32340979549720044529565710),(1349,1396148323836420118),(1350,9297987774448909254812),(1351,8634085150470546735193),(1352,1135039609597927580),(1353,1117021362126258219),(1354,111834936590391012961943602),(1355,129207784136843),(1356,14020592919508079771708),(1357,113813212414094),(1358,129206509420686),(1359,1414234190802993194),(1360,16710811702),(1361,112443752373287389384572978),(1363,10551960991960700018710),(1365,18136064262251954405949466),(1366,1139544862318485724),(1367,8855139796090580492315),(1369,1121521666642092234),(1370,1666385743700254775),(1371,15772237994),(1372,1139536064144818376),(1373,136355885244596),(1374,1418692713071067178),(1375,9298244509316631068777),(1376,1135020363916157006),(1377,1085491220020134095),(1378,1139543211977146575),(1379,129206710821018),(1380,75264635327079109363335352),(1381,13577871088677286715472),(1383,14020088508102268911676),(1384,8412728726839155613899),(1385,13577366650333239574576),(1386,1085492869623087313),(1388,968388282987135177),(1389,9335137998015148269772),(1390,9150670557827808493768),(1391,1026944424662982860),(1392,1026919682631098536),(1393,1121521666642092236),(1395,132506990543023),(1396,1026944424931434711),(1397,120960843423946),(1398,139104597319868),(1399,6715398548333900587023),(1400,1288077324264357913),(1401,563016480183746616),(1402,1292566082363932698),(1403,26296350451642499535708185),(1404,1053963273178300620),(1405,28411823044005510452002830),(1406,132506990739625),(1407,13356005721448725102666),(1408,76171219020335037466517712),(1409,10551960980964509982742),(1410,96218677100583),(1411,963853889651286074),(1414,1292563883072307222),(1415,16616688732437931716369072554770653190),(1416,13577312604388730871887),(1417,1585333595798102089),(1418,1139536064144801946),(1419,27918336094),(1420,4722929486155689426973),(1421,4722929496601989464156),(1422,15052993570294320398402),(1423,15200693646216236204092),(1424,4722789853673566847002),(1426,4722789852024635015190),(1427,38690090763120168722120729),(1428,1085491219147604103),(1429,8892141388229699272872),(1430,1950088878576943126),(1431,963884683359764680),(1432,1121520017039089872),(1433,11811659833),(1434,130307229155533),(1435,13208413754460270772294),(1436,129207784259659),(1437,96768767647783),(1438,71032804631084653700833480),(1439,103915527168138),(1440,11437373169657520209951),(1441,1896072624640639014),(1442,4722789854223926706202),(1443,1139543212648267957),(1444,12349472829),(1445,13577871061738244931632),(1446,132506990280809),(1447,100949475365906288218857546),(1448,11622025295916583059516),(1449,8265082710607321956496),(1450,1288072926217846801),(1451,14765211731),(1452,14764630043),(1456,576512431430516758),(1457,13577600845760602898512),(1458,963853886832238615),(1459,1026935627563204762),(1460,2150183021712667094620374800023562),(1461,9298240006267967496396),(1462,12617908281),(1463,114852675792886373519163437),(1464,1058470171206344843),(1465,1053942371987087403),(1466,4722789854223926640666),(1467,14765211723),(1470,129206508961863),(1471,115154907229775632706363448),(1472,626472924366164552817562976456),(1473,14765670427),(1476,1085496718383251629),(1477,1427417850506677007530128195947216313386287135),(1478,129206576603278),(1479,1139547061006074068),(1480,465561775366858298187848461682597985271839),(1481,1630362445917511754),(1483,1139547061006074073),(1484,113652604392412726822567977),(1485,13577366650333038387277),(1486,129207180632271),(1487,132506990485680),(1488,132506722107537),(1489,9335137999114122969294),(1490,4722875442960160981071),(1491,12322848430735546228806),(1492,67963555842068352477073370509482319890),(1493,13652112894997371207764),(1494,132506923581645),(1495,203423812059186),(1496,117661301424274),(1497,8634067136076064604364),(1498,9335119933581074186256),(1499,28411823044005510452027406),(1500,106391117392786004835549214),(1501,454634856505791655805331191643960242651202),(1502,1026919682966675598),(1503,37782916796577929243353117),(1504,13208413748962376736809),(1505,1540278906014392339),(1506,1950089428668301334),(1507,9150512881256066572303),(1508,1396148323836420134),(1510,10551960978765486702617),(1511,15906521293),(1512,123314123386407213708361757),(1514,9298240006267967553743),(1515,1053965464549842987),(1517,977398780843909322),(1518,1522263958689046551),(1519,2213875031462281166870),(1520,12322888959833724805134),(1521,32644945066125572801159182),(1522,544988887534764112),(1523,139104865837229),(1524,134705946730703),(1525,120960642048205),(1526,16980517037),(1527,10552226713686711427089),(1528,129207784562858),(1530,2089335797133173826439968242941962),(1532,1080943079298834479),(1533,4722789847626051567654),(1534,29922832695026112912244742),(1535,117570471175457090184601610),(1537,9298244509316563935374),(1538,247607957310063223079140941863),(1542,1121528814205788361),(1543,129207784546474),(1544,79170139185167),(1545,113259361722383),(1546,100949106358957323512569887),(1548,576504186167091222),(1549,12617969311018801094687),(1550,113260167282715),(1551,131951865233435),(1552,1085496717980573866),(1553,1585329197751697487),(1554,1116991675178483832),(1555,98967590600762),(1556,8412526042313250930856),(1557,98967590600734),(1558,1139547061005811892),(1559,9298244509318241452204),(1560,101716571013289),(1561,788225053686874250),(1562,1139547061341249709),(1563,8892375604000980631728),(1564,1139543212648366256),(1566,100062739587126),(1567,9335151511563211866284),(1568,1053911039865626654),(1569,1139540463399272636),(1571,932325396946477086),(1572,1080994218401956011),(1574,7505378012114797879950851885645862),(1575,96768768688143),(1576,111610900471954),(1577,319902813784011824389300913127694978301982),(1579,15099740184),(1580,8892357587952868196564),(1585,9298280541963685331113),(1586,684613670324084766),(1588,1117015867252736089),(1589,9187564041576979701936),(1590,139100570378413),(1592,1286239),(1594,1085491219280551951),(1595,136901614207006),(1596,128104850071694),(1597,100949106403997718168330257),(1598,10335526995),(1599,1085467577835462710),(1600,8855364996965891448886),(1601,918845935957803149),(1602,62265435670816832381771798),(1603,1582191371073917348503010435743750),(1604,134702792351920),(1605,10470252679),(1606,1612347497450889254),(1607,1058471270650429582),(1608,128106460790951),(1609,139100503318704),(1610,76472970630178407433207976),(1611,1067478468093370536),(1613,1067481766359851174),(1614,15906463915),(1615,120959836307539),(1616,13651581491132062326834),(1617,103366375415984),(1619,8634085101539662078048),(1620,96768767614991),(1621,833266548055834670),(1622,16175112368),(1623,1135020364117237831),(1626,7896138802688328556678),(1627,6442696720),(1628,62127843434526),(1629,139104060448956),(1631,936862535235526801),(1633,129206509445262),(1634,9298240006267967209642),(1636,139104597016733),(1637,74962440774666399421923508),(1638,74962440774666399421923513),(1639,1139544861445783740),(1641,72846488553454369823391887),(1642,164713282643592123120496281013406914592793),(1644,8855450562615200546984),(1645,138555109974133),(1646,9298276004824792498293),(1648,124806650757288),(1649,1000289707918863523600560095266),(1650,1121530462130864233),(1651,136901815558313),(1653,113643749955257346237980728),(1654,123615100178952994481725446),(1655,1012654900665982928595003260938),(1657,9335137998564904116413),(1658,2013495320),(1659,1080943078694838302),(1660,1008905284121591904),(1661,1085497267669557417),(1662,71032730772026571004960902),(1664,1058463574136578248),(1665,121506236194840),(1668,927840490828922958),(1669,544988887534731344),(1670,927841584031326247),(1672,3039519),(1673,157787704016946),(1674,8633868956249298886791),(1675,70728875855028390225838247),(1676,117657945194519),(1677,963870386016215063),(1678,648550235332927503),(1679,45944494231019391491113007),(1680,1630433370859986986),(1684,86441664356074460052430873),(1685,76473413581743948660441260),(1687,8265069139324829949967),(1688,91282533276818569756532750),(1690,9150688561780017922200),(1691,1080962878159519856),(1693,122408351372412926619615298),(1696,123315045737123898500644930),(1699,123617129618052973334986786),(1700,13651153624428450390066),(1702,1914089222441812010),(1703,129207381909651),(1705,129206576603271),(1707,9298244509318241558704),(1708,1085496717913743495),(1709,963856087935868955),(1710,4612194984015730294826),(1711,1085497267669303441),(1712,1058474019497042121),(1713,129206979223647),(1714,108202698242201285848326219),(1719,123709421117645),(1720,96768768688167),(1721,13208350699117684908079),(1722,8412728728488490205391),(1723,139104865886381),(1727,4722789854223926747162),(1729,1139534413400842421),(1730,1139531664621740208),(1732,13872496542763753201720),(1733,1292566082364039194),(1734,67133518578305132504567109716080394274),(1735,1053910490579599466),(1737,931005871798913141802892345400),(1738,113648177709769989458182200),(1739,1139547057851531384),(1740,1139544862251368629),(1741,94909975115782900746747951),(1742,138554572284001),(1743,91282533384915406173888526),(1744,1080992560945946667),(1745,113253590360079),(1746,8855364976073895190575),(1747,10551893426970099425297),(1749,11585118260682303971354),(1752,702640708787593232),(1757,1080925489059192903),(1758,9150512885652569923662),(1759,7140022261010161706786314215211100),(1760,9298275989428407902297),(1761,86445796863649464919375903),(1763,9298086840441269624910),(1769,1058470171138965642),(1771,129206173646957),(1772,9335137998015013699756),(1773,1139547061341741230),(1775,1058470171608998062),(1781,1135035757279698987),(1783,12281905238),(1788,38690090848697360352739384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2260841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b641a9c2a918ad 0x15426d8811003a 0x239433388ec886b 0x41c1e58ad0886f) (w 0x19644784107803a 0x2b4447288ed11ea 0x49a23cc01d089e 0x17ee00e84c782aa)) (q (w 0x17f625084430765 0x41c00e8b3108f2 0x2b442fe4107866a 0xcd400e8107134e) (w 0x197c221894a820f 0x7427d8335020e 0x204426d887a820f 0x10d4364444380aa))) (q (q (w 0x178a21ac0550056 0x35bc4f9805515c6 0x13ec00e8335020e 0x2dac21b4107803a) (w 0x11dc56f850f11e2 0x17ea21bc01d089e 0x66c44145fb817a 0x20bc43f87cf0cb6)) (q (w 0x221c442888b10ee 0x1bc4d2419b80aa 0x1a40a045fd8322 0x1d2438389510002) (w 0x71c3b2855107fa 0x9842fe886f044a 0x1efc27f82a914ee 0x209442788ad0fc6)))) (q (q (q (w 0x50232cc8f911fe 0x8dc0378ad30d06 0x89c19642378f76 0x120c1128223038e) (w 0x208447b8561046e 0x2d8a11bc01d0c6a 0x120c3be82230eb2 0x1ef415485fd0bf2)) (q (w 0x14a425b88230fc2 0x171400e8635046e 0x196420386be846f 0xeec2e2823711da) (w 0xf5c1ee83e507c6 0x89c4a74237803a 0x120c1128223038e 0x1f0c27f85290cae))) (q (q (w 0x240c47e87e7120e 0xf8c1dd8635046e 0x741eb83dd07ca 0x3e400880270336) (w 0x34c00e83e300aa 0x5dc2c088448023 0x120a07bc0f70216 0x2b4c03782270446)) (q (w 0x289c4a887550282 0x281c3e08aff0e92 0x241441389091202 0x3dc07c8011004e) (w 0xeb422680d3017a 0x1284088835d075e 0x15431a89fb094a 0x10dc21383dd07ca))))) (q (q (q (q (w 0x41c1f183bb07ae 0x19a2008c335003a 0x336c47488e50a52 0x1afc47688f511e2) (w 0xeec00883f507fe 0xcd400e810707c6 0xffc28786be8023 0xf5c1f1894b16d6)) (q (w 0x9c2ee8010804f 0x4600e8335020e 0xeb422689fb0bf5 0xffc25283950942) (w 0x41c00889a70d7e 0x266a008c335003a 0x44013ca03086a 0x1fa432e8daa81ef))) (q (q (w 0x282457f81550e92 0x7401586c909b6 0xd7423d844300aa 0x14c425284a10222) (w 0xcd4083899b07c6 0x42e008852f003a 0xa4c2cd829f19c9 0x1d9c53386c50eb2)) (q (w 0x97c2e0815b0ed2 0x15431a802b0d92 0x13fc2b0801d0886 0x42c1fa8401129a) (w 0x14c41dd847b0a5e 0xdfc4cd86bf07c6 0x444f98335020e 0xf8c3ae801d01ee)))) (q (q (q (w 0xcd400e81070022 0x170c1a9843081ef 0x31c409380b7084a 0xac36484db04be) (w 0x280c35f844300aa 0x3dc08383e30ce2 0xcd400e801113e6 0x3dc0088075094a)) (q (w 0xcd400e810707c6 0x1afc1eb8855083a 0x27cc07b810707c6 0x1d619a801d0022) (w 0x97c4e98a370b81 0x1b240938a9709fa 0xb5c09a81110886 0x30c25383f50c62))) (q (q (w 0x358c4a58be9016f 0x444f986bf00ea 0x7407b8335020e 0x358c05b894a80eb) (w 0x3dc03a8b810b9e 0xf5c00889f30d7e 0xcd408383e307ba 0x15e456f4011803a)) (q (w 0x1d6561847515ba 0x280205bca6701ad 0x3de36580d78bba 0x41e10a815d1825) (w 0x6442af8ae713f1 0x1cc44df85210c36 0x149c2fc87750eee 0x4425586351602)))))) (q (q (q (q (q (w 0x42e26984dd06e2 0x42c2178b7f0ae1 0x18d42e2842909fe 0x15ac26084d30956) (w 0x3dc06b801d0022 0x1e3c35881068217 0x16b4113855f0c36 0x12ac00e86350b66)) (q (w 0x34c5e241078022 0xd2c2fc844d0efe 0x18d40c881070a4e 0x2a2c350413589ba) (w 0x11343bf80d30d8a 0x29a4293834b0bf2 0x137431a813513f2 0x29a44fc41358b8a))) (q (q (w 0x17e428c8527020e 0x1e2c3c989250b76 0x15542af861b0f0a 0x18d409a83f50936) (w 0x2b7c25e83190956 0x134c2e284bf06e2 0x41e008801d0982 0x283c170813f0fd1)) (q (w 0x155c0e386a11516 0x26fc30f861b0abe 0x1dfc3bb86c50cba 0x41c21785290bf2) (w 0x18d42e28a710852 0x134c26e84c30956 0x4407b810b0982 0x2ba206bc0d7003a)))) (q (q (q (w 0x13d400e40f78796 0x5740fb808c820f 0xdbc22680210217 0x1cdc32f83b70936) (w 0x4426184c1065e 0xc6400e85e5053e 0x4425e84bf0796 0x28e44184135803a)) (q (w 0x4fe2f280550336 0x4fc154815b1a05 0x126c1b7844d0042 0xcbc1d983b706ba) (w 0x13045b584bd0632 0x5de538801d097e 0xaa40cdc15b0fb9 0x4d40bb888103ef))) (q (q (w 0x740088055020e 0x23c418c410781ae 0x42a09ac47708ea 0x1aea085c4c30982) (w 0xcc2b082391692 0x574046810b120a 0x1134010871d01ea 0xd7424d836f140e)) (q (w 0x197c1d983b71202 0x23c44848319065e 0x12ac08381350bba 0x4425e84bf0982) (w 0xa7c06b8427003a 0x111c23c83b281eb 0x11dc07b8a7116d6 0x35c00e84bf0982))))) (q (q (q (q (w 0xbf40a140f78022 0x130402a810b145e 0x17740ad8011003a 0x130432f85cb0a7e) (w 0x126c22683b70042 0x1cdc1b780f7065e 0x12f425f83cb0632 0x41e06b801d0022)) (q (w 0x23a41248a650ae1 0x60447688f511e2 0x23e2085c18302fa 0x15442a784ff0ac2) (w 0x1e2c51389251b26 0x71c52285c50f0a 0x6dc17f821f05ae 0x4d611c8635037e))) (q (q (w 0x70417f82d70cc5 0x18d409a835b0a4e 0x6541a041358472 0x50414a8b37022a) (w 0x1d0c4a886c50e6a 0x30c454641418e92 0x13fc0a08551038e 0x22c447e89071012)) (q (w 0x4d4414890310ae 0xcc0bd81790472 0x1304255815d011a 0xce400e80110986) (w 0x15407c80a500ce 0x130408583190736 0x12f425f86350956 0x34c008835d003a)))) (q (q (q (w 0xecc1b783b70042 0x5d42a0835a8067 0x1562268a39021a 0xd742138033027d) (w 0xedc226802100aa 0xcbc1d9849b06de 0x2dac08584bd0632 0x12ac26080f514e2)) (q (w 0x35c2ee81070c6a 0x4400e84bf01ee 0x1aec170889e8043 0x241448084ff0ac2) (w 0x84484880711f6 0xc6419783b306ba 0x17740838b6b0216 0x18d406b80f514e2))) (q (q (w 0x12f425f84c10956 0x13dc008801d0986 0x1fa2010c011003a 0x7426187f909b6) (w 0x9a019c0210022 0x8400e80110982 0x15610c808c804f 0x945b8855d013e)) (q (w 0x1984635836d171a 0x12f418c89950982 0x4425f802714e2 0x7401089f3133a) (w 0x12ac4bc86c8804b 0x14bc27f80330886 0x29c44ce8bd508f6 0x1304010899b004a))))))) (q (q (q (q (q (q (w 0x1b2204fc011003a 0xcc25586350a06 0x26745ea847b0ac2 0x266c012853114e2) (w 0x4400e84c10042 0xbf410f89ee81af 0x15340c38191038e 0x1e143988a270a4a)) (q (w 0x2f5423d856109fe 0x14bc012853114e2 0x267422184c11336 0xc641a5860d0636) (w 0x4425f8ae3097a 0x170c01089f3003a 0x9e06b8027013e 0xd7435d82e10d91))) (q (q (w 0x13fc2b080270766 0x942988bd508f6 0x266c2558a710a5e 0x27cc4ce89950982) (w 0xcc010801d0022 0x2dc402a855c8023 0x865e08172803b 0x22143f88a2b10e9)) (q (w 0x9e5ab8a7c804b 0x241a019c0111261 0x16c202ac63f0c72 0x18ec482409f9936) (w 0x64433940d78c72 0x261c5aa40f58022 0x1e2207bc011078a 0xe5c56e40f98726)))) (q (q (q (w 0x310441241078726 0x15602a89088217 0x512086cca711b9 0x2e7a09ac0111346) (w 0xf0c412413f8aee 0x263416a4141902e 0x230431f88be82eb 0x240431f88fe82ef)) (q (w 0x22d432088c0836f 0x33e43208c24837f 0x209c31f8824846f 0xcb631f87c08493) (w 0x744549864111b5 0x23e219ac011005e 0x1f021a0c8fb0c7e 0x1521a9c63f078e))) (q (q (w 0x6443d5405581ae 0x18f446140d78f76 0x434470435b916a 0x23e40c88886821b) (w 0x36744ed88e086e3 0x444d18aa686ff 0xe562bb8c428727 0x24aa1d6cac11181)) (q (w 0x440a243af8022 0x5260088148828b 0x13ba1ebc0110875 0x4427543dd8022) (w 0x51e008814687cb 0x25720a5c0110295 0x4427644298022 0x10c600884e8885f))))) (q (q (q (q (w 0x10fa21ac01109cd 0x4422044378022 0x10f6008843c8877 0xea21d3c011074d) (w 0x441d243a98022 0xe8e00883a2874b 0x28721d5c0110755 0x4450a443f8022)) (q (w 0x110e0088afa8883 0x2bca226c011126d 0x4458144798022 0x120e0088b2488f7) (w 0x24d224dc011164d 0x4434a44b78022 0x136e008879689a7 0x255a26ec011162d))) (q (q (w 0x4431b44e78022 0x13ae0088ba889d3 0x2d82276c0111641 0x445d344ef8022) (w 0x14c60088bbe8a5f 0xba29fc0111775 0x4449c402f8022 0x153e00887908a83)) (q (w 0xc922b5c0111289 0x442f843258022 0x160600889488ae3 0x2ee22e5c0111799) (w 0x4458d45f18022 0x17f60088d1e8bf7 0x127a30dc0110f29 0x445a2449f8022)))) (q (q (q (w 0x18de0088d288c6b 0x2f9232bc0111a15 0x446ae46598022 0x198e008893c8cc3) (w 0x2e2a333c0110f39 0x4430c46698022 0x14de00885368c33 0x26ca338c01117f5)) (q (w 0x444c046738022 0x1a0e0088b748cff 0x248234ac0111b7d 0x445db46a18022) (w 0x1aee0088d7e8d6f 0x2e2346c0110d19 0x446fc40b98022 0xd6600883588d93))) (q (q (w 0x13521c4c0110711 0x4402f44d58022 0x1b2e0088a5e80bf 0x2c62366c0111909) (w 0x4400746d98022 0x1b760088ba4801f 0x2a9a375c0111355 0x4407047098022)) (q (w 0x3860c884408023 0x10da375c0df0dd5 0x2dc408470d8e2a 0x1dcc1eb40b79a36) (w 0x2f6c1e584888e3b 0x21d2244c47707c6 0x26d421b45fd8bfa 0xba390c0e30322)))))) (q (q (q (q (q (w 0x19c63a81870446 0x1bfc4a18be10a46 0x1c5a393c3230776 0x204421d8191178a) (w 0x2262398c8210126 0x22f23a1c80105c2 0x19fc41e4417882e 0xeec63f86e91a12)) (q (w 0x2b0c27d85d31826 0x914125822718b2 0x26fc3a186228e8b 0x23f441081490d0a) (w 0x7b40248bf48eaf 0x188c5e18213182a 0x1bfc445887710fe 0x6444df871108fa))) (q (q (w 0x110434286870d12 0x1b923aec3230292 0x1cd414b843b0b72 0x85435589830e22) (w 0xc8c3ae88110322 0x343422088168ebb 0x21ec07088188ebf 0x304c3ab875f0eba)) (q (w 0x2e34594801c81c3 0x9a42af80e106da 0x13dc2ec85ad1602 0x170c3a284ab097a) (w 0x55453881e30c1a 0xbc17f822702ba 0x56c2ee80b7139a 0x1b3c27d401d8bbe)))) (q (q (q (w 0xbfc00e853b0b56 0xbec63586ce803b 0xc8c389843a81c3 0x105c46144bd8e4e) (w 0x23dc0e88af6882f 0x1f7c40088211132 0xfd42d5c417097a 0x30842d78af90a4e)) (q (w 0xac17a81fb0406 0xbec16b8a7103c6 0xc4c2ef85dd016e 0x38462c84fb1826) (w 0x740aa815b02ba 0xfd402b85aa8bb3 0x109401585270b4a 0x5fc2e982830c1a))) (q (q (w 0x78c1048c130bb2 0x5740aa82d714e2 0x56c2ee80b705f6 0x38427d8c590bbe) (w 0x274c44c45a5803a 0xe9c1ae8b670222 0x1a14344898b0dfe 0x208444180710292)) (q (w 0xeec16b88bb0f76 0xfd45c189d28b57 0x52421d88111026 0x1bf44a8865d0e22) (w 0x17661918be10e06 0x109429383f50979 0x2b842e982830c1a 0x176403382210ec6))))) (q (q (q (q (w 0xb5c0f1802b1522 0x16ac1dd8c5902aa 0x38427d85a5005e 0x56c2ee80b718d6) (w 0x177c00e815d05f6 0x223c6c58dc2884b 0x109443c8817183a 0xb5c2ee85df0056)) (q (w 0x2b0c00e815b02aa 0x2b8a00ec01d01c2 0x13e427a85ad0cf6 0x762ee801d0c0a) (w 0x1ba424b81910725 0xb0414f8c771a12 0xb0c2ee80b7057a 0x28ac47b40e18bbe))) (q (q (w 0x32bc4008a1b1132 0x1c4437f843b17c2 0x1a1434386891316 0x105c1fa87310292) (w 0x31d4070857b15f2 0x2dc0aa829f03c6 0xeec08d85af0586 0xbf42d984f707d2)) (q (w 0x17742ef802b0c0e 0x105e01181a081c3 0xba212c76f0442 0x16bc64b842501c2) (w 0xaf416085df05fa 0x19fa00ec01d0c0e 0x1ee401788b900e6 0x93c11f83bb07c6)))) (q (q (q (w 0xf2c4648881044e 0x177400e88e5195a 0x1cc390401d8bbe 0x1b3c56140e18646) (w 0x2002212cc6b0912 0x1f7c44c882115ee 0xb0415e8c288913 0x87c4fa8220897b)) (q (w 0x34dc31d88588b4b 0x16b616082bd0b57 0x105e1108417043d 0x2c722e9c0710291) (w 0xea2231c46308d2 0x2ec09d446993ba 0x4ee08b81468177 0x5222ecc0d50ca1))) (q (q (w 0x1816037807f80fe 0x2c620580b10dc1 0x134a370c6f9085d 0x1bf60a586f992a2) (w 0x13b2390cc050429 0xd2432f473183a2 0x8b448c4745869e 0x1d760f886528eaf)) (q (w 0xe8a3afc4951669 0xf1c4ef47618776 0x1d8e0768bde878f 0x51a13fc27f104d) (w 0x174a381c70312a2 0x192234c07108d2 0x12e1da80a30096 0x1964808b9311f5)))))))) (q (q (q (q (q (q (q (w 0x79c00180891969 0x2ec25241e583ca 0x97c39f40bb8246 0x13045d9473f8322) (w 0x1c3e38783d68ecb 0x11a23b7c0df08d1 0x173c306446981da 0x1dde26089a68ee7)) (q (w 0x1176057804708b9 0x1a4c4a187390355 0xd14181835f0ece 0x28442dd85090be6) (w 0x13fc19186250e1e 0xe9c4ee8b5486bf 0x17ce38183a68b77 0x128458a835d0222))) (q (q (w 0x1c0e191876e8c4b 0x21d239cc06f028d 0x1dbe69888990ce6 0x10ba3bdc9471041) (w 0x8c047477d8956 0x1e06190851e8eff 0x1e1e22f80df0879 0x13723c4c7150875)) (q (w 0x13c04746998d32 0x16c2027ca190332 0x2624274478b87ce 0x18ec0198b1e8f1b) (w 0x8c0d1478f8ac2 0x1e46019871e8347 0x327a3c9c3d5085d 0x174461f47958956)))) (q (q (q (w 0xaa425b479782fe 0x148c18d865e8f33 0x5240748cec8f3b 0xd741d347b3828e) (w 0x1fb64ec88268faf 0x32ea41cc2bb1399 0x20ee44588870aee 0x18e444584c113cd)) (q (w 0x2f8c43a48459112 0xadc577885b06ba 0xd244088227047e 0x2b0c2108319143e) (w 0x22144f3888102ba 0x18fc44385830abe 0x18e444588450c62 0x45c34648519112))) (q (q (w 0x1cc43a81d11022 0x8fc127885b0f56 0x22140aa87f1044e 0x217c66682fe90bf) (w 0x2114318885110f2 0x221c31c888b0b06 0x32ec4f388890c7e 0x222431c888b13ce)) (q (w 0x222431f86391076 0x1c4312483b93ce 0x1eac556841d1022 0xfa44eb831910f2) (w 0x4fc67d83bb07da 0x222c44085770152 0x332c3164845910e 0x16c467d83e913ae))))) (q (q (q (q (w 0x31fc1788497108a 0x221c445883b05da 0x279c444863f0c72 0x21461ff85e287d3) (w 0x18ac57c888115aa 0x125c42283e90b06 0x20ec1768c7f05e2 0x18fc31c88871116)) (q (w 0x125242fc9e71112 0x13ec20c8a1f15be 0x56c4408af910be 0x31fc1788497108a) (w 0x221c2c189e705da 0x222c1f4862b0c7e 0x217e41d88890c72 0x107c42d811107c1))) (q (q (w 0x2cbc18c8c9b06ba 0x16cc50f8adf0372 0x18ac42f8ac307c6 0x22141f4855f0b06) (w 0x21d463f8497108a 0x20ec16b82ed05e2 0x18fc31c88871116 0xf86444888113ce)) (q (w 0x20443d58da70fe1 0x2fe21f4c15d02aa 0x20ee10a8217020a 0x29b2422c37906c5) (w 0xb4c0208013039a 0x139c34584ef028e 0x2c7242dc4dd1316 0x16ea42fc45108ae)))) (q (q (q (w 0x78c44545bb80e2 0xb5c57a814690c3 0x1be40a3486385fe 0x18f425a85708df3) (w 0x28b40bc81a090cf 0x1c3427341a183ce 0x186a435c3230e1b 0x17142fd486d85c2)) (q (w 0x228e260805490f7 0x2bdc17084c1120d 0x177c416889d038e 0xcc419788cf1146) (w 0x56c3f18155100a 0x228e41288ed0d9e 0x4441b3841f0631 0x111c46748a991da))) (q (q (w 0x113c1a488a90dd6 0xedc18d88a309f6 0x1c443788bf076a 0x56c3df87e300de) (w 0x19c1dd882502ba 0x1bae1948644888f 0x2272437c4ff11f1 0xaa435b88a384be)) (q (w 0xe3c1b682649153 0x13ec5cb88bf0b1a 0x21a426083230942 0x233c4d4845f07ea) (w 0x221c1dd89050bc2 0x209448280551152 0x23e40ad87e3088e 0xb5c30c444791ba)))))) (q (q (q (q (q (w 0x128462884a48b1b 0x32c205812e9153 0xb8c172864c8197 0xb8e2ef800e825f) (w 0x162a172c78d0aa1 0x134a2c5c2030c56 0x2af408c478d965a 0x105c12f886503a2)) (q (w 0x13fc2f285df149a 0x35c401748ad91b2 0xb9439a81d10a42 0x23744f2891f09b6) (w 0x236427f88ad142e 0x27845f689e4915b 0x184630885bc9167 0x112c48a82450219))) (q (q (w 0x22cc2eb84dd0c5e 0x7fc100889302fe 0x1cd462641ff91b6 0x1aa43558a751306) (w 0x231412f89530322 0x17942ee8a4d11b2 0x236c44981d103fe 0x13fc46c41ff844e)) (q (w 0x236c43281ff0403 0x2db452741ff846a 0x13fc46a88a50cc2 0x180c17f45d783a2) (w 0x16bc30382fe918f 0x105c0e3866111ba 0x18bc47085d7005e 0x13fc2f28a4d0bbe)))) (q (q (q (w 0x2db427145d791b2 0x157c0fe841710ca 0x293446c88c70bae 0x175e0bc85e50bbe) (w 0x87c2af891510c9 0x1714470896b0c5e 0x29d422585bd0b86 0x2f2412f81870402)) (q (w 0xbfc007829f10fa 0x237c26e84d30d8a 0x236c0ff85d71166 0x198c22e82d28403) (w 0x61c10f886503a2 0x247c4c589430a42 0x13fc46e84dd09d2 0x22cc46c8a17115a))) (q (q (w 0x235445281e902f2 0x80c16b81ff11b6 0x35ca22ec20103f6 0xbc44a1837f169a) (w 0x219433181190daa 0x293420b88d904be 0x7ec22e85e50bbe 0x5e410082d70406)) (q (w 0x46644981ff11b6 0x7fe0bc8585142d 0xc9a100c25f09d9 0x117612f8637131a) (w 0xc0c183854b1155 0xc41a780a28baf 0xdb407740318632 0x2a40de896c8147))))) (q (q (q (q (w 0x6f6037868c81df 0xeaa432ca710aad 0x1bc22048ad80fa 0x232e5a184da918f) (w 0x234e41286431035 0x10f2472ca0b11b1 0x136c388844d18fa 0xe461c88c8291eb)) (q (w 0x2372485ca2511b9 0x1eea488c75105ee 0x2e248cc8210c0a 0x33e46128cab0c82) (w 0x20a248fc2b50566 0x248645088090276 0x2e2493c0df0291 0x1102494c81b13c6))) (q (q (w 0x1904449492b9826 0xd6a496ca93066a 0x20a20dfc1bf03c6 0xcfc2cd492f8c7a) (w 0x38c21b49318676 0x3464463493588b6 0x249a49bc7ad1026 0x1e843e287f900de)) (q (w 0x2fe449b49278fd2 0x24ae4958816926f 0x24e669b863f1849 0xb8c2ef815d13c9) (w 0x24ae6d2892a9277 0x24f60178a930ead 0x71c2c6493f9bbe 0x286410f82ff00ce)))) (q (q (q (w 0x11f449f81990472 0x37bc06f8af10d12 0x209c08b85e114e2 0x56c3f28155100e) (w 0xad431f889f0f82 0x307c2c6493f93ca 0x55417f8067038e 0x66411c8a19043e)) (q (w 0x3684542458d856a 0x12844a5835d036e 0x1a141fa844b0982 0xbc03781491352) (w 0xd0444e80df0b1a 0x56c3f185e1119e 0x924482805513ca 0x177c0bb893f0f7e))) (q (q (w 0x27922c6c93b05c6 0x251602a893f8982 0x87c344847d1279 0xbfc4138299101e) (w 0x251431989ed03fa 0x1f946f7889f17ce 0x55431f880702b6 0x19249ec9e500aa)) (q (w 0x12541ae83490cbe 0x157c35f84fb17b6 0x279431886330baa 0x112c26088f100aa) (w 0x3094413880f0d0a 0x201c0ad87e5127a 0x227c6cb87c11bde 0x1540aa85e10c7e))))))) (q (q (q (q (q (q (w 0x35bc695406593ca 0x1e1c1fa84c11296 0x92440a86870e22 0x233c4828d3705da) (w 0x1544f2815b0fc6 0x112c48a802e892b 0x205414c8685043e 0x27b42af81fd05fe)) (q (w 0xbc444e85e10c66 0x2f9c0db84ff0982 0xd04032815b092a 0x279402a85e102aa) (w 0x163449d82e302ee 0x5de2e88d9880cb 0x2162032c5df00c9 0x249a24acc250c72))) (q (q (w 0x1abc345858d8276 0xdb41054815842a 0xf8c1da83b70662 0xdb4601420b93c2) (w 0xedc1da820b066e 0x3462105c9e107c6 0xf62198c1490b1a 0xecc47e89031bd6)) (q (w 0x2c046cd834b0c72 0x377c4f083e30796 0xcc4342898b0896 0x1fb41068ac30d9e) (w 0xbc0ae815b02aa 0x278403383e30796 0x177c53882e30416 0xb8a105c0650bc2)))) (q (q (q (w 0xcde2ef820d93c2 0xf663da86410f81 0x1294088868d00de 0x154c03180bb129a) (w 0x2fac31886330b52 0x24b417f8227099a 0x29c45f6821d123e 0xbc0a889290bc2)) (q (w 0x18e17981e3001e 0x71c5498a7114b9 0x45c0de40bb83c6 0x8760f18dda837b) (w 0x1f042a9c1bd13c5 0x365c17f8227049e 0x16360f1800f0c82 0x2bdc43186790fc9))) (q (q (w 0xb5c6f78929022e 0x2ec2c689550496 0xbc320889f100e 0x78c48f800f00c6) (w 0x1bc0ab87b48177 0x45c57b88630fb2 0xb5c2f088c513c6 0x78c00789550496)) (q (w 0x1ed22c6c0651126 0x324c113824f0aa6 0x224c3fd858d19f2 0x18c017891f0176) (w 0x78c007821d125a 0x82c5f680650416 0x176c1db406380ca 0xec40ae89f08177))))) (q (q (q (q (w 0xec44de89988763 0x16c42c280070176 0xf8c1e581e30236 0x2ee17e82b50566) (w 0xbec2f08d350c61 0xd344f843b183c6 0x151420f81b91916 0x16c42c18adf0632)) (q (w 0x134456183b10236 0xf2c0ad81e302aa 0x2ee0ae80bb07c6 0x18c4002894d1151) (w 0x11d41a482fb13e2 0x5741f184f5143e 0x18c0aa80bb158a 0x3422031c0650416))) (q (q (w 0xb5c4aa86330b0a 0x89c26082d31926 0x1a244c5847d1b3e 0x3074609813b0d0a) (w 0x5740aa87f7102e 0x19410e88bd03a2 0x2ee031888f005e 0x3c105c6391181)) (q (w 0x2ec46185df069b 0x6fc05c40bb80c6 0xbc03180bb116a 0x6fc171406380ca) (w 0x34402740b980ca 0x31b46498c291432 0x57400e834d1186 0x18c11f8cad139a)))) (q (q (q (w 0x230a05cc0b900ca 0xad41a68c2903fe 0x32b405c82b30572 0x2e60328063047e) (w 0xad4614829913f9 0x2ee11f8cad0566 0x30a405d8d7713c1 0xacc15c82b5001e)) (q (w 0x325205dc23f195a 0x32b419b80d198da 0x334a0ffc23f0176 0x29c400789e10aee) (w 0x5e450c85170bbe 0x8fc65681ff02f6 0xf7c2bb851683ff 0xa6611f8cad02f6))) (q (q (w 0x46c2ef8d610a89 0x10940a142b987c6 0x80c14c80d10572 0x7fc1f181550b62) (w 0x32b405c80bb139a 0x18e0328063047e 0xf2a032c9e505c5 0xfd41eb40b987c6)) (q (w 0x2be420e8bb28177 0x2b7c62c40d19092 0x173c66741ff8982 0xffc58a42b9861e) (w 0x144c64b42e3861e 0xd361fa8af8866f 0x21221d8c31118d5 0x190c3c943df8992)))))) (q (q (q (q (q (w 0xae618b82b8884b 0x19ea27ac641001d 0xc5c1714397872e 0xc5e1e58adc85c7) (w 0x24722a2c9c71885 0xf8c03a45539446 0xebe32083ae80eb 0x2da2083c30d020d)) (q (w 0x5e414c458d82c6 0xd6631d83588533 0x2c22edc63d0db1 0x5f401840b1860a) (w 0xf3618283cc8063 0x152312c9b70c49 0x179427a45ad8b5a 0x19e631f86c889eb))) (q (q (w 0x21ea083c315020d 0x190c36e467b8c72 0x13e11c804e8d93 0x1e15f82bb000d) (w 0x206a15dc2df16dd 0xafe03e8c1102ba 0x130425283f50e1d 0x356c3fd84ff0646)) (q (w 0x1b6608888031436 0xbcc26680d10c61 0xc8c1a6870e8dbb 0x224444c84ff0982) (w 0x1c3e1cd889b1126 0x1b6643181170db1 0x1b6440c835f1041 0x145c01781d11822)))) (q (q (q (w 0x163c17c815d05f6 0xbb44d38bed00c6 0xd7c46c46d98abe 0x101c2af86d9118a) (w 0x2ecc1fa86310c5a 0x1b742c78af901a2 0x3c1ef870f0736 0x235c67946d980c6)) (q (w 0x1e4e36c84c10c56 0x24b43da81bd1035 0x2734113824f005e 0x1fec67c82b31946) (w 0x1e4c4aa86d90982 0x1c3c1cd86dd17da 0x1b66031800f07be 0x25443f0880f1045))) (q (q (w 0xfd41eb871702b6 0x200c260832315f2 0x1b6446d88cd11ee 0xe6c36e83df0e1e) (w 0x45c43146d980c6 0x1b760e887f91032 0x13640b2872506be 0xfd40aa858f0db2)) (q (w 0x101c007864102b6 0xbc63a855f05f2 0x269c5f6862d0a2e 0x34431882fb05da) (w 0x2be43b2841909f6 0x18c1cd85e507be 0x1b7444841658982 0x1c9c38983d689b3))))) (q (q (q (q (w 0x26a43ef46dd8646 0x233236ec6dd1042 0x179c2f486dd09b2 0x145c0178c7502ca) (w 0x13ec17682f905f6 0x1d9406884190c62 0x269c0aa8bed001e 0xf7c2608af907ea)) (q (w 0x56c031839b0bca 0x7fe1ff81fe82cb 0x13044d38af902ca 0x17941ef80630736) (w 0x179c2f4871c82cb 0x18b4203855f06be 0x236c0688bb311ca 0x2364191839b0b1e))) (q (q (w 0x19044f083df118a 0xd7e1ae876081a3 0xabc03183f501a1 0x2eca068c00f13c2) (w 0x2e8c2c1841d0bc2 0xe6c31986310aee 0x178406844d980c6 0x18c1cd83df15f2)) (q (w 0x2844c740d193ca 0x87405482671432 0xbec67c80d1155a 0x190426c82ed05e2) (w 0x3c031839b13ca 0x2845a940d1841a 0xa64077813f0aaa 0xd411d82f303ce)))) (q (q (q (w 0x324c61489551432 0xe6c11f8c3514e2 0x1bea01ac20d00c6 0x210463d855f0136) (w 0xe6c1ef8def09fe 0x21c410e890111f6 0x237c44f88f1006a 0x26e3e08063041a)) (q (w 0x1abc3808c7b1bdd 0x1f0404d82270426 0x237c031839b178e 0x227c19a887111f6) (w 0x23c401a821d001e 0x1ad4119409b841a 0x9b416e818b0d1e 0x11f416982d5042e))) (q (q (w 0x1a3434286891316 0x201c08b807d0276 0x26c0488151104e 0x18c44f821d066a) (w 0x23ec2c788ef10a6 0xd4438820d001e 0x1b62048c06511e2 0x18bc2e185e118d2)) (q (w 0x1a2c48a8bef0abe 0x1aa435784ff0896 0x87449688db0426 0x1cc11382ed11b2) (w 0x834649824f0f6a 0x235c01a802f00c6 0x19400780910c82 0x24400786411126))))))))) (q (q (q (q (q (q (q (q (w 0xd44598cf8806b 0xd6048800f0c82 0xd44aa824b0515 0x3c106864111ae) (w 0xd604880d100ca 0x19609d811715e9 0x5740ad86390461 0x2462f080630736)) (q (w 0x26e01a800f0982 0x6ac2dc8327113d 0x1c4439a873b0876 0x1a1434386e71316) (w 0x21a40a483bf08aa 0x1f0403880df0e06 0x56c0ae87e50fda 0x37bc36783230672))) (q (q (w 0x23bc484880711f6 0x163c04d88f1115e 0x18c26084c300aa 0x21a204dc035001e) (w 0x1c4191870300b6 0x18c47d8def00b7 0x1fb40ad87e50136 0xd40ae87c1001e)) (q (w 0x24601a800f0122 0x22a420d85e10809 0x18c1cd809b02aa 0x111a068c03502ba) (w 0x2abc077c5f30b32 0xbc03e8937102a 0x31414e804f030e 0x18c1cd8403017e)))) (q (q (q (w 0x5540ad800f09be 0xd7400282b502ba 0xd404d80d10186 0x24dc0778814817f) (w 0x61c0cc802f00fa 0x2f4060829d0bc2 0xd7405f84a50222 0x18c15a80d10186)) (q (w 0x56c04d800f09be 0x2f601a815d02aa 0x2ed205fc353088d 0x151c2dd80c1865a) (w 0x24340ce838f15f2 0x1294088819f18da 0x3c05f80bd134e 0x24002808f09be))) (q (q (w 0xd740ae80630736 0x24401a809b0186 0x1c0c31f87e481a3 0x3042dd8d5b183e) (w 0xd041c783750a8e 0x3442018401171e 0x2fc0aa815b0736 0x18c26f800f02ba)) (q (w 0x26c061835d0012 0xdd2060c091006a 0x34319857f0b0e 0x30c06082b305f2) (w 0x269c031839b0012 0x2f605e80910136 0x18fc4038117113d 0x18fc3df40c1983e))))) (q (q (q (q (w 0x178446740d18f82 0xfd43f189050f0e 0xd041918def0c7e 0x277c5aa86870e22) (w 0x2f445480c101a2 0x3c26f8063017e 0x5740aa815b0136 0x1402740bd806a)) (q (w 0xabc11f88a9142e 0x18c1cd8577043a 0x2be2027c0910136 0x16c46840bf9092) (w 0x1f943e088fb03fe 0x56c4d3816507be 0x57405e804f017e 0xd404d809102aa))) (q (q (w 0x59202dc0630736 0x16c4138249009e 0x3c048815502ba 0x18e43e0400f806a) (w 0x18e445040358f86 0x18fc402404f913e 0x71c59c405b900e 0x227431f889e80c7)) (q (w 0x202431d88048123 0xf0c2b085308137 0x2fe03e8828817b 0x232a007c5df001d) (w 0x105a077c8d911ca 0x24047416583be 0x24bc40d418b800a 0x67e1e285708333)))) (q (q (q (w 0x6ae3198acb05fd 0xbda0f3c7910d41 0xe4a0ffc3a701fa 0x34bc40d420d81ba) (w 0x8c619183d6843b 0x8ee2aa83370ab9 0x119423682ab19a9 0x3661b780d88533)) (q (w 0x13ea14ec31b0a45 0x26e2155c31708ea 0x36ec45f42af830e 0x156c2be84708567) (w 0x129c20c8053073e 0x156a15ac3730942 0xdac2be8633167e 0xaa15ac4c9056a))) (q (q (w 0x38c3ef432d801e 0xcd6118843d1106 0x14fa19bc3c31139 0xe8c181c37b0606) (w 0xf741e08d4086a7 0x207c367436b87ca 0x304c28d83a886e7 0x2a2c59989d2871f)) (q (w 0x1a1c4c186851316 0xefe4d7847a8727 0xf5e413845f0f8d 0x147a200c01d0135) (w 0x3c3f8401b8036 0x65429244198552 0x10643e2441b8652 0x10ee22284fa8833)))))) (q (q (q (q (q (w 0x111e24084871679 0xde61bc83830a95 0x11560d881a90a41 0x2262232c63d0bf5) (w 0x2212236c89b09fe 0x7444a94481987a 0x2e743a28318890f 0x13265a882d28987)) (q (w 0x76a1d5c7010755 0xf142a044d98d46 0x146e3b885cc8a2f 0x14c63df806f1049) (w 0x363a2ccc6a515e1 0x19ea2ddc6410c7a 0xcc38f84350b22 0x163c0ab8a78886b))) (q (q (w 0x1684138875c8bcf 0x9ac6c645e98c3a 0x17a42b0856f0bda 0x14cc6a08d3b0bce) (w 0x1ff42c085f70362 0x12b42e287f50fd6 0x1e143ba87550832 0x18fc26d8a350066)) (q (w 0x3c6a387f08363 0x2e642f4856f0a67 0x6c423384e51a82 0xcc3aa87750f0a) (w 0x18fc3fa87eb0ffa 0xb7c29941b18b8a 0x14ce3f587fd0fe6 0xa4a2f3c479100d)))) (q (q (q (w 0x9b43f88a7d17ba 0x199c0f88653001e 0x28d45d581850f1e 0x14d426984db0d8a) (w 0xcc3ba85f919d6 0x34ec4e2872d0e0a 0x116423384e51a82 0x12b425881b10bce)) (q (w 0x18fc3fa87eb0ffa 0x6c63fd88070b8a 0x14d42f6826d1b19 0x171431f85f919d6) (w 0x2c7437385330ade 0x186c33d8a350ada 0x1fd43f587fd09b6 0x1dd42e283590c7e))) (q (q (w 0x18fc23084670066 0x7c60d887fb100e 0x7c401984350e9d 0x171431f87fb0362) (w 0x20020d8c15b100e 0x18fc019877519d6 0x201c0d884190b8a 0x20a42a788248363)) (q (w 0x9b60e382d483e3 0x1a921acc1fb0b49 0x10660a4814500da 0x10d60b181670a99) (w 0x1812299c2a90419 0xaa4586454f81ba 0x6f22b7c0dd0b96 0x4ec344847d0e42))))) (q (q (q (q (w 0x179e0518dd28b97 0x3f22f4c0dd0e11 0xe9a2f6c4ab16ee 0x12941ae84ab0dc2) (w 0x1df425045fb8952 0x17cc48d835d0e3e 0x17ce2fd8111028e 0xc9e193898d0275)) (q (w 0x2ab22fdc3c310cd 0x4fc1ca46678516 0x5e40dc866c872b 0x17662ec84628d1b) (w 0x9946248179082d 0x88c64883b68d43 0xccc04583b88d6b 0x1ad42d946d986da))) (q (q (w 0x1b762608c588d6b 0x1b8c12d83f90b81 0xba43a5874d0c8a 0x7cc0d785930aea) (w 0x19c419f8043002e 0x134c3588c8d042e 0x137453a84e91286 0x7ce27f82e506fa)) (q (w 0x291212dc44f0f31 0x129432284ab025e 0x454089801707ea 0x5140a487870222) (w 0x1e144a88715055a 0x134c273870d08f2 0x21dc43f87f10066 0x3c227825b105e)))) (q (q (q (w 0x258c3d48580825f 0x113c3ef87e50fba 0x96e23b846f08ea 0x1344498855f00a1) (w 0x250c3f3801b166e 0x13a42e285c70eaa 0x18fc29485810066 0x11d422784270fb6)) (q (w 0x11bc3ee8adf06ee 0x1e6a028c4770fca 0x18742a6827103da 0x1dd43c289890bee) (w 0xc9401984e90816 0x171431c84790cf6 0x8ac18b87e70abe 0xddc3ee87d30f92))) (q (q (w 0x8ae3ef84ff0fca 0x13fc11580510fc5 0x11dc23a844f0fbe 0x1f743ea86bf15be) (w 0x1d2028c7e108de 0x96c3f14075820e 0x11dc3ea805100ea 0xaaa028c7dd15be)) (q (w 0x1f8c56a81070af2 0x1f7456f847704b6 0x5543e2407588de 0x7342a6410785c2) (w 0x2c74329822b8aca 0x171c4c48b37063a 0x13a439a827308aa 0x1f4426d86cb0b02))))))) (q (q (q (q (q (q (w 0x1f8c31f852909fe 0x113c3ed87d30f92 0x1f843ee8adf06ee 0x1f943ef805100ea) (w 0x1344424407588ee 0x1d423b8adf08ea 0x1cc339425b8fba 0x1f3c113823f0f9a)) (q (w 0xb5c54c42ab801e 0x1e7c15582ff0b6a 0xa7c2fb815d0a4e 0xcc25b87750f0a) (w 0x2b543ef8051089e 0x18e43ee846f00ea 0x11dc3f2825b0fce 0x1f9412d87e70b8a))) (q (q (w 0x41c30f405188ee 0x369c3e340758956 0x5743ea87c50f3e 0x1e1403a8ac302aa) (w 0x144269803312a2 0x1f443f287e70c72 0x17743f287e70b8a 0x1443ee86dd00eb)) (q (w 0x1c41ff8624820f 0xeec18787dd0f8e 0xfb43cf8ac30faa 0x1d408384cf09f6) (w 0xb8431a407580a2 0x1a9c20b41078c76 0xbc1008067038e 0x1f1c11681170276)))) (q (q (q (w 0x5540ae87c50f3e 0x1d544a885a3044e 0x1f7c294803309a6 0x1f8c31f87d10776) (w 0x1f3c2ee87e500ea 0xcbc1db425b801e 0x1f9c09d84d100ce 0x97c269810712a2)) (q (w 0x17743f2863f0fba 0x45c27d800f0f9e 0x1f440aa87c50f8e 0x1d43f1805104b6) (w 0x1444ac87d480a3 0x1f143cf87c7022e 0x1f9431f815502ba 0x1d43f187d10bba))) (q (q (w 0x2f2459d82ce80a3 0x97c362865d04b7 0xab60e886688557 0x78c3f142e984be) (w 0xc3e32086430fca 0x97c1008b590d31 0x18f418787e6863b 0x994186875e861f)) (q (w 0x1eac038887887f3 0x209c32b881a88df 0x221c321887c88eb 0xc3e18787d8896f) (w 0x133e3f180e3110d 0x6f2268c64107b9 0x1eac442887503a2 0x34722bac02f0fe2))))) (q (q (q (q (w 0x1ca4277843f022e 0x190c5eb4579887e 0xbc49681e31b42 0x1bc0ae87bc8b27) (w 0x6442f286968b47 0x83c0a5868514ea 0x7240c4864d0d4a 0x239c602818f02c6)) (q (w 0xbc5b981d11156 0x29d41688611001e 0x6140a586851316 0x194c326872f0d4a) (w 0x62410781c902c6 0x239c6028191031e 0xbc5b981d11156 0x190c2dd45b5801e))) (q (q (w 0x16ec00e88da8b77 0x26b40a445c791fe 0x22142d180dd1516 0x208c2dd88db001e) (w 0x184600788850552 0x2a4c308815b0fc1 0x236c104889b0b8e 0xa842da45c78b76)) (q (w 0x3742e584410d6e 0x1ef408288230b46 0x5540ae87e11006 0x3c442820902b6) (w 0x6dc44d88ab11ce 0x16ec46d85c70b1e 0x224c31e8dea820b 0x4140e882090b26)))) (q (q (q (w 0x82e10588c28b27 0x168e3e1863b0f7d 0x63c130825703a5 0x16d614a82930312) (w 0x3c445863b110d 0x33e431e88588b8f 0x1a1c4c185b48c23 0x18ec479461f8292)) (q (w 0x18ec412462591d6 0x18fc44446579052 0x1b9a338c00f110e 0x17420580f3005a) (w 0x2d4173812d0262 0x74c36d80c90226 0x1adc15081730d22 0x18ec0e581d102c6))) (q (q (w 0x11040c781890d0e 0x1a2433586850cfa 0xb603780dd0292 0x260c01682890b69) (w 0x1bc0a484410d0e 0x1eb45fc881301ba 0x5540ae87d10fe6 0x22342c98da102b6)) (q (w 0x7440078b73112a 0xaa430f402d820a 0x1f443d68a9300de 0x164c0ad815d003a) (w 0x7441048895111a 0x23f202ec02d020a 0x229205ac8d90c7a 0x78c00e88b10c7a)))))) (q (q (q (q (q (w 0x23cc31e88d48193 0x1f9c31c87e48227 0x4c64f0815b025b 0x63e3e1863d0f69) (w 0xa26007801d07c1 0x21f44f3863d10c1 0x2782144c00f0512 0x56c3e842e78bba)) (q (w 0x17406e85930b6b 0x4140e8802d0512 0x4140e88812805b 0xd741dc402d805a) (w 0x4162dd88da80bb 0x3c43e863d1115 0x177421c802a8b27 0x3c27f85c10a4a))) (q (q (w 0xa5c39a86a914ea 0x6444a986ab1306 0x164c07681988b77 0x222c31c88888c3f) (w 0xd430280dd0d23 0x3c00e81310fda 0x1b2e06e80508d7f 0x260c5a082930056)) (q (w 0x3c03782130d56 0x1b7606e87d08db7 0x1f8a13ec27d02d9 0x1b6c037822d0d6e) (w 0x3c1f488748db7 0x1bc35b86908dc3 0x3c3f680350262 0x1b6c2d146e382ba)))) (q (q (q (w 0x1b8c00e85c70cae 0x23e236dc15b02ba 0x1a4237dc8fd0c76 0x80c3084691801e) (w 0x63c127824d0f16 0x66403e806f06b6 0x190444f420393c2 0x18f4450424d9126)) (q (w 0xb9c015435b9126 0xa7c527835a85cf 0x4142c782ff0192 0x27842f285930226) (w 0x44e04b82e68193 0x63c0378593001e 0x18f43fd42e78332 0x1a2c173463d9012))) (q (q (w 0x89c12789530d5e 0x3262c9802d0192 0x18f401581170ec5 0x3c175835b0bba) (w 0x2d406482d70322 0xb9e0cc89e10b26 0x85c357868b0225 0x64406482e70406)) (q (w 0x3c2c98199016a 0x18e447d40c9805a 0x74064411391fa 0x45c06e861885cf) (w 0x201c31ec7ed00de 0xb431c81550262 0x13c01a869105ae 0x202231cc0c905ce))))) (q (q (q (q (w 0x1a440aa81310c7a 0x19603780648263 0xd431c8131009d 0xb5c064802d05ce) (w 0x13a098c0c902ba 0x1b6c34882e784be 0xb417f801d053e 0xed2098c1310192)) (q (w 0x93c35f463987c6 0xb40648131044e 0xe22098c4c10193 0x1f5460980dd1a1a) (w 0x21e440b815b02ba 0x21231ec02d001e 0x18f42f18ac3134e 0x3240f1800f0262))) (q (q (w 0x2bf40ce8236810b 0x1534293855f17da 0x112c39a84ff1ae6 0x64410b86a90d56) (w 0x279c082802d1426 0x278c1ec806f001e 0x4c604280c903c6 0x324176824f1b09)) (q (w 0x18f61c9814487b3 0x12a1ecc3d90261 0xc3c06e838900ce 0x284c0c8815702a2) (w 0x16141ec82370386 0x93c1c2878b07ce 0x279c01689e30262 0x6fc00780c903c6)))) (q (q (q (w 0xb5c499404b810a 0x138c1264131849a 0xbb411b41c39426 0x19c53d43d985e2) (w 0x13fc24e83b71462 0x284c39b832f0322 0xf7c4e384f10632 0x12c082802d098a)) (q (w 0x279c12f81bf07b2 0x3c06481e3010a 0x3c06481e30bc6 0x3240f18085049a) (w 0x15140c88130893b 0x2bf45cf85271426 0x92c0f1800f13ce 0xbfc14f81c28263))) (q (q (w 0x414098855f0b16 0x92c0f1800f13ce 0x324042804b093a 0x78c616404b805a) (w 0x2e7c2a2408582f6 0x5ee03e89e28263 0x279c0c8825f1512 0x93416b8a13001e)) (q (w 0x78c0258105010a 0x1d042a640858192 0x70e0c884ff042e 0x157c0bd849d9426) (w 0x414025802d010a 0x3c06481e313ce 0x3c24e89e6810b 0x3240f18105005a)))))))) (q (q (q (q (q (q (w 0x170c39f824c893b 0x41450984ff0c5e 0xb4113800f13ce 0x12c0bd849d0abe) (w 0x3240f1808507b2 0x18bc6448236898b 0x13140f183d917da 0x2140bd849d0abe)) (q (w 0x21602580c903c6 0x3c17f815b0589 0x130426384a682f7 0xe6c006800b06ea) (w 0x2140f1817a86eb 0x3614064449d8192 0x127404280c90982 0x2b7c2ea8764893b))) (q (q (w 0xdd42608aed09f6 0x16142c1849d0e56 0x12c1cd80c90a26 0x32ec0644375810a) (w 0x1f2a1bac375010a 0x186433780dd02b2 0x30ac03e811700ca 0x1e0c613800f092e)) (q (w 0xb5c17982f105da 0x12c064802d06ea 0x137c15f4159810a 0xdd60c88820857f) (w 0x204c1ba825f1511 0xb5c00788111046 0xdd60258085057e 0x1a2c03a85e90dc1)))) (q (q (q (w 0x85c1c486af016e 0xcc203ac15b001e 0x2262198c5e900a2 0xcc4342898b14fe) (w 0xdd403a82890322 0xbcc0ad815d057e 0x214025802d05ae 0x78c1f040758192)) (q (w 0xdd60648289801e 0x18c41ae841d1571 0xeec1f584f7074e 0x1bfc0be85b3186e) (w 0xbfc0e083310d12 0x5740ad824b00fa 0x56403a837502aa 0x70602580850192))) (q (q (w 0x208c098855f0385 0x70440880c91042 0x3c0ac824b00ea 0x21402582bf005a) (w 0x1eac11685748097 0x12c104800f110e 0x2274321889280eb 0x201432187fa810b)) (q (w 0x1f1406e81488193 0x3c3f887e902b6 0x204c0ad86dc82b3 0x22720e0c00f10ea) (w 0x26c490813b0c76 0x70e1bf81550cae 0xafe481863b11fd 0x85c357868b0385))))) (q (q (q (q (w 0x33e20e1c04b005a 0xdc2198cd370c86 0x85c10980d7045a 0xdd6025802d001e) (w 0x24e41408cd905fd 0x1bc32b43eb93ca 0x190c298449d8b46 0x1316469806f0f6a)) (q (w 0x23e2263c25f0b75 0x22fa271c8d90c86 0x138a2a2c8b50c86 0x89c0168085098e) (w 0x131c3bd45758096 0xb42c1c00f0bfa 0x168e2ba815b044e 0x564263813b1041))) (q (q (w 0x1abc34581550bfa 0xb400785a30426 0x5742ba815b044e 0x33dc26341598aea) (w 0x84e025802d1042 0x1b5c028868b0c6d 0x45c34082d50056 0x8b42634575801e)) (q (w 0x15d440288010f42 0x12c016825f0426 0x57417f82c3053e 0x1812263c15902aa) (w 0x1eb44098bf90382 0x574263804b005a 0x42422d81188383 0x262c16782d50256)))) (q (q (q (w 0x2a2c36186bd0cee 0x1312084c0e304be 0x110c08cc0c902a2 0x38c469825f0212) (w 0xc3c04285dd0056 0xaf416181c10662 0x56417f829f0582 0x426025802d001e)) (q (w 0x4ea095c11702e9 0x153c411415982ea 0xb40ae87bd045a 0x56c3f0804b11fe) (w 0x1d2084c109020a 0x5543f840758252 0x12dc0ae807502eb 0x2044084800f0096))) (q (q (w 0x2042084c00f0212 0x12dc3f8815d00ea 0x424179804b001e 0x208c109881280eb) (w 0x35cc3dd41c180ea 0x14c403785830b2e 0x11f44a1815b06ea 0xb412f82cf0daa)) (q (w 0x42403a82d70096 0x2fe42a785b48427 0x1d4025802d0f5a 0x200c03287bc8887) (w 0xb5c01684430426 0x1960e0810905e6 0x11f402584c506e9 0x21412f82cf0daa)))))) (q (q (q (w 0xb5c025802d00ca 0xc3a032c0750212 0x1b5c345863702ae 0x324469825f059e) (w 0xb5c025802d010a 0x19403a810905e6 0x1d40ae806480eb 0x30412f815880cb)) (q (w 0x1d602d86710122 0x1a2c39c815d01a1 0xb406082d50dae 0x19c4048825f13ca) (w 0x194124804b00ca 0x1944f281550096 0xbb449c402d8096 0x64437d406585e2))) (q (q (w 0xdfc0ae849d0386 0xb6025802d0b8e 0x60c0be81810b55 0x227431d88a08097) (w 0x12c260862c8213 0x1a5a0acc5150a26 0x72414982d104e2 0x29d44c181170b96)) (q (w 0x1a1434387d11316 0x25c31d81890322 0x1bc116807f0882 0x1f1c3f1802b016e) (w 0x1443e4879f0f8a 0x3c3e787d30fb6 0x5742f2802d0a8e 0x28c01d02aa)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026922431410020487),(5,1026919682631073931),(6,1026919682631073939),(7,183),(8,61056436064227560388222998),(13,59485062437019639940397353020015870024),(14,16712081633),(16,67133275189388981916361330632406958114),(18,777497073546983741538617909274),(19,13651581491133874642994),(21,14362787926),(22,15704530991),(23,1425454),(24,537330057645358923178858102924),(25,3383424),(26,1135043455203942416),(27,8892123369431062618246),(29,891425031574052344718489354278),(37,138554573103233),(39,138555109154874),(40,9187491942195056205848),(42,138555110064257),(43,1062978719843729580),(44,1053938529602715687),(45,1117024659453255708),(46,113812742193227),(47,1288147151642361958),(49,129207783481387),(50,9335169525958701285505),(53,100949475365906288218857486),(58,74962255955894852605173774),(66,131956428775482),(72,136355549028410),(73,113255536713758),(74,1288161449923706959),(75,1288077325875011598),(76,24846642980786600741089406530492738447876611489798),(77,1135039057962737692),(79,8892384600201830457510),(81,1058471271925932171),(83,2535548817783202240660741470543901),(84,1139543212648169648),(88,2028471242300489109506482273075206),(89,9335151511563211866289),(90,138553498542182),(91,117659959230487),(92,132506520920271),(93,1540347076943732806),(94,37783101309056311812907037),(95,1134975281120272399),(96,9150666010241070784539),(97,14765605011),(100,1080987066341269532),(101,85836869512945915763302412),(104,1117024658647949328),(107,819734300173066256),(108,1026934527917006987),(109,76472970774313388866068634),(112,2089306092920087690501150726103057),(119,8634085103188325433382),(120,118477903405421912725274630),(121,122407908650548009959440401),(122,4722830383870988599310),(123,38689205310393031751581713),(124,132505983885488),(125,117659959230615),(126,12322934001327489499150),(128,129207784300683),(129,139102315061402),(130,128657893892202),(131,4612194957624229470234),(132,138554572283962),(133,1080992561818869790),(134,9298240005718076661856),(137,138555109154918),(140,8855446032618770104335),(141,1085495068646301872),(144,163425615864559321056148537350),(149,10588696838177907007517),(150,1135043455740813336),(151,36058473758514446166656741042513190934),(152,1139543212715114672),(153,9150666047630171045977),(154,2066283055127776673814),(157,1288061931101593614),(159,1139543212648112304),(160,1080977166776803358),(161,76171477306278362813399208),(162,157232243359766),(163,157232243359758),(164,157232243326990),(165,1288046537603203086),(172,131956765106305),(178,8670789466544439402664),(180,91819019944070),(181,8670987639219748421766),(182,12215287987),(183,124804368777350),(184,76170222770010281481306200),(185,14905419600110310195234),(186,123707272380444),(187,1139547611030438069),(189,9150598473842270011560),(194,194620672491619),(197,113259563843727),(199,1135030261064409104),(203,10847144907794660253702),(204,138553498542110),(205,15369773080),(206,139104060407989),(207,576514084792033297),(208,70728875850522589561700486),(209,100067236438159),(213,911200341589544677946864574544),(216,1116978477884383260),(217,1013431426556256402),(219,1117024664687747178),(221,128655277023401),(222,17833426938439130755080209),(223,1085490669324083278),(233,2170465435547780508135207559380998),(235,163425616307353245215308726278),(236,10994736874783114616842),(237,10994736881380184383498),(241,16980582641),(242,1053959974441812139),(243,74962256181087484129321052),(248,9298239935891034996766),(249,1427416490872854581979107158318139087715090466),(251,1031448017846607927),(255,827011653689239581708784320526),(256,576493191587774490),(257,623994625845456064273090732047),(258,1819518574713471015),(261,1135043459364692046),(262,23878351220449002249248793),(264,555396320233986056471815483610283811291146),(270,1008919572671488015),(277,13355951674954057474093),(280,12618036865563303231567),(283,9150593965844059193473),(285,1058470170803470504),(288,1085463728604979342),(289,819754100107386934),(291,1139543209292456105),(292,136355549028382),(294,136354475286586),(296,76473229073766966828966043),(298,15052930516600733884422),(301,6369444191570174142607773384761394),(302,9335137998015013822638),(305,11289668611578937106450),(306,1080994218401956012),(307,136355885252788),(310,1414224295198343194),(311,112443752373287389384835154),(317,132505043869801),(318,16443162803),(319,1139543208419590174),(324,139104395206710),(325,9335137994166387581104),(332,2454419176951112886146214660423705),(333,101166815223965),(334,1612398074985766950),(341,130872714015360478022664247),(342,174245343221420068151800719575267477307423),(343,1396207697665646614),(345,1080977167783485511),(346,76473745627645273978806446),(347,8892357580805170086086),(348,139104932765884),(349,114852675792886373519155245),(351,1135039063197229162),(369,139102651064474),(370,576519582752784426),(371,1135043454196703283),(372,21270183498708504413061611276076335135),(379,8265069165717538734161),(384,247614002861602096447494873094),(385,55497419007054343252594314072614830150),(389,14794739153262386675778),(391,123155503915032),(395,1117025214578426056),(398,8117143916960140419114),(402,70376529608786),(403,4611951758295274070030),(405,12027664488512367419398),(406,1753174),(408,8855446060664706367617),(410,103369872876489152425246799),(411,1080917242319331386),(416,136355549028454),(419,1026934528051200142),(422,1053963272909848659),(425,6774587281134563385326454354542662),(427,134704738697353),(428,8597034018745594798253),(429,138553498542138),(431,1504317188130594886),(433,1486230763086635018),(434,1486246156249423882),(437,8276094666767776804783863443873858),(440,1080963973643624487),(441,123709890822174),(444,1630361895557537869),(447,138554573062273),(450,132506722099345),(451,1630361895557636173),(452,1734183115005848895502),(453,70730277978735121440293067),(455,55501394621795361887564946971713470511),(456,111611974221965),(457,10589223764282984054806),(458,9335137998015148032176),(459,15906554061),(460,62871780364736984255660168),(463,120960642089162),(465,1504246261309063238),(466,12322785372643846045710),(467,1504246261309063182),(468,1504246261309030414),(469,1932087675817869326),(470,1135043459364593742),(471,4464634536726975152184),(472,1121528813467541680),(479,2176963519570034008086),(483,4169319983513908494353),(485,16175112400),(486,247614305056154502556540813318),(489,120951849705499),(491,1116976276444995614),(492,9335169517162608263297),(493,932357836364963985),(494,1585337444088873040),(495,139104865886413),(496,136351656714294),(498,1585337444088905816),(500,10552551020138882097206),(501,614092315047283940166502514817),(508,5030631864561960149491722701078680),(510,1522263958689046546),(512,9298280533162357432348),(521,11437526291494759424041),(523,819751900950118568),(524,963203791195364248658964037649),(525,13208332681419566800903),(527,14564368538),(529,9187523507530797392056),(530,1585329197751697425),(532,1585329197751664657),(534,100949475365900790123339790),(535,1585337444088905808),(536,1585320401323098192),(538,199018853261347),(539,1540279456911376406),(541,8670996659068353568976),(542,1540279456911474710),(543,70370824732686),(546,1058471271858905303),(547,75264303267669734277693647),(549,3416427),(550,70375254491224),(553,132505043869835),(554,1612345298024603689),(558,4611951761044053139481),(561,123314123386405014953541657),(562,563013732344275036),(564,26297088411492835238600721),(566,15704285242),(567,7600878292668978028559),(568,1121521666105204940),(569,1026940026482163865),(570,1117015858796429342),(572,68727597629496),(573,1288061931101593622),(574,3481903),(576,128655075074102),(577,576491542320398358),(578,1121521666105114777),(579,91277847448039477437923375),(580,5756068754221672398890),(583,76473708761182573084483798),(585,1117015867454570648),(586,9298276004824792498305),(587,819754099772031030),(588,9150593986187239162008),(589,4722911466257004249113),(590,9298239956233677561871),(591,4169432588351825117201),(593,8670996649171406602394),(603,1080987068086100022),(604,15772459182),(606,9187505471139035340972),(609,1058471271321952460),(612,316950433268979296791528030234),(613,9298240006267967611082),(615,8855256894083166822423),(616,1585333595798175824),(617,3539072),(618,12322861933837510909966),(619,10551974491763392094230),(620,14905446625006609326090),(621,3440768),(622,3408000),(624,129207784038539),(625,131956428775526),(627,3506304),(628,3473536),(629,8296332496021207130562548075782162),(630,576493191252230170),(631,70370824765462),(632,1085492868750647503),(634,12281913441),(640,1414224295265525810),(641,114852675792881974466011165),(651,576514084523597841),(653,15053101676479338151988),(663,1504253408134668358),(665,36572920876629999223037977),(667,576519583088328746),(668,6288294709540321106910483858055195),(670,927841582420713487),(671,55497419007051623021921723318199173186),(672,70375254458448),(673,131957033337000),(674,1080987069696712782),(681,129207784620237),(684,129758144315562),(691,123155570753564),(693,576519583088295974),(695,4464359791307088150553),(696,70375254491216),(697,4103505916690493054526937070523963172245274690),(700,5756032739715620003862),(704,544999334170386520),(708,1135039063399170220),(709,130307833176253),(710,262473513392659557448776220682),(713,138553498542134),(716,7890565463819542844999709053100038),(722,1049438780548047018),(725,9298239976027773534337),(726,1135039059909247105),(739,138554572283958),(742,13724936103172250435636),(745,1288072926217814033),(747,199027308986435),(748,136129065463146919049809389030130734678022),(749,68725987016733),(755,1058471271925932206),(758,100950988043956329078448142),(760,12987196947361572855838),(761,63473328333144050939191310),(765,563012082338488349),(772,1666460512772571166),(776,9298167918433735606401),(777,13355924648406880313355),(781,68727597662268),(783,1135030260057432087),(784,932341891634348167),(786,138554572284005),(788,101716369547318),(794,576493741612089370),(795,10551803352778528759833),(796,1085491219147604110),(798,6493519656562427379734),(802,14351864145614343323654),(803,963884133267914886),(804,14499438098204019736582),(805,14647012050793696149510),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,96768768434215),(811,138554572283934),(812,66526963794000),(813,1116992771535577142),(814,3547451),(815,129206576603334),(816,563012083009732650),(817,4722848401019082522671),(819,76473561187229983676276912),(820,174245343079359018887799839951105105870879),(821,3481873),(822,1053939081573400742),(824,136355549028406),(825,4722830383871055749134),(826,8302025743848468275343),(828,544997684231733304),(829,68727597793372),(830,3416349),(831,255041945181199821217651351566),(833,576493741612023834),(837,3514655),(838,1053970417721925801),(839,14647165183078376472610),(840,138555109154870),(841,14499591248083033849922),(842,871584748658467005222938746972),(843,503638508511075218679651362702857299361826),(844,70376529477682),(848,72544293987523164015820975),(850,117570471193471488694116358),(851,96218677321870),(854,108202698242195238399959087),(856,3547439),(858,72845455409661261185933454),(859,2066283061724846432270),(861,576493741612130330),(866,3547447),(868,62128917250127),(869,8302003190655757836311),(870,7600761190282103611414),(871,125359426871496),(872,2744635),(876,1058464123825021063),(879,932341341543014539),(881,76171477234163036360949807),(882,108202661326189092844003375),(883,14942313105852063088706),(884,98967590600806),(885,963148483613934191257938182154),(886,1080944184179867760),(889,3187019),(892,70370824765454),(893,138554572284006),(894,576477796478664718),(895,3481935),(896,3514703),(902,576509136654090262),(904,3449175),(906,3514711),(908,307039356319737415769300418588),(913,123615100291544634567647238),(920,4722848400468722704410),(921,9298217484420801749146),(922,3449191),(923,1085485721589465289),(924,1288055334031802385),(929,85770296410173),(931,100063611895862),(936,1080977169931051089),(937,1288077325875011610),(939,11142342353119804121105),(940,3481969),(941,4722762847470307696671),(951,91282533276856502907691022),(953,9335174025162094452920),(955,16980418785),(956,139100838338653),(959,927833342124089482),(960,13208337187768711700553),(961,810742502202245148),(964,1932092074401251350),(965,1085497266461343889),(966,576490992228941846),(970,111061009932371),(971,9335174029561348718773),(972,4722911482202137485337),(973,2454431560583041301546289728946210),(974,108207531762086483552165926),(979,117661704511693),(985,1012721392766761445256419581966),(997,810742502202212376),(1003,1504313881341321230),(1014,138555109154846),(1015,1085463728873414798),(1030,4169319985712931749905),(1031,10551929455767118389273),(1045,3691784811453211507453265604501529),(1046,819751350858530950),(1048,819735405792378934),(1050,80273610948666),(1052,1085470876437438617),(1053,91282754871981364071415822),(1054,963869287847886934),(1056,72846488503903778604712080),(1058,1486232412488294410),(1060,1139547061341618381),(1062,9298244509318241714380),(1064,136353737760950),(1066,9335151511563212128460),(1068,1135006073687965820),(1069,1427393350175690777636576004053539818154704914),(1070,896312544523829383),(1071,123314123386405015691821122),(1073,55617081221922357638283278),(1074,15839617194),(1075,68725986951197),(1077,4722830402015615115286),(1078,563016480049291293),(1079,131948912402531),(1081,132502963200081),(1105,131948911976499),(1108,120960373194898),(1110,12322780866295170981919),(1123,1771099121151404851217),(1129,131956428775454),(1138,128657893646432),(1146,5682173688787065561110),(1157,8855446079355061403737),(1159,12322934001327489499206),(1160,1080987069696835665),(1161,196819561537571),(1162,13355929156955920621615),(1163,113813011112078),(1164,5313121686781776183318),(1169,819708464468508697),(1170,3449209),(1173,72543149883997349266898966),(1178,12618009843414642122777),(1180,9150666023438097121409),(1183,1139547061274517633),(1184,1080943081916342302),(1185,3481959),(1192,3547423),(1196,576504185093308433),(1200,10551974489564368805902),(1202,1062978716488294539),(1204,13872496542762679066649),(1207,914316493377355804),(1208,1139543212648317130),(1209,1012721393541574235948121702410),(1214,3514721),(1217,3449143),(1218,15532703475857474396182),(1220,3481963),(1221,3416379),(1226,1026944424931369167),(1231,316949224343213723158590046230),(1232,1292563332980850710),(1233,1292563883072208918),(1235,16980418780),(1243,139103523545288),(1244,1396148323769171990),(1245,2892119),(1247,3416445),(1248,139104060407965),(1250,14315123807345938333762),(1251,16980418748),(1252,120960171851915),(1254,132503769120943),(1256,18136064257745605194104854),(1257,1414163272303042586),(1258,139103322128538),(1264,138555109933185),(1266,136355549806721),(1267,1117015865105063990),(1268,2535581007851665260734022372622370),(1269,1135039057694302232),(1279,13208413754460270542886),(1283,65977879126102),(1284,128649773473822),(1289,136354475286630),(1293,10469818395),(1297,139103993348301),(1298,8855401009271242760281),(1302,1053938531213361290),(1303,1116994424628682904),(1305,972895727079022663),(1306,3449203),(1311,132502963200105),(1312,76171219020309195453202601),(1313,9335079440223466274955),(1314,1711436585998450748),(1315,8053899350),(1316,76472970774312289354465422),(1317,968387732895285383),(1322,138555109056542),(1323,13208332681418425950255),(1324,1630414672786972770),(1325,11142315338119445266446),(1326,1139543212648317098),(1331,83568722632727),(1333,2028404386284037923462673126735878),(1334,2028404384168011861222355525255174),(1336,227),(1337,1008906378531954727),(1338,3416435),(1344,1878034033922203690),(1345,2213875031462549700630),(1349,1396148323836420118),(1351,8634085150470546735193),(1352,1135039609597927580),(1354,111834936590391012961943602),(1357,113813212414094),(1358,129206509420686),(1359,1414234190802993194),(1360,16710811702),(1361,112443752373287389384572978),(1365,18136064262251954405949466),(1366,1139544862318485724),(1369,1121521666642092234),(1370,1666385743700254775),(1371,15772237994),(1372,1139536064144818376),(1373,136355885244596),(1375,9298244509316631068777),(1379,129206710821018),(1380,75264635327079109363335352),(1383,14020088508102268911676),(1388,968388282987135177),(1389,9335137998015148269772),(1391,1026944424662982860),(1393,1121521666642092236),(1397,120960843423946),(1398,139104597319868),(1399,6715398548333900587023),(1400,1288077324264357913),(1403,26296350451642499535708185),(1407,13356005721448725102666),(1410,96218677100583),(1411,963853889651286074),(1415,16616688732437931716369072554770653190),(1416,13577312604388730871887),(1417,1585333595798102089),(1418,1139536064144801946),(1422,15052993570294320398402),(1429,8892141388229699272872),(1431,963884683359764680),(1434,130307229155533),(1435,13208413754460270772294),(1440,11437373169657520209951),(1443,1139543212648267957),(1445,13577871061738244931632),(1447,100949475365906288218857546),(1450,1288072926217846801),(1458,963853886832238615),(1459,1026935627563204762),(1461,9298240006267967496396),(1462,12617908281),(1465,1053942371987087403),(1470,129206508961863),(1473,14765670427),(1476,1085496718383251629),(1478,129206576603278),(1479,1139547061006074068),(1480,465561775366858298187848461682597985271839),(1483,1139547061006074073),(1485,13577366650333038387277),(1486,129207180632271),(1488,132506722107537),(1489,9335137999114122969294),(1493,13652112894997371207764),(1494,132506923581645),(1495,203423812059186),(1496,117661301424274),(1498,9335119933581074186256),(1502,1026919682966675598),(1504,13208413748962376736809),(1508,1396148323836420134),(1511,15906521293),(1512,123314123386407213708361757),(1514,9298240006267967553743),(1523,139104865837229),(1525,120960642048205),(1526,16980517037),(1528,129207784562858),(1534,29922832695026112912244742),(1535,117570471175457090184601610),(1542,1121528814205788361),(1543,129207784546474),(1545,113259361722383),(1548,576504186167091222),(1549,12617969311018801094687),(1550,113260167282715),(1551,131951865233435),(1552,1085496717980573866),(1553,1585329197751697487),(1555,98967590600762),(1556,8412526042313250930856),(1557,98967590600734),(1559,9298244509318241452204),(1560,101716571013289),(1561,788225053686874250),(1563,8892375604000980631728),(1564,1139543212648366256),(1567,9335151511563211866284),(1571,932325396946477086),(1575,96768768688143),(1577,319902813784011824389300913127694978301982),(1585,9298280541963685331113),(1586,684613670324084766),(1590,139100570378413),(1596,128104850071694),(1600,8855364996965891448886),(1603,1582191371073917348503010435743750),(1606,1612347497450889254),(1607,1058471270650429582),(1613,1067481766359851174),(1614,15906463915),(1616,13651581491132062326834),(1620,96768767614991),(1622,16175112368),(1627,6442696720),(1628,62127843434526),(1629,139104060448956),(1631,936862535235526801),(1633,129206509445262),(1634,9298240006267967209642),(1636,139104597016733),(1641,72846488553454369823391887),(1646,9298276004824792498293),(1648,124806650757288),(1649,1000289707918863523600560095266),(1651,136901815558313),(1654,123615100178952994481725446),(1655,1012654900665982928595003260938),(1658,2013495320),(1659,1080943078694838302),(1660,1008905284121591904),(1661,1085497267669557417),(1662,71032730772026571004960902),(1664,1058463574136578248),(1670,927841584031326247),(1672,3039519),(1673,157787704016946),(1674,8633868956249298886791),(1675,70728875855028390225838247),(1676,117657945194519),(1677,963870386016215063),(1680,1630433370859986986),(1691,1080962878159519856),(1693,122408351372412926619615298),(1696,123315045737123898500644930),(1700,13651153624428450390066),(1702,1914089222441812010),(1703,129207381909651),(1705,129206576603271),(1707,9298244509318241558704),(1708,1085496717913743495),(1711,1085497267669303441),(1714,108202698242201285848326219),(1721,13208350699117684908079),(1722,8412728728488490205391),(1729,1139534413400842421),(1732,13872496542763753201720),(1738,113648177709769989458182200),(1744,1080992560945946667),(1745,113253590360079),(1752,702640708787593232),(1758,9150512885652569923662),(1760,9298275989428407902297),(1763,9298086840441269624910),(1771,129206173646957),(1772,9335137998015013699756),(1773,1139547061341741230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2260841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20742de8d110c6d 0x1fe12f850d0a0e 0x260c14b825f0211 0x6440c4c1490d0e) (w 0x127432b86fb01ba 0x208450d880c8383 0x70e47c88bb0f76 0x13ec306835107e1)) (q (w 0x15f4315862715c6 0x12e417882f900ae 0x7040168a710412 0x84e0ae801d00a2) (w 0xdd60c8867f1255 0xdd448c80630385 0xbfc27d82270776 0x55431886030c02))) (q (q (w 0x29c400785dd0056 0x304c016801d0382 0x2dc10984c102ba 0x1440e0800f0bba) (w 0x29c42f3815d003a 0x14601682090972 0xe3c1ae8dd70b3d 0x21e440683c7073a)) (q (w 0xb41048a710bce 0x6f40e381171102 0x21d440887ab045a 0xb42031c00f1106) (w 0x18a0dec2d904b2 0x1a243ac847d0dfe 0x204457788750276 0x3c02888870fe2)))) (q (q (q (w 0x740aa815d0412 0x18e06e88c680a3 0xe9c024825f03b5 0x151c1dd83e30416) (w 0x1a2437f869100aa 0x1f8a0e0c7ed0292 0x13045a341c38c7e 0x1b8a109c02d03b7)) (q (w 0x4b434882a905ce 0x93c6af42e780a2 0xb9e10982e686eb 0x201c3f6845d009d) (w 0x2424348812d02aa 0x84e02882e70426 0x5fc10483eb15d9 0x144109805500ca))) (q (q (w 0x84c5f389388427 0x3762173c02d00a2 0xe3e016820919c2 0x60412282f10729) (w 0x84c01682e7071e 0x3c16282fe85cf 0x1541098495048a 0x201a162c05105ce)) (q (w 0x1fb41548909064e 0xb14177825f0dc6 0xd41f1820b00e6 0x15ec1ba85b1009e) (w 0x1a440968495048a 0xb410982e700aa 0x1f5c2ac421380a2 0xe2434481c70dfe))))) (q (q (q (q (w 0xd41dd81910ba6 0x16c41058c130226 0x92c0168cfb06ea 0x1fb406e821300aa) (w 0xb16028812d0d22 0x188c2f184ab0875 0x1cf40e0803b0b6e 0x8a434786530d3e)) (q (w 0xa8448488ef10a6 0x14cc0318389052e 0x3c0898191041a 0x84c2c781a502fa) (w 0xb402a82c50abe 0x1cd44c18685137e 0x1fb406e81490d0e 0xd4028812d0d22))) (q (q (w 0x1e720e0c05105ae 0x46c29381130322 0x1a1c105873507c6 0x37403781490382) (w 0xd409686910fda 0x154109824b02ba 0xa520e0c051005a 0x260c089819116da)) (q (w 0x1a4406e81490d0e 0x4b40e087ed00de 0x84c125815d006a 0x1f92089c05100aa) (w 0x2614482412d8386 0x3740a4822d0d0e 0x344124806f00c6 0x19c41a0819102ba)))) (q (q (q (w 0x44c6ed812d00a2 0x56c016820900a2 0x18e127878a80a3 0x260c14b825f06b5) (w 0x44e02881e30b26 0x19c0398b8d037d 0x14408986ab042a 0x9145c44113805a)) (q (w 0x299c4d080968383 0x97c0a781990406 0x1442c9835b05ea 0x164c14280b50322) (w 0x3c015805103c6 0xb0415e86108387 0x89c2d481128407 0x1440f1824f031e))) (q (q (w 0x82417f861f00ae 0x29c400785dd0056 0x70410180b50322 0x78c2c9802d0bfe) (w 0x17fc0e081c300a2 0x15a089c5dd005a 0x70e0168a710412 0x97c4e88111083d)) (q (w 0x83616b859306b6 0xc62109c4c3037d 0x16a41a782ff041a 0xc3c07180b50322) (w 0x154c0e18513090a 0xac306802d14e2 0x3c08982030bba 0x83602881e30b26)))))) (q (q (q (q (q (w 0x89c0c780e10425 0xc3c10685b31742 0x154c0e18513090a 0x113c2ee8a710056) (w 0x2d4016800f0c1a 0x78c2c981130406 0x45c1c940e180a2 0x6fc18d84a28227)) (q (w 0x274435685230222 0xbfc36082d71286 0x15c12f85a7052e 0x644016820906b6) (w 0x144429380510b26 0x1774538802b0c3e 0x80c05a80e10a76 0x38602881e3001e))) (q (q (w 0xb417f81fb1841 0x181c53880e1048a 0x38601680e10382 0x21404b847b0231) (w 0x38425b88d301da 0x3c2ee802b00a2 0x3b414b86c30d16 0x21412f802b11a6)) (q (w 0x14407084b70bba 0x12dc2718191001e 0x38602880e1001e 0x271c1ca824500ad) (w 0x27844f285770412 0x974016805101c2 0x27844f2802d0412 0xb6538805101c2)))) (q (q (q (w 0xbc4f2823f0261 0x345c64d4051805a 0xe54016802f001e 0xb4017823f195a) (w 0x91c4f280510b0a 0xb401789e5139a 0x71c033807480a3 0x6d461882490446)) (q (w 0x55417f817b048e 0x360c028802d005e 0x32ea02bc05105fe 0x16f4503842707f2) (w 0x11ec2b7868514ea 0x97c12480dd0182 0x6dc02d85c30baa 0x4b433881550166))) (q (q (w 0x8d411c893902b6 0xbc02b823f0122 0x3ca03ac051005a 0x146401e859f0196) (w 0x155c34b858d0abe 0x7b427e81a902e6 0x16fc14b8293038e 0x1d6416a89d30b7a)) (q (w 0x19f44c58a751306 0x1a244578853120a 0x11ec2b786850d0e 0x92403f80dd0182) (w 0x170c0aa825f00b6 0x34433882270c1e 0x56c0968269047a 0x14411a82391272))))) (q (q (q (q (w 0xbc02b823f0122 0x2bb403a8547005a 0x1b2c5b2403d80a2 0x2cc2c386a080a3) (w 0x3c301862f187e 0xf40f1802d005e 0x97c53a8bae80af 0x170c093868513aa)) (q (w 0x30fc005800d0c6e 0x1f2c24b8783184e 0x5dc0aa805718da 0x78c673800f138e) (w 0xb4017803d02b6 0x1d608986368017 0xc3c06e8235010a 0x5dc1988c6d0586))) (q (q (w 0x12dc016802f19ce 0x3c01e81e30016 0x97c62786b680ff 0x324266863303fa) (w 0xb0c187808500fe 0xcc411a8c6d053e 0x3c00584b702ee 0x78c016802f19ce)) (q (w 0x1774015400b807a 0xbc02b8c6c80ff 0x1e5c6154057805a 0xf400581e319ce) (w 0x2e02b802d005e 0xbc01e82fd0979 0x24d202bc9c7005a 0x2ce51284311376)))) (q (q (q (w 0x3065da86430f69 0xac25b80b3061d 0x22fa059c643001e 0xd441a584690cbe) (w 0x2cc246860d11a6 0x190c007802b096e 0x2fc410c8a9c8167 0x2e32065c31b0566)) (q (w 0x1d44068cbf10432 0x190c06580b30776 0xac016802f047a 0xbda059ca71001e) (w 0x245a065c3bb01a2 0x3465f8836d0432 0x1514191846911a5 0x2cc46e80cb01a2))) (q (q (w 0xac53884e30182 0x12dc25589b70bba 0x1744576862f0c62 0xbfc11e89c70a8e) (w 0x78c02b802d005e 0x15e007800b007a 0x55426084051151 0x15c198800d0bba)) (q (w 0xf40f18ce70572 0x364e3802d005e 0x4e404e838d00c1 0x81c4b2855b0c66) (w 0x8d40ef857f0442 0xb4017800b001a 0x2c145893e8017 0x18ac5388554801b))))))) (q (q (q (q (q (q (w 0x1b441d1403d8016 0xac12f8323059e 0x214488854509c6 0x13041b685dd096e) (w 0x3c0f1803d06ba 0xf60e3800b05ae 0x1304006817d046d 0x3600582ed05e2)) (q (w 0x8dc4f28c791871 0xbc00582ed05e2 0xf40064057805a 0x2c3158864807b) (w 0x234c57b807e80c3 0x340f180850192 0xf40ae8157061e 0xb5c0078061038e))) (q (q (w 0xfba006c00b05e6 0x2a44248a7119a6 0x2a4050813f0aee 0xf6006805713ca) (w 0x2aec63c818b1151 0x15dc61c8cfb06ea 0x269c61482f3155a 0x2c17682f1001a)) (q (w 0x15e016802f007a 0x106c2cb85950131 0x37403a40618a42 0x16c00783e10492) (w 0x15c096809105e6 0xf6005803d02b6 0x10b440b862118a5 0x56c65b805f104a)))) (q (q (q (w 0x12f40f182f309be 0x1a2c04b86d50dfe 0x87c0e382cf0dae 0x269c614825f05ae) (w 0xb401782f1001a 0xac033800b05da 0x234c007803d0bba 0xb3c36b868b012e)) (q (w 0x78c16b821f038e 0xac005802d005e 0x97c033800f0bba 0x12140af4057807a) (w 0x303c313860d15c6 0x15c10d81b910ca 0x12f41768c2905e6 0x2c178800d134e))) (q (q (w 0xf4538802d005e 0x111c33a883480af 0x1bfc216888f0116 0x346440981490d12) (w 0x22743d6889902b6 0x269c0f18057010a 0x3c2ee802b001a 0xf453884e100ce)) (q (w 0x2b2202bc02d005e 0x219460781b90c4e 0x45c43181c7043e 0x15c25b881110ea) (w 0x78c1768c29001e 0xbc400689a7097a 0x29c4016802f0016 0x25ba02bc067007a))))) (q (q (q (q (w 0x1bfc08884a7085a 0x1fa40a486890726 0x1fcc400815b016e 0x1fc406488050f42) (w 0x78c2a382f300ae 0x1774015800b001a 0x15e033803d001e 0x234c18780b700e9)) (q (w 0x55c25b80850192 0x2c179800f02ba 0x1d60ad80b680bf 0x177401580ed11a6) (w 0x323c4474099801e 0x2760a285d30222 0x35d2054c0710859 0x2a444784470ee6))) (q (q (w 0x204c04e86890dfe 0xac179815b0912 0x1eb444e8c79001e 0x8840e380991506) (w 0xb5c02b8223030e 0x30a425e85dd00be 0xbc178800d134e 0x78c00582ed005a)) (q (w 0x2645418085007a 0x71c111818705ae 0x177402f80570442 0xbc01e81e30016) (w 0x20ac3e7400d805a 0x12dc408887502b6 0x15c11081c7001a 0x3c2ee802b00be)))) (q (q (q (w 0xf40f182f305ae 0xbec016802f0016 0xbec005400d8016 0x30a40f18158807b) (w 0xbc00582ed05e2 0x18b202bc03d005a 0x17e0068855072e 0x13ec1cf8d750715)) (q (w 0x177402f85cf0c02 0x34005868d0846 0x15c160817d03c6 0x15e016802f007a) (w 0x87c36f8d1502d1 0xbc4016802f03ca 0x19202fc00d0016 0xbc4016802f1656))) (q (q (w 0x2e8a032c00b05da 0x46c2d985af09ee 0x34016802f0d1a 0x26601e805700ca) (w 0x92402881170c79 0xbcc04c805b80b6 0xf402b815b0016 0x1a344288c368133)) (q (w 0x5f40ad809900b6 0xbc007805700ca 0x3400582f3005a 0x9cc5364057807a) (w 0x640ea81cd015a 0x175c2e085bd0a12 0x3234292854d086a 0x1b4c4a18989146a)))))) (q (q (q (q (q (w 0x274c55589d10daa 0x61c2af81a505ae 0x284c08284ff04be 0x279434685af1936) (w 0xb4017803d001a 0x16e02b800b07b2 0x17d44138117100d 0x2c1798943191a)) (q (w 0x9cc329851a80cb 0x734206850d0bd6 0xb3c2e085bd02c6 0x183c03286d50ece) (w 0x19627f800b05ae 0x1d243b48ca10a95 0x16c08880650556 0x41416b825f09fe))) (q (q (w 0x61c2c5855f034a 0x1a342d78c9b1426 0xbc01e800d13ca 0x15c00583d9005a) (w 0x3c3a9807e807b 0x274c36b868b11a6 0xf402b81e305ae 0x45c469405b8016)) (q (w 0x78c17980c900b6 0xf60058057007a 0x3c4f381e3096d 0xa24550867080af) (w 0x1bac292405b807a 0x12040de81870c9a 0x21e402f821f014a 0x1cd437f88830152)))) (q (q (q (w 0x1a1434386891316 0x109c0e381d5039a 0x16c3e78af715e2 0x5743d58811022e) (w 0x15c0ad8289110e 0x125c3f881a50472 0x20bc43b887f110a 0xb4017800f007a)) (q (w 0xbb417982f105ae 0x18201ec00d0016 0x61c27f829704ae 0x1a9c10f80a500ce) (w 0x2a444781e500be 0x1fcc006889b1132 0x2234419889505e6 0x5743d6889d034a))) (q (q (w 0x8e40ad881300a2 0xbc4613802d005e 0x21d40f1808505da 0x109c005800f007a) (w 0x19ac34387351306 0x1a9a02bc6890dfe 0x25c447806703ca 0x3421380570ba6)) (q (w 0x204c028815d0f5a 0x309c016802f02b6 0x78c04282ed05e2 0x2c007803d10ea) (w 0x52202bc00f00fe 0x1c40c380511346 0xaa44478c9b1026 0x1eb43e8811b0b5e))))) (q (q (q (q (w 0x227c0ae815b0d1a 0x8e402b8091049a 0x3401e8875184e 0x3c00582f105da) (w 0x1ad2005c02d005e 0x19c038820b07c6 0x15411f89e1001e 0x36016802f0016)) (q (w 0x1a1201ec2af043d 0xd400681491502 0x1a444f0805102ba 0x71c01e40578016) (w 0x8fc16b804f00ae 0x260c016802f00aa 0xd400681490d0e 0x1a444f0805102ba))) (q (q (w 0x2a2c027403d8016 0x260c01e89cd053e 0xd400681490d0e 0x1a444f0805102ba) (w 0xb4017800b00aa 0x1fb400589e102b6 0x2c32b400d8016 0xd400e8198806b)) (q (w 0x33f201ac00d0016 0x16cc63180a114e2 0x2c00785a5082e 0x88410f8023001a) (w 0x8e016802f047e 0x8840c380670311 0xbc0ad8051043e 0x171c1bf8035005a)))) (q (q (q (w 0xd201ec00b0046 0x2c01185c7077e 0x2c0aa837e809f 0x1e9c0b840558046) (w 0x27ac27c810908ba 0x113c23b8ae30916 0x12c2e3837f001a 0xf411e80550136)) (q (w 0x2c011802d005e 0x344c23d404b806a 0x42407684ff04be 0x170c662802b057e) (w 0x34007860d0bba 0x8d42d685c7006a 0x26c016802f007a 0x2c01186fb00aa))) (q (q (w 0x240a025c04b14e2 0x1dc455184ff0aae 0x29d44e982dd0ca6 0x1a140b0818d1316) (w 0x11ec08b804f08ba 0x189400685e504be 0x15404d85ab04d2 0xc342c48a710df6)) (q (w 0x8d411c804b0a86 0x27ac016802f007a 0x171c01a837f00a2 0x56c084800b0046) (w 0x8e011800b06fe 0x71c12f812b08f5 0x55420081090046 0xdfc0ad865700a2)))))))) (q (q (q (q (q (q (q (w 0xd600585c7001a 0xf60c6819514d5 0x19c64681871865 0x97c36086b71286) (w 0x4141ad81dd1516 0x16bc293829f03be 0x37411f81fd016a 0x7ec4e682c3061e)) (q (w 0x164c016802f0046 0xd4005800d003a 0x25c6548a828097 0x97c16786d70d16) (w 0xbc11f8023038e 0x742c980ed005a 0xac1ad800b001a 0x80c17f82d70bba))) (q (q (w 0x8fc005800f0096 0xd400e802d005e 0x2c0cc4023801a 0x3401a801d0046) (w 0x36033882c8017 0x1be200ec2a713d1 0x139a011c00b00fa 0x2c4ac402d8016)) (q (w 0x97c107878c806b 0x2d2a025c00b0402 0x174410e862f0282 0x2c412815d05da) (w 0xcc3aa85fb017e 0x205c412815d043a 0x13e00581510fd2 0x1f43ea80dd0d99)))) (q (q (q (w 0x14f40a88157009e 0x2c113800f049e 0x1de4226404f9826 0x156005846b0f32) (w 0x1541d68dc7075d 0x23046de87d50552 0x504235847480ab 0x15403e88270f8e)) (q (w 0x15610e800f0a7a 0x15202bcc65104d 0xbec0a8815d02ae 0x13e609824f009e) (w 0xf9202ac00b07b9 0x2c2fb405b8016 0x18600585f880bf 0x166a032c00b0b41))) (q (q (w 0x2c2ce407f8016 0x246005861c810b 0x10fa04cc00b085d 0x2c226409b8016) (w 0x2860058482813b 0x1d6a054c00b0935 0x2c01940b38016 0x2d600584d28067)) (q (w 0x137205fc00b09b5 0x2c27440c18016 0x32e00584ec8193 0x1502068c00b09dd) (w 0x2c2b540e18016 0x416005832481e7 0x18d2084c00b0ae1 0x2c33141138016))))) (q (q (q (q (w 0x4ae00586688233 0x19ca096c00b0a6d 0x2c60c41318016 0x51600586828273) (w 0x36520acc00b0d29 0x2c35d415f8016 0x5c6005850282d3 0x420bbc00b0d99)) (q (w 0x2c07b40118016 0x3d600580f481ef 0x8020bdc00b0edd 0x2c42d41898016) (w 0x63e005886a8317 0xb920ccc00b133d 0x2c47a41a58016 0x6de00586fc836b))) (q (q (w 0x3ba0dcc00b0e19 0x2c34c40ef8016 0x70600582ba837f 0x1cc20e1c00b03cd) (w 0x2c3cc41dd8016 0x796005836a83bf 0x67a0d5c00b0355 0x2c264419f8016)) (q (w 0x7ee005851683cf 0x7ca0fec00b0be5 0x2c09741f38016 0x80600582ac825f) (w 0xc72101c00b05d1 0x2c2bc42078016 0x82e4c180be8017 0x2382106c1791481)))) (q (q (q (w 0x82c14b42139b82 0x85608881688417 0x353210cc25f0141 0x2262114c0c909fe) (w 0x19211bc89b01e6 0x196412881b1282 0x20844118a091229 0x9160ad80508473)) (q (w 0x21d2123c5291919 0x92644d88991ae6 0x227444986c9111d 0x221c36488788497) (w 0x77612f81dc849b 0x221424081c70349 0xccc1ae8369105a 0x19c5778a9b076a))) (q (q (w 0xfa440888790276 0xb4345815d09f2 0x21d43f8888115be 0xa261868498850b) (w 0x1724422879b1ac9 0x2eac2a581d5039a 0x20bc44184810452 0x262405f8a350e6a)) (q (w 0x1bcc18587070192 0x151c43b887f138a 0xa4e36488868517 0x113c07084270515) (w 0x197c12642ab8672 0xd24155888515b6 0x113c07083bb1102 0x2e7456d824c8557)))))) (q (q (q (q (q (w 0x152a126c44f1102 0x93444282ad8902 0xc641ff8ab906ba 0x2e5c2af82890556) (w 0x222c25584b3095e 0x3242ed809d1312 0x21d422788811112 0x1fc4142887d01fe)) (q (w 0x12041fa826e81ff 0xf6c3b684a1056a 0x21e43d5830b06ce 0x221c3648429079e) (w 0x222c25584af03c6 0x274070871f146a 0x21fc01980bf0bb6 0xa1443e844f10ee))) (q (q (w 0x11c41bb85e50fe2 0x21b207fc88101fe 0x12ac02d424d896a 0x1c7c142887d089e) (w 0xf3c145426f8066 0x157c2be888501c2 0x12bc1ef8887172e 0x934445826f00b6)) (q (w 0xddc44480330e3e 0x3fc3e7847308fe 0x109c43a828510fa 0x16e3f8844f1102) (w 0x7141cc81a30061 0x67430584970486 0xd5c1328391171e 0x2154210831906aa)))) (q (q (q (w 0x346c06840319102 0x99c4088485022e 0x10841cf803102fe 0x1eac5f584c310aa) (w 0x163c364842910f2 0xeec3f884ab1102 0x16c43a844f00aa 0x22141ae82ac8063)) (q (w 0x2bac1cf40ff8abe 0x16c064898901fe 0x78c24781e3172e 0x137c02d8031110e) (w 0xcc38f40318956 0x113c04e40318062 0x1d443e40318062 0x2da018c05b0062))) (q (q (w 0x11ec40840ff8916 0x1fc4016868b10ea 0x34440840318062 0x10f41fa84a50222) (w 0x1c544408ae3097e 0x16c015844f005a 0x6762ed887c82ff 0x222c3f8844f02fe)) (q (w 0x113c0ce417f8062 0x5fc07f888b0fe2 0x1d207fc05b0062 0x113c2ed407580b6) (w 0x5fe018888b0fe2 0x222432d812f0f9d 0x5fc43e807501fe 0x16c01580311116))))) (q (q (q (q (w 0x5fc43e815b1022 0x4c202dc1550063 0x45c0b4407380e6 0x1d6425581aa80eb) (w 0xe5207fc0c90212 0x12c0db412f847e 0x196c55f805e8097 0x113c44084711112)) (q (w 0x5fe05f89250c1e 0x21f422783bb01c1 0x7541b1419d80b6 0x220c24082290a96) (w 0x130c442856110ea 0x1bcc060844b1102 0xe0425683cf138a 0xe6c22780e1013a))) (q (q (w 0x21dc43f805b10fa 0x20442cc89c48347 0x120428f83210652 0x21d442685271106) (w 0x21e426181a3110e 0x67443b882f10fe 0x2fc39a80e10702 0x11c4015802d0d16)) (q (w 0x183c44084850f9e 0x16c43e809d095a 0x2dc0c741a3889e 0x11c4227802b1106) (w 0x68e0d18881090a 0x21fc19a83f70e31 0x4a422783c110ee 0xe0402d887d0062)))) (q (q (q (w 0x2204238802b090a 0x21e444084c28357 0x2fc38881a30356 0x16c43e809d01c2) (w 0x105408241ab889e 0x120438c81b787ee 0x21dc43f83cf0356 0x2741c080310252)) (q (w 0x16c43e844f01c2 0x68c44084710056 0x7161a187808357 0x2b6c24081b70e32) (w 0x222c44181ab110e 0x21fc238802b0346 0xc4094888110ee 0x113c070809d0702))) (q (q (w 0x2fc39a805b10fa 0x1e6c0e082628347 0x16f402f826b07f6 0x196c23c86b9020a) (w 0x6dc0e287190dce 0x20bc43f88830902 0xe04018812910ee 0x21f422780e1013a)) (q (w 0x28d439a892500b6 0x222406089bf017e 0x102c08241ab910a 0x12040bf8719082a) (w 0xf4444388790986 0x5443d583d5078a 0x4a4440887710fe 0x3841c0819d0062))))))) (q (q (q (q (q (q (w 0x113c02d887d013a 0x21e426181aa8253 0x124c0a687ab078a 0xc444081290056) (w 0x16c43e844f01c2 0x177424841298346 0xc4c186805b0512 0xc6018814f0252)) (q (w 0x16e09181251061 0x21f2094c27902d9 0x5620a6c8790526 0x28d405f41598956) (w 0x67612f825a82ff 0xb20d1c16910f9 0x86444b41ab8f12 0xb0c3ee80e3053e))) (q (q (w 0x6de28a85110c1a 0x177c44085dd0056 0x12842798b2e8383 0x158427f854b06ba) (w 0x2dac1fa88ed11d2 0x112c45c843d0172 0x2fc060818f0e22 0x1f74071877710b2)) (q (w 0x22040e0844f0916 0x17742ef86e90056 0x5f4188850f0306 0x66a0e0c3150302) (w 0x7160e088f108be 0x22040e281df0335 0x33740e088f1001e 0x60c0c0817d0382)))) (q (q (q (w 0x160414c819a838b 0x210c282856d1b12 0x66e0e088f1114e 0x22e411f8073005d) (w 0xfb405c82270f72 0x66c4768317195a 0x186c0fa80bf124a 0x2204374867b19ba)) (q (w 0xc440e288c90bc2 0x21640e088f10a26 0x12ac0c1818102fa 0x1ba40fb8d8880e7) (w 0x60c66e80bf124a 0x704478818102fa 0x66c00788808337 0x7d61ae83a28337))) (q (q (w 0x155c0e38207112d 0x178444085130a1e 0x13fc1a6810483ef 0x1ba466e81f711d2) (w 0x23b405c81c51192 0x5f40c180730336 0x1ddc0e083150302 0x5a408b881e80e7)) (q (w 0x18bc17987ff05ae 0x3c44085130a2a 0x158411440b9912e 0x2d3c5b588b8820b) (w 0xc54287823b06ba 0x32437f807311ae 0x23b40be81830172 0x38422781b68337))))) (q (q (q (q (w 0x177441e807311ae 0x22040be81830302 0x2cbc45c41b78bbe 0x13fc57f835d0786) (w 0xc44476819b11d2 0x1ba442c807311ae 0x2e4060844b107a 0xeec0c0817d0306)) (q (w 0x17740db83bb0796 0x1194138801c8337 0x13942308d89148a 0x3042c08925137e) (w 0x229c4218cdd017e 0x6040be80b910b2 0x23b41e788f10306 0x1cc46b83bb0796))) (q (q (w 0x60c0c0817d0dd2 0x53c3ee401d8336 0x3c00e8880836f 0x1ffc23581b6803b) (w 0x66c478886701c2 0x2e442c807311ae 0x60c0be8181003a 0x1ce1138130803b)) (q (w 0x206a05cc615059d 0x1e8c41281f107aa 0x17140cc417d9046 0x1ef410187c28303) (w 0x1eb43d787b70f4a 0x66600e8c8e8307 0x224c46e822d090d 0x21f446d87b511b2)))) (q (q (q (w 0x66e05a81090d62 0xc620dbc3d506e1 0x7439941c1803a 0x7c600e89b6838b) (w 0x290a0fbc01d1491 0x745594203803a 0x8ee00e8b66845b 0x2ae2121c01d068d)) (q (w 0x7458a425b803a 0x99600e899484c7 0x2ef2133c01d09e1 0x74222426f803a) (w 0xa1600e82b684f3 0x1b3a06dc01d01b5 0x7425e4289803a 0x28e00e80a28517))) (q (q (w 0x362003c01d000d 0x741ca40d9803a 0xaae00e8d748527 0x199a156c01d0bcd) (w 0x7409742af803a 0x47c01e8294803b 0x2fc05080d11306 0x235445288d91126)) (q (w 0x1f6406e81e910fa 0x21f414f828b0586 0xf611f881b001e 0xbac03ac0750ff5) (w 0x355c1ac889319f2 0x318c01e89cd05ae 0x206c007887d03c6 0xa34030403d847e)))))) (q (q (q (q (q (w 0x19c0a485c501de 0x149c63c868b124a 0x355c0a1802d017e 0x8fc40d887d11c2) (w 0x3be01e88df001e 0x21f417980751125 0x3ba03ac2d7001e 0x206c03a8d5706b2)) (q (w 0x1d64e6800f047e 0x4d408b8cc90ff5 0x1f6406e866d030e 0x6ec67c88390502) (w 0xa7c11f881b1126 0x21f45f6807505f2 0x3740c040ef801e 0x149c41c81870fb2))) (q (q (w 0x21f46178cf90cda 0xf446f800f1036 0x83447082f9053e 0x4be03a823f01de) (w 0x1fec17081170345 0x224c0978a2f029e 0xf440d80ef11c2 0x7fa01ec075001e)) (q (w 0x1d645a87b500e2 0x65c32684ff0455 0x2a2c14b82a50542 0x1b4324869b04be) (w 0x5443ec87b50832 0x47c08e87fb029e 0x20fc068809b08f6 0x3c43e88d5114a)))) (q (q (q (w 0x260c016868b1126 0x2374060844b017e 0x8455140ef91b6 0x5a4472810705ba) (w 0x235441f825f037a 0x193c3b588d91126 0x45c09d806917fe 0x53c0ab87fb0f6a)) (q (w 0x3a407280dd0fb2 0x1cd451a865d01de 0xb405f80b50d16 0x3c43e88a5107e) (w 0x206c104889311ba 0xc1c55a4021807a 0xf6446817f060a 0x8ec2ae811104d9))) (q (q (w 0x3c43b40ef86da 0x354677403d807a 0x37406840d5807a 0x4be3ec881b020f) (w 0x4d628f8a330b81 0xdb41dc844903ed 0x129c06181268287 0x7041ff825a824f)) (q (w 0x606235809c82ff 0x2ffa0b2c17902c9 0x5e601e8023008a 0x1520d1c45909a1) (w 0x71c065405588b6 0x7a600788868377 0xa9c0fbc5dd1209 0x1914326818d1792))))) (q (q (q (q (w 0x1d4c0748041119e 0xb7416c80d10276 0x44c0c4868b1306 0x29412f802d017e) (w 0x209408888eb109e 0x23e40918805113a 0x29601e800f110e 0x3820ffc103120d)) (q (w 0x3da115c1b90742 0x275425288dd0956 0x307c0388327120e 0x22fc44e8805104a) (w 0x55c052814f0f7e 0xa5a11dc0c504a6 0xbc05f898306e2 0x8ec267888704a6))) (q (q (w 0x7ec3df426d919e 0x25411e88dd1216 0xa06016868b05fe 0x22fa145c9d511b9) (w 0x5b413b826d0502 0x8ee007823b0252 0x8f446e89110131 0x129425582ff012a)) (q (w 0x1c7c34580a5117e 0x1ca04ac033005a 0xbc47c82ff009e 0x4a40b68277012a) (w 0x31411d85e1110e 0x4a43178a94809f 0x152c2f085dd0abe 0x262453a84a906ba)))) (q (q (q (w 0x23e406480c109fe 0x13c56388ff04a6 0xa2a039c0c5014a 0x241454a85e309ea) (w 0x11540ca8b0e812b 0x9a403382970296 0x5b441680ed1682 0x213c04a85df110e)) (q (w 0x13fc467825311d6 0x1a2c44e81cd038e 0x29d40648943005a 0xbc05f89830182) (w 0xd7447c812d1b42 0xf456388ff0952 0x8140ca864e812b 0xf40768b41052e))) (q (q (w 0x1404a88248253 0x1cc02780a5018a 0x29d443785c0809f 0x66447f83f50182) (w 0x228c4434073814a 0x26c0338073001e 0x2094007888701da 0x7fa039c403119e)) (q (w 0x213c4128c1f0402 0x77401e889d11d6 0xbc007888704be 0x2940398ac711fe) (w 0x9f40274095913a 0x37410c889c809f 0x13c06380cd0fc6 0x20940528073050e))))))))) (q (q (q (q (q (q (q (q (w 0x34dc09b8ce6818b 0xa7c15489050536 0x33c06687e3018a 0x13c03980a5018e) (w 0x7da027c095050e 0xa1c3f180fb0552 0x34c10c814f009e 0x4ea027c89d009e)) (q (w 0x32c34581c7001a 0x227412f8287005a 0x20940278c1f100a 0x160f48095000a) (w 0x192a006c03d03a5 0xf4000404f807a 0x1ce01e864e8003 0x25ca04ac03d0ca1))) (q (q (w 0xf42b940a5807a 0x31e01e86e6818b 0x2c72066c03d1389 0xf434940cf807a) (w 0x4de01e864481f7 0x13aa0a5c03d0c91 0xf45c8416d807a 0x74e01e853e832b)) (q (w 0x75a0f4c03d0e45 0xf467641d7807a 0x8ee01e8d3a83ff 0x29a129c03d1a81) (w 0xf410840a7807a 0x4ae01e812a8423 0x1a92136c03d17fd 0xf45e84277807a)))) (q (q (q (w 0x48601e812084fb 0x62a140c03d08c5 0xf43d9418b807a 0xa2e01e885e850f) (w 0xa6214dc03d190d 0xf40f24299807a 0x7ce01e81f283cb 0x802159c03d0bb1)) (q (w 0x224376403d807a 0xad600783e88403 0xade03380831075 0xc00780531059) (w 0x2241b782430112 0x21f421287aa80a7 0x60c3d14089910e 0x90e1b782428307))) (q (q (w 0x23843fd81711125 0x6cc4e4410d821a 0x2b641b784a90012 0xdbc4e4828904ca) (w 0xecc1dd819a8367 0x28c1ff8083050a 0xdbc25384ab14e2 0x14c01782430366)) (q (w 0x6dc0c14265801e 0x2240cd82b7021a 0x25f40d982430106 0x1e1405a86b1005a) (w 0xbc53880a30066 0x3e2041c00f00a6 0x2d4358817b044e 0xcbc06c81c10106))))) (q (q (q (q (w 0x29c4051826501b6 0xbc00784a70956 0xdbc121806700a6 0x20e1b784a907fe) (w 0x2ec2044c20d1521 0x261b780090106 0x20a2041ca710145 0x28e40d87e910ce)) (q (w 0x1ef406b80f30f75 0xb434580a30e72 0xeec13383ff04b6 0x245c1da86470636) (w 0xc22983b90c72 0x494088800f06de 0xbc0418009009a 0x7743d6400380a6))) (q (q (w 0x51c39c8aef0f7a 0x35e017802d0d16 0x20c0048111001e 0x158c1b140d980a6) (w 0x25448a81a50dee 0x22144438b7310ea 0x3b4073882f0902 0x222a06dc0c10896)) (q (w 0x49408880250406 0x2405a865d009a 0x14c0178083001e 0x14ac12a80f2804b) (w 0x20cc1248191012a 0x1360ee889d1132 0x37402681570fc1 0x36c015802501ca)))) (q (q (q (w 0x1a2c39a81470026 0x36401680bf01a2 0xbc08880390736 0x24041800300a6) (w 0x7744094003801e 0x20c00188111046 0x444029802f001e 0x3b406840038012)) (q (w 0xc6a7816a8013 0x96061800302de 0x322015c1ef03ad 0x2c2026cc8d1286) (w 0x5c029c33b0702 0x1d4c02a809d007e 0x1a2c019871f12c2 0xb438a80e3087a))) (q (q (w 0x2c6115809a8107 0x1932061c3610c25 0xdb401240d9826e 0xf0c0fe40db9aa6) (w 0x3e60f9822881c7 0x43619183ab0059 0xa42092c5190b79 0xbfc10f829f030e)) (q (w 0x274c16a82d7038e 0x5ae12f86c30dae 0xef41d3837b0211 0x3c20b7c02d0e02) (w 0x17140ef417b8296 0x66e15482188307 0x48e2018123158d 0x1bba0d9ca730415)))))) (q (q (q (q (q (w 0x6c440241b78296 0x7743f041b19012 0x37402541d78fa2 0x12e0eb81dd1046) (w 0x75c02581071025 0x104c0ec404b805e 0x9b4039864d0d46 0x5a40de804105ba)) (q (w 0x45c07480e50312 0x41e12f84d70276 0x6fa0ebc14f1005 0x41c44d41df87ea) (w 0x239c425814f1006 0x2544411800f110a 0x240405a865d0d8a 0x2446641078bba))) (q (q (w 0x3c4428823020e 0x2408b81d68013 0x7a2004c89b1046 0x16414b410780f6) (w 0x2d404d86c500ce 0x208c04180b280b3 0x1f8444288e71096 0x1774547800f119a)) (q (w 0x2212041c4df0012 0x20c480800f0336 0x20e44d80090fc2 0x221404180dd1045) (w 0x2600487e1001e 0x20e00a801701e5 0x2ce02280470349 0x5b6073843302d9)))) (q (q (q (w 0x64437285b9052d 0x75e26687fa8337 0x38445b883700a5 0xfc00b80b1013a) (w 0x1c5421e80d10136 0x1c5445a8437005a 0x236200bc02d031e 0x5e00b88bb0162)) (q (w 0x5e00b80930371 0x14e007823502c9 0x1dc0a380470219 0x14bc1e08231079a) (w 0x3ac4a887110dfe 0x2fc064809d01c2 0x326191818f016a 0x4360cb80730d39))) (q (q (w 0x6520b2c0ed1371 0x308c1e183230a5e 0x114422b8302831f 0x2d3c1918c230786) (w 0x226444788950496 0x32443c4195913a 0x3b443f80ed105e 0x22ec36488f8832f)) (q (w 0x5e0cb80168373 0x1320cbc3cf01c1 0x71c0c38229147e 0x58c0b0821683df) (w 0x221405e888683fb 0x2f643c88750fe2 0xa2a101c2730121 0x22c100416d82da))))) (q (q (q (q (w 0xef425880988117 0xabc20e82628133 0xf7c149813f0382 0x76403986a2827f) (w 0xf0418f83a483b3 0x1cb4039823b00f6 0xfd41ae85c1030a 0x151c25584a5094e)) (q (w 0x7a404c828a8403 0xcc068807b0e3e 0x49a058c09b0162 0x130415584a704a2) (w 0x1962105c00306da 0x227c449889d0786 0xa2c0f2420d911e 0x14242858b10842f))) (q (q (w 0x33c23081e48433 0x522115c0991626 0x4440da423181d2 0x41c068423581a2) (w 0x39404a41078136 0x304a083c10701d2 0x1a2c0a4817702a6 0x11bc09d4153805a)) (q (w 0x8ee03884d482ef 0x3120bfc73702fd 0x90e3aa846108ce 0x2254019820d0d92) (w 0x83644e888f0786 0x308c58984610189 0x94610c83c30d92 0xc6c19681330175)))) (q (q (q (w 0x330c54e8a4b04b6 0xc002808b0dda 0x4440cc40bb86da 0x1c5c32e80ee8267) (w 0x22c05d8cc3171a 0x1b6441a4005800a 0x1532045c0030246 0x1fa05dc1cd0ad2)) (q (w 0x9a03fc3790ac6 0x19ec04884ab0592 0x1fea013c1110b8a 0x75a048c9d50206) (w 0x38c46f40ef8982 0x90c32c40e3920a 0x312091c0330d92 0x12ea062c3090702))) (q (q (w 0x5220ebc71b02de 0x47c0f480d500f6 0x90e19b888e8293 0x129a118c07b0461) (w 0x7a410b42558996 0x241c058809901d6 0xa4a075c84f11d6 0x97452e8dd903f2)) (q (w 0x85e14580c883f3 0x75a12dc35d1159 0x2f3c31641d7881e 0x17042e183f510aa) (w 0x198442b425d8b7a 0x59e0b181671096 0x3204058809902d9 0x21d4417888b029a))))))) (q (q (q (q (q (q (w 0xcc38f887910fe 0x43204cc02d0e02 0xad2058c1a902c2 0x1f22086c02d0d16) (w 0x8d20b6c7eb029e 0x29c3e2426588b2 0x29e3f387db0f92 0xa5a142c1570f59)) (q (w 0x97c545811d0162 0xa462e181be8163 0x221c5b986611115 0x236a155c481110a) (w 0xf447e40098012 0x14e40b0819111c6 0x744155825f03ba 0x2d435880bf1306))) (q (q (w 0xabe26689c08557 0x12ac0c0880f0e8d 0x55c3f881270f9e 0x157c1ae87ab055e) (w 0x221c11485510eae 0x744441848110fa 0x2d4358802d0d16 0x3c15580c10896)) (q (w 0x1eea0c0c0090006 0x644400875702a2 0x77429c811706e2 0x240e8818104be) (w 0x2d435880bf1306 0xabc3f84181801e 0x14f4114813b0abe 0xade0e8800f1106)))) (q (q (q (w 0x6e4611807d03ad 0xdc40c88d0d020e 0x45c08f816114e6 0xadc12f81dd0a72) (w 0xcc38f81d10302 0x2fc4c1802d0d16 0xaac30780b50d62 0x129a03ec00f0012)) (q (w 0x60626682af1a42 0x2b3a03ec07d005d 0xb2c1ae85c10f2a 0x12040828aff059a) (w 0x221c00481111106 0x2fc51a80330f0a 0x3c44580c10896 0xee442e882c8373))) (q (q (w 0x11bc0a880bc83af 0x2bfc0e3835d03ae 0x840048481020a 0x3c443888300fa) (w 0x51c03380c10896 0xb4345888b0372 0xb3414840bd801e 0x40c0c0863107ea)) (q (w 0x1fc40dcc4cd05e6 0x3042258111022e 0xa2c04e41d7801e 0x10c31980950956) (w 0x4b42af837d05ae 0x1732096c229028a 0xfdc21c8275166e 0xaae16885c10b7a))))) (q (q (q (q (w 0x85c145849f0535 0x14b4026807f034e 0x1dac15582590c9a 0x7540e68137012a) (w 0xcc3aa80e7025a 0x197405f8a350e6a 0x183c060844b016a 0xb434581470026)) (q (w 0xacc04e407f81a2 0x10c319817b0956 0x157c1be80ab05ae 0x8a406581450aa2) (w 0x112c007882f10fe 0x1a2c0a380130182 0x362021c0d1005a 0x4d405682750a5a))) (q (q (w 0x1cd416885c10b7a 0x2d432e80bf146a 0x2c1402640ad81a6 0x964163818b0a5a) (w 0x7540e680ad0156 0x1fc1968043038e 0x220c10484810062 0x19c007882f10fe)) (q (w 0xb434581470026 0x2405e81d701a2 0x3c443807d0042 0x1360a787de8087) (w 0x10341fe407f9436 0x13fc056c5c10b7a 0x1fe0f4870b00fe 0x28d407680e901ba)))) (q (q (q (w 0x59c12f811d017e 0x15940e68228817b 0x2c427f85bd040a 0x2a2c14b801500e6) (w 0x8240b380bd0136 0x47c05f8a351306 0xcb2058c25f023a 0x16f409480bd8bba)) (q (w 0x241c54a84ff0176 0x97c05888f9109e 0x112c05f8a351306 0x2408e811f0182) (w 0x1d0a058c04300fa 0x2b427f88fd009a 0x58c0ea80010e0e 0x28d40b4825f0312))) (q (q (w 0x1094040404d817e 0x25433282531846 0x3740264081809e 0x1d4c06880e501d2) (w 0xb434580090162 0xa44318404d8086 0x6e450d40b187ea 0x2ee08880c10896)) (q (w 0xe0c2c881290035 0x152c0848c23039a 0xce41ae84ab0aa2 0x98c25484a50fd6) (w 0xfd4286840d0206 0x97c27f85c10b7a 0x1cd44c180330e3e 0x30422580bf146a)))))) (q (q (q (q (q (w 0x44408b811d023e 0x3640dc8c1e81b3 0x444060844b0176 0x2f240d380848177) (w 0x6f432682a70a6a 0x1f7c523814f1002 0x141c27f854911f2 0x4dc0008707015a)) (q (w 0x6240f6816303aa 0xcc3aa816904be 0x197405f8a351306 0x39407480dd016a) (w 0x13405d875301a2 0x24021802d0d16 0xd8a021c07d0042 0x804611404d86fa))) (q (q (w 0x97c12a836d1176 0x47408f811114e2 0x1c7c47c884711c6 0x28d401687010066) (w 0x40a03ec8fd017e 0x1f417984cd0162 0x220c50d811104be 0x1f602188d9001e)) (q (w 0x38410386170425 0x5440e189110956 0x97c0e382cf029e 0x17740d880b50cba) (w 0x115c0404085822e 0x58400a88c3116e 0x25c0b28b4f002e 0x47c1048085065a)))) (q (q (q (w 0xcc38f807d023a 0x260c01687010d16 0x14c662800f017e 0x44412a836d06ba) (w 0x7da00bc04314e2 0x3ac083832d0456 0x213c4758907117e 0x10c12a836d002e)) (q (w 0x1c7c538811f0222 0xcf404040178066 0x53407e807b121e 0x9541ae836d10f2) (w 0x21fc41788871116 0xb438f8701002e 0x8240078a710066 0x47408f81110086))) (q (q (w 0x201c0a787e4802f 0xf24062810880f7 0x19e420880cd0103 0x27fc283828d1b12) (w 0x1bc4385832b015a 0x944489826d03d2 0x3a406e807b0a52 0x183c08e811f022e)) (q (w 0xcc3ba87550e3e 0x97c05f8a350e6a 0x244417680fe80f7 0x664111823d04de) (w 0xa5c033829f030e 0x151c03d809b1516 0x97c08880bf1306 0x2ed41ae823a80f7))))) (q (q (q (q (w 0xabc45f8151094e 0x1ec60f8005099a 0x177417181c10672 0x1c0403e8547065a) (w 0x5c5118111005a 0x1612f804314e2 0x9bc36382690561 0x6a422d822304ee)) (q (w 0x19c0c38161002a 0x5945a08265046a 0x97c00280ed012e 0x2fc4c1802d0d16) (w 0x21e423783a6800b 0x1eac1ae836d07aa 0x1fc42668151094e 0x4440078005110e))) (q (q (w 0x5c0168701022e 0x54403a40058086 0x44412a835d06da 0x5608b87fb11ba) (w 0x3bc04882f30161 0x444538825f002a 0x1c0408b87fb10fa 0x10c002800f005a)) (q (w 0x1040f681d8800b 0x5a40c480e502c6 0x3ec07840158026 0x2e6c230829908ce) (w 0x196c294805f1b12 0x21fc19685dd1112 0x26200bc00f105e 0xb7c00b842717aa)))) (q (q (q (w 0x71c06581450156 0x29c40298cc51116 0x4c01987750eaa 0x51c00a88871106) (w 0x14068802d0d16 0x3c02185470412 0x22241288878802f 0x151c1968aa10286)) (q (w 0xfcc5c640418c1e 0x2dc43c81571986 0x288c0208427031e 0x220c4178887002e) (w 0x1c540a38067002a 0x1c7c3aa868b0e02 0x29c4019802d01a2 0x10c1048547001e))) (q (q (w 0x540a34017800a 0xb406880158d16 0x151c007801710fa 0x1600280430412) (w 0x5e09c8d0d052d 0x9cc46081df01c5 0x7240d68bfd0546 0x64407a81311792)) (q (w 0x1cbc38580ad030a 0x4f40fe81e90bba 0x28d42a3811f023a 0xcb407480b50d62) (w 0x29c4156801701da 0x2fc4c1825f0086 0x1060078005005e 0x1ce43ea81570f61)))))))) (q (q (q (q (w 0x5c06e80410046 0xbc021800f055a 0x2fc4c1802d0d16 0x10612f8a71000a) (w 0x308a02fc4130c99 0xab443c853d0bda 0x65a03ac02f0222 0xab443c407b88ce)) (q (w 0x1c0403a807d8046 0x29c4019802d0e3e 0x21f40078887005e 0x14021800f0082) (w 0x3740b6807e800b 0x45c12f80ed01d2 0x195414b4041823a 0x260c51a804100b2))) (q (q (w 0x10612f823f017e 0x882021c0050012 0x1a2c0a380670376 0x8fc12f804302d6) (w 0x5241404043800a 0x21e4237816f03f6 0x1a2c3d5882f10fe 0x1340d24075805a)) (q (w 0x1c2c05682cd0452 0x28d406f80d50dee 0x13608e811f017e 0x71c014805d0349) (w 0x19c11082230342 0xe6c001804d0136 0x1fc40a787cf00ea 0x20bc441823f022e)))) (q (q (q (w 0xc02014c00f0902 0x101c1be833f0866 0x6940798c8d01c2 0x61c1dd82670452) (w 0x88411186b5038e 0x2d54033801308de 0x1cd401480d1028e 0x1eac01680bf0d16)) (q (w 0x10c441887f0902 0x1411f8009001e 0x19c0dd87ee8053 0x1040b5868b028e) (w 0x8a2020c23f04be 0x7bc3f74043947e 0x1fc409d80670482 0x220c016868b02a2))) (q (q (w 0xa411f800f0082 0x23f2014c009000a 0x238c50d803d0302 0x44429c81610322) (w 0x260c0e881dd04be 0x112c05a86b1017e 0x2bba01ec02f0182 0x296c646853d04f6)) (q (w 0x5ea020c02f001e 0x4e40f282170566 0x1bdc0c083631116 0x47c08e81e90fe2) (w 0x20bc43f8111022e 0x8a41be80330e3e 0x30422581d11106 0x4d801e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,1695883),(2,131956428202015),(3,101716369547399),(4,15705309290),(5,702640709861367830),(6,264949393471234821048244518918),(7,183),(8,7453178213453494149142),(10,1062184592418039587504658792471),(11,767585090751508492140681617430),(13,59485062437019639940397353020015870024),(14,1139543212648005807),(16,128657894269024),(17,43433863667738),(18,1058466872604311686),(19,114861604017020797788315675),(20,8634085129026378620959),(21,32945368614000418885812230),(22,428),(23,1425454),(24,14564114486),(25,413),(26,43432789884945),(27,8892123369431062618246),(29,891425031574052344718489354278),(30,783685162994425887),(32,59489078695814979273687061862591807519),(33,8892123335893340446762),(37,1053937980517310490),(38,2170458010627886175930901552390150),(39,1787947744971800582),(40,1013393482733314071),(41,15772016813),(42,1585320400987488281),(43,1116976276981882910),(44,70728617429408593565966358),(45,819741454247182390),(47,64473845642157266535594521106070208546),(48,1693419988130267192),(49,132506990534801),(50,111230030850586753274085406),(53,100949475365906288218857486),(57,1823976541990764550),(58,4178627032051452425972213897977881),(61,66528037576777),(62,581900129488335454606366859290),(64,61147003124512628533347503401964568653),(65,58830784421895),(68,9298244509314483298460),(69,8670938102374572728378),(73,113255536713758),(74,1841990940500246534),(77,2080555022),(78,6510313560),(79,8892384600201830457510),(80,30790016974870),(81,1135030261869314078),(82,123623216985037856336625674),(83,623968933515043709097479495704),(84,544983387359035417),(86,13652112885100960956434),(89,58830448975883),(90,432),(91,117659959230487),(92,94905289052747901348233258),(94,2039894),(95,420),(96,416),(97,13355924648407215857675),(99,1824012830304206920),(100,255045874817343417259506548767),(101,32438948806682),(102,1747451636638908488),(103,1837523629186318408),(104,2080587798),(107,8633895977295427133466),(109,129207381917903),(122,463901001343385614),(123,3579082724898160984081),(124,2515283741154743727621145616498722),(126,12322934001327489499150),(128,129207784300683),(130,563012083009773610),(132,6510313552),(133,1080992561818869790),(134,123700360208438),(137,32989308665882),(140,481918149437308975),(141,1085495068646301872),(144,17530678889124769464139782),(145,2515318406498379772378629068685391),(146,13651113089833116254247),(147,120959836323978),(149,2535548806298001085418097323819039),(151,1008889885857603610),(152,463901001410535438),(153,129206508961819),(154,7505377983709173423876106913333298),(156,43433863667734),(157,1288061931101593614),(159,9335169526511544172698),(160,1080977166776803358),(163,157232243359758),(165,1769933346462318598),(169,1013423169010393110),(172,106394622706556704860012641),(175,13873068568086351134776),(180,32989308706842),(181,15791205656841020694554),(183,53331616178190),(184,14020088505352482938909),(185,14905419600110310195234),(186,123707272380444),(187,708163968866211064260631715869),(188,963141228878316783730038136855),(190,76171182126842486362800158),(191,9335137987018622599370),(193,563016479780823065),(194,194620672491619),(196,32439284351002),(202,7140235196975444869275641294020666),(204,129206509060238),(205,7261870192064704909931283600498710),(206,777520042916281023267550462007),(207,53332488609809),(209,1585333595798167632),(210,58830449360938),(213,47834259308566),(217,67706560945637868213493782),(218,693607674835296278),(219,1472695771055865862),(223,7785300018),(226,1135036313143730330),(233,6774587281134231325918179115991110),(237,1139543212648308917),(241,16980582641),(243,37783211921946417352228890),(244,15089702383366206349318),(248,16980353224),(249,20605244982263295998680271371192549410),(250,1504313881341321286),(252,1139543212648317102),(253,53332220174353),(254,166029410197518),(255,15089589791726120427526),(257,14020088505350335438901),(261,1139539913442263247),(262,41210936202296670315817806882214256698),(264,67797402372312751034157163526645973002),(266,85216178167863),(267,8275478164164698871879740156035103),(268,1657386792058101839),(270,1008919572671488015),(276,59380809392170),(277,123323420671536547930841167),(278,136904298930378),(280,1288072927828500487),(283,128647558545446),(284,13356496611056107773982),(289,1080977166776803386),(290,123698749366295),(291,13208413754460539248678),(292,13208922699151381577775),(293,1080987069696376890),(294,563016480384835613),(297,15053106169082507141192),(301,12323339315397743992863),(302,111834973447847063887560754),(310,14351814606019314769930),(311,98967926202510),(316,129207717535959),(318,15052993577442286829597),(319,1139543208419590174),(322,10268131344),(323,123623216840922668260892686),(324,15101305032),(329,1139543212648005808),(333,193132550029904561722414415878),(334,1612398074985766950),(342,129207784562862),(346,1288153193788170294),(405,12027664488512367419398),(406,1753174),(425,6774587281134563385326454354542662),(431,1504317188130594886),(434,1486246156249423882),(441,123709890822174),(450,132506722099345),(451,1630361895557636173),(468,1504246261309030414),(472,1121528813467541680),(486,247614305056154502556540813318),(489,120951849705499),(491,1116976276444995614),(510,1522263958689046546),(523,819751900950118568),(530,1585329197751697425),(532,1585329197751664657),(549,3416427),(554,1612345298024603689),(566,15704285242),(573,1288061931101593622),(576,128655075074102),(613,9298240006267967611082),(620,14905446625006609326090),(640,1414224295265525810),(670,927841582420713487),(691,123155570753564),(722,1049438780548047018),(745,1288072926217814033),(760,12987196947361572855838),(772,1666460512772571166),(784,932341891634348167),(788,101716369547318),(798,6493519656562427379734),(806,14315123789751604543522),(809,15089887040847405711394),(813,1116992771535577142),(814,3547451),(815,129206576603334),(822,1053939081573400742),(828,544997684231733304),(837,3514655),(856,3547439),(858,72845455409661261185933454),(866,3547447),(868,62128917250127),(876,1058464123825021063),(896,3514703),(906,3514711),(922,3449191),(924,1288055334031802385),(937,1288077325875011610),(939,11142342353119804121105),(959,927833342124089482),(1056,72846488503903778604712080),(1066,9335151511563212128460),(1075,68725986951197),(1081,132502963200081),(1169,819708464468508697),(1178,12618009843414642122777),(1184,1080943081916342302),(1204,13872496542762679066649),(1208,1139543212648317130),(1214,3514721),(1217,3449143),(1254,132503769120943),(1258,139103322128538),(1279,13208413754460270542886),(1284,128649773473822),(1302,1053938531213361290),(1306,3449203),(1322,138555109056542),(1323,13208332681418425950255),(1324,1630414672786972770),(1336,227),(1337,1008906378531954727),(1349,1396148323836420118),(1352,1135039609597927580),(1358,129206509420686),(1359,1414234190802993194),(1360,16710811702),(1366,1139544862318485724),(1371,15772237994),(1373,136355885244596),(1399,6715398548333900587023),(1407,13356005721448725102666),(1411,963853889651286074),(1416,13577312604388730871887),(1434,130307229155533),(1461,9298240006267967496396),(1465,1053942371987087403),(1470,129206508961863),(1473,14765670427),(1478,129206576603278),(1494,132506923581645),(1504,13208413748962376736809),(1508,1396148323836420134),(1526,16980517037),(1528,129207784562858),(1542,1121528814205788361),(1545,113259361722383),(1549,12617969311018801094687),(1550,113260167282715),(1553,1585329197751697487),(1571,932325396946477086),(1585,9298280541963685331113),(1606,1612347497450889254),(1614,15906463915),(1620,96768767614991),(1628,62127843434526),(1631,936862535235526801),(1633,129206509445262),(1634,9298240006267967209642),(1649,1000289707918863523600560095266),(1658,2013495320),(1659,1080943078694838302),(1664,1058463574136578248),(1700,13651153624428450390066),(1703,129207381909651),(1708,1085496717913743495),(1745,113253590360079),(1752,702640708787593232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2260841 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8c06b806310f1 0x1ac40208193009a 0x2d40d2855f0e6a 0x7442408229017e) (w 0x3c01e8883005e 0xa600280090052 0x32740038159094d 0x61c111821f011e)) (q (w 0x87a003c29f1792 0xb3c0e382210efe 0x210400389cd05ae 0x4042ee813f038a) (w 0xcb412f823f175a 0xa4029800501da 0x260c019871f0222 0x29c405a865d017e))) (q (q (w 0x26c6548296800f 0x29a020c0bf1306 0x13612f815102ae 0x1c02681e3027d) (w 0xa412f804101ba 0x1e0888005047e 0x2eb41b6817f0389 0x18f400a816a809b)) (q (w 0x8240148547002b 0x1e0038005047e 0x444026815100e9 0x45c3f8814f0f9e) (w 0xdb443c405d801e 0xcb405b80c90022 0x21fc4418a7100ba 0x1f3c4918111105e)))) (q (q (q (w 0x3c08b87f1029e 0x4600380050052 0x254149822b1115 0x32c16980ab05ae) (w 0x4c03b8221038e 0x1a2c32e814700ce 0xcc01680b50e3e 0x79a009c82f10fe)) (q (w 0x222c255865b05c2 0x25c401281c70fe2 0xdb436c8bf100b6 0x962ee800f009a) (w 0x9443c801301a1 0x8fc00785dd1112 0x440038029000a 0x7c310401394e2))) (q (q (w 0x3dc0878879006e 0x2a4417a84b50506 0x53c3f8823f1116 0x18a40ab87ab139a) (w 0x78c2f1401f801e 0x7c05b4025801e 0x94068800f01a6 0x14c00280310026)) (q (w 0x4400780070052 0x1024205809c800f 0x5cc13981bf07fa 0x4c45e481c9035a) (w 0x141c0c2819101ea 0x1cc397870b015a 0x3a409e81fd03d2 0x260c08e811f04be))))) (q (q (q (q (w 0x2d435880bf146a 0xbc15680168023 0x4c07680108027 0xbc2a380bf1306) (w 0x17a008c25f14e2 0xbfc12787c10f6e 0x83c5e4829f04e2 0xb5c39c814704da)) (q (w 0x260c0b181cf0392 0x2fc0c481690d16 0xcb42ee825f005a 0x44002802f01da) (w 0x3440078029000e 0x1c014800f0022 0x4e2138aa08023 0x157c00c825b0aa9))) (q (q (w 0x5e115802703d2 0x4c19680a5042d 0x4e40b780171112 0x47c15688790a7a) (w 0x1e1438f882f10fe 0x29c40fc888b0066 0x28d401687010d16 0x1f40178883017e)) (q (w 0x1c008802f14e2 0x1e002800f0052 0x21f400480210079 0x3740204011801e) (w 0x21f411f814f0fb2 0x157c1014013801e 0x2f240d685570c9a 0x4c40e382cb0392)))) (q (q (q (w 0x9b409587851306 0x238401980bf043a 0x7e415681b314e6 0x47c3fd8013005e) (w 0x236441f88d5022e 0x3c43e825f14e2 0x4e00280070022 0x21f4104823f0029)) (q (w 0x1c0088547001e 0x159a00ac013000a 0x2384089812f05c2 0x44009801503f2) (w 0x21f40028a7104be 0x9f2002c007001e 0x308c09083a9067a 0x225444782430496))) (q (q (w 0x1c04019871f1126 0x25409e889d005a 0x2cc43a80e501d2 0x1e419889b08da) (w 0x8dc646833f0655 0x2b2008c89b1132 0x1c1cd8011051e 0x40a587070dde)) (q (w 0x20cc07680e901ca 0x2fc51a873510ea 0x644d846d0166 0x6942a582610055) (w 0x129c1fa835d0b82 0x223c61184ab094a 0xcc38f889310ea 0x30422580bf146a)))))) (q (q (q (q (q (w 0x26c041846d113a 0x1444c889b001e 0x109419f827c800f 0x2540908237191a) (w 0x28b413081870536 0x20cc44a800300b2 0x2fc39a80330e3e 0x19c23680b30412)) (q (w 0x226444d809b0106 0x2cc00080070736 0x226c449887508da 0x824002889d001e) (w 0xd414240018222 0x177444f4007911e 0x4644d8899048e 0x9a4114807319c5))) (q (q (w 0x28b413781c70072 0x61c0c68223044a 0x226441988950022 0x227405f87351136) (w 0xcb406880e501d2 0x51c03388750ea6 0x14016868b0002 0x6dc1954001801e)) (q (w 0x4607680e901ca 0x32009c10501f1 0xa5c03c826104ae 0x3605f89830136) (w 0x4c00680ed0179 0x8dc123852d113e 0x226c41988950492 0x21d40c880bf0e6a)))) (q (q (q (w 0x40178899001e 0x35a000c005113a 0xe6c1c280110166 0x824236889b1066) (w 0x64411b833f0a4e 0x1cd4124889910ea 0x67a006c00f017e 0x254359823304fa)) (q (w 0x72c0bc81af0242 0x8c07a81310166 0xcfc006888f1b46 0x22540c88249046e) (w 0x226c44988991066 0x42c780bf0e6a 0x21d407280e908da 0x2282006c00f000a))) (q (q (w 0x19b41dd8bed10ce 0x12404a4013813e 0x424114854b04fa 0x16cc2d783bb0abe) (w 0x8dc646833f0a4e 0x53c3f98013030e 0x1f44006802f047e 0x225407480dd01ca)) (q (w 0x224c43a88991066 0x112c05f87351136 0x11b4000800f0182 0xe143d6400d800a) (w 0x9246d1806f0a4e 0x10c6464013801e 0x88c1108187038e 0x19c009802f047e))))) (q (q (q (q (w 0x226c44c800d0136 0x400280bf0e6a 0x7ac03984d88003 0x4f407a8131008a) (w 0x368a006c0e501d2 0x8240068147055a 0x42a388991066 0x21d4016868b14e2)) (q (w 0x27fa009c005001e 0x2fc39a807b0022 0x5604587f28023 0x177444f8011022a) (w 0x224c44c88330736 0x21d4076832d113a 0x4c0178005001e 0x25410840118002))) (q (q (w 0x3f40b7840f008e 0x44447824b1846 0x22644198895027a 0x227400085471126) (w 0xb438080330e3e 0x1443a80e501d2 0x2df44ff4011801e 0x227444c85dd113e)) (q (w 0x3b419680bf0e6a 0x51c033800110ea 0x14016868b0022 0x8ac1064017801e) (w 0x4400b80068033 0x3c43a80dd0fa2 0x1d540404007800a 0x7fc00a40118066)))) (q (q (q (w 0x8f43d640159066 0x19c03480178446 0x33c1368015028e 0x10442e28011019a) (w 0x227c0af807b0cf2 0x226441988950bba 0x1dd444e85471126 0x3a4016868b0066)) (q (w 0x4c01780ed065a 0x1c14681870002 0x46007800510ea 0x1dc0a3804701f9) (w 0x3f40b78364802b 0x1a2c3808015027a 0x19c00b401f805a 0x1bd400f8147006a))) (q (q (w 0x444478015009e 0x4c0178007030e 0x21d441980e901ca 0x227400085471126) (w 0x1401687010d16 0x6640004007801e 0x34404d80670222 0x62009c0070023)) (q (w 0x1774130889f012a 0x65411e832d0082 0x174c118802f0f5a 0xfc009888f1b46) (w 0x225400380d10136 0x224c43a88991066 0xcc38f80010a8e 0x1401687010d16))))))) (q (q (q (q (q (q (w 0x4440264007801e 0xdb40934013828e 0x7841dd81090956 0x4c03382210d6a) (w 0x29c4449823f029e 0xb43458001000e 0x3743e880ed065a 0xab4002800f10ea)) (q (w 0x2282009ca710002 0x177409f889f0456 0x22540a382870222 0xa1200ac7f31066) (w 0x8fc0a7801500e2 0x1c7c00380011126 0xcb4016868b0066 0x21d406e87d101da))) (q (q (w 0x14009888f001e 0xbc0068022802b 0x20cc009888f002a 0x3c00288751132) (w 0x342000c0010a8e 0x3604d80670266 0x306a008c0010021 0x17742dc832d160e)) (q (w 0xaa4152889f0076 0x1cc0ab873b0fa2 0x223c2e982310f5a 0x9840c382950022) (w 0x20cc11f80410446 0x163c44988751132 0xb438a868b000e 0x19c05f87351306)))) (q (q (q (w 0x4068809b007e 0xeda008c00f000a 0xe141f38527053a 0x6446d1806f0f5a) (w 0x26c0338011005e 0x226405f87350002 0x1c007800510ea 0x21d4002c2450003)) (q (w 0x360068007801e 0x462e9815d0f59 0x1a2c006888f000e 0x2daa006c001005a) (w 0xdb42aa820b166a 0x8b413c85e28027 0x4007836d0026 0x5740bb401594e2))) (q (q (w 0x140aa80178fe2 0x1a2c0068001001e 0x1e8200cc015005a 0x8f40aa87f70ba6) (w 0xb4345825f0082 0x5d400fc0d1022e 0x54c068802f022e 0x64010c001001e)) (q (w 0x46a00ac00d002a 0x5741a5808d047e 0x2e3432f80db0512 0x661f180031ab2) (w 0x3c028810d10f1 0x64006802102b6 0x2006c001002a 0x159452c401582aa))))) (q (q (q (q (w 0x115418d81730772 0x1b4039846d046e 0xa54135815d0f5a 0x4540338a2d030e) (w 0x164068809b015e 0x2d43628003000a 0x30422580bf0e6a 0x226441988950002)) (q (w 0x3444d800f10ea 0x223c00280108043 0x227400a87f30042 0x3c016868b10ea) (w 0x1400f40118002 0x1412f8058803f 0x2222010c003001a 0x28b40c385dd048e))) (q (q (w 0x11ec09d80b700ce 0x220c44288870fe2 0x1a2c001815b0042 0x3405f8735005a) (w 0x540088001001e 0x4400f80008043 0x5401080170042 0x3c016868b0022)) (q (w 0x1d5c3d540118002 0x2c002888716e6 0x2d4358801502ba 0xbc007800d0002) (w 0x57400540118022 0x21e2005c0150002 0x5e0028875056a 0x46c35a821b0b49)))) (q (q (q (w 0x34007823f013e 0x4ea006c00107c6 0x1c00287f115de 0xbc0ae81550016) (w 0x44006802d0d16 0x36c2002c001001e 0x1a2c0688c1d0ba6 0x1a2c0ae8017005a)) (q (w 0x40078005005a 0x12ac0844001802a 0x197c62383bb1a9e 0x295c4104005953a) (w 0x1cd401782ad09fa 0x1e18d8001017e 0x204c0c481c7156d 0x25a467a400b86da))) (q (q (w 0x20a44138a55049a 0x8e427f8d48801b 0x116c19640119042 0x6440f98a56802b) (w 0x1cd4410823909fe 0x2074060844b017e 0x1f1a00bc1d11016 0x340a785dd002a)) (q (w 0x440980330eea 0xc8c10c8352802b 0x115c22883c31846 0x17242b28652803f) (w 0x16f42078b11019e 0x14a403d8bc1070e 0x97c50486c91846 0x205c4108825104e)))))) (q (q (q (q (q (w 0x25f440e880b1026 0x1cd40198755005a 0x30422580bf146a 0x115c04183cc8043) (w 0x17042ee832d00d6 0x308c50480c3070e 0x2084412825f0d92 0x20744058813102e)) (q (w 0x28d4016897d0e02 0x84060844b017e 0x46400880168043 0x112c05f8a3504be) (w 0x44400540118182 0x2e1b68001094e 0x1e8c0028087000d 0x12ac0f884251986))) (q (q (w 0x4016897d0016 0x132a002c0011036 0xdb4005800794e2 0x160008825000a) (w 0x208450485290035 0x10a40d1840f0966 0x1e8c4a087e9084a 0x20741cd8157029e)) (q (w 0x2fc39a802d12fa 0x6e000882500f6 0x15c15486791041 0x2094413801b0f8e) (w 0x170c304401b8002 0x12ac093836710aa 0x55c0a787a3084a 0x28d4016897d104a)))) (q (q (q (w 0x8e0018001017e 0x25040888cbf0095 0x1540da831b0776 0xcb405b845b126a) (w 0x3c01187c70bba 0x25f438a881304be 0x440d801b005a 0x12d40b8401b800a)) (q (w 0xb6c150819c8047 0x8bc129802f0ca6 0xd141138cf7035e 0x5f403284250852) (w 0x8c3f481510f46 0x20a408585f10f8e 0x19743aa87850036 0x2d4019897d0d8a))) (q (q (w 0x204c40d8825005a 0x14000881d1016 0x209c0918820800b 0x50440b8825103a) (w 0x170200dc60f0a8e 0x74c396842b030a 0xcb400f8457018e 0x1fa4259801b0bba)) (q (w 0x25f4380881d029e 0x28d40198755005a 0x504084840f017e 0x440b88250d92) (w 0x116c05e401b8a8e 0x6c3e38057003f 0x2094364881304be 0x28a00dc001102e))))) (q (q (q (q (w 0x1b240a0801b002a 0x440b881b104a 0x840044015800a 0x4002881b002a) (w 0x71c54f801c800b 0x97c538855703f2 0x204c05a865d0aee 0x8a00ac0050002)) (q (w 0x5443f480a310e6 0xcc3c28829049e 0x209c02b81828037 0x2c40b401d8f8e) (w 0x404e81fb0956 0x20a43e3801d003e 0x204c00a801b0f46 0x3402005c001000a))) (q (q (w 0x157c40b8c0d0bba 0x8c1dd83c5104e 0x53c3f480a3049a 0xcc3c288290016) (w 0x204c00a801b0f46 0x2f22005c001000a 0x19b40c38c8d0bde 0x97c01785bd047e)) (q (w 0x208440980171412 0x28d439a80b50d8a 0x2fb413f860f017e 0x2c00480158002) (w 0x2e41144017800a 0x346318417038e 0x97c01785bd047e 0x208400780111412)))) (q (q (q (w 0xcc3ba80b50cba 0x204c41480bf146a 0x2c00b80050012 0x22420b40058002) (w 0x744017823f001e 0x4940304009838e 0x2e12f85c51792 0x1600280011035)) (q (w 0x13ec093835f102d 0xbc26080130202 0x2f2409a81910a3a 0x28d4227832d01a6) (w 0x28438086c50e6a 0x2d405f86790152 0x204c538825f005a 0xaa441288210a52))) (q (q (w 0x56c0aa87c7104e 0x34c09a400d8002 0x1b14504825f1516 0x2fc51a8735016a) (w 0x19e422783d7065a 0x340ad87c70552 0x209441088270a52 0x3600280011026)) (q (w 0xe1b68003024d 0x4667b8c130261 0x40404981f5024d 0xbc2ee8a71065a) (w 0xc40b8cb90022 0x1c040ae84c102aa 0x44128821005a 0x282412f825c8027)))))))) (q (q (q (q (w 0x208400088130982 0x4c05f8a350002 0xa006c005001a 0xe0aa836d000e) (w 0x29c412f85011989 0xc008802f00a6 0x5540ae87e905c2 0x208441480b50cba)) (q (w 0x1702001c0011026 0x97c0b48aff07a6 0x112c05f8a351412 0x5c425588230182) (w 0x42c0aa87e905c2 0x204c41288211052 0xc01987850002 0x2752001c005001a))) (q (q (w 0x18cc55d82d7042a 0x15dc26081db155a 0x208a003c0011026 0xc0038001002a) (w 0xaa40054007800a 0x1dd451a815b0f8e 0x2d401980bf0d8a 0x204c4108829104e)) (q (w 0x1e00380050002 0xec40b483731705 0xfd40cd802f047e 0xcb405b80930356) (w 0x2fc36287350bba 0xb8400c8817016a 0x20a40ad81550fd2 0x400788131042)))) (q (w 0x24167400b83c6 0x2d432e882304be 0x20a440987e905c2 0x2c0f181550002) (w 0x20440028003000e 0xf0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h79 h80 h93 h95 h96 h97 h109 h111 h115 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2260841 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3955 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),(R u109 Z2097 109),(R u123 Z3100 123)⟩,⟨⟨Z323,Z4043,Z323,Z323⟩,(R u82 Z1329 82),Z2261,Z3458⟩,⟨⟨Z568,Z4160,Z568,Z568⟩,(R u34 (R u1 Z1663 1) 34),Z2511,Z3686⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),Z2789,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3975 u79 79) u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R Z3201 u61 61)⟩,⟨⟨(R u80 Z388 80),(R Z4064 u93 93),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1397,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3522⟩,⟨(R Z643 u45 45),Z1754,(R (R Z2616 u55 55) u59 59),Z3759⟩,⟨(R Z967 u115 115),Z1965,(R Z2883 u55 55),Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4000,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1218,(R Z2196 u59 59),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1438 96),(R u109 Z2358 109),Z3577⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z1810 34),(R Z2695 u115 115),Z3803⟩,⟨(R u82 Z1011 82),Z2016,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4022,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u57 Z1251 57),Z2235,Z3359⟩,⟨⟨Z521,Z4140,Z521,Z521⟩,Z1510,Z2436,Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,Z2755,Z3833⟩,⟨Z1065,Z2044,(R u127 (R u123 Z3063 123) 127),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,(R u34 Z2119 34),Z3111⟩,⟨⟨Z342,Z4048,Z342,Z342⟩,Z1343,Z2267,Z3464⟩,⟨⟨(R Z588 u16 16),Z4167,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u34 Z1719 34),(R u34 (R u18 Z2557 18) 34),Z3704⟩,⟨Z922,(R u34 Z1924 34),Z2802,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1185,Z2171,Z3222⟩,⟨⟨(R u1 Z417 1),(R Z4091 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1404,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3538⟩,⟨Z671,Z1766,Z2652,Z3764⟩,⟨(R u18 Z972 18),(R Z1983 u55 55),Z2901,Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4006 u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1225 96),(R u123 Z2210 123),Z3319⟩,⟨⟨Z460,Z4117,Z460,Z460⟩,Z1453,(R u109 Z2363 109),Z3582⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1827 98),Z2707,Z3809⟩,⟨Z1025,Z2025,(R u57 Z2969 57),Z3920⟩⟩,⟨⟨⟨Z302,Z4027,Z302,Z302⟩,Z1288,Z2241,Z3392⟩,⟨⟨Z529,Z4144,Z529,Z529⟩,(R Z1526 u32 32),(R Z2457 u16 16),Z3639⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,Z2762,Z3841⟩,⟨Z1076,Z2051,Z3083,(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3964 u79 79),Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3190⟩,⟨⟨Z353,(R Z4054 u93 93),Z353,Z353⟩,(R (R Z1363 u31 31) u59 59),Z2271,Z3489⟩,⟨Z618,(R u98 Z1737 98),(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨Z935,(R u98 Z1938 98),Z2871,Z3880⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,Z1201,Z2177,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4101,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1420 u32 32),Z2343,Z3543⟩,⟨(R Z694 u16 16),Z1779,Z2656,Z3784⟩,⟨(R u18 Z985 18),Z1997,(R (R Z2909 u119 119) u128 128),Z3906⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1231,Z2224,Z3327⟩,⟨⟨(R Z510 u66 66),Z4122,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1470 u31 31) u61 61),Z2369,Z3591⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3817⟩,⟨Z1038,Z2029,Z3004,(R Z3924 u93 93)⟩⟩,⟨⟨⟨Z309,Z4032,Z309,Z309⟩,(R u18 Z1299 18),Z2252,Z3405⟩,⟨⟨Z536,Z4150,Z536,Z536⟩,(R u96 Z1541 96),(R Z2461 u16 16),Z3651⟩,⟨(R u18 Z894 18),Z1894,Z2776,Z3849⟩,⟨(R u18 Z1087 18),Z2060,Z3087,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3970 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,(R u98 Z2145 98),Z3197⟩,⟨⟨(R Z377 u16 16),(R (R Z4059 u93 93) u115 115),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u123 Z1376 123),Z2275,Z3496⟩,⟨Z624,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2598,Z3745⟩,⟨Z948,(R u98 Z1950 98),Z2879,Z3884⟩⟩,⟨⟨⟨Z194,Z3994,Z194,Z194⟩,(R u96 Z1213 96),Z2185,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1427 96),Z2349,Z3560⟩,⟨(R u80 Z712 80),Z1799,Z2673,Z3794⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R u57 Z2932 57),Z3911⟩⟩,⟨⟨⟨Z249,Z4016,Z249,Z249⟩,(R u57 Z1242 57),Z2229,Z3335⟩,⟨⟨Z516,(R Z4135 u115 115),Z516,Z516⟩,Z1506,(R u63 Z2399 63),Z3596⟩,⟨(R u80 Z821 80),(R u98 Z1841 98),(R Z2749 u119 119),Z3829⟩,⟨Z1046,Z2040,(R Z3015 u121 121),Z3931⟩⟩,⟨⟨⟨Z317,Z4038,Z317,Z317⟩,(R u82 Z1319 82),Z2256,Z3445⟩,⟨⟨(R Z559 u79 79),(R Z4154 u115 115),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u96 (R u80 Z1644 80) 96),(R u80 Z2479 80),Z3680⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),Z2782,Z3860⟩,⟨(R u82 Z1103 82),(R u57 Z2074 57),(R Z3093 u59 59),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),(R u109 Z2103 109),(R u123 Z3101 123)⟩,⟨⟨Z330,(R Z4044 u115 115),Z330,Z330⟩,(R u82 Z1331 82),Z2262,Z3460⟩,⟨⟨Z573,Z4161,Z573,Z573⟩,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3688⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),(R Z3202 u61 61)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,Z1398,(R (R u109 Z2324 109) u111 111),Z3524⟩,⟨(R u109 Z651 109),Z1763,(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R Z969 u115 115),(R Z1979 u55 55),(R Z2884 u55 55),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4002,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1222 96),Z2198,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z450 65),Z4113,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1439 96),(R u109 Z2359 109),Z3578⟩,⟨(R Z746 u16 16),(R u34 Z1811 34),(R Z2696 u115 115),Z3805⟩,⟨(R u82 Z1012 82),Z2019,Z2965,Z3917⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4023,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1256,Z2236,Z3375⟩,⟨⟨Z522,(R Z4141 u115 115),Z522,Z522⟩,Z1519,Z2437,Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1874 u45 45),Z2756,Z3835⟩,⟨(R Z1070 u93 93),Z2045,(R u123 (R (R Z3068 u115 115) u121 121) 123),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3961 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,(R u34 Z2122 34),Z3113⟩,⟨⟨Z345,Z4049,Z345,Z345⟩,Z1344,Z2268,Z3465⟩,⟨(R u80 Z592 80),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨Z924,(R u98 Z1932 98),Z2804,Z3876⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,Z1186,Z2172,Z3223⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1410,Z2329,Z3539⟩,⟨Z677,Z1768,Z2653,Z3765⟩,⟨(R u18 Z974 18),(R Z1984 u55 55),Z2904,Z3901⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1226 96),(R u123 Z2212 123),Z3321⟩,⟨⟨Z472,(R Z4118 u115 115),Z472,Z472⟩,Z1455,(R u109 Z2364 109),Z3585⟩,⟨(R Z750 u31 31),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3810⟩,⟨Z1027,Z2026,(R u57 Z2972 57),Z3921⟩⟩,⟨⟨⟨Z303,(R Z4028 u115 115),Z303,Z303⟩,(R u18 Z1290 18),Z2242,Z3395⟩,⟨⟨Z530,Z4145,Z530,Z530⟩,(R u96 Z1538 96),(R Z2458 u16 16),Z3641⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1886 109),Z2763,Z3842⟩,⟨(R u18 Z1077 18),Z2054,Z3084,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3965 u79 79) u93 93),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3194⟩,⟨⟨(R Z374 u16 16),(R Z4056 u93 93),(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R Z1364 u31 31) u59 59),Z2272,Z3491⟩,⟨Z619,(R u98 Z1739 98),(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨Z936,(R u98 Z1942 98),Z2872,Z3881⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3985 u93 93),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1208 u32 32),Z2179,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4103,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1421 96),Z2344,Z3545⟩,⟨(R Z695 u16 16),Z1790,Z2664,Z3786⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4013,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,Z2226,Z3328⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2388 63),Z3593⟩,⟨(R u80 Z818 80),(R u98 Z1838 98),Z2736,Z3823⟩,⟨Z1039,Z2030,Z3007,Z3926⟩⟩,⟨⟨⟨Z310,Z4033,Z310,Z310⟩,(R u18 Z1303 18),Z2253,Z3424⟩,⟨⟨Z541,Z4151,Z541,Z541⟩,(R u96 Z1542 96),Z2472,Z3661⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z1898 109),Z2778,Z3854⟩,⟨(R u18 Z1089 18),Z2063,Z3088,(R Z3945 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3972 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1167,(R u98 Z2148 98),(R Z3198 u61 61)⟩,⟨⟨(R Z378 u16 16),(R Z4060 u93 93),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u123 Z1387 123),(R u109 Z2307 109),Z3500⟩,⟨Z626,Z1746,Z2604,Z3749⟩,⟨Z960,Z1958,(R Z2880 u55 55),Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3995,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1215,(R Z2191 u59 59),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z441 65),(R Z4108 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 Z1432 96),(R Z2354 u45 45),Z3572⟩,⟨Z722,(R u34 Z1800 34),Z2690,Z3799⟩,⟨(R u82 Z1007 82),Z2011,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z261,Z4017,Z261,Z261⟩,(R u57 Z1245 57),Z2230,Z3337⟩,⟨⟨Z517,Z4136,Z517,Z517⟩,Z1507,(R u63 Z2401 63),Z3602⟩,⟨(R u96 (R u80 Z822 80) 96),Z1850,(R (R Z2750 u119 119) u125 125),Z3830⟩,⟨Z1048,Z2041,(R Z3016 u121 121),Z3932⟩⟩,⟨⟨⟨Z318,Z4039,Z318,Z318⟩,(R u82 Z1322 82),Z2257,Z3451⟩,⟨⟨(R Z561 u79 79),(R Z4156 u115 115),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u96 (R u80 Z1646 80) 96),(R (R Z2482 u111 111) u128 128),Z3682⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2783,Z3861⟩,⟨(R u82 Z1107 82),(R u57 Z2080 57),(R Z3094 u59 59),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),(R (R Z2114 u97 97) u121 121),(R u123 Z3105 123)⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,(R u82 Z1332 82),Z2265,Z3462⟩,⟨⟨Z574,Z4163,Z574,Z574⟩,(R u34 (R u1 Z1668 1) 34),Z2541,Z3697⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),Z2794,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3977 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),Z2166,Z3220⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,Z1402,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3525⟩,⟨(R u109 Z653 109),Z1764,(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨Z970,Z1980,Z2897,Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4004,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1223 96),(R u123 Z2199 123),Z3317⟩,⟨⟨(R u65 Z452 65),Z4115,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1444,(R u109 Z2361 109),Z3579⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1813 34),(R Z2697 u115 115),Z3806⟩,⟨Z1021,Z2020,(R u57 Z2966 57),Z3918⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4025,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1283 u93 93) u121 121),Z2239,Z3385⟩,⟨⟨Z524,(R Z4142 u115 115),Z524,Z524⟩,Z1520,Z2446,Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1877 u45 45),Z2757,Z3837⟩,⟨(R Z1071 u93 93),Z2046,Z3071,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3962 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1135,(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨⟨(R Z347 u79 79),(R Z4051 u93 93),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1349,Z2269,Z3467⟩,⟨(R u80 Z596 80),(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨Z926,(R u98 Z1936 98),Z2805,Z3877⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z1192,Z2174,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4095,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1414,Z2341,Z3540⟩,⟨(R Z692 u16 16),Z1769,Z2654,Z3773⟩,⟨(R u18 Z981 18),Z1985,(R (R Z2906 u119 119) u128 128),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4008,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1227,(R Z2218 u111 111),Z3323⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,Z1464,(R u109 Z2365 109),Z3587⟩,⟨(R u80 Z814 80),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3813⟩,⟨Z1032,Z2027,Z2991,Z3922⟩⟩,⟨⟨⟨Z305,Z4029,Z305,Z305⟩,(R u18 Z1293 18),Z2243,Z3397⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,(R u96 Z1539 96),(R Z2459 u16 16),Z3642⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1892 109),Z2767,Z3847⟩,⟨(R u18 Z1081 18),Z2057,Z3085,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3967 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3195⟩,⟨⟨(R Z375 u16 16),(R Z4057 u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1366 u31 31) u59 59),Z2273,Z3493⟩,⟨Z620,(R u98 Z1740 98),(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨Z937,(R u98 Z1943 98),Z2876,Z3882⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3986 u93 93),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1210 96),Z2181,(R u63 Z3235 63)⟩,⟨⟨Z429,Z4105,Z429,Z429⟩,(R u96 Z1425 96),Z2345,Z3547⟩,⟨(R u80 Z700 80),(R (R Z1795 u97 97) u115 115),Z2665,Z3787⟩,⟨(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128),Z3909⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4014,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1236,Z2227,Z3331⟩,⟨⟨Z513,Z4133,Z513,Z513⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2390 63),Z3594⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3826⟩,⟨Z1043,Z2031,Z3010,Z3928⟩⟩,⟨⟨⟨Z314,(R Z4034 u93 93),Z314,Z314⟩,(R u18 Z1306 18),Z2254,Z3428⟩,⟨⟨Z542,Z4152,Z542,Z542⟩,(R Z1551 u93 93),(R u80 Z2474 80),Z3665⟩,⟨(R u82 Z901 82),(R Z1901 u97 97),Z2779,Z3858⟩,⟨(R u18 Z1094 18),Z2064,Z3089,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3973 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),(R u98 Z2151 98),(R Z3199 u61 61)⟩,⟨⟨(R u80 Z381 80),(R Z4061 u93 93),(R u80 Z381 80),(R u80 Z381 80)⟩,(R Z1388 u95 95),(R u109 Z2311 109),Z3505⟩,⟨Z630,Z1752,Z2610,Z3756⟩,⟨(R Z965 u115 115),Z1959,(R Z2881 u55 55),Z3886⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3996,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 Z1216 96),(R Z2193 u59 59),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z443 65),Z4109,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1433 96),(R u109 Z2356 109),Z3574⟩,⟨Z735,(R u34 Z1801 34),Z2691,Z3800⟩,⟨(R u82 Z1009 82),Z2013,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3913⟩⟩,⟨⟨⟨Z262,(R Z4018 u93 93),Z262,Z262⟩,Z1247,Z2231,Z3339⟩,⟨⟨Z518,Z4137,Z518,Z518⟩,Z1508,(R u63 Z2402 63),Z3613⟩,⟨(R u96 (R u80 Z823 80) 96),Z1852,(R (R Z2752 u119 119) u125 125),Z3831⟩,⟨Z1052,Z2042,(R u127 (R u123 Z3050 123) 127),Z3933⟩⟩,⟨⟨⟨Z320,Z4041,Z320,Z320⟩,(R u82 Z1323 82),Z2258,Z3452⟩,⟨⟨(R Z563 u79 79),(R Z4157 u115 115),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u96 (R u80 Z1649 80) 96),Z2488,Z3683⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),Z2787,Z3862⟩,⟨(R u82 Z1109 82),(R Z2086 u45 45),(R Z3096 u59 59),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,Z2117,(R u123 Z3106 123)⟩,⟨⟨Z336,Z4046,Z336,Z336⟩,Z1341,Z2266,Z3463⟩,⟨⟨Z575,Z4164,Z575,Z575⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨Z917,(R u34 Z1922 34),Z2799,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3979 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2170,Z3221⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1403,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3536⟩,⟨(R (R Z665 u79 79) u93 93),Z1765,Z2647,Z3763⟩,⟨(R u18 Z971 18),(R Z1982 u55 55),Z2898,Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4005 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1224,(R u123 Z2204 123),Z3318⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,Z1452,(R u109 Z2362 109),Z3581⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1826 98),Z2700,Z3808⟩,⟨Z1023,Z2021,(R u57 Z2968 57),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z300,Z4026,Z300,Z300⟩,(R (R Z1286 u93 93) u121 121),Z2240,Z3390⟩,⟨⟨Z525,Z4143,Z525,Z525⟩,(R Z1522 u32 32),Z2456,Z3637⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z1880 109),Z2761,Z3839⟩,⟨(R Z1074 u93 93),Z2047,Z3082,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3963 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1141,(R u34 Z2128 34),Z3177⟩,⟨⟨(R Z348 u79 79),(R Z4053 u93 93),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1355,Z2270,Z3488⟩,⟨Z615,(R u98 Z1736 98),(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨Z934,(R u98 Z1937 98),Z2859,Z3879⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3983,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1198,Z2175,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4099,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1415 u32 32),Z2342,Z3542⟩,⟨(R Z693 u16 16),Z1777,Z2655,Z3774⟩,⟨(R u18 Z983 18),Z1988,(R (R Z2907 u119 119) u128 128),Z3904⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1228 96),Z2223,Z3325⟩,⟨⟨Z491,Z4120,Z491,Z491⟩,(R (R Z1469 u31 31) u61 61),Z2367,Z3589⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3816⟩,⟨Z1037,Z2028,Z3003,Z3923⟩⟩,⟨⟨⟨Z308,Z4030,Z308,Z308⟩,(R u18 Z1297 18),Z2250,Z3399⟩,⟨⟨Z534,Z4149,Z534,Z534⟩,(R u96 Z1540 96),(R Z2460 u16 16),Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1893 109),Z2768,Z3848⟩,⟨(R u18 Z1083 18),Z2059,Z3086,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3969 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3196⟩,⟨⟨Z376,(R Z4058 u93 93),Z376,Z376⟩,(R (R Z1367 u31 31) u59 59),Z2274,Z3495⟩,⟨Z621,(R u98 Z1742 98),Z2597,Z3724⟩,⟨Z940,(R u98 Z1948 98),Z2877,Z3883⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3993,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1212,Z2183,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4106,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1426 96),Z2348,Z3559⟩,⟨(R u80 Z709 80),(R (R Z1796 u97 97) u115 115),Z2671,Z3789⟩,⟨(R u82 Z999 82),(R (R Z2009 u111 111) u119 119),(R u57 Z2921 57),Z3910⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4015,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u57 Z1239 57),Z2228,Z3333⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,Z1500,(R u63 Z2392 63),Z3595⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125),Z3828⟩,⟨Z1044,Z2039,(R Z3013 u121 121),Z3929⟩⟩,⟨⟨⟨Z315,Z4036,Z315,Z315⟩,(R u82 Z1316 82),Z2255,Z3437⟩,⟨⟨Z547,(R Z4153 u115 115),Z547,Z547⟩,(R u96 Z1643 96),(R u80 Z2476 80),Z3670⟩,⟨(R u82 Z903 82),Z1905,Z2781,Z3859⟩,⟨(R u18 Z1095 18),(R u57 Z2067 57),(R Z3092 u59 59),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z3974 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),(R Z3200 u61 61)⟩,⟨⟨(R u80 Z387 80),(R Z4063 u93 93),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1394,(R u109 Z2320 109),Z3521⟩,⟨Z632,Z1753,(R (R Z2615 u55 55) u59 59),Z3758⟩,⟨(R Z966 u115 115),Z1962,(R Z2882 u55 55),Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3999,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1217 96),(R Z2195 u59 59),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1437 96),(R u109 Z2357 109),Z3575⟩,⟨Z737,(R u34 Z1802 34),Z2692,Z3801⟩,⟨(R u82 Z1010 82),Z2015,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3914⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4020,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u57 Z1248 57),Z2233,Z3341⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,Z1509,Z2435,Z3620⟩,⟨(R u80 (R Z825 u79 79) 80),Z1855,Z2753,Z3832⟩,⟨Z1053,Z2043,(R u127 (R u123 Z3051 123) 127),(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z322,Z4042,Z322,Z322⟩,(R u82 Z1325 82),Z2259,Z3456⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u57 Z2499 57),Z3684⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),Z2788,Z3864⟩,⟨(R u82 Z1113 82),(R u109 Z2091 109),(R u123 Z3099 123),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
