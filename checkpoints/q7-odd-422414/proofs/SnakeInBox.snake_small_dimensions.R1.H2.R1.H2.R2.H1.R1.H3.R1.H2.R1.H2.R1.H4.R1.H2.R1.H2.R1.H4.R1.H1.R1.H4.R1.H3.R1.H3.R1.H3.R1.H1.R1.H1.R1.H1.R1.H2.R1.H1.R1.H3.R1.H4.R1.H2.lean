import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2404649 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12483715218) (lf 9150593986187843240136) (lf 3424599)) (node (lf 82209907429036952849072140) (lf 811075) (lf 1108013067185963174) (lf 113259361976336)) (node (lf 972861642219094152) (lf 14027432139) (lf 203417436569650) (lf 12482797626)) (node (lf 32438747504683) (lf 6241820755) (lf 3350935) (lf 32438747504683))) (node (node (lf 11208417415) (lf 1515577) (lf 6241755165) (lf 3162467)) (node (lf 12013723795) (lf 98531217821732469624815622) (lf 16712081641) (lf 10201374744)) (node (lf 1286173) (lf 12322848423038629232654) (lf 2039929) (lf 126457662455886)) (node (lf 4094009387) (lf 48934106488855) (lf 3490077) (lf 4094009387))) (node (node (lf 13624254603) (lf 11584834534455804051482) (lf 53332555800657) (lf 3342701)) (node (lf 47830433718291) (lf 7047028807) (lf 1126029664986939562) (lf 131951865233436)) (node (lf 1261718) (lf 62128917192777) (lf 2056427) (lf 16107044965)) (node (lf 97318524510351) (lf 53332287348821) (lf 3424567) (lf 97318524510351))) (node (node (lf 113809185431691) (lf 12685107357) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 14429642899) (lf 5302214667) (lf 62129722695729) (lf 123156980039726)) (node (lf 56628003266567) (lf 132506252353681) (lf 137454792966332) (lf 56628003266567)) (node (lf 16174686383) (lf 123709622509781) (lf 3227973) (lf 16174686383)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 6241804363) (lf 3178841)) (node (lf 792713258540826760) (lf 1745101) (lf 1908841) (lf 128652524994576)) (node (lf 1269787) (lf 15906513101) (lf 8121131093) (lf 12483076154)) (node (lf 58827831894059) (lf 14564368595) (lf 3514795) (lf 58827831894059))) (node (node (lf 1188989885655097350) (lf 1405189058262892568) (lf 123709890863261) (lf 3408231)) (node (lf 14161436819) (lf 127008023060679) (lf 59930565173291) (lf 136349643374616)) (node (lf 103914386186389) (lf 114363102478534) (lf 13872528070710125199416) (lf 123159664394326)) (node (lf 7315365933) (lf 12617996333166656798742) (lf 3260709) (lf 7315365933))) (node (node (lf 11476885643) (lf 103916399648923) (lf 106390194929471084095537232) (lf 3457393)) (node (lf 47832446984211) (lf 14027399367) (lf 62129722712109) (lf 12482723875)) (node (lf 18143888220177) (lf 123709085573325) (lf 16846332125) (lf 136354877866086)) (node (lf 96768768688294) (lf 66526963769431) (lf 3211577) (lf 96768768688294))) (node (node (lf 13892722831) (lf 4228341815) (lf 860261) (lf 3359103)) (node (lf 118209782145159) (lf 129206509461643) (lf 13577380161131920359472) (lf 131953073193006)) (node (lf 127005875364007) (lf 5839167571) (lf 778303) (lf 127005875364007)) (node (lf 16174686353) (lf 136904298930391) (lf 3162439) (lf 16174686353)))) (node (node (node (lf 4764852231) (lf 11437260579666835849238) (lf 1558297154291384346) (lf 3473755)) (node (lf 1812127763) (lf 56630151028807) (lf 13282160193960349040712) (lf 10200834072)) (node (lf 3959644179) (lf 8707854109071898132620) (lf 16645005524) (lf 136351925076026)) (node (lf 102816082649227) (lf 14832836821) (lf 3375377) (lf 102816082649227))) (node (node (lf 1812062219) (lf 1515673) (lf 1008927826794610844) (lf 3228009)) (node (lf 29139004497941) (lf 127007486173319) (lf 1630361895557480490) (lf 102265050841116)) (node (lf 990878240020267148) (lf 1712209) (lf 136905641238745) (lf 131955757547606)) (node (lf 26941189349391) (lf 118211661586583) (lf 3457325) (lf 26941189349391))) (node (node (lf 24740957921293) (lf 1126003273486450858) (lf 106390194929471083827036192) (lf 3391859)) (node (lf 10268893331) (lf 15638077641) (lf 16175177963) (lf 15435874339)) (node (lf 319523) (lf 132505178595529) (lf 16846135485) (lf 319523)) (node (lf 1450033) (lf 66526963769429) (lf 3473723) (lf 1450033))) (node (node (lf 113811198697611) (lf 12617973936) (lf 57731273482311) (lf 3473791)) (node (lf 31338296188951) (lf 5436448843) (lf 132506990739664) (lf 113261912113206)) (node (lf 1515687) (lf 712787) (lf 8658034801) (lf 1515687)) (node (lf 3959857203) (lf 136903762043033) (lf 3359055) (lf 3959857203)))) (node (node (node (lf 9597689991) (lf 1107986675685277862) (lf 6510321749) (lf 3440993)) (node (lf 5570256915) (lf 56630151012359) (lf 132506789404873) (lf 10201096216)) (node (lf 12550643867) (lf 44535523106831) (lf 16577781975) (lf 16643981379)) (node (lf 102266259726474) (lf 14832803989) (lf 3162391) (lf 102266259726474))) (node (node (lf 5033385995) (lf 1531963) (lf 778327) (lf 3457387)) (node (lf 116558434312338) (lf 1035945575462789254) (lf 138004481728683) (lf 123155772080156)) (node (lf 990895282651824268) (lf 53331750412305) (lf 1121531563521933496) (lf 128657893703776)) (node (lf 11142112670088899674150) (lf 1108004270019068054) (lf 3506479) (lf 11142112670088899674150))) (node (node (lf 1171471) (lf 1548349) (lf 15101296848) (lf 3342709)) (node (lf 14429659287) (lf 5302231115) (lf 131957302051020) (lf 102266258800686)) (node (lf 1315106070263595042) (lf 132506252353741) (lf 15906611389) (lf 1315106070263595042)) (node (lf 1450159) (lf 53332287234073) (lf 3350935) (lf 1450159))) (node (node (lf 13892968591) (lf 12617973936) (lf 1612345848116297766) (lf 85771570872336)) (node (lf 48932092911641) (lf 6241787981) (lf 1085497268139327664) (lf 126456051843126)) (node (lf 1908913) (lf 118211795902611) (lf 3187075) (lf 1908913)) (node (lf 3691405331) (lf 136904298930377) (lf 3490127) (lf 3691405331))))) (node (node (node (node (lf 1138823) (lf 7852171315) (lf 8265118743802991411352) (lf 3473751)) (node (lf 82209907429036952849072136) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 972878684850667668) (lf 14832738507) (lf 203417436438578) (lf 113262180548666)) (node (lf 58827026571307) (lf 7852433491) (lf 3416479) (lf 58827026571307))) (node (node (lf 13355901063) (lf 31339772813337) (lf 15101305045) (lf 3309923)) (node (lf 14161207443) (lf 118211393167559) (lf 16175145161) (lf 126454038577176)) (node (lf 51131384602653) (lf 114912858300615) (lf 66528306077785) (lf 128656685744206)) (node (lf 7315234859) (lf 47834326425623) (lf 3522845) (lf 7315234859))) (node (node (lf 10403045515) (lf 11584834534455803985946) (lf 53332555800609) (lf 3285391)) (node (lf 30238247673863) (lf 5973352521) (lf 1126029114627145898) (lf 136349911810076)) (node (lf 1261710) (lf 53331750363153) (lf 2056379) (lf 16643981413)) (node (lf 97318524477583) (lf 66526426882133) (lf 3473719) (lf 97318524477583))) (node (node (lf 9731956871) (lf 1548475) (lf 1884387) (lf 3187075)) (node (lf 12282159239) (lf 58829174300683) (lf 13577380161132188991568) (lf 11677769774)) (node (lf 56628540137479) (lf 8855378520966094717072) (lf 134156258083004) (lf 56628540137479)) (node (lf 1450129) (lf 136903762043093) (lf 3260741) (lf 1450129)))) (node (node (node (lf 1105927) (lf 1499191) (lf 6241738779) (lf 3359067)) (node (lf 936828446616682632) (lf 14228750536) (lf 66528037642343) (lf 131951059927056)) (node (lf 32437539397651) (lf 14027432077) (lf 8121131061) (lf 126456320278586)) (node (lf 58827026554891) (lf 14832804051) (lf 3547567) (lf 58827026554891))) (node (node (lf 10268778631) (lf 1515703) (lf 15101304989) (lf 3424615)) (node (lf 7748434236364146507923) (lf 118210990497927) (lf 1630362445917470794) (lf 10469269532)) (node (lf 121506572230805) (lf 114363102478478) (lf 13872528070710125068344) (lf 14362124374)) (node (lf 90673421238059478307651596) (lf 12617996332616565440534) (lf 3309861) (lf 90673421238059478307651596))) (node (node (lf 13624369291) (lf 138001394393267) (lf 106389051217826615441096736) (lf 3482023)) (node (lf 47832446984199) (lf 14564270279) (lf 59930564993069) (lf 13825064995)) (node (lf 53328528777241) (lf 132505178595533) (lf 16846332093) (lf 131957099724906)) (node (lf 96768768688270) (lf 53332287348761) (lf 3277113) (lf 96768768688270))) (node (node (lf 113811198713999) (lf 4228341807) (lf 893029) (lf 3383707)) (node (lf 7896026202252887867526) (lf 113263389532298) (lf 132507057856721) (lf 136351119769646)) (node (lf 127005338427527) (lf 5839167571) (lf 210015311609918) (lf 127005338427527)) (node (lf 1466419) (lf 123709622509721) (lf 3211591) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 11437260579116744491030) (lf 1558297154291318810) (lf 3490139)) (node (lf 3422740499) (lf 56630687899719) (lf 13282196222757368004680) (lf 95667712540696)) (node (lf 3959644171) (lf 1695823) (lf 16712130791) (lf 14362001475)) (node (lf 129205167055019) (lf 16443449557) (lf 3457297) (lf 129205167055019))) (node (node (lf 2885804043) (lf 2039993) (lf 794719) (lf 3309929)) (node (lf 86321931657363) (lf 127008023044231) (lf 138004616012003) (lf 10469531676)) (node (lf 990895282651873428) (lf 53331750412365) (lf 136905641107641) (lf 136353804124246)) (node (lf 26941189316623) (lf 135804116066455) (lf 3408175) (lf 26941189316623))) (node (node (lf 112710479126669) (lf 1126003273486450842) (lf 123709890961617) (lf 3424627)) (node (lf 118207768879251) (lf 15638143177) (lf 132507057873101) (lf 16107044899)) (node (lf 352291) (lf 132506252353743) (lf 16443613405) (lf 352291)) (node (lf 26941189365777) (lf 53332287332377) (lf 3506491) (lf 26941189365777))) (node (node (lf 11745222791) (lf 1540280) (lf 57731273482279) (lf 3506559)) (node (lf 48930482233367) (lf 6241755211) (lf 132506990739632) (lf 117659958689846)) (node (lf 1908903) (lf 5839151123) (lf 8658034785) (lf 1908903)) (node (lf 3557187603) (lf 136904298930389) (lf 3408207) (lf 3557187603)))) (node (node (node (lf 10134610055) (lf 1107986675685277846) (lf 6510321741) (lf 3473761)) (node (lf 10134659219) (lf 56630687883271) (lf 16175145191) (lf 113259898847256)) (node (lf 12550627475) (lf 12322848423588720623686) (lf 16577781943) (lf 117661569302606)) (node (lf 128654538793098) (lf 9003002018649834406036) (lf 3277079) (lf 128654538793098))) (node (node (lf 5033517067) (lf 33539064487963) (lf 778319) (lf 3178861)) (node (lf 116558702747794) (lf 1646665) (lf 129207851638955) (lf 10469810204)) (node (lf 10403111055) (lf 62127843434513) (lf 1121531563521802424) (lf 131956428636256)) (node (lf 11142112670088899674126) (lf 1108004270018969750) (lf 3522863) (lf 11142112670088899674126))) (node (node (lf 25839664226315) (lf 33539064504349) (lf 15101264080) (lf 3252619)) (node (lf 118207768879239) (lf 58829174317131) (lf 1974385) (lf 11677491246)) (node (lf 1368103) (lf 123709085556881) (lf 137455329968348) (lf 1368103)) (node (lf 11879702673) (lf 66526963769369) (lf 3547567) (lf 11879702673))) (node (node (lf 7600842263877932630150) (lf 581699) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 84628054144109948558278664) (lf 7315529805) (lf 7852548179) (lf 128655075131446)) (node (lf 1515657) (lf 14228807826) (lf 3260675) (lf 1515657)) (node (lf 3959840787) (lf 123709622395033) (lf 3539279) (lf 3959840787))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 9150562459341049888920) (lf 3490135)) (node (lf 114908697059469) (lf 1679561) (lf 1108013067185733798) (lf 123154966773776)) (node (lf 972878684850667656) (lf 15906480331) (lf 203416228479026) (lf 117660227125306)) (node (lf 58827831877675) (lf 6241853525) (lf 3449251) (lf 58827831877675))) (node (node (lf 13356032135) (lf 66524279136309) (lf 123709890928797) (lf 3342691)) (node (lf 12013756563) (lf 127007486189767) (lf 16712016073) (lf 128653061865496)) (node (lf 85837127663781805736280084) (lf 114912858300559) (lf 66528306077753) (lf 131955220676686)) (node (lf 4094042157) (lf 12617996333166656897094) (lf 3178789) (lf 4094042157))) (node (node (lf 11476787339) (lf 11584825526706189451290) (lf 53332555735073) (lf 3375473)) (node (lf 47830433718279) (lf 7047094345) (lf 1941613) (lf 11677319203)) (node (lf 1228942) (lf 62127843385361) (lf 16846250171) (lf 128658296356966)) (node (lf 96218744414351) (lf 48934106603545) (lf 3506487) (lf 96218744414351))) (node (node (lf 113809185431687) (lf 12685107357) (lf 1917155) (lf 3219847)) (node (lf 14429642887) (lf 7181262859) (lf 13577380161132188991536) (lf 126455514972206)) (node (lf 15503581351) (lf 8855446076609772716176) (lf 1056863) (lf 15503581351)) (node (lf 1974449) (lf 119311441764505) (lf 3293509) (lf 1974449)))) (node (node (node (lf 1543626759) (lf 11437260579666835947558) (lf 5570650139) (lf 3391835)) (node (lf 936845489248256140) (lf 1630279) (lf 62129454243913) (lf 136349106503696)) (node (lf 1946378259) (lf 15906611405) (lf 13724918087123332661300) (lf 128655343566906)) (node (lf 58827831861259) (lf 16443416787) (lf 3383707) (lf 58827831861259))) (node (node (lf 13490135177) (lf 12416639129) (lf 14832803997) (lf 3457383)) (node (lf 1220629) (lf 127008023109831) (lf 1630362445917470762) (lf 95667980976156)) (node (lf 121508719730837) (lf 114363102445710) (lf 13872528070709319761976) (lf 126458199326806)) (node (lf 1433647) (lf 135804250415303) (lf 3326245) (lf 1433647))) (node (node (lf 13624500363) (lf 103916399583387) (lf 106390194929471084095537184) (lf 3506545)) (node (lf 10256632912558071889926) (lf 15638012103) (lf 13429720636300764741676) (lf 14362001443)) (node (lf 53328528777233) (lf 114912858316945) (lf 16846266589) (lf 136355146301546)) (node (lf 96768768655502) (lf 66526426882121) (lf 3391803) (lf 96768768655502))) (node (node (lf 11745222795) (lf 4228309039) (lf 958565) (lf 3408255)) (node (lf 1253401) (lf 128656552321162) (lf 132507057660081) (lf 102266795671606)) (node (lf 127005875298439) (lf 696403) (lf 2056439) (lf 127005875298439)) (node (lf 32439284441139) (lf 136903762043081) (lf 3342663) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 135801968320663) (lf 1558297153620230170) (lf 3318163)) (node (lf 5570224147) (lf 56630687948871) (lf 13282196226605860028488) (lf 100065759117336)) (node (lf 10537361555) (lf 44535523139655) (lf 16712130775) (lf 15033172035)) (node (lf 129204361715851) (lf 14564368533) (lf 3490065) (lf 129204361715851))) (node (node (lf 5033287691) (lf 16711622809) (lf 6510338135) (lf 3342697)) (node (lf 117108525670547) (lf 963883583378350214) (lf 130307900334283) (lf 113260167282716)) (node (lf 990895282651873420) (lf 53331750412361) (lf 136904835801273) (lf 15033213024)) (node (lf 25841409253391) (lf 1108004270019068102) (lf 3440943) (lf 25841409253391))) (node (node (lf 112159850864778) (lf 1126003273486385306) (lf 123709823844560) (lf 3277173)) (node (lf 10268893319) (lf 14564270217) (lf 15906726093) (lf 16643981347)) (node (lf 417827) (lf 123709085573265) (lf 16443613373) (lf 417827)) (node (lf 62125695688721) (lf 66526426865689) (lf 3522875) (lf 62125695688721))) (node (node (lf 13892706439) (lf 1540272) (lf 57731273252903) (lf 3539327)) (node (lf 31337759301641) (lf 7315497035) (lf 132506990543024) (lf 123157516910646)) (node (lf 1515697) (lf 5839151123) (lf 8657969249) (lf 1515697)) (node (lf 32439284424723) (lf 123709622493337) (lf 3440975) (lf 32439284424723)))) (node (node (node (lf 11208351879) (lf 1107986675685179542) (lf 6510321693) (lf 3490145)) (node (lf 10403094675) (lf 98530627489893313900199942) (lf 136904835915977) (lf 117657945423896)) (node (lf 12550627467) (lf 12322848423588720623630) (lf 16577650871) (lf 123159127523406)) (node (lf 128655344099466) (lf 1761367) (lf 3293463) (lf 128655344099466))) (node (node (lf 9597722763) (lf 32439015923739) (lf 6376054863) (lf 3244397)) (node (lf 1237015) (lf 5436416071) (lf 1126029664987136202) (lf 126454307012636)) (node (lf 10335993998) (lf 62128917192781) (lf 1121531562716496056) (lf 136354475212896)) (node (lf 11142112670088899641358) (lf 1108003719927611542) (lf 3359031) (lf 11142112670088899641358))) (node (node (lf 43433863553039) (lf 33539064438813) (lf 1859683) (lf 3375481)) (node (lf 118209782161559) (lf 7181279307) (lf 70926084186217) (lf 113261375242286)) (node (lf 30239724199943) (lf 132506252353737) (lf 137455329968316) (lf 30239724199943)) (node (lf 16174686383) (lf 66526426767385) (lf 3178821) (lf 16174686383))) (node (node (lf 1187857) (lf 614467) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 119309428007063) (lf 7315628109) (lf 7852417075) (lf 131953610063926)) (node (lf 1908921) (lf 14363025554) (lf 3293443) (lf 1908921)) (node (lf 12483739827) (lf 136904298930329) (lf 3359063) (lf 12483739827))))) (node (node (node (node (lf 1204363) (lf 7852204085) (lf 9150593986187708924056) (lf 3539287)) (node (lf 114910844559503) (lf 1745097) (lf 1108012517094375590) (lf 126453501706256)) (node (lf 972878684850651272) (lf 14832771277) (lf 2007157) (lf 123157785346106)) (node (lf 32438747488267) (lf 7852466261) (lf 3482023) (lf 32438747488267))) (node (node (lf 13745036271623) (lf 66524279136281) (lf 15101305037) (lf 3359079)) (node (lf 14161240211) (lf 113812943986823) (lf 1925227) (lf 131951596797976)) (node (lf 85837127663781805736280076) (lf 114912858267791) (lf 13872528070710125199448) (lf 136353267253326)) (node (lf 7315267629) (lf 12617996333166656897046) (lf 3195173) (lf 7315267629))) (node (node (lf 13624270987) (lf 11584834533905444192282) (lf 53332287299617) (lf 3441009)) (node (lf 47832447000599) (lf 7047159881) (lf 62129722712141) (lf 12214255651)) (node (lf 10335993998) (lf 62128917192721) (lf 16846332141) (lf 131956831289446)) (node (lf 792729753094504590) (lf 53332287348809) (lf 3522871) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 1548445) (lf 827491) (lf 3416479)) (node (lf 14429905047) (lf 129206509478091) (lf 13577380161132188794928) (lf 128654538260526)) (node (lf 15503646887) (lf 1728595) (lf 1056831) (lf 15503646887)) (node (lf 16174686353) (lf 123709622509769) (lf 3342661) (lf 16174686353)))) (node (node (node (lf 2617368583) (lf 11437260579666835947542) (lf 1558297154291384394) (lf 3440987)) (node (lf 1204243) (lf 47834058006599) (lf 66528037642313) (lf 85772107743256)) (node (lf 3959660571) (lf 14832738445) (lf 16712114389) (lf 131953878499386)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 3326217) (lf 90067113590792198824411146))) (node (node (lf 1138699) (lf 16711622839) (lf 14832738461) (lf 3211625)) (node (lf 15944596496403) (lf 118211393151111) (lf 1630362445917274154) (lf 100066027552796)) (node (lf 846763051944411276) (lf 113813011087502) (lf 136905775554777) (lf 128657222615126)) (node (lf 26941189349415) (lf 119311441649815) (lf 3244331) (lf 26941189349415))) (node (node (lf 15944059559947) (lf 846779546229620890) (lf 106390194929471084095471648) (lf 3359091)) (node (lf 10256777027746147745798) (lf 14564335817) (lf 13429734148748914294828) (lf 15033172003)) (node (lf 53328528744465) (lf 123709085573321) (lf 16846266557) (lf 136355548954736)) (node (lf 96218677297294) (lf 66526426882073) (lf 3440955) (lf 96218677297294))) (node (node (lf 13892706443) (lf 12685090993) (lf 1892455) (lf 3441023)) (node (lf 13745439023113) (lf 1679437) (lf 132506789224625) (lf 12214362166)) (node (lf 1450151) (lf 5704933395) (lf 2048246) (lf 1450151)) (node (lf 3691421747) (lf 119311441666201) (lf 3375437) (lf 3691421747)))) (node (node (node (lf 4765048839) (lf 828762948696850582) (lf 1810525) (lf 3375457)) (node (lf 3422773267) (lf 47834057990151) (lf 136905372803303) (lf 102264782405656)) (node (lf 10537361547) (lf 44535523139599) (lf 16712130743) (lf 16107044931)) (node (lf 129205167022219) (lf 16443482325) (lf 3522833) (lf 129205167022219))) (node (node (lf 2885902347) (lf 16711622809) (lf 6510338127) (lf 3391851)) (node (lf 117108525703317) (lf 1035941177416278150) (lf 130307900334251) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 62128917192783) (lf 1121531563521933528) (lf 126458870415456)) (node (lf 34637770711055) (lf 972895731106496662) (lf 3457327) (lf 34637770711055))) (node (node (lf 112160656171146) (lf 1126002723126591642) (lf 15101296856) (lf 3309941)) (node (lf 12282175639) (lf 1663051) (lf 16175177933) (lf 100067235512366)) (node (lf 811043) (lf 132505178595473) (lf 16443482301) (lf 811043)) (node (lf 62125695672337) (lf 66526963769417) (lf 3277117) (lf 62125695672337))) (node (node (lf 113811198697607) (lf 1507504) (lf 1612345848116297798) (lf 83572547584016)) (node (lf 48932092846103) (lf 5167996941) (lf 132506722107568) (lf 12214640694)) (node (lf 1450121) (lf 679955) (lf 3162371) (lf 1450121)) (node (lf 3959873587) (lf 136903762026649) (lf 3457359) (lf 3959873587)))) (node (node (node (lf 13355835527) (lf 1107986125593821334) (lf 6241820701) (lf 3514795)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 16712016103) (lf 123155503644696)) (node (lf 837755303000948874) (lf 12322848423588720590862) (lf 1117028512710705334) (lf 13825253454)) (node (lf 3288703019) (lf 48934106587159) (lf 3522841) (lf 3288703019))) (node (node (lf 10403029131) (lf 11584834534455804051498) (lf 1843297) (lf 3309933)) (node (lf 30238247673875) (lf 5973286983) (lf 1126029664987136170) (lf 128653330300956)) (node (lf 10335993998) (lf 62127843418129) (lf 1121530463204868280) (lf 15704342629)) (node (lf 11142112669538808283150) (lf 1777753) (lf 3408183) (lf 11142112669538808283150))) (node (node (lf 9731956875) (lf 1423171020843745308) (lf 7181492323) (lf 3424633)) (node (lf 12282159251) (lf 7181295691) (lf 62129722695761) (lf 117659421818926)) (node (lf 56628540203047) (lf 123709085524113) (lf 137455329837244) (lf 56628540203047)) (node (lf 11879702673) (lf 103972048137830297449857048) (lf 3195205) (lf 11879702673))) (node (node (lf 82209907429028706310520840) (lf 680003) (lf 1108013067185963206) (lf 102264245534736)) (node (lf 828746454143238280) (lf 100344827939109294114947084) (lf 203417436569682) (lf 136351656640566)) (node (lf 1400875) (lf 1744981) (lf 3326211) (lf 1400875)) (node (lf 12215279762) (lf 136903761928345) (lf 3408215) (lf 12215279762))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4634281d50dc1 0xc6a3a9c46b0999 0xa2a3aac337086e 0x19ac3134757859e) (w 0x18ac33085b48c4f 0x1cec1ed86a68eb3 0x198432f475b8e9e 0x1d7e1f7828a8ebb)) (q (w 0x197c3b0c6610c31 0x149a3b1c4510cbf 0x19a42b547658916 0x19ac30b47678b1a) (w 0x1dae33586688ed3 0x11443b6c56b0c2e 0x1dc62c3862c8edf 0x1dac32e477388fa))) (q (q (w 0xcb23bac56b0ed7 0xc043ab47778036 0x178432d863c8ef3 0x1652266c283099a) (w 0x57c0dc45958c3e 0x1df620e86c08ef7 0x5123bfc6730ad5 0x10e4394478181aa)) (q (w 0x6240dd47838866 0xb2416783ba8f0b 0x1e2626884f08f0f 0x9da3c5c3fb08b5) (w 0xd4c22d478d83c2 0x1e4628c856e8f1f 0x5123c9c0d90281 0x1e4c36f479581b2)))) (q (q (q (w 0x35c06c86f28f2f 0x1e40a147998282 0x1b5c03c86f08f37 0x1e7e03680088f3b) (w 0x187c30e47a18dae 0x17de32585f68f47 0x116a3d2c1e504ed 0x187c2fc47a786ba)) (q (w 0x17023d4c5b90bf3 0x19ac30547ab8b0a 0x17323d6c6170c17 0x45c00447af8cce) (w 0x179a3d9c1150f63 0x1ed62d682830b02 0x109c211834f0515 0x1ee622b845b0f6f))) (q (q (w 0x15aa3ddc2ad0651 0xd2422c466f8cde 0x1efe14584270f7b 0x1f063dc83fb07ea) (w 0x109c3e1c4230515 0xf961f2875e8f8b 0x10e421d87c10e35 0x1f1e2c385b68ebf)) (q (w 0x1f26004806f0e39 0x1b823e5c06f0011 0xa2a3e6c71d00f2 0x19ac2de47cf8692) (w 0x1f4e28e821a8fa3 0x18022c4c5890b89 0x19ac2fe47d58cc2 0x156a3ebc65d0bfb))))) (q (q (q (q (w 0xa2c3ecc5110612 0x1f7632586708fb7 0x6f42dbc56b0b6e 0x8b406b80fe8fbf) (w 0x16ee2c585ba8fc3 0x11623f1c7d50be9 0x7dc10947db8fb6 0x1bcc1e486fe8fcb)) (q (w 0x19942d347e78dea 0x50a2e4c1590b92 0x1bc23f4c11d00de 0x177414147eb8f82) (w 0x5642c085ac8fdb 0x160c32885028b03 0x1fbe2a1856e8b5b 0x5023f8c06d0285))) (q (q (w 0x1fd608d87f381a2 0x9ca3fbc26304a5 0x46c00447f984c6 0x1e40a347fb823a) (w 0x1ff63d785be828f 0x9023ffc2130482 0x19ac2f8480183ee 0xc7c401c6170be3)) (q (w 0x201e1ae87c4900b 0x17fc404c6670c19 0x15c42ba873c9017 0x1bd42b986fe901b) (w 0xe6409680ba901f 0x41422b812d8136 0x4a405d4811820e 0x20440a08395013a)))) (q (q (q (w 0x8b413980d70fc2 0xe6409580ba9023 0x117c39c412b813a 0x1cdc2b987489027) (w 0x19ce30f8672902b 0x203439d85730e9d 0xb3c16984f6901b 0x19262c38648902f)) (q (w 0x206636f83c90dd5 0x206e143828906c9 0xcb240ec17504e9 0x1984329481f8562) (w 0x193a410c5cf0ca7 0xabc196464f8cd6 0x208e002811e8cd7 0x1944412c6670b7d))) (q (q (w 0x20a608a8140904f 0x22415c65d0a59 0x1c72416c0e501c2 0x198c2bb482f8876) (w 0x56400085a51063 0x60e0c1818b1067 0x9da0c5c5090a55 0x20de0de883583a2)) (q (w 0x194241cc3db0a55 0x10ec3e6483b8cce 0x209c10747cd8866 0x6fa413c5690a02) (w 0xe5405d483d8312 0x3fa41fc0ff020a 0x1464399484182ee 0x145439648438e92)))))) (q (q (q (q (q (w 0x2421c8430a26 0xae22bbc5790aee 0x1ebc31445798592 0xcbc2bc832a8c53) (w 0x211633385b28af3 0x6740e748478b9a 0x212e0fb820e9093 0x213638881890dd5)) (q (w 0x9ca417c433105d 0x7dc123484f84b2 0x57c0df48518ad2 0x162e2c585d490a7) (w 0x242eac0e50289 0x20e6113883890ab 0x51242bc15f08f9 0x12c261485980ea))) (q (q (w 0x21762b6885b8092 0x130a42fc4c5097d 0x13a2430c045008e 0x12fa431c34703aa) (w 0x1d440bf873b09a2 0x16142da81bd037e 0x1b840af820d0b82 0x502432c5690ada)) (q (w 0x1e0c41782e9105a 0x17362e6885090cf 0x21943fd81f70e0d 0x16403c806900ea) (w 0x147437a8463028a 0x12c41685190e6e 0x2146417878310ce 0x1a7c1f281770209)))) (q (q (q (w 0x2144110822704ee 0x1cf4416882f05ce 0x1e0c28a851d0dea 0x214621988670096) (w 0x219628382590abd 0x1bca433c7fd0419 0x1412434c5170a2a 0x1140a1486b83ee)) (q (w 0x144c231486d8092 0x21c628d846290df 0x1d403c87fb0331 0x124416814510e7) (w 0x504037882c90eb 0x130c41788750286 0x15b43c1851908c6 0x124439485190a2))) (q (q (w 0x214a439c141028a 0x28c0a048538ad2 0x21de1c9851090eb 0x18e2328c8450ca1) (w 0x21162e886398c96 0x21e60e5816f039d 0x21ee4248049039d 0x156a43ec3b30289)) (q (w 0xc0c182887f8a22 0x21442b682ed0512 0x12ba440c04b0a2a 0x211412148838312) (w 0x10cc37a4845895e 0x22064408142910b 0x16fc31bc6670c6d 0x2204197882e8ccf))))) (q (q (q (q (w 0x13b426c487d90fa 0x21f643e87829103 0x1cda443c58b047d 0x3840a048898866) (w 0x502446c7831117 0x1421987070ff6 0x1f22447c78301c2 0x20bc18980750866)) (q (w 0x223e447887d1123 0x224e08d84330e0d 0x1ce244ac189111d 0x214642888950866) (w 0x160e2d985830b99 0x424444888510a6 0x147443e8059111a 0x223c42887830a32))) (q (q (w 0x21f43e6887d1122 0x1f361a984548b9b 0x1e02428c0750011 0x98c2af478180ea) (w 0x22160e884e690fb 0xef41dc82cb056d 0xf9c15183ba911b 0x18ae330862a911f)) (q (w 0x1392330c3910515 0x12a60dc84790952 0x2256278817909e9 0x225e1f083e70515) (w 0xa2a44cc35309e9 0xb2c145489b87f2 0x1836412860c913b 0xeda412c89708b5)))) (q (q (q (w 0x225c1dd489f912e 0x228e1c5828a9143 0x87c452c0a50281 0x16d431684a8914f) (w 0x16342c285870c8a 0x8442de85c10b86 0x15a42b282270916 0xe2c1bd44a982be)) (q (w 0x14dc0be853a8b0b 0x12a60ea84a88b0f 0x12ba2c6c195039d 0xd3c3e745bd8c72) (w 0x87c0b8821a8b83 0x1f3e06f8141014a 0x1772046c1e30119 0x177614180011062))) (q (q (w 0x7b60f681f51065 0x9ca418c43b0e4d 0xa2a454c27502ea 0x17c0a148ab86ba) (w 0x22be21d86f0915b 0xdea458c43b0d35 0xef41dd88b38712 0xc1c22b48b5803e)) (q (w 0xa2420288b788b6 0x10e438d48b9850a 0x27c0a248bb8876 0x56245fc143117b) (w 0xb3c22b47b58f6a 0xe4c2ad48c188b2 0x231608786b69187 0xad2463c4390dbd))))))) (q (q (q (q (q (q (w 0xd1c22848c98596 0x233630f864c9197 0x14aa467c35b08b1 0x11323b5c56b0ed6) (w 0x202433648d18eda 0x23562b5840f11a7 0x83a46bc51908c5 0xdc40fb84110c1a)) (q (w 0xb842ee460d84d2 0xb2424242e185b2 0x8f428248d985a2 0xebc1cd48db8962) (w 0x79427948dd8762 0xdcc1b485dc91bf 0x2386289853886e7 0x238e1fd83f50515))) (q (q (w 0x226a472c48909ed 0xd64455489b87e6 0xf6c3b1852c9157 0xab41de47638916) (w 0x12c021832a91cf 0x10443d6844c91d3 0x23b626a84bc91d7 0x1a40a248ef85ce)) (q (w 0x1876466861c91e3 0x162610785890c09 0x180630087610899 0x1ab23b0c33709c5) (w 0x9da466c14b022e 0x99c13948f383c6 0x15ac339860491eb 0x19b6336856a8ce7)))) (q (q (q (w 0x23de20e82650d59 0xa0a47cc4170abe 0x1f7431645e78bce 0x1ba424584770ad6) (w 0x19a43b484488c5b 0x181630f86048cd3 0x91c3b4c58b0ce9 0x98c36c47dd8ad6)) (q (w 0x176c2e348fb84d2 0x15ac10786750b8f 0x23fe063822711fb 0x24061da80230771) (w 0x240e195801f0651 0x9da482c22104ed 0x242627b890782fa 0x171c109490b83ca))) (q (q (w 0x240415b83b4921b 0xca448182b8921f 0x1dd63ba87649207 0x11da488c1330d59) (w 0x5c429e49138916 0x120248ac49f0902 0x1784141491782ce 0x120401282b48bc3)) (q (w 0x5cc243402588fe 0xa0a48dc47f1233 0x69c26645e58bca 0x197e32f8526899b) (w 0x15aa48ec49508ed 0x201422846698cd2 0x184e30f8612900b 0x1ba23b4c7690ad5))))) (q (q (q (q (w 0x18b4372491f8eea 0x247e48f86e48c5b 0xbaa490c2690db1 0x248e25f84bd009a) (w 0x156a3b4c7690481 0x4242084925882e 0x15ac4698410924f 0x11641c8845a91a7)) (q (w 0x23ee47d86d69253 0x1d52495c2950635 0xab41da492d852a 0x24c60218144925f) (w 0x1bc42849338282 0x239e28c88e690a3 0x12423b2c5710ec9 0x9ec150449188d2))) (q (q (w 0x124e23484928543 0x143224ac4690929 0x11ac267450d88da 0x63e0a9818e899f) (w 0xa7214fc27b053d 0x55c230429d84f6 0x20e62b9883888c3 0x232a2c6c06d0b19)) (q (w 0x144c48a48cb8aea 0x1ffe13487fe922b 0xb820c1c1530305 0x9fc1b942e184fa) (w 0x23ae21988ea86e7 0x23b1c5730ec5 0x15fc000457d8afa 0x62bd80008aff)))) (q (q (q (w 0x5622bdc5a502b1 0x16a40ac45a58b4e 0x5662d581588b4f 0xa0a0d5c5b10355) (w 0x178c14145a98bbe 0xbfe2f782fe8507 0x15aa2d5c6750ad5 0x192c2c9456b8ce2)) (q (w 0x6ae32581aa8b27 0x165a2d0c61f0b41 0x176c2cf45978bb6 0x168e2ed85a28b3f) (w 0x17a22d8c6630c41 0x198c2cc45db8cc6 0x169633285a48b33 0x18c22d4c6650b51))) (q (q (w 0x196c2f045df8cb6 0x632180008bc3 0xa0a2d3c6430b4d 0x18542ce42838c86) (w 0x15f630a857c8b3b 0x163a2f1c6150bc9 0x17642bf458f8bb2 0x119c14084608aff)) (q (w 0x1766184888088c3 0xca22f2c4390c19 0xb7c49545e9851a 0x183640485f28bdf) (w 0x9a430ac22f0dad 0x188620b84588c3f 0x66a318c43b0db9 0x5c410f46438092)))))) (q (q (q (q (q (w 0x14ac3eb83a68c97 0x198e26b88948cb7 0x164332c1090285 0x17dc309831d0826) (w 0x19c616f856b0efe 0xcb4194804705d9 0x7c01181448ceb 0xa3c2ee47d79192)) (q (w 0x26c05c4881852e 0x1892464c1410262 0x10a4467492b8afe 0x24de022819a926b) (w 0x22e249cc23104e5 0x116249dc0e701ae 0xa6418f493d86a6 0x25061bb82e0927f))) (q (q (w 0x250e21d84110826 0xc6a4a2c60d081d 0x9644544947851a 0xa3405e83aa9293) (w 0x31c32d494b8282 0x253611082728cb7 0x7fa4a7c23304e5 0x254612a82510236)) (q (w 0x15ba4a9c259129d 0x8cc29f49558a26 0x256628a856e92af 0x1b624adc1d11209) (w 0xae4196461f8c3e 0x257617680470006 0x22442c4c51109 0x157a4afc0e301be)))) (q (q (q (w 0x251c1da496184ca 0x115a4a3c3670812 0x202420a49638f86 0x259e06383a692cb) (w 0x156c4b4c4c509c5 0xa541d286030c92 0xc420a496b8916 0x89c32d496d863a)) (q (w 0x25be05e81448cb7 0x2f416b88730985 0x17f430583a7082a 0x25ac27186dd0c8a) (w 0x1b64372810f0916 0x131428d88710d5a 0x136447d826704c6 0xdc4374855f0ab6))) (q (q (w 0x146c36b48738662 0x20ca4b5c65b123e 0xec0cf8093018a 0x90c1208415074e) (w 0x1ebc404860509ce 0x1d9c336877f0c8a 0x98c35686d9021e 0x1b1436d86e304ce)) (q (w 0xdc44b5850b0dd2 0x157c2ad84c504b2 0x15bc494833110e6 0xe4c1df86eb0f86) (w 0xf8436f83f50d26 0xb82439c28b12c6 0x25c614b896b851e 0x18ca4b9c50709fd))))) (q (q (q (q (w 0x8ac13b49758bc6 0x157c27688fb12ef 0xe4c3e189290ab6 0x259433648fb8516) (w 0x1ab436c82df021e 0x134413382630dce 0xd4c36e855b0abe 0xdc41c987c31252)) (q (w 0x23ec14583e10dbe 0x248a439c87312c6 0x146c2b748fb89a2 0x25e62f1863e92cb) (w 0x11824bdc5190dc9 0x18e4301492b9256 0xa5422f83a50956 0x224bec37105be))) (q (q (w 0x18c0a2497f808e 0x9dc0e8808280c7 0x231a07ac22101ea 0x21cc463c45707c2) (w 0xb82439c7c30516 0x25ba4c0c28f0182 0x1f5418e83a700b2 0x1846308860f0bee)) (q (w 0x43c35682670265 0xb7c30884150212 0x15042a186e70db2 0x11641988395077e) (w 0x1b7c1b887c310e6 0x1b74145896307c2 0x184630884149307 0x149413b81d109d1)))) (q (q (q (w 0x245c37245258442 0x1ba437584890916 0x1974292852c922f 0xa4c2f345258c8a) (w 0xb7448d857f0dca 0xa3406080c505ca 0x182c1d283a7082a 0x1b1436d86e30bfa)) (q (w 0x19742928526930b 0x42405e81408a4b 0x26144c4c3a7130f 0x1b5c48b85250bfa) (w 0x1b9c23286d904d2 0x1bac1bf85410a86 0xfd434983bf0ada 0xf8436f83710662))) (q (q (w 0xd4c374828b12c6 0x1f0c43984591306 0x2616232891a922f 0xe942a086e5051a) (w 0x19bc29287d50916 0x1ba42b686eb0ece 0xdc44c18353122e 0x258c1f086df077e)) (q (w 0x21cc22c83310516 0x231c14548738f86 0x4ca3e1c8730f86 0xfcc4b148738212) (w 0x1b7a1f9c28b0f86 0x143c2c347c386e2 0x245e26c855a918f 0x9ca4b1c8b707e5)))))))) (q (q (q (q (q (q (q (w 0x27405c4983845a 0x9da09cc139026a 0x2044116898b82ee 0x8b636c82690dae) (w 0x1400f837b0779 0x5040a2804300f6 0x8b436b88b91276 0x116436c835b04d2)) (q (w 0xa242b784270a86 0x109c3ed422d87e6 0xfcc144822d0ada 0x24ee16f88d4845b) (w 0xfcc213830908b1 0x1b942458524931b 0x17e418d828d1236 0xb7c374877f0ece))) (q (q (w 0x1b9c232833106b2 0x263443f854108b2 0xfcc21386eb0512 0x15b43ec8458931b) (w 0xa241168427131a 0x258c1df86dd07e6 0x12ac0d184ce845b 0x23dc2b047d98962)) (q (w 0x99c2b048f7882e 0x263e048857e931b 0xb7c2578415006e 0xb844b6857e9323) (w 0x1184282809312db 0x188c4c684c51322 0x10742f185e70d5a 0xa5c20b841b0832)))) (q (q (q (w 0xe9c2248295051e 0x18dc2fc87a3074a 0x1dfc3ea86531012 0x1ba419b866f0cda) (w 0x1b7436286db0dc6 0x26442f3499386e2 0x103c14782970836 0x202431b83a5074e)) (q (w 0xb7c337866d0faa 0x134414586e706fe 0x1b6c37184c509ae 0x99c35649958d8a) (w 0x265e20b841d0ac2 0x1b8436e8371132a 0x103c18a84489333 0x1f5440487a3074a))) (q (q (w 0xc56337866d0efe 0x1d54150c0110541 0x90a4cdc337063a 0x56436c8259033e) (w 0x141c28588f90abe 0x267620b86c50dc6 0x11844ce840909fd 0x188c4cd82df0816)) (q (w 0x123c2d485e30bd6 0x1b8c27184e70916 0xcdc20c841b0db6 0x19bc32985ab0b16) (w 0x1d9c322877f0bf2 0x102c262898c8817 0x1ab420b839d0dd6 0x105c4c6499d883a))))) (q (q (q (q (w 0xcdc334499f8d5a 0x124624885269343 0x19bc3ae845f09f6 0x1784317863d0fb2) (w 0xb7c49d836d0b52 0x19ea4d1c66d0c6e 0xcc419c84f503d2 0x25b24d3c449134b)) (q (w 0x179c28d86d70192 0xa5414782970dca 0x1b7c1b883a5074e 0x1b6c3718337133a) (w 0x1f5420c841b0d8a 0x17e433688090cde 0x117c255496d8efe 0x131426886e705be))) (q (q (w 0x14644cb86e5133b 0x25b437489990dbe 0x1b74370866d0c6e 0x26660f484f492db) (w 0x19ec37389a989a2 0xcd419983391346 0x1e8c4d5c4490662 0x1ba436d86e30efe)) (q (w 0xc524d6c6eb1342 0x25b44d6431586e2 0x25b636e86e10ade 0xc7418d845f0541) (w 0x134437382df0956 0x265c262840b0dd2 0x19b43bf86370bf2 0x11042d485eb0dd6)))) (q (q (q (w 0xf5c36d86e30836 0x26be37583d10792 0x26c6008857f0bd9 0xc744cd8377006e) (w 0x24ec25784130eaa 0x19b431b880905be 0x12be19b877f0bf2 0x266c1bb80311361)) (q (w 0x103c2098755063a 0x3641dc49b1866e 0x13fc4dac3671367 0x178c3118461136f) (w 0x122c25789b105b2 0x1b6c37184e30a46 0xf441e483d70d8a 0x19bc32983db0d26))) (q (q (w 0x1dfc2fc866d1012 0x12be19b87670c8a 0x10b6216842f0515 0xc7c0848059027d) (w 0xeec1b3828d0822 0xcdc4dcc0d91366 0x19b440483db0d26 0x24ea4ddc77f0bf2)) (q (w 0x26d626886e7136a 0x26e24dec9a5089d 0x26d44de89b9888e 0x1a4c36e89bb0dd2) (w 0x17e4336880907b6 0x9da4dac77f0f46 0x26fe0e889bb8462 0xcdc24589c189d2)))))) (q (q (q (q (q (w 0x16449f89429387 0x111c3cb87950212 0x270c374899d137a 0x19144da85190dca) (w 0x202431b85f90f46 0x1b8c336877f0ece 0xf241eb86dd0d8a 0x24fe1ed869307a2)) (q (w 0x24fa4a1c45d0a09 0x1bac40c86dd135e 0x1e8c4dc844e927f 0x19b43bf88090bf2) (w 0x1d5423884e2936b 0x17e432284ab1336 0x19b43bf87670c6e 0x1b8449f896c9373))) (q (q (w 0x25b62c08640927f 0x1ba419b83bf0cd1 0x21ac36c46698dc2 0xefc4c9840a937b) (w 0x1b7437486eb0dc2 0x24941c9887e8817 0x19a420b840b098a 0xefc4d6440b8dba)) (q (w 0x230e1c888c28cd3 0x24fc36e86690dc1 0x26743c886e48cd3 0x26561b889949327) (w 0x19b431b89930dbe 0x26b6461887e9327 0x19a420b83bf1326 0x1b74370893f0816)))) (q (q (q (w 0x19a646d84148817 0x19a41b683770bb9 0x138c25884c7031a 0x1b94245845f0522) (w 0xc7414680111236 0x1b8c37483370eaa 0xb7c37586c50db6 0x4d401e800891b7)) (q (w 0x1ab405a89010286 0x424087839b0dbe 0x24ec209836706e2 0x24fe336880905be) (w 0xc7418d85eb0541 0xa861eb84410b52 0x12044c9c16f09ed 0xa3418d849b0662))) (q (q (w 0x21cc20a49c5876a 0x2652439c367071e 0x21cc4e286df1032 0x1b9449f841d0d5a) (w 0x153426b899d0516 0x236c16f85470a9e 0x1dfc2fc856b0c92 0x194c33688090c6e)) (q (w 0x11942a186d90cde 0x151e2b685410dce 0x1e5c4d383db0d25 0x24ec20983710212) (w 0x1e8c336880905be 0x117c334493f8efe 0xb7c22082a1128e 0x251e1ce84190836))))) (q (q (q (q (w 0xed414689a50635 0x21ce1338872932b 0x424439887506f5 0xb7c4ca8367082a) (w 0x1dfc2fc866d1012 0x24fc20e86ad082e 0x21d64c4841490e7 0x24fe36f881906e2)) (q (w 0x192446d854710e5 0x18dc3bf85f90ad6 0x24fc2b684650ca6 0x19bc3ea866d1012) (w 0x150437382df0dd6 0x24422a3c5430db2 0x1daa439c109021e 0x21cc20a84fb129a))) (q (q (w 0x135c255828b072a 0x1b9c262854f0a9a 0x20242a186d90a82 0x21ce1df866d0c6e) (w 0x112419a83331345 0x244613385628667 0x1ab413388770ac5 0x21cc1998417083a)) (q (w 0x236c26d8547077e 0x18dc2fc87a30c92 0x1dfc2b586531012 0x1b6416f866f0cda) (w 0x15042a186e708ca 0x1b6c371840b0ada 0xcce36e86eb0dc2 0x25ea205c43f0626)))) (q (q (q (w 0xcdc27184af0916 0xd9c1da44af877e 0x118415484ff0a8f 0x13a424585230dca) (w 0x18f43118753034e 0x1b6c37185e10bc6 0x151a439c3bf0576 0x1d5420788db851a)) (q (w 0xefc19b887305b2 0x235c491487387a2 0xc4c373854110e6 0x13143758819050a) (w 0xb7c4e189b090e7 0x194c30985f910e6 0xaec36d86c50cde 0x1a4c1e4877f0816))) (q (q (w 0x268440c84af07b6 0x12be375856b0c92 0x12bc3738541135d 0x15fc1bb866890e7) (w 0x117c2588033031e 0xc7415084c90532 0x21cc16f89b90eaa 0x184c2fc86c50792)) (q (w 0x19b431b866f0ca6 0x16bc2d485eb0bce 0x1b6c371841b0bc2 0xcdc3bf840b0576) (w 0x63e25784190dd6 0x7442d7c26704e9 0x192443f84c509ce 0xcdc20582870ad6))))))) (q (q (q (q (q (q (w 0x12bc20e86ad082e 0x562439c6e70a82 0x13243b2893f8a16 0x1d7419b89b91336) (w 0xc44c747658cde 0x1d941b883a7082a 0xb7c3aa831d0022 0x179c2f5818f10e6)) (q (w 0x106c20c85a90bc6 0x184c20582bb095e 0xcdc3bf85f90c0a 0x1bac36286db0dc6) (w 0x102e051837a831f 0xaa4257c3bb076a 0x248c23188d70ecb 0x15042688285050e))) (q (q (w 0x20641df843f0666 0x25ee12c893890e7 0x1b9c374831310e5 0x2626084879690e7) (w 0xaa428c849908fd 0xb7c4c48412931f 0xf241ed869310e6 0x1bac3bf8613031e)) (q (w 0x1b8c3bf87a31356 0x63c37486eb0db6 0x4241b3841090e7 0x9d24c4c7971366) (w 0x1ab4133899583d2 0x266e0a7814b0cf6 0xa824d1c4610a01 0x13444ce86e705be)))) (q (q (q (w 0x106420d86db0dc6 0x251c36c42a18792 0x15b42a085430dce 0x194c31b82a1132e) (w 0x19bc33685f90c26 0x1bac36d86e30efe 0xefc0c786e910e6 0x263c19942a19032)) (q (w 0x13444ce84650dca 0x24e24a3c43f0626 0x2694228498f84ce 0x251c4c786931336) (w 0x1b9a4a3c77f0f46 0x1b6c26284d11322 0x119423f49918d8a 0x21fc2b689978a82))) (q (q (w 0x264419982870932 0xa3414786e50bce 0xe9c1d28295052e 0x18dc4a386df06e2) (w 0x1dfc33686050c26 0x10fc18986db0dc6 0x1ab420c841b082e 0x63c3748873083a)) (q (w 0xb24278418f8542 0xb4427942a1859a 0x7a427b433389ea 0xbe4179831a8933) (w 0xd4006857e90e7 0x12424a3c31f0636 0x9da248c5a90c5e 0xbf4266462f83d2))))) (q (q (q (q (w 0x122c266c4e309d2 0xbf417984aa9323 0x177e2ef863c85e7 0x267624382cd0901) (w 0x269628c82b30775 0x1e224d3c1ff04ad 0x224d5c2cf05a6 0x1162069c0db01a6)) (q (w 0xa541d240db9156 0x4140968106935f 0xf8422b412d84e6 0xb2425749b181b6) (w 0xf9c3d349b9850e 0x14643b249c3845a 0x26e422d4765850e 0x8b6460822c938b))) (q (q (w 0xeac1e1829705c1 0x4340a080bd074e 0x2024208840f0212 0xdc4337866d0faa) (w 0xaec37586c50dc6 0x1b9c4b48922821b 0x15ac338856d0c92 0x118c19889b90916)) (q (w 0x1d9422d86e90dca 0x43436f83e71386 0x1f14213842b0d5a 0x1b84189822d082e) (w 0x2ea086c6eb031e 0x63e08281070136 0x19ec34982350c5d 0x2692116c14d0296)))) (q (q (q (w 0x1db4227467181ca 0x17c0a7867a8edb 0x1e5c0a1882d0d26 0x50a3cbc6df0282) (w 0x80410f496980b2 0x8841df853a843f 0xfb41f1828a8a77 0x11fc165802487db)) (q (w 0xffc1fb828a9387 0xffe11a827687ef 0x1d5e1c883070ead 0x12244e3c2370a79) (w 0xf2c1e38693099a 0x1b8c2278451070a 0x8d413949c98db6 0x19bc32984fe9397))) (q (q (w 0x13fc22e8914939b 0x15044aa49cf8a0e 0x161a4e9c10d13a3 0x1b5c28185170a0e) (w 0x179c4a380c90126 0xe941d58441078e 0x1b6c3718371052a 0x275620c841b0d8a)) (q (w 0x128427981750a79 0x8cc29e49d789a2 0x1314271848913b3 0xcdc4c689d70dd2) (w 0x1b7c28a89d70dd2 0x105c20e86ad13aa 0x19142a0810d0dc2 0x1dfc30285f90ece)))))) (q (q (q (q (q (w 0x274c372866f0ca6 0x1ba4244878893ab 0x4c198833708f6 0xb642f382e1128e) (w 0xeac1e383c10122 0xa5418a8411081e 0x1b1436d86e306e2 0x1dfc30986050bf2)) (q (w 0x25e2009c66f0c56 0xbbc3a983d307b2 0x26d414581a70d26 0x122425284e909c6) (w 0x145432286db0dc6 0x1d9c19b89a1021a 0x434287851513b2 0x14544eb86e9094e))) (q (q (w 0x1b944ea80130dbe 0x161c08686e113a6 0x275400986df0a2a 0x43437089d30dca) (w 0xa1c14483f28027 0x50420b892685b3 0x184c1d580bd08ae 0x1b9414a877f0c0a)) (q (w 0x13544e7855a862b 0xf4e2a083f30f8a 0xf4c24e89cf0a6d 0x4c289866f0ca6) (w 0xdc418a8371021a 0x27144b143158026 0x43418a86df0a2a 0x150c47b40138026)))) (q (q (q (w 0xf4e24f810c862b 0x19a40c683770afd 0x106418a85e70db2 0x1b1436d86e30836) (w 0xf6625584c50962 0x14541ec85471275 0xa5414c82910dbe 0x1b9422f8477051a)) (q (w 0x18ac329863707a6 0x1dfc337866d0c26 0x1b8400986e705be 0x18521f9c489021a) (w 0x141c280849d83ee 0x1b7c28a85370a7a 0xc5436c866906e2 0x1b9422f84ab098a))) (q (q (w 0x184c3298637122a 0x11943bf866f0cda 0x1b8400986e705be 0x245230ac3f3021a) (w 0x23de086801308ca 0x8f436c854304ad 0x14dc283850103d6 0x1b7c084817f0a2a)) (q (w 0x18dc1b884130962 0x19b449d86130ca6 0x1b9422f877f0cde 0x4341f9861511ee) (w 0xfce00986e705be 0x1b7c30ac515095d 0x115a493c28d052a 0x177c26749638f8a))))) (q (q (q (q (w 0xbec26f81a3123a 0x11dc25584b1058a 0x17e431586370636 0x249c3bf866f0cda) (w 0xb6447b86e508be 0x4c37382df07e6 0x4e08685210dc6 0x15ba1f9c36d1281)) (q (w 0x1e2437445df8a82 0x13da3c4c331066e 0x1d5418d86e90662 0x11fc240828d02de) (w 0x274c232877f0bf2 0xf4e1e9810d0a26 0xf4c16f89d10dcd 0x42409e43d3821a))) (q (q (w 0x26323aac059017a 0xf4c37048f789a2 0x26844cd86e887a7 0x1a4c4928927889a) (w 0xefc1f683f109aa 0x14c43b386170dc2 0x249608680130a82 0x249a4a0c371135d)) (q (w 0x11dc14c829107b2 0x249437382df08be 0x1d9c30b86e10912 0x19bc329862b0c26) (w 0xfc4349866d0c6e 0x1dfc30289410dbe 0x4341df83d30dca 0x52c4cf49258026)))) (q (q (q (w 0x13543c484510892 0x1d9c30b86e10a82 0x1b7c1f8869307da 0x1b943bf86051282) (w 0x4c08683bf07a6 0x249c3704789924a 0xfc434987670c2e 0x1dfc30289410dbe)) (q (w 0x4c1df83d30dca 0xa441ec4925821a 0x249e22f82df0532 0x11f419a800f07b1) (w 0x2494493831b0642 0x1e2437382df08be 0x184c31586530c6e 0x1dfc337866d0bf2))) (q (q (w 0xf4e37083d30dca 0x27323c4c6731281 0x141c29889c308ba 0x150426a87c50ab6) (w 0xdc444d83f90626 0x1b7c3c486e50a26 0x4c1df83d307d2 0x184c43a4531821a)) (q (w 0x1b9c16f877f0c0a 0xfa436f83710a62 0x43400983bf07a6 0x436262855c8027) (w 0x6621e9c2d70bd1 0x1a40a14531808a 0x103a492c10910eb 0x17f430583a507a6))))))))) (q (q (q (q (q (q (q (q (w 0xe9c4c3841087a7 0x11fa493c6050c26 0x20b40a24979855a 0x1e5c33d88cd00d2) (w 0x23443cbc39d029e 0x4c36e83f10d26 0x1dfa466c3bf0dc2 0x1b7c493c371124e)) (q (w 0x11da466c3bf119a 0x267e14686e508be 0xed24d7c3290f76 0x267e1b3892f133e) (w 0xeea4dac0e11051 0xa2a157c2af0eee 0x118c25e84d5118e 0x150419487bb0546))) (q (q (w 0xb5c4cf840e8eef 0x127436c499f935e 0x117c280856f0a86 0x14f44bc85070dca) (w 0x11944cf84890a6e 0x4c36e85df0dce 0x194c315877f0c26 0x58c36b449d8cde)) (q (w 0x184c1ce8988935f 0x113c3cb86930efe 0x127419887670c2e 0x4c36e86e1119a) (w 0xa2c19188ec893b 0x23b62a089b9095e 0x18603280610011 0x252e084894b0651)))) (q (q (q (w 0x15dc244829b08ed 0x141428380970a6e 0x143204bc45f09fe 0x80e27f85050406) (w 0x1fb404b89150dc9 0x177c373846505ba 0xf1c36286db0dc6 0x19bc329862b0782)) (q (w 0x103c2088039124e 0x25e1b8877f0c26 0x195431184610405 0x1b7a4c4c2830bc6) (w 0x2334370849d012e 0x12761e58966812f 0x1b5c01781f90afd 0x37441685ed0a0a))) (q (q (w 0xed41dd829d06ce 0x11e414682bf002e 0x1b7c36286db08ee 0xabc4bf832c81bb) (w 0x1042157c2ad0f76 0x202420782d71296 0x1b74337866d0faa 0x14fa4a5c3710026)) (q (w 0x252c36f49678a0e 0x221413b494b8a2a 0x1a4c16b8235097a 0x202432483cb081e) (w 0x1ba4336856b124e 0x134425e497f86e2 0x185c305840f05ae 0x262c08349c5889e))))) (q (q (q (q (w 0x1ab434980b7046a 0x15b44e2822d029e 0xd44145867b10de 0xcc44bf83570696) (w 0x15b400986dd1296 0x145436f837110de 0xa6c06583aa820f 0xb7417287ed0aee)) (q (w 0xf04282840f03f2 0x1f543298809078e 0x117c337866d124e 0x1b8c1b881070dce) (w 0x144c37286c50db6 0x145436f85170dae 0x25e37088cd012e 0xe9c1d28015053d))) (q (q (w 0xabc05183ba820f 0x249a116c92f055a 0x21fa14fc6df1032 0xabe2a0828b09aa) (w 0xb7614382a3095d 0x12bc1bc80611035 0x1a4a466c2ad125e 0xefc1ed83bb01a6)) (q (w 0xab448c8978924f 0x1b742ef84651233 0x25c370829f0026 0x5c2f5829c9297) (w 0xcf428484790b52 0x18b448f848b0682 0x4c36d86e30dd2 0x25fe337862b0dca)))) (q (q (q (w 0x20b44e2c3670779 0xcb416b8047081e 0x79427b49cf8652 0xa3423b848913a7) (w 0x11244bf86e5139e 0x185c22f80130dba 0x18ac3bf86130ece 0xe7437586e50cde)) (q (w 0x26de29189b692ff 0xefc1ed8693133e 0x117c00986dd12fe 0x194c315877f0c26) (w 0x25fe37586e50cde 0x267e2f5833d0b51 0xf6c34989b701b9 0x25fc1988449077e))) (q (q (w 0x185c22f8013073a 0x19bc329862b0ece 0x12b206ec6eb0dca 0x56426484e5033e) (w 0xcf4284850b0bc6 0x1ba448f848b0682 0x117c36286db0dc6 0x19b431b87670c8a)) (q (w 0x37414f497f8dca 0x16a42f540dd8dce 0x113c4cf829c936f 0x177c4a580dc933f) (w 0x19ea06ec0970dc2 0x14b41a3822111e6 0x1d9c30b865d0892 0x252e37286e90916)))))) (q (q (q (q (q (w 0x185c22483311215 0x242e28c894b0ece 0x1baa4a5c2870861 0x37437080971216) (w 0x275611888f2939f 0x275e22783470cf6 0x275c223c4471381 0x1a4c3b386170c8a)) (q (w 0x1b94374848b07b6 0x98c49c49c18a32 0xc8e19188949273 0xc8c1db836711a9) (w 0x12f416b82e901a6 0xf6c34983bf09a2 0x25c37589cf1382 0x3742b688d70dc2))) (q (q (w 0x267a069c0130dba 0x122c23c8017088e 0x1b6c37186e90c5a 0x185c22f839d0026) (w 0x19bc31587670c8a 0xf6c34983d107ae 0xc8e28c86e51216 0x14040fb89390db1)) (q (w 0x194c48583db0d26 0x1464372845f0cde 0x19ea223c51d0dae 0xcbc1ab805900fe) (w 0xbc417b819f0652 0xa425584ad05ae 0x16a42d2858f0996 0x5c14e85eb0bda)))) (q (q (q (w 0x148c23b8479051a 0xf6c19184470a16 0x18dc48583d707a2 0x19bc33685910c56) (w 0x34c373845f0ece 0x1b8c1ce85190dca 0x4c36e86c50db6 0x37404b86eb0dc2)) (q (w 0x1fe1b883d28053 0x1b8404b8029053d 0x25e11782728053 0x1212069c3030cc1) (w 0x184c20940dd8912 0xba4195419f8efe 0xbde0308009053f 0xa2a191c2e70651))) (q (q (w 0xf4626889ab1186 0xf4e14282890801 0xcbc200c04b0285 0x132e24d88de888f) (w 0x1a4c0a6898f0d59 0x178c32b458f9336 0x16a6158832e8b4b 0x114429382c50921)) (q (w 0xcb2248c6170cba 0xcc433d852780d2 0x1d9c30b84511196 0x17ae37480130dba) (w 0x6c2f6c8b311cd 0x8b419680470012 0x198615685190f76 0x1b7437082ad0bd5))))) (q (q (q (q (w 0x28c49745eb8026 0x242e15685190776 0x12122f5c5eb0dbd 0x134424d84f302de) (w 0x14642f589851337 0x1b7c00986dd055a 0x29c04f88e68bd7 0xbdc030866a930b)) (q (w 0x14541f188c680c3 0x89c10e86d685ef 0x8841d683e50d26 0x14b41cd88dd02b6) (w 0x247c245850708f6 0xde405a82f70dd6 0xb9c14682a30516 0x184034832b065a))) (q (q (w 0xa420e86ad082e 0x197437280130dba 0x1144198866f0c56 0x1d9c30b88cb0cf6) (w 0x11da030c6e10dd2 0xf6426f8479002e 0x25fc10184090956 0x1dfc30986e508be)) (q (w 0x18ac336883b0c6e 0xd042f186570cde 0x106436d86e30dd2 0xe6e01486e10836) (w 0x11441cd80610dcd 0x1b7c37087670c2e 0x12fc174819880c3 0x15042688315097a)))) (q (q (q (w 0xddc00b857e8737 0x63423c84770c82 0x1b6424484cf0cd2 0x12c418a84f10346) (w 0x19d416b84d70956 0x106c36286db0652 0x636373845f09b6 0x7ac46e81150155)) (q (w 0x14141bc80b50a0e 0x1024195885109fe 0x135c255828b05ae 0x11dc24484f1098a) (w 0xcc40c6828d0546 0x18dc41d862b08a2 0x19b433786170c26 0x1b9c22f87670efe))) (q (q (w 0x1b9423180610736 0x107435686df0bd6 0x1b7401484170dc2 0xba449340618026) (w 0x233417b832f0dd6 0xab411684af1336 0x2ae1df86e10a32 0x7ae22083d71321)) (q (w 0xa2c47682e70eed 0x1bac28a82f705ba 0x1ba43b3864503d6 0x2ac37284630736) (w 0x106436d86e3094e 0x4c36e80290dc2 0x146448c40ab877e 0xf6407389ae83d7))))))) (q (q (q (q (q (q (w 0x13fc1b384090772 0xb1c28a85370a0e 0x11dc23e86eb0912 0xefc01486e10c5a) (w 0x18dc3bf861308be 0x19bc315866d1076 0x14542a3422d8dca 0x11e424586eb0406)) (q (w 0x176c32b829d002e 0xa3415f87ed0bc6 0x1b6c37186e9045a 0x1b8401484190836) (w 0x117c1df80130dbe 0x19bc315866d1076 0x1454463422d8dca 0x23e44de86d6857f))) (q (q (w 0x15b428e8367071a 0x1a4c06c83bb076e 0xa2c15f86eb07b6 0xefc0c6834b06a2) (w 0x1f620c6c6e708be 0x247429184ff0812 0xb1c2f186330c7e 0x136c0c6828d08ee)) (q (w 0x18dc41d862b045a 0x1dfc336866f0c26 0x11940f586e508be 0x1b7c03080ab0dce) (w 0x4c36e86db0dc6 0x1b8401484190836 0x11fc25a898c80c3 0x10743568417093e)))) (q (q (q (w 0x41a055c5130a82 0x1b8c3f685db0ce6 0x6361b880130db6 0x105c116c2670abd) (w 0x1b84014841d0d5a 0x197c22842bf8a82 0x141c0c68341091e 0xca405586eb057e)) (q (w 0x1b8401484190836 0x11bc00986dd00c2 0x14c4260418d8dd2 0xd9215fc541062a) (w 0xcbc15f84d500d2 0x262415d80ab0dc2 0x106c36d86e30a42 0x129c37080290832))) (q (q (w 0x2ae23780130dba 0xafe3f685db020d 0xb1e20e88f50d59 0xafc247852d0442) (w 0x106c20c846f0bfa 0x1b8c36d80130052 0x193c05586eb0dd2 0x1d7403083710c2e)) (q (w 0x63419884510c32 0x19cc1d240ab8dc2 0x1841b880ab051a 0x1074356841711ee) (w 0x2ae2a086e10052 0x19ec0c6c28d0a4d 0x114446583a50662 0x1d9c3bf86170c0a))))) (q (q (q (q (w 0x2ac231839b0dd2 0x1b8401480130dba 0xafa055c06106e2 0x185c30284510682) (w 0x1b8c37487670efe 0x264a16ec0130db6 0x1f5430c84510662 0x11fc240828d074a)) (q (w 0x11fa17bc513092e 0xe9414683158936 0xc521b2c6170bfa 0x1a4195431588ca) (w 0xde6492841505ae 0x4da1c6c49b09e1 0x1bc08a8055016a 0x9c07d40b590a2))) (q (q (w 0x2b405b8693018a 0xbc09b81110afe 0xbb40258041082a 0xa2c05a832b05ae) (w 0x179c1c684d70a9e 0x20241bc867b0686 0xe9430385ff0b3e 0x114418a828d054a)) (q (w 0x15b42a186d906ca 0x105c36286db0dc6 0x11bc16e841d0d5a 0x1194014841b0832) (w 0x1b8403083710156 0x21fa013c0130dba 0x8b2020c28909ae 0xe942fe84910a0e)))) (q (q (q (w 0x9c0208675051a 0x1ab420b86db0dc6 0xbdc37584db083a 0x106c20c846f05ba) (w 0xdc405584650052 0x4c36e86e100c2 0x2b611088f4804f 0xe9415f82c10a5a)) (q (w 0x185c30c85fd0eba 0x1b6c371833108a2 0x9c17b86eb08de 0x106c009846f05ba) (w 0xa420e86ad0832 0x119403083710dc2 0xb942bf40278156 0xa4c04985e707b2))) (q (q (w 0xe9c1d28505002a 0x181430986371076 0x1b9422f877f0cda 0x1b8c05586e7004e) (w 0x106420d86c50db6 0x1841b886e10052 0x144c24f89c6804f 0x1e0405980088127)) (q (w 0x32c2bf802f0206 0x1b5c1d580c9017a 0x1334101851708e2 0x1914302883b1392) (w 0x1d9c3bf866d0c2e 0x129c1cd82370dd2 0x1ab400986dd0d8a 0x195c2f38371083a)))))) (q (q (q (q (q (w 0x106436d86e30bc6 0x1b9401486e10836 0x19b441d8202805f 0x118c01786e708be) (w 0x1a4c32b80930dca 0x20641e383cb0bc6 0x9c1df84410792 0x1064030839d06e2)) (q (w 0x1b8436d86e30836 0x169410140278052 0x232c30e84e8805f 0xa9c1964061868e) (w 0x2ae1b883a68127 0x214405ac6df12de 0x1f0c20a40b78cc2 0xcac19682d7055a))) (q (q (w 0x4ca062c92500d2 0x1a4c0598267022a 0x2dc062867b029e 0x105c3bf86050c26) (w 0xa420e86ad0886 0x4c36e86e1004e 0x2417685a88167 0x15044288875022e)) (q (w 0x1b7c4b783a8816f 0x316197828d055a 0x314043c0870b5d 0xd3405b800705da) (w 0x263c34940b78a82 0x181405b867b029e 0x1ab405984430efe 0x1b840138029083a)))) (q (q (q (w 0x2d205bc0130dba 0x110c339856f0a32 0x21c37080270052 0x1b84014841d0d5a) (w 0x1442043c0b3016e 0x99c2b7855f0a26 0x2cc05b80871036 0xa420e86ad082e)) (q (w 0x275434940878dc2 0x1a44b740b38f2e 0x2cc36f8371074e 0x2d61b883a48167) (w 0x9c01484430165 0x181400986dd0dc2 0x122c27440b38efe 0x9d411a81d10dd6))) (q (q (w 0x53c349826704e6 0x1d9c32280b30cf6 0x9c22280870dca 0x1b84014841d0d5a) (w 0x2cc33d40298dd2 0x1b8401380290b1e 0xb642e08458804f 0xa600986dd004e)) (q (w 0x1162043c0df0281 0x2de1fc80b38f8a 0x4c36e82d90b82 0x1f1415740c5804e) (w 0xa420b88d481f7 0x1b7c194837105ae 0x170407d83e70596 0x9c00986dd05b2))))) (q (q (q (q (w 0xb643df4029818a 0x31601380130dba 0xa14099c2cb0ce9 0xb642e08029018a) (w 0xa600986dd004e 0xa1416589ab0ce9 0x1704014845a818b 0x9c00986dd05b2)) (q (w 0x9e2a7894e8027 0x1b92014c4a113a5 0x1baa09bc8e112fa 0x15d437485730052) (w 0x9c25088de845b 0x8de25089d8804f 0x1b9c36f8393026d 0x13441f6828b0466))) (q (q (w 0x128446f84c509ae 0x15cc37583bf059e 0x4de11685750dd2 0x8cc29f855504e1) (w 0x4dc25088df09da 0x15cc37586dd045a 0x4de37085750dd2 0x9da149c10f0bc9)) (q (w 0x2dc22d42a78466 0x15c43758137016f 0x5e413b42af8026 0x17ba16ec535057f) (w 0x9437289410fc6 0x15b42a086e708ca 0x15ba012c6df0dba 0xb74012855b0a5e)))) (q (q (q (w 0x226c1f487570612 0xb7619883bf059e 0x1ba42b886eb12c6 0x152422b42f78026) (w 0x15c4375856d0a6e 0x25142f743158026 0x154c4ab436585be 0xdc41b286e71246)) (q (w 0x145443786e50dbe 0x115c20b856f0a26 0xbdc14282d1062a 0x1bac157833105ba) (w 0x4dc36e86e90ae2 0xb4c05942af8026 0x4c09b845b13a6 0x13bc48340b3855e))) (q (q (w 0xb7c087861085bb 0x98c37386ad0db2 0x942af83d104ce 0xf8436f837105ba) (w 0xcc436e83bf0726 0xd74455842306b2 0x2cc455842308ae 0x960098137055e)) (q (w 0x1272059c58b0485 0x1b5c30b83710bfa 0x14e420e85170896 0x157c13382330d5a) (w 0x163c36f86930a1e 0xfb41fb828b0942 0xd443ab80270cf6 0x8b419883570696)))))))) (q (q (q (q (q (q (q (w 0x1ba42b986eb077e 0x12844ab40278aea 0x8b606385e4826f 0xd44145850f026d) (w 0x1ba401380290696 0x4c2b985750dd6 0x1f143de4027804a 0x94014c3f91136)) (q (w 0x1ba209bc0270dc2 0x1bac0128571127a 0x9c3708013026e 0x1ba41a980c50f8a) (w 0x4c09b86eb0ae2 0x4e01386e1004a 0x1ee209bc1f70ffd 0x9c37080250026))) (q (q (w 0x961a4889a8027 0x802013c1d104e1 0xabe10c821d01be 0xd1c16ec1e30cf5) (w 0xc56087841085ef 0x2ea1a8c5170a79 0x641db8101071e 0x46408e8009003e)) (q (w 0x10c08a80088177 0x64e0c9825686cb 0xd36197834d05d9 0xa2a0cbc19704ad) (w 0x19f21bcc429084a 0x1074475438d8672 0xe6e0b28480871f 0xbaa1d6c5fd1055)))) (q (q (q (w 0x15b426184bf060a 0xf8e401831c87b3 0x22721f2c35508b1 0xfde195832d0606) (w 0x111628985190fcd 0xf6c1e588690dfd 0x8c1d980ea88e3 0xece0b281c88047)) (q (w 0xe32186c30d1129 0xe3636b879d00ce 0xcdc33e80690de1 0x154098448f868e) (w 0x1bf419d867c8923 0x12be12c8242893b 0x2225ac4c50959 0x6ea26fc0a10036))) (q (q (w 0x1e441744ed8b76 0x1e0c072800889df 0x5140a18893023a 0x28400444f18e0e) (w 0x144607287828a1f 0x21e4024819d10f1 0x14c627781448a47 0x50c29ac04910f1)) (q (w 0x3842a4c0090a8f 0x13bc3c185310a22 0x14460d0883289df 0x111a0c8c191134d) (w 0x2614448444780de 0x111c41681450282 0x111e3c1882f055a 0x1f4a298c1f70419))))) (q (q (q (q (w 0x224405285538c96 0x173407381450282 0x12bc13a45558f06 0x6c62b481d10362) (w 0x4da257c8470485 0x10cc278827304b2 0x214a2c7c1430212 0x1ce40c481b90362)) (q (w 0x16fc3e387af0bbe 0x163c11082110b86 0x1f240a184f10212 0x17342b480e501c2) (w 0x57c41783130f06 0x6c627784330dc2 0x1d4424484f70e75 0x1dc40de847b03a2))) (q (q (w 0x13bc37085690f8e 0x163e0c4873889e3 0xc9c27885c30fc9 0x224c05383bd051a) (w 0x50402c889100d2 0x17342b481b1028a 0x1b840af8783105e 0x20020d8c4ef0866)) (q (w 0x884298459f8ad2 0x17442cf825904e6 0xa3419384f10b86 0x42444980a7077a) (w 0x50402c889100d2 0x57c0d880bd028a 0x1e0c41785cd0ad2 0x1bd427784330dc2)))) (q (q (q (w 0x10cc22388890aaa 0xef62c787068363 0x8fa223c8670481 0x6ea277c1bb108e) (w 0x130a278c5690b06 0xab424345558332 0xaa6154828a8b07 0x87c0b882010435)) (q (w 0x167e0b088328b1f 0x140a2d2c1d50cfd 0x131426045a983ee 0x9ec4db829c8b9b) (w 0x17962dd81b8853b 0x17ae14084671065 0x13ba2ffc48909c9 0x1c07544ef8ad2))) (q (q (w 0x38c28746118006 0x1cda30ec21d0432 0xcc4472462d82be 0x34406a80088c83) (w 0x37c452821a8cbf 0x198601081448437 0x6c4014c0290f71 0x19ae0b782768cd3)) (q (w 0x1f12152c2a50f89 0xae2339c7570266 0x1bc20042b98596 0x19ee08b81428803) (w 0x13e02780511065 0x13a2362c295063d 0x18b437a46db8676 0x1b8e19b831c8c5b)))))) (q (q (q (q (q (w 0x16aa373c5750ec1 0x6dc3b34761910e 0x17c4313831f08f6 0x1cc0a241b7852a) (w 0x9b4490477781aa 0x1e5e27a86fc8f07 0xc723dec3310676 0x15a420987bf8c1a)) (q (w 0x93e0ff824e8f87 0x5023e4c01d0289 0x267415a47d981ae 0x1f960b881c8856b) (w 0xa1c1bd481982ea 0x71a40dc3bb056e 0x1c920e3c17502e2 0x1c1a417c339068e))) (q (q (w 0x47400448478ff6 0x1ab40a5869290a7 0x24052864a8d5b 0x206a325c0e70a3a) (w 0xf6c347481b9166 0x24c432548678d86 0xcec3b1464b81ce 0x221e45584f690ff)) (q (w 0x15a42b383391009 0x19fc388870707b6 0x802402c6970e06 0xd1c3b140a98152) (w 0x39c32581408ec7 0x192c002821e8c97 0x39c3e480e70a3a 0x1cc3cf421f8c96)))) (q (q (q (w 0x1c1c20e86b08c97 0x2402481c68f3f 0x5140a180e101ca 0x9a410f826b0dae) (w 0x12f426a889e838f 0xc7418f82d7051a 0x10423e4c5410ad2 0xf541ee84fd099a)) (q (w 0x191429282450a52 0x17c42c588090eba 0x1f242fd85f30bea 0x159c245887f0dea) (w 0x129c37b86ef0ad2 0x15bc28c86f911ae 0x13ca122c2690a82 0xcec12243d589a2))) (q (q (w 0x5fc0ce83d50dfa 0x1f9413a825904d2 0x1abc0a481d902fa 0x5040848365014e) (w 0x1b43ce80e10cfa 0x16403987a100ce 0x8c434a8221038e 0x9ac36b82330dfe)) (q (w 0xf520e3c269043e 0x18643ae852d0912 0x1c0c0ce833908a2 0x15a42b3807900da) (w 0x732122c3db0f06 0x916122836582e2 0x1c2c3b1870f0fca 0x1e0c11085690a32))))) (q (q (q (q (w 0x8cc388821f0dda 0xf7611881c70d2e 0x1c2c3b182450e1d 0x8c434b82210ad2) (w 0x91637687830e22 0x67414684b9090d 0x1e403681c5100a 0x1e0c122836500b2)) (q (w 0x10fc03e821f0dda 0x15bc11881c70466 0x1bb43c187e507ba 0x1f60ba81c7043e) (w 0x150423281710901 0x71624485190ade 0x7844d88423110d 0x1c2c245870f048b))) (q (q (w 0x14b40e2c489038a 0x8cc38882210ace 0x87c0e386ed0f06 0x7160e2871087bb) (w 0xcec18dc2df0635 0x11fc4bc828d0e06 0x15bc2a0870d08ca 0x50a25cc5690a32)) (q (w 0xb7c18e44cd90f6 0x1e4381833b0a53 0x11e40ad84cd00b2 0x17c42b4870d08be) (w 0x29c3e446198c4e 0x1c0c070833b0282 0x1e0c02c80790c96 0x14d400447638dda)))) (q (q (q (w 0x5140a180e101ca 0x14d43b186188a6b 0x1c3c25c870b08c6 0x17c43768783048a) (w 0x1e0c11981c502fa 0x12e610f81c70dda 0x1f438383dd0cba 0x248c0ce43dd838e)) (q (w 0x1b40e884c50fca 0x15b429a84e909c6 0x26e4322870f08c6 0x9143dc87c50eca) (w 0x116c19881c50972 0xf741df8457116e 0x159c03e870702fa 0x71c37687830466))) (q (q (w 0xefc296407d843e 0x12e4215865d08ae 0x1c441108567038a 0x1ac437687830466) (w 0x1f40a787070292 0x87c0e382310d2e 0x2402481ca80fb 0x5140a180e101ca)) (q (w 0x1f433f81df00ce 0x87c0e386ed0f06 0x71608d888a80fb 0x4740a1804504a9) (w 0x87e131881c838f 0x137c129424580fa 0x180405542558286 0x12e622f86f887bb))))))) (q (q (q (w 0x1fe20e3c1c704a9 0x52433e421f843e 0x354015883e84ab 0x137e0ec82748057) (w 0x120a300c64b0285 0x120c28f461988ca 0x5c413b476388ca 0x230c29784048f93)) (q (w 0x14be22b88c10ab6 0x7222adc1c104e9 0x2840a047c98f92 0xd6c1af828a8143) (w 0x6c01081cc8fcb 0xc1c3e284308ff3 0x113a218c397085a 0x1140ce4805866e))) (q (q (w 0x5c440c883f839a 0x122c272417582ea 0x221e131827090ff 0x9e60b8816f04f1) (w 0x10c62ae84310ac1 0xb7c3bf85f90639 0xb7c209455d8876 0x222e0c484ac9113)) (q (w 0x6f2448c49f0901 0xf3c32d48938f52 0x117c3b9856a8cb7 0x9ac087819e8ee7) (w 0x33f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(9,95663820357678),(17,9113587888804125139090),(18,1121520016837714127),(19,12617973809),(20,16711950543),(21,828748103611990151),(23,7504788689187307978678088982134850),(32,1126036262459506893),(39,2028404384167642876792489273040902),(48,2596428235151942711924780267995153),(49,10067517575),(62,118209983750207),(63,124829265653041931548819543),(67,12282183827),(70,114358941237388),(73,936862535436583047),(75,16711647415),(80,12013748371),(84,14161494195),(85,1540282755513507862),(86,1286201),(89,15975159623998677270554),(90,1540282755513507910),(91,16711950544),(93,534855083633868990706883903631),(98,1085486821168242889),(105,121510599155912),(109,132506252443860),(110,1108012515215065193),(122,673463561990712115465021431822),(125,1117021915305377992),(131,6937391252185562137352696987500616),(134,137455329575021),(149,14832328853),(150,995414277253963912),(153,8634053621978312048841),(155,2213875031462281166870),(156,8117522258917835604108),(163,113811198787734),(172,1819509228529090594),(186,128655344214191),(193,264949393987766175309473398790),(197,13872528070708245995576),(198,114363102011463),(199,7969948304129068834952),(200,75564763627949240576262283),(201,9224430485583491883162),(203,9224430485583491711115),(207,38689094629925842594422813),(213,128452353101016640017219596),(216,1835103),(219,8376952110394068705086330764910639),(226,14429937811),(227,1126003273486254231),(245,127008761372879),(246,2028404386284037923462672724082694),(257,13726043988679308509266),(269,135252279746707),(271,187),(278,27808503850348464511860761),(283,136905708413144),(290,14429921343),(295,6936818044912077586578),(298,6715263390865646919705),(316,1540263),(321,14794739153262386675778),(329,27808503850348464511885334),(334,247614002861602096447494873094),(335,1058460275534053515),(336,132506990485703),(338,1040455223813464263),(339,2039984),(340,1040449725651321031),(343,1107987775264055462),(346,609136323133382044985236701318),(348,1035947225669755014),(351,1908920),(355,828757995458109486),(364,1013427025824710702),(366,97318456377360),(368,247613398214211335395356065798),(377,1630361895557636173),(379,6530931090557260931118),(383,124523344331401877609070604),(390,132505983910093),(394,12765570287955020832797),(397,12322906978080524984390),(401,1058460275534569670),(409,132506990485680),(422,70729872118832601561677962),(424,1121523865061097655),(434,101716638163086),(441,247614305056154502556540813318),(444,123709890822301),(454,6715258910908740976686),(455,38689205292380282576674842),(461,1108013067185963183),(470,12655042961844489355320),(473,127005405601962),(478,8634085135073625366571),(488,1126032413766131916),(489,1117015867454570701),(490,132506923630768),(492,9113750042583590322314),(494,316941969976585270539126571030),(497,13023824698389683585038),(498,123709823770769),(502,136903762043084),(505,30226208005707572233650182),(507,8154438278260954095758),(511,16711549081),(512,13893197963),(517,14228807831),(534,14832697501),(536,1126029663242092732),(546,9113732027083957936182),(547,153522700935649406041897353242),(560,194620672491619),(568,9113511280876987007001),(583,6715258919705907961910),(584,66498447057536491931697290),(585,1621361843598311496),(586,1621361844068098120),(588,132506722107537),(590,8855256889683039871030),(596,20106865613482366968483541180318138385),(599,11179006164834193850394),(602,1630433364417462314),(604,1035927977034801206),(613,16175169767),(614,1053944579131490446),(615,1639371844329504812),(623,1540271),(630,15975159617400802197518),(631,235226743528457478738983337998),(632,235226441149419614742667018254),(646,1675405039931916340),(647,98416425255046),(648,2028404386888390116771249403281414),(657,1053944579131400334),(658,124524082331787358938792016),(659,114363102445713),(660,12322906978080524984334),(663,75566977480459957820899480),(664,11437260581316170539046),(666,14429839502),(669,1121531563520761913),(675,11745214603),(676,96217066487942),(681,1108003718115508374),(682,75566534713553545852207242),(685,103365838463119),(686,4722848412015541075982),(693,233105055793214),(699,14351864145614343323654),(700,8486466158039661658246),(701,1747451634491162658),(702,14942159955973048975366),(703,15089733908562725388294),(704,1842027226665943074),(705,9076838540038266020006),(706,14832787602),(707,136905708437720),(708,12654745688531666354198),(709,3547451),(710,129204361674891),(711,1107987775196676242),(713,3481873),(714,3514641),(715,3547409),(716,3186967),(718,3318039),(719,17115838850114959986196219847254360074),(720,3514653),(721,3547421),(722,6862837375892594237487),(723,1805998429646979106),(724,1666395639304904759),(725,237503102304318),(726,229255959691314),(727,1441949),(728,3187043),(731,166584602312766),(733,3547439),(734,1914089222441615402),(736,123709286916303),(739,3547447),(740,1409681662438375458),(742,1126029113016270957),(746,14429569159),(748,130307833077937),(749,3187015),(750,2028448957264014187361744988487686),(751,2015467),(752,14647165200672710262850),(753,14942313105852063088706),(754,15975159617400802197542),(755,15052993570294320398402),(756,114363102478407),(757,29922832695022814377361414),(758,8523373161384344993938),(759,100949254004975754436804687),(760,3383631),(763,3481935),(764,3514703),(766,3383639),(767,13577853047339735679024),(768,11745312914),(770,3514711),(773,3383643),(774,2842959),(776,963870386017198219),(777,3514715),(778,1121515068901195974),(780,1053969871657287846),(782,1107986675685179530),(783,9187316319954550644782),(784,15101198429),(787,3383655),(788,2941243),(789,3449191),(790,8486511180284925698087),(791,16174743697),(792,113261375381550),(795,3416427),(796,3481963),(800,132502963167313),(801,128654538793115),(804,3481969),(805,11745247375),(807,3383667),(808,3039535),(809,3449203),(813,316949224343168704206558650393),(815,10268893322),(816,11208343687),(817,16174940365),(818,1163291),(819,2974007),(820,16711802975),(821,1507495),(822,228707009282110),(823,230906032537662),(824,127008090284167),(825,8634089657922827706572),(826,1053956675907190982),(829,10537255051),(854,6420169582762187407393),(866,100949106390486919353589774),(877,111225898279992691517685777),(881,100949475338883040650280974),(883,13577312604388730871887),(936,8264925050529462878257),(937,1639370194860736556),(938,1812127759),(939,14832836817),(940,2941231),(941,9150666047626010296409),(942,3449209),(943,123709420675167),(944,38689094494810157191938090),(945,614092919289030998972157051046),(946,127008090284233),(947,227057741840446),(948,38689094494810157191938074),(949,38690090862203211029659704),(950,38689205319407381120532512),(951,38689205319405182097276960),(952,3481959),(953,38689574294822350798438438),(954,316949224343254281396377288766),(955,11745304711),(956,119311240405195),(957,91277699689437103546294314),(958,1080949679992873053),(959,235304079048766),(960,13892788359),(961,102266258841655),(962,91277847263391892245962766),(963,1108003719860527254),(964,38689426680334067081797694),(965,123709018415257),(966,16174743727),(967,132506252411087),(968,16779108567),(969,14429667481),(970,14429659278),(971,8707800051580771631158),(972,84672663699510),(973,13892968602),(974,819733752497750062),(975,1008908581582118970),(976,6715272446999947296814),(977,3514721),(978,1974456),(979,132506252411081),(980,2744623),(981,3449143),(982,2892123),(983,3416379),(984,86322065850502),(985,10537361542),(986,247613398103517356856889933858),(987,123709890896079),(988,15101264079),(989,1040449725382910154),(990,71333338764784021524627473),(991,12802463769505168965646),(992,15101190297),(993,27808245686013321267068942),(994,15101305032),(995,3481903),(996,11812593834),(997,113809252540550),(998,1085491220020134095),(999,16510279827),(1000,3383607),(1001,968375087236792470),(1002,3449175),(1003,119311374598343),(1004,12282183833),(1005,9224489053272187502792),(1006,38689094494809606832078874),(1007,38689094494803559316766734),(1008,100615582810248),(1009,2810191),(1010,123709286916241),(1011,9150593984536427307062),(1012,13893066891),(1013,1013409981984784438),(1014,14315123807345938333762),(1015,2015419),(1016,11745312907),(1017,10336018579),(1018,12550611091),(1019,137451504287898),(1020,96768768532615),(1021,12550627462),(1022,2580791),(1023,18136064257745605194104854),(1024,11584834534455804092442),(1025,2892111),(1026,871548477452536443168008822816),(1027,132506252452049),(1028,3416411),(1029,2842967),(1030,136355549806721),(1031,1117015865105063990),(1032,123707340300424),(1033,1053965465020031072),(1034,1117019166458519654),(1035,132505715417264),(1036,12416573610),(1037,609136020496085260904162279558),(1038,1540281),(1039,1040445877024571527),(1040,3039547),(1041,837755303000883335),(1042,123709488234700),(1043,35062464758535447755767830),(1044,10537320595),(1045,15200693644016407478328),(1046,14429642890),(1047,1080977166776803345),(1048,136353267253343),(1049,247607957051759257103510880262),(1050,1507377),(1051,11142662116940020236302),(1052,13872496542762679066649),(1053,3416435),(1054,91277847263391892178780174),(1055,8633913992795529765030),(1056,828759648484114580),(1057,135797739929686),(1058,267427389981714209783853432858),(1059,1008891537675518010),(1060,8633913992245169733770),(1061,11437260581316170539030),(1062,9150422825756194070571),(1063,1507389),(1064,13892731023),(1065,102814740267142),(1066,118207299043466),(1067,13208332681418425950255),(1068,13892763783),(1069,1126029114626760843),(1070,1112518315744649355),(1071,1126029114626883693),(1072,1126029114626662539),(1073,111225898279992692725637137),(1074,137453718380605),(1075,9150287705671201398812),(1076,136905774252086),(1077,1666385743700254775),(1078,1400971),(1079,16712130787),(1080,16577749175),(1081,12322848430735546228806),(1082,13892796561),(1083,16645005529),(1084,11745443982),(1085,8633913992245169840270),(1086,137455329837243),(1087,111225898316026438285582384),(1088,16617114724944771795730637837180223498),(1089,13355929156954310008879),(1090,13577871088677286715472),(1091,12550865072),(1092,12765628835850359529498),(1093,13355929156955920621615),(1094,74357424376962983069401222),(1095,9076811512392650924182),(1096,1121531562649469094),(1097,12359597778953730048014),(1098,16175169744),(1099,123709622509772),(1100,1085497267669557424),(1101,136904298930380),(1104,9076811512392449573014),(1105,121510196510920),(1107,1107986124788383891),(1108,188),(1109,132506252378321),(1110,10335953035),(1111,113261912252470),(1112,113259898986520),(1114,9076766440658155200647),(1115,15101264077),(1116,1117016417008984216),(1117,14362984543),(1118,10403078286),(1119,1204366),(1120,15101296841),(1121,137454792941781),(1122,963856087936098331),(1123,136905708208341),(1124,8117522241875204046988),(1127,123709823754385),(1128,38689205319407381657403424),(1129,4722789871817656352794),(1131,16577749207),(1132,1108012515953549478),(1133,1108004270018027591),(1136,1121530463204991160),(1137,123709622419609),(1139,1040449725517127830),(1140,114363102093451),(1143,1126029114627186893),(1144,13892763793),(1145,1507473),(1146,1507485),(1149,9224457533572756652236),(1150,38689094494807957900247062),(1151,316949223531480426020239458329),(1152,1108004270019068039),(1153,8486466158589753508040),(1154,1441849),(1156,16174940336),(1157,1040450275608486035),(1158,15975159621249294188566),(1159,74357424381469331744735432),(1160,134156258082973),(1161,13208413754460270772294),(1162,136904701657304),(1163,9224471047120954818764),(1165,135255434215622),(1169,9224435015574619799756),(1170,13892722715),(1172,15101239504),(1173,262474119589653374185372729350),(1174,100949475365906288218857546),(1175,9076838534540707905743),(1177,1228939),(1178,123708816728209),(1179,128654538793103),(1180,1532057),(1181,38689574254288855445921854),(1183,14905514211440371007522),(1184,12618036868861905264719),(1185,203424885522482),(1187,67963555842068352477073370509482319890),(1188,61),(1189,1008927826257715356),(1190,1540153),(1191,2039996),(1192,1126003273486483626),(1193,2039869),(1194,16779256039),(1196,16779256023),(1197,466993),(1198,579425459516329135913662243016),(1199,12282159242),(1200,1126034062026694813),(1201,15101264072),(1202,16779108535),(1203,1121523865061097589),(1204,1261583),(1205,2028456387322359833842423351623686),(1206,1643868843061641250),(1208,247614305093061503154592694290),(1209,203426093613138),(1210,13318999627365622546498),(1211,1499312),(1212,9076843046387410723023),(1213,1253437),(1216,16617114724944771758837132096971137030),(1217,12617965721),(1218,1040449725315375251),(1219,221207),(1221,1507465),(1222,137454792966301),(1223,1286297),(1224,4103511361208363789542352484517682080536657986),(1226,16174776465),(1227,1130538761971359942),(1228,132506990542993),(1232,316946805790553202896428195902),(1233,13652184952591946137650),(1234,1040450275608019079),(1235,9224214310052061986962),(1236,132506923434129),(1238,1126036262123962585),(1240,132506252443863),(1241,1108004270019068057),(1242,14429692051),(1244,1108004270019059913),(1245,1441945),(1247,1253425),(1249,74357498236005668777279694),(1250,1108003719121911891),(1251,1121531562716496025),(1253,16711647385),(1254,4722888954308798857278),(1256,16712032487),(1258,1253521),(1260,136905708339416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404649,get4 s2404649 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404649 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227638883cf0d2d 0x147437583cf0dbd 0x227e36b86930a2e 0xa5418f860d0821) (w 0x105c3a4872706e2 0x16403c83310212 0x116c0a084570a36 0xf3c39e86ff028a)) (q (w 0xc52452c3bf0796 0x1a3c18f83710c1a 0x45414a8331082e 0x2434d845b08ae) (w 0x1cc03c86a30d3e 0x146c1e4804300b2 0x1a543548141028a 0x9a444f83bf114a))) (q (q (w 0x147434e460d84d6 0x156413a48a58d2a 0x1cbc49184c30382 0x1c6c17587c305be) (w 0x16403680790212 0x14742b681450282 0x13323e1c4170662 0x8544af858d00da)) (q (w 0x116c22b87c3042b 0x118c1ed8729116e 0xefc28e851b0e66 0x1f0e0ec82768b1b) (w 0x1634459c6f300fa 0xf3c34a458d914a 0x85430648a58dfe 0x227c2c688a50ad2)))) (q (q (q (w 0x856134823904d6 0x842c6c1d90399 0x50c308809f0012 0x183628b8515028a) (w 0x1f5405e83710755 0x1e7402c831f0bea 0x15a4198826904d6 0x23361b883149197)) (q (w 0x232c0a081150d5e 0xa5418f85f31012 0x183402c864b0f3a 0x116c22b8331082e) (w 0x1be434a84710dea 0x854289851710d2 0x9ac2b483bf113e 0xb444ec421584d2))) (q (q (w 0x19c1b145f388b6 0xe5c2c3460d80f2 0x22dc22b85f30516 0xafe15f853c872f) (w 0x1bd41e586f300fa 0x9a411c83bf072e 0x1f445288b280fb 0x9ac11c86d70d2a)) (q (w 0xd4203ec21504d2 0xf3c34f4351845e 0xf2c39e45f38792 0x1a722f9c5f30d52) (w 0x25da44fc72907b6 0x22ce03e88a583b2 0xd8a453c0df114d 0x1cca465c2870512))))) (q (q (q (q (w 0x1f4a2f9c5f3113e 0x243a054c3b90152 0x1a92166c3b5059a 0x1e1a1dac7390796) (w 0x1bac1e786df01ce 0x116c14582d106a2 0xd461df82d9116e 0x1b7c30f80e70151)) (q (w 0x1b841ed83cb0dd6 0x1f4459869306a2 0x159c11c83bf042a 0x262c082407d84d6) (w 0x8c41df86d701ae 0x8c4134826b0f86 0x8c43e1407d80fa 0xa1447187a68153))) (q (q (w 0xabc1258218820b 0x5cc0e642158ada 0xcdc378421982f2 0x122c37c424b8dfa) (w 0x187e1f085c086a3 0x25e22c2c0a70b09 0x146c22246938a32 0x1d7e3af81b0888b)) (q (w 0x17ba3e9c4390155 0xb3c4dc45ef8876 0x22ce21d8940913f 0x17aa062c2cf0189) (w 0x15d440242cf82ae 0xf462a083d08bd7 0x154a3c4c43b0f11 0xe441fb45538a3a)))) (q (q (q (w 0x1dd62b8877487ef 0x167a402c5751341 0x3c407a459f82a2 0x14962b8852481eb) (w 0x160a46ac519125d 0x10e405a45838a32 0x1b8e21b86e2816b 0xfda2f5c4370bd5)) (q (w 0x1c0c848dd8eae 0xae002802a8323 0x24ea402c4371009 0x10f40db48df8876) (w 0x239621c807e836f 0xc7a475c5711321 0x10d414a833900ba 0x159c0c582e091db))) (q (q (w 0x1e7437b86c700fa 0x9ac36b864b011e 0x17343b148f784d2 0x7440e081c309ce) (w 0x122447b822104ee 0x1be428986ff0a4a 0xe7414a828f052e 0x1e7403e856d0ace)) (q (w 0xa34134826b0dae 0x173632e864505ae 0x1bfc37c848b0a49 0x1f437988690a32) (w 0x17362e6876384d2 0xc7c2fa87d50169 0x8843c648f98ad2 0x19742e688f70dfa)))))) (q (q (q (q (q (w 0x144c37f8297051e 0x1b5c47c82950df2 0x9ac3ce807d00b2 0xf540ba45cd84d2) (w 0x23de13b878d82fa 0x9ac36b890783c2 0xbfc2f1491984d2 0x13842978159082e)) (q (w 0x120c04084b703ae 0x5c41d98149009e 0x9d413386af02ea 0x164437b86c70dde) (w 0x75e34a84890ada 0x744137810d09cd 0x62c283850b03ae 0x159c11082310a56))) (q (q (w 0x19c33e808f0c8a 0x246437e85250ada 0xe7428f85cd0cba 0xa5c147828d0a42) (w 0x16436b864b11f2 0x9a4135879d00fa 0x9a413586d70f86 0x9a448c86fd0ec6)) (q (w 0x1be414a88f8821b 0x43437f851310d2 0x9ac3ce805900fa 0x374274410d84d2) (w 0xa9c2b381d10386 0xa5437c828d0c8a 0x1e7403e805911f2 0x376134826b0dae)))) (q (q (q (w 0x13cc23f84b308c9 0x37437e81e1092e 0xa3414a86f90ade 0x1e7402c807d11f2) (w 0x376134826b0dae 0x1bcc0c5c3e9072d 0x1f0a06ec26901ba 0x59424241c3848a)) (q (w 0x246437e85250912 0x23e414682950df2 0x37437f81c30de6 0x8e43ce805900fa) (w 0x376134826b0dae 0x11440a780a90d29 0x19f403e85690ace 0x9a413586d700ce))) (q (q (w 0x1bd408680dc83af 0x8e430b826903ae 0x9ac0ec86d681bb 0x84075410d84d2) (w 0x75e13b81cd0462 0x9ac36b8535021a 0x5140a1809f04d2 0x75a06ec0dd05ff)) (q (w 0x50c04f8277048a 0xd9413b41d7828a 0xe5e308811e86cb 0xe9c1b4c36905c1) (w 0x1bdc363807d017a 0x23c14b828f0bfa 0x16418f831d0c96 0x1e7406e85f10ad2))))) (q (q (q (q (w 0x9dc12286f303ae 0x9a413586d7021a 0xda420f831488ff 0x50408a86af05c2) (w 0xa3c14b808f08fe 0x192c379831f063a 0x75c12280590f3a 0x1b5c2b4810d04ee)) (q (w 0x9a437b86c704d6 0x37606e860b0be2 0x208a086c45f08f1 0x131c3da41d78006) (w 0x77c0f0849c848b 0xcec48486fc852f 0x1e7403382970cfa 0x1b5c06e833105fe))) (q (q (w 0x25dc06ec26904d6 0xbfe3d1844c84d3 0x1baa1b4c83f0391 0x11fe110822f0a5a) (w 0x1400d8201042d 0x12ce08a8086893b 0xa5424583ad0751 0x19ea1d6c5690ace)) (q (w 0x19c0a244b780da 0xe2c1b184548a57 0xaba297c2870512 0x1340cc453582ce) (w 0x213a026c4bf097a 0x5bc15745cd8442 0x8e428d822b0be3 0x9a2305c0dd04d2)))) (q (q (q (w 0x159c23f47638be2 0x11fe13580dd00fa 0x3723dac1e504d1 0x37411582390ec6) (w 0x2940b782168ec7 0x214423f80df010e 0x15a403f88dd0cba 0x147436f826900fa)) (q (w 0x1d8c28b86eb0916 0x1ba430586e501ba 0x1fe20b826b0f6a 0x1fc36e833b05b9) (w 0x9a4198845b08b2 0x1fe13587b50dd2 0x1b742e0862111c9 0x1fc29285fd1166))) (q (q (w 0x1b7c03e856705b2 0x145c375848b0a3a 0x182c37280dd0ec6 0x1fe13587b50dd2) (w 0x1d74224847f058d 0x13a432686470f46 0x74403e85690ace 0x1b8417b826b04d2)) (q (w 0x145c375848b00fe 0x1b9413480dd0ec6 0x9ac3da86e90c16 0x1fe4af814480fb) (w 0x1f603e81d904d1 0x1c7206ec8a70011 0x1f4a134c6850676 0x121a135c6170bfa))))))) (q (q (q (q (q (q (w 0xba42bc42b5856a 0xb7c25842c78006 0xb7619885ee85b3 0x225a17bc37109fd) (w 0x764138447f8852 0x117c48944ff8466 0x2bc058804e8c17 0x1f4a057c127024a)) (q (w 0x6c10e40b1879e 0x79444c4127803a 0x18860ec83b2843b 0x9dc22b81770259) (w 0x193611988e08c8f 0x1b763bf85f90641 0x1b9603e821f0d2d 0x116a375c90b0011))) (q (q (w 0x116c0d8476387d2 0xd9603c83648f6b 0x208e390815f0de1 0x17416f83e30895) (w 0x4c03e86d887c7 0x140432881b88897 0x1f40c488448ca3 0x1c0c20e83e2908b)) (q (w 0x1c3435887070cfe 0xb7c38e43e38362 0x1f413686ec909f 0x22660f282a690a3) (w 0x57c44586670419 0x199e0fb826d08be 0x125417a838312e9 0x12c428285010582)))) (q (q (q (w 0x624333847908fa 0x170c31c877108be 0x7dc10685bf1076 0x72224ac26d02be) (w 0x228c48048dd82fe 0x1bb40c486fa9147 0x5340a5867691cb 0x14c603e853091f3)) (q (w 0x14a637d85290de1 0x9bc2a7c54f09e5 0x153c138426f903a 0x1ea418e426f84de) (w 0x794137454f8376 0x17962f285aa84df 0x1ea637f815f0e91 0x10fc381833907c5))) (q (q (w 0xf8e358867f029a 0x6f40dc80330a21 0x144603e87688067 0x1f404881f50425) (w 0x11b410381588ed3 0x240624f89d8903b 0x1d122d4c3710b51 0xc7c18e829505be)) (q (w 0x242e0af87449213 0x24660de87850df6 0x1c0a48ec1df04e9 0x24a48fc07d043e) (w 0x1bca03ac5c100ea 0x1ec40a1409383ee 0x71e0e381408f63 0x56c29849218232))))) (q (q (q (q (w 0xcf40d18752924f 0x1fca3a9c4e909ca 0x19440f492f822a 0x207e033814280cb) (w 0x22b2498c6390959 0x984490493b822e 0x22460b288909243 0x1f92059c0b30b55)) (q (w 0x116c49ec457084a 0x2024a0c93511c6 0x45409e404f809e 0x56c109413d81a2) (w 0x20fc1d94945817a 0xd24471483f82ca 0x25be24d83d492af 0x23f24bac07d0ecd))) (q (q (w 0xc5211dc07d0476 0xe0c2864979883a 0x1bcc0fb87048707 0x25fe08987dc92fb) (w 0x2314400c07d1001 0x11641fa87e49313 0x7dc288498b88ae 0x17624c9c6f31323)) (q (w 0x11642af85630a82 0x174c20e82fe9337 0x1a742f9814b1312 0x96413386b71376) (w 0x1ca42b981b10e0a 0x9d437981d90e66 0x18340e642ff83b2 0x26ec0b8878d1172)))) (q (q (q (w 0xbfc13b88c108b2 0x9644c9460d83b2 0x26241b288ba9313 0x9dc3c687310ae2) (w 0x1c1446281d90e66 0x9d430682ff0856 0x10743b642ff83b2 0x764153436580fa)) (q (w 0x14fa17fc2ff0c1b 0xfe42ab8233094a 0x1da428844a58f8a 0x1f42d585c703ea) (w 0x1da628389a283eb 0x7b240ec81d1345 0x7b60c0818702ba 0x1d824c4c3d70891))) (q (q (w 0x83a3b0c07d0312 0x1f422349938442 0x116c214889a888f 0x261c109442988b2) (w 0x16d43d787ab1002 0x264c13b499d8b66 0x13bc2e781d10f56 0x209a4c9c07d047e)) (q (w 0x15ec311822508c2 0x60408885770afa 0x16405e8993030e 0x1c4c08481430282) (w 0x209e0fb86cd0e56 0x264e0fb807d1339 0x188c0c0881d11f9 0x5042be823f017a)))))) (q (q (q (q (q (w 0x444089858b0ca6 0x14442d5866f0212 0x7dc03e86cd0e26 0x754341481d82ba) (w 0x13be02c806909de 0x26760a188bf023d 0x14121eac3d50e61 0x11841c1c5010706)) (q (w 0x16042d8899f8cb2 0x61c4bf49a18af6 0x20ec28280950afa 0x15f24bfc07d0cda) (w 0x26ec34e49a38222 0xf524d5c211044e 0x11ec0e884890916 0xf560068015037a))) (q (q (w 0x6fc0e887551355 0x1f40c482430372 0x8941ea883288f7 0x83410981870302) (w 0x1b343958713047e 0x1cbc0fb815f00fa 0x16ec2e3862b08f6 0x16ac33781f50f5e)) (q (w 0x7d603e815f0cda 0x1d5434e89bf0379 0x7dc2988213044e 0x142c280422580fa) (w 0xf56311815908c2 0x24435b80ad11f9 0x5741ea857d0216 0x8fc0c38181044a)))) (q (q (q (w 0x171c0fb88010ec2 0x16ac3d7883b0b76 0x1cac38981f50cda 0x1bcc382807d0d9a) (w 0x15cc0d882ff0dbe 0x23120fac7290e66 0x8960de81d10b5e 0x200423dc2130eaa)) (q (w 0x1ebc2dd85c703ee 0x1f40af866d0b56 0x226439885750de6 0x16ec23d85108b5f) (w 0x1f42ba85ab0b8e 0x1224326447b83ee 0x2642be863f0ea6 0x117428085050a0e))) (q (q (w 0x1cc42ba86cd0e26 0x13142ff463f9132 0x6bc31f84bf0902 0x61c23d815b02ba) (w 0x1cbc11f854102fe 0x14443d7883b0c8a 0x7dc33687670ec2 0x1f42d7872d1086)) (q (w 0x14840d886f30e0a 0x1cc42ba82ff0dbe 0x7d639481f51132 0x1f40d281810371) (w 0x1f743aa81be88f7 0x16be03e85ab0b76 0x16ac2e3894d0a61 0x96403e87330ae6))))) (q (q (q (q (w 0x172c05f82288bff 0x6f400685a70066 0x884013820502be 0x171c23d85310426) (w 0x1cc42ba85ab0b76 0x7dc2ff85211132 0x1b34395871302be 0x1b7c379870500fa)) (q (w 0x96439481b105fe 0x17fc0fa402783ea 0x1c1437981b10e52 0x175c085825e8067) (w 0x160410488388217 0x25fc2308625019e 0x6ec0d283d50b3a 0x1cac38987550122))) (q (q (w 0x16ec336883b0d9a 0x1f74337875d0b56 0x97e2b9807d03ee 0x129c12f85cd0475) (w 0x15cc03e81f70fba 0x82441c80ce84bf 0x15dc0d2859b0af6 0x1d5404887850002)) (q (w 0x1b3439587131096 0x1d742d585c70b76 0x173403e85730cde 0x1f7412f872f0226) (w 0x60fb807d0ae6 0x140c312850b0b01 0xf544bf809508c2 0x24603e866d1076)))) (q (q (q (w 0x15f4048894d11f9 0x6240c3818107aa 0xcc0ae81f70002 0x1ccc2b9866d1076) (w 0x1f4366872b0e26 0xbfc36f86f30e0a 0x7d412c87290362 0x18944cf4001804e)) (q (w 0x16bc0c489a08067 0x11ec1068213040a 0x19b441d86cd0e56 0x1f42d585c70b76) (w 0x74413a40cf8aea 0x97e03e87550376 0x160412e88f50d6d 0x124a12ec6cd0e56))) (q (q (w 0x6a427384e5058a 0x42c16741a5834a 0xe0c08981a50b4e 0x81412e86350cb2) (w 0x1f7412f823b0442 0x96437986cd0e56 0x20ec44c87310a42 0x1d9c32285ab0b76)) (q (w 0x42e03e866d0126 0x15fc10280951095 0x140428184610c4a 0x61c0c089a10412) (w 0x33c0ae810b0312 0x16ac41d85c70126 0x1b3439587130cda 0x6c4379870500fa)))))))) (q (q (q (q (q (q (q (w 0x1b7c013852103ea 0x2264398857505fe 0x13d2000c7290002 0xd8422c402789a2) (w 0x2562be83d48127 0x4240a180590449 0x252422340cf80fa 0x8342e187c7019e)) (q (w 0x42e36f86f300fa 0x6960af87611039 0x61c0c080910129 0x4240e887dd0f0a) (w 0x5140a0827500b2 0x20ec2dd80bd04b2 0x19b42d588fd034a 0x1c4c3e0871b0876))) (q (q (w 0x1ccc03e86cd0e56 0x1442048c15d02be 0x25603e88fd130e 0x13bc398835309ed) (w 0x74413b817d1176 0x50402c810909e2 0x1eac10780bd028a 0x1bcc03e823f0b9e)) (q (w 0xf5405f857c834b 0x7d63d58653041e 0x444413857d127d 0x6040fa85cf1002) (w 0x2540d28189030e 0x1f4366872b0e26 0x252434e87330de6 0x42c0af815d0122)))) (q (q (q (w 0x33a048c6df0de6 0x33e37984471326 0x61c0c089a307a9 0x1ebc41d823f0312) (w 0x50405e820f0b7e 0x1b3439587130212 0x7944dd410b80fa 0x120c00f807a834b)) (q (w 0x13dc232835306c2 0x81613b817d12de 0x1e140c3818103e9 0x1a7410281d10376) (w 0x50402c8043034a 0x1eac10780bd028a 0x9042e885cf0f8e 0x57c0ae872d0216))) (q (q (w 0x1cac38980cf02b6 0x1b7c379807d0d9a 0x1ccc04885710e62 0x15c439840919292) (w 0x96445d851103ca 0x23d44a68277118a 0x884113869d0f82 0x1c14399897d0122)) (q (w 0x24600082ff0de6 0x115a085c15f1341 0x7d61fe89cb094a 0x254102c6691175) (w 0x115a04ac6f303ee 0xc52106c99b0a66 0x23f430980c307e6 0x1c6c45d819f0efe))))) (q (q (q (q (w 0x1f1435b82bb069e 0x9cc10684170856 0x1cac04a825904ea 0x1bcc0fb807d0d9a) (w 0x2560fa869d016e 0x231412c82050a21 0x25411088f504e6 0xc7204ac6f303ee)) (q (w 0x52405785030812 0x17dc2d0865300ba 0x173c38d86830a0e 0x78c47085d10ba6) (w 0xa9c24f8801004a 0x1adc46284570466 0x1cac3898267094a 0x2dc19881f70d9a))) (q (q (w 0x159437981f50d3a 0x23643e24095812a 0x25413a8273041a 0x57c0ae872d1086) (w 0x7dc29080cf02b6 0x2564a986f3016e 0x6f43c280510215 0x1c6c0a4805d0102)) (q (w 0x1a0c2c987c70ca6 0x78c2e885cf004a 0x964252880108ae 0x9cc0e886b7118a) (w 0x884111827711ea 0xcc40fa869d012a 0x24429081f7016e 0x1c1403e86cd0e56)))) (q (q (q (w 0x417f86df0de6 0x2060c4823e8003 0x1412048c1dd0f19 0x25b4267409588be) (w 0x134426a8362819f 0x67e16f88828217 0x24d4214889b1279 0xd6c44d845683bb)) (q (w 0xd7c3e2420d88b2 0x6242578784844b 0x9761af878a8477 0x97e479822b0001) (w 0x9ee13d827f0755 0x56c0d981cd0025 0x21e20d9c1d100b2 0x1dc0e7407180e2))) (q (q (w 0x1a0419b868a858b 0xf243a742ff905e 0xd6e227844d068e 0xd5e1ab84a10931) (w 0x10b414584d70ac1 0x11ee0af87de8707 0x1b1224cc3370edd 0x16a2250c15f1126)) (q (w 0x1a22252c8011042 0x13442b044af85be 0x13be426874c89cb 0x1042278c5b7037d) (w 0x26221f9c41307e6 0xe640804335866a 0xa5423e41018722 0x7dc1b885048acb)))))) (q (q (q (q (q (w 0x166e2f786f88b27 0x167608881130af9 0x432114c5c90451 0x22643a645a782be) (w 0x1d2a2dbc74b0b5f 0x1c3a2dfc70f0312 0x214422545a58b4a 0x17c413b45c3843e)) (q (w 0x172e26884ca8b93 0x175e34d83db0e4d 0x1a0a2ffc3db0e21 0x19e2312c69d029e) (w 0x18d647c868f029e 0xa9a2ffc5ff0d2d 0xcdc3ad463f83c6 0x10fc226844f0bae))) (q (q (w 0x193611587a48baf 0x196634d814b0d69 0x19a6353814b0d81 0x2e232cc659100a) (w 0x2e609781350732 0xb1a097c4d10099 0x21c429a413590c2 0xa2420346cd88c6)) (q (w 0x14d628d8534880f 0x1b7e05e828d1389 0x20aa1ddc2ad0775 0x1cb624586f38ece) (w 0x1cc23a9c48b10c5 0x1b023aac6a70796 0x1cba3adc679068e 0xf2c38243b5876a)))) (q (q (q (w 0xf2c35b475d8d2e 0x21b40cc478d8d1e 0x49e09380088333 0x5b6004816d0c39) (w 0x49a30ec65911a1 0x261400441278436 0x47a32cc04300f6 0x19640a247a58086)) (q (w 0x1c9a32cc0e70282 0x24023efc68d00ba 0x1f4120481d8a26 0x90e03e82428483) (w 0x8fa123c07d048d 0x1f43c2423f80fa 0x10f621e86c48f0b 0x25e218dc43b0635))) (q (q (w 0x7424e46c58866 0x191e1188646893b 0x8ea410c57110fd 0x15cc19a423b80fa) (w 0x4be2a0812e866b 0x14ba3a9c5710ea5 0x5540f643898712 0x7b6136847a82ab)) (q (w 0x1f72067c46b019d 0x1f448c447b80fa 0x1862ba80608a5f 0x2ca3eec4391211) (w 0x10d41ad40b380fa 0xf7621983dc86b7 0x1b7203ac28700e9 0x52405744338876))))) (q (q (q (q (w 0x10d62b485c2815f 0xcd22b4c07d1095 0x10ec4444335886e 0x20603e8080886f) (w 0xfca250c26d0941 0xac00443f38876 0x1dbc20e875a8b87 0x8ac13946dd91a2)) (q (w 0xe3a413c2630eb7 0x122c030438f821e 0x1c2c388867f03aa 0x1b7403e85350e1e) (w 0x1b7628d85de80c3 0x23d441381e300c1 0x27408f406184ee 0x5040a281030086))) (q (q (w 0x1841df85f301ae 0x18647a8827087e 0x50410b809d0401 0x5dc31a87e101ae) (w 0x9dc47a81e302de 0x1a5a030c82700c2 0x18206bc67f029e 0x25a43c240618456)) (q (w 0x1934030411f8212 0x8bc28b85c880c3 0x18641380610403 0x1cbc39881d50f09) (w 0x20ae0f18976842f 0x39c28e87cf0b1d 0x49a417c8270b1f 0x5040a280430a3a)))) (q (q (q (w 0x20bc030412781ce 0x16fc0ea868880c3 0x86c0b6482f8312 0x24a4202416d8a36) (w 0x22e41b1821b88b6 0x20e644e87049067 0x1ea425c22b0a69 0x12740a2484d8086)) (q (w 0x238c22d40e381c6 0x218e366804c893b 0x115c436c3f501b5 0x7c402d859e90ff) (w 0x1e1426485e503f6 0x218c39c81890ec2 0x19143e38821098a 0x15ac3428737042a))) (q (q (w 0x20ac29a816f0ece 0x1cd439d870700fa 0x1840d687150e7a 0x9dc0e8827304b2) (w 0x136433989ac80c3 0x116419288be8ce7 0x130c09a85590012 0x14d43dc867310c6)) (q (w 0x9dc0b782150d9a 0x9cc131819901c6 0xcec0db85248ce7 0x19cc38141b78916) (w 0x1c3c385889d036e 0x20ac38287110cfe 0x98c45c81ad0a6a 0x233435a41b784e6))))))) (q (q (q (q (q (q (w 0xb7435147858e36 0xefc1e7845b0d4a 0x514426814085bb 0x1f7c198843c9043) (w 0xefc16e845b0e92 0x17410b40ab8156 0x208405e80ab0d06 0x105c2ac88630f0a)) (q (w 0x6b433988331182 0x85429a882b04ce 0x38c45c827702de 0x1f1c2fb827304c6) (w 0x19b42b587d51012 0x1840db807d0cde 0x1f6a055c27304c6 0x191c1fd83f50f8a))) (q (q (w 0x9dc0b782150156 0x186139826300c2 0x2ae22b88771335 0x186326822b00c1) (w 0x25c13b82630be1 0x18404bc517045e 0x116c099821a80c3 0x4ce19d843c81c7)) (q (w 0x1c4a071c8b901c5 0x43c35e41b784f6 0x1c141e48706842b 0x86e1a285e2842f) (w 0xa7213dc7510e75 0xdea00bc479002e 0x75434342dd8712 0xcfc10d43458e8e)))) (q (q (q (w 0x112c2c780608437 0x18611587c3104e 0x1d3c39883c90e75 0x85e10b8710867f) (w 0x10742f587ad086d 0x43c21b4389821e 0x99c05582748a6b 0x17642b040ab8856)) (q (w 0x10ac133845904ea 0x176619b843c8b1f 0x2522f8c11b010d 0x206c446409586e2) (w 0x198e331828a8c8f 0x19d419483051129 0xa241a586628e0b 0x12c02185788697))) (q (q (w 0x1c4e22f82d88af3 0x22ec001895f10b1 0x1e1407481448f0b 0x1f6e21d87208f5b) (w 0x1eb43efc0051169 0x3a63c280e90a3a 0xcb23c2c43b0e49 0x1f1422a432d808e)) (q (w 0x15e40a144558362 0x19ca2bcc06f01d2 0x1e43af88b90456 0x19ce0d8895f028a) (w 0x15e407487cf0011 0x1eb428b86728f5b 0x2942a945178af2 0x39c0748009010e))))) (q (q (q (q (w 0x1bc0a240a58a2e 0x29628b80e7014a 0x223432380a7010d 0x29445d851d01ce) (w 0xf9c331408781d2 0x145e1a980a587c2 0xae41a583d10e09 0xd4c074878f018a)) (q (w 0x6c215cc0870362 0x145c22a455388b2 0x39c44781b106a6 0x21c15c851d0362) (w 0x1c0a22ac8bb0573 0xc3444b45178876 0x6c404385530f6a 0x39c450430d88aa))) (q (q (w 0xc341ae8359056e 0x21c15c84550a3a 0x38a043c0e90362 0xa7a15cc1b10ebe) (w 0x177c15c429f80de 0x5b215cc0870a36 0x34c195806f045e 0x116c22c82b907f2)) (q (w 0x34e45d81b1010e 0x229a117c43b0d01 0x514021800902ce 0x34c07380e90282) (w 0x22069c0870a36 0x5140b3c0a70086 0xc244d642b98282 0x115c186c3e9112e)))) (q (q (q (w 0x10c0b480dc8657 0x1f940a081450cb2 0x34c07481b107c2 0x376043851b01ce) (w 0x3741dc80e90571 0x22ec07380870a36 0x50c08e884a81bb 0x39e06e808700de)) (q (w 0x5f40a28327132d 0x146c073816d12be 0x34c06e808712ca 0x2f41108568810f) (w 0x37623281ea81a7 0x18a073c5190bbd 0x1f142a9406381ca 0x3940a040e98362))) (q (q (w 0x5b621d872282d3 0x50215cc0d90a55 0xf3c34d43278b0a 0x10ee0e2800887f3) (w 0x2415580e5076d 0x22ec1f3828706f6 0xf9c22d42ab8362 0x6c407488bb06f7)) (q (w 0x3a41bd81b088ab 0x46c13181c686f7 0x38c14f85450012 0x1e2c1bd800100ea) (w 0x10e407480870362 0x15c045407588aa 0x116c1f4820480af 0x6c203ac0750362)))))) (q (q (q (q (q (w 0x3a644f808b8f8a 0x40a0e3c0751176 0xc9c1db410382f6 0x81603a81b108a6) (w 0x22c214fc06d0a8d 0xa7c06c86310952 0x81405e80e10556 0xd7c1648785045e)) (q (w 0x14643ed808b06ba 0x5b445d8831038e 0x1d40d88087115e 0x22c28a80e88117) (w 0x6c2045c8bb00ea 0x59a074c8bb1362 0x26cc3ca81410fbe 0x5e41d941c781b2))) (q (q (w 0x2084021819d0736 0xebc15981450282 0x1b7c282419d9236 0x189c32785691226) (w 0x122c22f85250fa2 0x145c0fb819d0fb6 0xf8418687e50a86 0x89c2328457077e)) (q (w 0x22bc45d80750662 0x3a43c28831010e 0x3a60d8816d0116 0x3a445883eb08ad) (w 0x3a604588bb0362 0xcaa0b6c82d1175 0x1d40d880e90ada 0x115a074c08b1176)))) (q (q (q (w 0x22ec0d880e907d2 0x1edc0d8408b8116 0x6c2074c08b00ea 0x22c22b80750c3e) (w 0x1ee2074c0e90362 0x20cec9170726 0x10e404380e90fde 0x8be3e5814281d3)) (q (w 0xa7e03c85230285 0xa7c0a188bf10a5 0x225c3dc42ab80f2 0x17043e2819c8567) (w 0xd4c1a480e90ada 0x1d40d8808b069e 0x22fc07581448117 0x676430814281d3))) (q (q (w 0x39442c435d90ba 0xe6e140892a86f7 0x15040d8832b00e9 0xd740b6432b8116) (w 0x1f1446b82c9040a 0x1d40d8832b0ade 0x5b645d808b0a82 0x8162b487fd1001)) (q (w 0x1d4195c3490565 0x258a1aec1b102da 0x6c40b68075069e 0xebc1c9887c875f) (w 0xd7400085c10f8a 0x22c2a080870872 0x1d40d8816d069e 0x13c2043c76700eb))))) (q (q (q (q (w 0xafa045c07502be 0xd7c22d416d8466 0xafe26883328363 0x1c92199c2851295) (w 0x1d2a1aec7270ae2 0x1c9a1afc74d0ae2 0x1ce21d7c71d0ae6 0x112c0c484ef0ae6)) (q (w 0x1d1a1d9c0750472 0x1a3221cc7490ae2 0x1f1222ac5710676 0x57c33e44a987ce) (w 0x57c37e44f18d0e 0x1d446945178e8e 0xb7c3df840e8a47 0x11fc3b2454780ea))) (q (q (w 0x1d41d2455386f2 0x114603a8450874b 0x104a226c0750899 0x1d4208441380ea) (w 0x103e03a840e8823 0x1122227c075089d 0x1d41d4444980ea 0xeae03a83aa8753)) (q (w 0x10521d3c075074d 0x1d418e441580ea 0xc7e03a831e863b 0x2342190c0750641) (w 0x1d447e457980ea 0x189e03a88fe8c3f 0x16aa318c0750ed5 0x1d433745ab80ea)))) (q (q (q (w 0x193e03a866c8c8f 0x15aa32cc0750efd 0x1d432d456b80ea 0x19b603a89468cb7) (w 0x21ca23dc07508f5 0x1d44ba466f80ea 0x4e03a80128ce7 0x1dba083c075020d)) (q (w 0x1d418a468180ea 0x1b7e03a8772862b 0x1db23afc0751399 0x1d43ba476780ea) (w 0x14a603a85288ed7 0x112a2a7c0750a9d 0x1d4288444b80ea 0x1d8603a87608a23))) (q (q (w 0x17921b2c07506c9 0x1d40f645e580ea 0x128603a84a083db 0x2ca0d9c0750365) (w 0x1d42eb40b380ea 0x1db603a89908baf 0x1bca396c0750e59 0x1d430e46f380ea)) (q (w 0x6de03a81b68c3b 0x1262030c07500c1 0x184c32c407580ea 0x240c182895c8933) (w 0xea227ac35309ea 0x16241d3476f8c0a 0x1f7439745898ace 0x57c09b477385be))))))))) (q (q (q (q (q (q (q (q (w 0x1dd600d87de826f 0x153a3bfc28d063d 0x139a2a7c2df0312 0x185c322844f05fa) (w 0x2642ee42fd867a 0x156427c40998702 0x4742a28196867b 0xe060c4847a832f)) (q (w 0x64a3bfc77f076d 0xdc429141938a8a 0xa241ac86628a8b 0xdc420a4663850a) (w 0x125c28989c28f0b 0xbae18182ea892f 0x19d23c5c41708ad 0x72400942a5854a))) (q (q (w 0xa4e149870e8f1f 0x4a3d6c1f70e1d 0x7dc32847b5839e 0x2c2328c56702be) (w 0x68c12147bf8fc6 0x109c02041a98352 0x16260fb85888083 0x11622a3c3710a8d)) (q (w 0x10ac22b47cf8fca 0x1f6e1b883aa8fa3 0x14da3eec1b112c5 0x1e9c4b142cd859a) (w 0x1e9e01885768a6f 0x4a3efc46311f5 0x88411c849502ea 0x1c2c0f686ec8ffb)))) (q (q (q (w 0x1344218481b8a5e 0x12f418089228863 0x13a404386448603 0x41e1b881069063) (w 0xc72425c6050755 0x16b432747738ee6 0x21362fb856a8b5b 0x13ca3e4c1e10f91)) (q (w 0x21860f2827702fa 0x97c0f1826304e9 0x16f62de856a84bf 0x53435b813d0f61) (w 0x97c39486250d06 0x4130824e8f63 0x2402180450fb2 0x53435b892f0f62))) (q (q (w 0x97c39486250d06 0x1f840948982849f 0x51408c80190002 0x1adc12780d50282) (w 0x1a0c394814d0c4a 0x99c35b401984be 0x1a0c408869d0292 0x9dc0bb801904be)) (q (w 0x200cc75b0456 0x6600c8001843e 0x4a6082837910fd 0x15aa127c49b09ed) (w 0x21c30b425f8c72 0x113e1a3844e84c3 0x9764c5825d0f89 0x104a27bc33708a1))))) (q (q (q (q (w 0x5ac1624625883a 0x1a0e03381cc858b 0x16f234ec2270c61 0x190c12845bd85be) (w 0xb7c20a425184a6 0x94e37886fb06e2 0x163c133842b09c9 0x79413a44e58ada)) (q (w 0x1bfc2b886fd0c87 0x8741ac87de8d6f 0x15b4268802712de 0x218437e421d8dfa) (w 0x112a268c6ff0ae2 0xb7c087884511ee 0x1bec37684e50d5e 0x98c12c86f1098a))) (q (q (w 0x1bf440781e5043a 0x1adc37f84d10ae2 0x225c12784f489cb 0x13943e68353102e) (w 0x87426884d70ab2 0x15c437e86b703ca 0x1bb210ec6ff101e 0x139603e84d1843e)) (q (w 0x6f40df882f0b49 0xf041e385e689eb 0x93405986ec8783 0x936084825902fe) (w 0x1bfa2f7c84d0bdd 0x1bf235bc6f90a26 0x15e2394c21d1132 0x1d6e03e8869043a)))) (q (q (q (w 0x9ae1e5826b08a1 0x1fe210cc2190905 0x1e40a287b183b2 0x1f6603c88788f9b) (w 0x1e6a155c7cd0555 0x1e445e47df917a 0xaac3ec81950012 0xaae03c81430f9a)) (q (w 0x1522312c10f0c49 0x15260a287b1117e 0x9d413b824d1031 0xa9c10e424d83b2) (w 0x230408589ac8f9b 0xc5420b845708b2 0x42e1b8856d04a6 0x9360ec87cd0499))) (q (q (w 0x1bfc085880b0161 0x1dbc32c410b821e 0x2f4085476f852a 0x17e4294410b8282) (w 0x16f426286590f7a 0x64c0bf81c10df6 0x87408586ed04ae 0x1abc15586f10ada)) (q (w 0x1394033867d00b2 0x432f86950a1e 0x24126814101c2 0x42e2a4807300da) (w 0x196421e82970f99 0x139430186050bee 0xa543ed82ab0de2 0x408585130df2)))))) (q (q (q (q (q (w 0x1bc40a080bd01c2 0x1b400480590556 0x42e126854900e6 0xc2c09841938856) (w 0x26c0c9849108b2 0x207c0a080730012 0x26e08581430fe2 0xeac05882950d6d)) (q (w 0x253c10e419386e2 0x162c12182590c8e 0x5fc0c986070faa 0x3940108001039e) (w 0x1ddc0a28695017a 0x26c08487b300e6 0x139415586f10dda 0x15b408589210216))) (q (q (w 0x1f340f086fc8043 0x196401086f50aea 0x1a540c9860509ca 0x1ca204dc2ab0de2) (w 0x10742a2410b8aea 0x64e08487b30d5e 0x64c3f8865f0281 0x8437a810b0eee)) (q (w 0x1cc0c941c189ca 0x26c05e81450282 0x8437a810b0382 0x5341b2409b89ca) (w 0x1abc1c6867d0dda 0x1ecc0a2852b0ff6 0x6b43cc80d90eee 0x401086f50216)))) (q (q (q (w 0x52c20e875a8217 0x1bd4085869508e2 0x3843d040218042 0x1bb2085c1430282) (w 0x1ecc3fd86af0042 0x26c00081ad0216 0x42e03985d48043 0x8604d80010042)) (q (w 0x1cc430787d50751 0xc5c3e283e70826 0xefc1fb87250632 0x116c05e8109082e) (w 0xcc40a2814308b2 0x10ac22c409b80b2 0x706254845a8327 0x8ec3a5424d88b2))) (q (q (w 0x664366810f097e 0x98c2ac81d10e1e 0x9cc13b82590aa2 0x229422c86e90456) (w 0x22a4131829284af 0x95c37e8227018e 0x1d3c21388e30d4e 0x64c20b86c1016e)) (q (w 0x934398845908b6 0x26e39d809b0662 0x12c20c9c2f5019d 0x24342d5425784be) (w 0xa4e0fb847a84bf 0xa5e33b82270d19 0x1c1c34b80c704d5 0xc5e231812e84d7))))) (q (q (q (q (w 0x22a21d5c5190775 0xfec07d43bb84ca 0x25438d447187ea 0x1cda23dc7230e42) (w 0xa543ed44919026 0x170401288c68a93 0x16f63aa873a804b 0x1f4a307c6050fa5)) (q (w 0x9a439d465f8b7a 0x1ab437042ff85fe 0x1ade0ef82768d5b 0x13bc1d985730e0d) (w 0xebe44c83ae8767 0xea2366c33b063d 0x1f7a1e5c3cb018e 0xaac48f46e980f2))) (q (q (w 0xaac10f86d88557 0x10d2155c07d04da 0x18236cc56700c2 0xaae15584e50ace) (w 0xabc438804d0ce9 0x1f142a885590596 0x1ee42e08459084e 0xc9403f404d84e6)) (q (w 0xe4448b81350986 0x21dc0cc804d1252 0x1ee445288b90cd6 0x15b428e851b10e2) (w 0x172440687c10456 0x184115820106ba 0x3143e2404d8c9a 0x1fe1a987b908b2)))) (q (q (q (w 0x1d1a026c8270099 0x113204ac74b012a 0x144c44840c58792 0xabe1e4874c8403) (w 0x1dea192c54310f9 0x15d4227435384da 0x13de2ba84f6889f 0xaaa17ec57505f9)) (q (w 0x150447d43ad875a 0x147603e854e8a37 0x262238c3fd08e1 0x1f43fe409984fe) (w 0x17260d686d88a9f 0x22a335c5710e59 0x15d403a408b84da 0x10c62a0843080eb))) (q (q (w 0x1ae2186c4530619 0x193440646d9821e 0x128c27c471b80c2 0x26e22a809a8947) (w 0x1a2a22ac5710d51 0x4a394c68d0ae2 0x1934394805d114a 0x18402685671056)) (q (w 0x2e601e80b88e5b 0x1d5636185710d81 0x1c423adc0ab0e35 0x2ba3bdc70f0ae2) (w 0x16ec2d181bd02c2 0x10f446085fb082e 0x204439988330d52 0x1ca42b38313024e))))))) (q (q (q (q (q (q (w 0x9643ad8755021e 0x1b7421c817704e6 0x26c3bd851d06be 0x74438d843f1056) (w 0x134396822b04ee 0x193441388a50896 0x1d0c36a871900c2 0xea2399c0610ae2)) (q (w 0x1f54092808301de 0x17d420b85970b46 0x23041e781490bf6 0x20cc3538295087a) (w 0x1d3c09388110e62 0xd7c36e84390e66 0x9640e881770a3a 0x229413982770896))) (q (q (w 0x1ca439683130456 0x1c6c21f882b0136 0x1d6c3aa810f009a 0x193441380610ef6) (w 0x2134099404d812e 0x134c180889480c3 0x158444282708107 0x20e041851a812f)) (q (w 0x9a204dc2610bad 0xe92077c31d0dc6 0x57c3da4125852a 0xb40c7412782b6) (w 0x4ce0268000805b 0xe9c37c80c70d45 0xcdc387418f824a 0x170419687ba8457)))) (q (q (q (w 0x98615688d50716 0x1f12134c3710cb5 0x10ac11888e3005a 0x1282016c4270846) (w 0x1d32196c05d03aa 0x123436a8719048a 0x13a427384690916 0xe2e24c8436848b)) (q (w 0x182a24cc2df0639 0x11c17544a1852a 0x134e0c480b285d7 0x16a2127c1e5049d) (w 0x20ec3d7880110ca 0x165e13388a88a37 0xdf22d1c8cb01f5 0x25439845d78146))) (q (q (w 0x17d644b8764812b 0xc5200bc01708ed 0xc561b887d31016 0xbc617882fb0955) (w 0xbee386845f0e15 0x1a0225cc4b90df5 0x6241a945fb8792 0x15b446b84c28c17)) (q (w 0x19361bc84588987 0xb6401b82990bb9 0xbc415e837706da 0x237c22f84370642) (w 0x18e42fb82df0932 0xa6632c86130ad6 0x2ca16cc0590f29 0x1a02059c51102aa))))) (q (q (q (q (w 0x1caa178c339029e 0xbde236846705ee 0x16da1b6c605074d 0x5f424043778ae6) (w 0x196e405841088cf 0x1b5622c895708ad 0x12622c4c3710b11 0x1e0c27246dd80ba)) (q (w 0x192c08b88548dc7 0x1c72325c9b50c02 0x9da1c5c7390716 0x43c361471b82ea) (w 0x1cb62a187f68e57 0x2cc399c5cd0c3d 0x16ec0dd81bd02aa 0x2cc10841558b56))) (q (q (w 0x9d413b82590442 0x16ac2e3815503a2 0xa541e483a88167 0xcbc25d821882ab) (w 0x1dc158816b058a 0x866113821080ef 0xda215fc2bf0861 0xafc01342c582e6)) (q (w 0xafe1a48322804f 0xd8c13088a30dd5 0x98644b882508ae 0x104191c3d10a6d) (w 0x15ba020c54113a2 0x2e40a143a98a3e 0x7cc1b785048173 0x18ec31e85770bc2)))) (q (q (q (w 0x69c27084cf019e 0x179416080350022 0x16ac2dd810d037e 0x193c41d856b0ee2) (w 0xd622f825705ea 0xfa41f083e701f5 0x1dc42f48912819f 0x170415585710ad6)) (q (w 0xfa435483e10d36 0x7440d7878e83e7 0x68c0ad82bd048a 0x11e448984ab02fe) (w 0x1dc431c801704ae 0x142c28482d70c8a 0x1dac0f980870ad6 0xd2c35385710916))) (q (q (w 0xe7435086a308be 0xfa435483e7077e 0x1a6c155889705de 0x33c34d80dd0d4a) (w 0x1f42a186968347 0x17dc18d41af8f22 0xcec48d856b051a 0x26c435341f38ae2)) (q (w 0x233c33b846503e6 0x1a941f486a9112e 0x33c0d785190346 0x7ca0d7c3e70f8a) (w 0xc3422c41f388ca 0x9161f387c50a86 0x160426481850959 0x18e448982910bce)))))) (q (q (q (q (q (w 0x15ac31582070a12 0x1f432386f30ed6 0x122c22f82450d2e 0x1a6434886a70ae2) (w 0x225c17783bf0d42 0x1a8c0d180cf0d4a 0x33e1f486a9035e 0xf8406788ab0149)) (q (w 0x33e16b84c2814b 0x5b20d1c0a50a6d 0xd8a0d7c515014a 0x9161838515113e) (w 0xd3c1a4835504c1 0x258a130c5190346 0x1212143c0a5050e 0xb241688787128a))) (q (q (w 0x22dc1b142918a32 0x171c14387e50522 0x1b9405281f70b56 0x1aa42b8821f0d2e) (w 0x9840268695035e 0x4a130c1a30d4e 0x75411f817111ba 0x9d413b867704b2)) (q (w 0x162c0fb82870fca 0x13434a86e50b56 0x19cc32284e903a2 0xcc4245821f0d2e) (w 0x1aa42b882610d46 0x116c0d186a7035e 0x106c3f640a5814a 0x26d400441a38832)))) (q (q (q (w 0x986031893b035f 0x15d435488990d4d 0x1ccc3b642878ae6 0x134372869503ee) (w 0x42408e80bd0d2e 0x2402f8143028a 0xa46031869f050e 0x1a544ca82590ed9)) (q (w 0x1dfa17ac10f009a 0x196430e85f9077e 0x1a6c17a86a7066e 0x50402c8069014e) (w 0x7140708697028a 0x1b94347841d0522 0x137a148c69f050e 0x15d437a42f584c6))) (q (q (w 0xa1c34f43498dfa 0x1a341ad873c850f 0x144c240434f901a 0x1cec196871c86ab) (w 0x1b8439b86f50d0a 0x31c37e435b85fe 0x1df41ee436f8d4e 0xef21eec73b06de)) (q (w 0xecc44c85bf0aea 0x15d41bb43b38896 0xef629085b686ef 0x10c629b84a91361) (w 0x10c400080c70b11 0xddc39c8537077e 0x11e602686fb044e 0x41429b87c510d9))))) (q (q (q (q (w 0xef427784790d4a 0xddc39c81ad0e1a 0x2542082c21f0e96 0x13423cc54304c6) (w 0x12141f487d68977 0x84a267c513103a 0x7dc2b3853101ea 0x16d42dc85950f56)) (q (w 0x133c3a2852f02be 0x5bc0bc868900ba 0x1bec41a827703c6 0xcc40148723009a) (w 0x1ce426d835f016e 0x1c34352823306ee 0x136c1af817f0976 0x136c1af81f5020a))) (q (q (w 0x3d61bb8739020a 0x1262082c1ad0765 0x1a5c02e80c70f7e 0xcc41b083f50cfe) (w 0x1c0c29b845901b6 0x134218800100fe 0x184400d807a86bf 0x6e02681410286)) (q (w 0x2084075c09f01d5 0x6e026801b03ae 0x6c4ca81e90679 0x1f1422988e305a6) (w 0x14dc1af84270856 0x13bc3bd807f0862 0x62402688e5035a 0x151c00042d381ea)))) (q (q (q (w 0xb2433f861500ba 0x108c3e284530fca 0x1f4a19ec331082e 0x1a5c06384990fc6) (w 0xfa41fe805d0002 0x83422b867f077e 0x2dc3818331067a 0x13447282d30052)) (q (w 0x13423c80f50312 0x11e408240f582fe 0x3d60bf804d01ea 0x13437e85710dfd) (w 0xb4e1bb8738820b 0xcf61a987590b4d 0x11f428a83a30001 0xcf424485390a0a))) (q (q (w 0x16cc41d804d08be 0x16d43d582130c56 0xd7e0af856706a6 0x66a0c5c5150315) (w 0x150c4a881ff000e 0x6b402681fd009a 0x7fc12480a08337 0x2860cd804d03fa)) (q (w 0x66e38385730e21 0x1eac1a9895b0a61 0x8fc2e885cf0f8e 0xea20fec15f03ee) (w 0xa9415182a10a9a 0x1f1444c804d0cea 0xc543814249884e 0x12a4000821f018e)))))))) (q (q (q (q (q (q (q (w 0x1ad434d8537077e 0x13424e82490de2 0x201c2158427082e 0x87c471801a8493) (w 0xd842c784310a6e 0x9bc03f845906b2 0x6a150c249035a 0xfd41c984eb1222)) (q (w 0x14dc22c80db043e 0x9240d680930862 0x8fa124c07f0542 0xa860fb810d0c52) (w 0x2054316819b04b2 0x5f424d888704e2 0x13444c880f0912 0x199c0cd417d83ca))) (q (q (w 0x203c16982630547 0x1314124804d1132 0xa9412882a2854b 0x89c05081ad102a) (w 0x13440789bb050e 0x5f427984c504de 0x3d416988990ae6 0x66a151c1e50492)) (q (w 0x87c2f980c70b12 0x15bc15185190002 0x15cc113817d04de 0x13440782d301ea) (w 0x22640f289bb050e 0x1624421417d8492 0x183c2e942a388de 0x8841388259047e)))) (q (q (q (w 0x31c0cd81f70546 0x1a4c421821f0be6 0x126c13784650ade 0x2264026880f08de) (w 0xa8e0f289bb050e 0x174427986390969 0x964150823f0912 0x117c0fb854f04e2)) (q (w 0x203c16981e509b6 0x22643a18719009a 0x150c131825084e3 0x1ea4138819b04a3) (w 0x1340be82a3102a 0xebc05080f5035a 0x203a0bec8990492 0x132c40a804d03fa))) (q (q (w 0x190c131819b04b2 0x67a124c89901ea 0x7dc11f85d10c72 0x203c12c82630336) (w 0x131413a804d1132 0x5f407a81e50492 0x22ac251419b85a6 0x66c21185590f8a)) (q (w 0x26c400d419f83ca 0x6b40f280931376 0x98c0cd817d0626 0x79413a819f04ce) (w 0x1c3c2ba87068127 0x1b042ba86b882fb 0x884283835e8337 0x9f426e84950ca2))))) (q (q (q (q (w 0x11a431b84b1095a 0xd4c22f833d0b66 0x1d1a0cfc1f70a42 0xd52124c7370aea) (w 0x894106416f82de 0x17428e420d816e 0xa405b86f10662 0x1bb4106867d03aa)) (q (w 0x1341a486fb0dfa 0x89645482630126 0x115c1fe83e90035 0x6c11a853e84e3) (w 0x1f14122845305a2 0x99c13182710aae 0x24c0d68029016e 0x152c29c401b9152))) (q (q (w 0x2fc02d82ce84e3 0x14040e98223001a 0x6e42988213037e 0xd5429c815b0a0e) (w 0x3d42b38513093e 0x64a006c23303ee 0x12c425681d30446 0x92422f819f092a)) (q (w 0x1d0438b868b001a 0x148404980f50da6 0x34124405b85a6 0x15d43a88685033e) (w 0x24c07a81ad00b6 0x26fc0cf400d85a6 0xb4c04980f50492 0x127c0b789ba80b7)))) (q (q (q (w 0x194c006828700b6 0x173c3e386390f56 0x5f40fb823f0ba2 0x24c07a84650036) (w 0x894454826304b2 0x1f041ae400d8c7e 0x120c240805d0046 0x10e40f181790e52)) (q (w 0x8840ad815f04ee 0x173c3d585690426 0x51408480bd048e 0x159c02c88bf0286) (w 0x7dc23280f5009a 0x6b405082510ef6 0x24c006880d020a 0x31c22a836e8037))) (q (q (w 0x119c2b485190002 0x10e44dd82770442 0x6ec0ad815f03a2 0x173c3e387ab037e) (w 0x3d402685670ba2 0x9443bd8465020a 0x24c00681ad0142 0x43c123401b8036)) (q (w 0x7dc07a87550036 0x6b405082510ef6 0x2ac049800d020a 0x36049800d101a) (w 0x1564454401b8a82 0x135444d84570047 0x118c05b80290602 0x6e00689d10036)))))) (q (q (q (q (q (w 0x16e12d81f10481 0x146a049c5710d4d 0x24c35440a1882e 0x131446180fa8127) (w 0x105c0d588c108ae 0x1604057818100a2 0x88c11380330e86 0x5440ae81b7041e)) (q (w 0x168430287ab0ca6 0x174c2e780c70ffe 0x200400081f70ba2 0x78c394810f01ce) (w 0x129c026856703a2 0x87c3bd846f0a82 0x1d5412c81050126 0x172c00d88a904ce))) (q (q (w 0x8841024033801a 0x31c0828277021e 0x1dec02680e70002 0x9640828093043e) (w 0xcc45482670eaa 0xce00685cb0036 0x41401981370871 0x98c3bd810f04b2)) (q (w 0x6c2cb87551152 0x8843e3883680a3 0x7dc40084470ba2 0x14405e814500b2) (w 0x964131877b021e 0x10e40af85671152 0x165c3aa81050066 0x98c18b401b8036)))) (q (q (q (w 0xcc00d81e5004e 0x115a00dc00d035a 0x6c019c02d08e2 0x164c000401b801a) (w 0x14542ef800c80a3 0x54c0c082288127 0x7f4063846d040e 0x9643ff8447094a)) (q (w 0x23d40cd8273021e 0x7dc000852102be 0x24c10f817d0466 0x13400d88990692) (w 0x24c4e882488127 0x24e00d8899001a 0x24c40685cb0019 0x79401340af8036))) (q (q (w 0x3400d8093101a 0x9c131812e804f 0x24c406800d035a 0x3605784630036) (w 0x159c00684df0025 0xfa43e980008037 0x1e41754027877e 0x24e2b3800d0026)) (q (w 0x117446b865300a1 0x24c12184bd0b9e 0x206408781cd02fe 0x99c12c875502e2) (w 0x150400d855904ee 0x3400985df043a 0x14602682a70ace 0x159c00680910025))))) (q (q (q (q (w 0x1dea048c01b04c6 0x6c131809100a2 0x2032028c2a704ee 0x34009826311ee) (w 0xc8a048c01b0ace 0x2be04880938cc6 0x73403c80670b45 0x9dc460845902e2)) (q (w 0x4c0288091015e 0x7641538567001a 0x1462b3800d0026 0x159c00681d90025) (w 0x2be2b682708123 0x14400d82630e35 0x2442b3800d0026 0x6e19d832c801b))) (q (q (w 0x146006855d0e99 0x1962048c3bf074d 0x3441840f5801a 0x4de4b8831c820b) (w 0xa4c0fb81b504bd 0x208a0b7c00d04da 0x5ba0bec4f100ba 0x50c0a28109017a)) (q (w 0x34228419380b2 0x67e006844c8337 0x139a0d5c00d0a59 0x3427141b5801a) (w 0x6e60068448836f 0x15e20e9c00d09d1 0x3430f41fd801a 0x81e0068626840b)))) (q (q (q (w 0x18c2043c00d010d 0x342d5420f801a 0x88e0068646843b 0x15aa112c00d0c9d) (w 0x3446f4229801a 0x94600687888493 0x1a0212dc00d0ce5 0x3436f425f801a)) (q (w 0x9c6006875e84db 0x1d9a13ec00d0db5 0x342884287801a 0xa8e00684328543) (w 0xd92152c00d0ec1 0x342f242cf801a 0x7b600681ec85a3 0xe3a169c00d0ed9))) (q (q (w 0x3437942eb801a 0xc8e006861c863b 0x148a045c00d0115 0x342a2432d801a) (w 0xd26006881a867b 0x9aa149c00d0525 0x343b7426b801a 0x95e006825686b3)) (q (w 0x3121aec00d0bdd 0x342d640c5801a 0x186006806086bf 0xe0204dc00d0135) (w 0x3434e4361801a 0x9a6006826886cb 0x134a04bc00d012d 0x341c54377801a))))))) (q (q (q (q (w 0xa6600682988703 0xbc2059c00d0165 0x342fd42f1801a 0xd600680348717) (w 0x88a006c00d07b9 0x5fc149438f8f56 0xea620e873c8747 0x42c0a1806d0875)) (q (w 0x46c0858852875f 0xe3c10943af875e 0x1b40ca8878871f 0x504084829280db) (w 0xece08483a2832b 0x24c21eec1f70409 0x1afa1fac22908be 0x16ec10e443391ea))) (q (q (w 0x1c34136870a8873 0x204104835e8877 0x111e10e858b03e2 0x11262a0854306d1) (w 0x1122226c48b0219 0x5e4162444983a2 0x1c2c2d386ec858b 0x105c0fe44518e1a)) (q (w 0x9dc0bc80ae88a7 0x1e7c0fe40af84e6 0x1d438141798e0e 0xd8222ac70f0e0e) (w 0x16141db446783ee 0x1ec0d8833288db 0x7c02187b3056e 0xee40108519028a)))) (q (q (q (w 0x18c33e42b7876e 0x139419982f10f66 0x52c0fe43338dea 0xfbc199869488f3) (w 0x1bea199c3bf07ce 0x1bf421b867d1352 0x7f44028613029a 0x1bc408486f501ea)) (q (w 0x1abc3ab83bf082e 0x1e8c19a83f287cf 0x19f219ac0f50c26 0x1a543ba808d05e2) (w 0xcd437f83f10a2a 0x1bd41f387b30016 0x1bdc145830f084e 0x1bc408484e50d8e))) (q (q (w 0xe443ab83bf082e 0xadc1998585056e 0x2005c5850de2 0x424272800b067a) (w 0x3f413b400b882e 0x1bf434a867d03d2 0x7f4402814b029a 0xe5a046c3bf09ca)) (q (w 0x1bd421384a911c6 0x1bc4005809f011a 0xfda005c4170d5e 0x13ec3b5408d8276) (w 0xd2c37e832d1226 0x105c14682cb0516 0x18ac37f8391077e 0x7ec6f90446))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(5,547235089190748503103195275318),(6,4868332957025881613335841863295008),(9,11677450286),(11,59485062437019639940397353020015870024),(12,14362001441),(13,34155954825249060334985233),(16,135801901277238),(17,1941725),(18,1121531562246676687),(19,12618694466434170798102),(20,16711950543),(21,101165539991687),(22,15101304985),(23,7504788689187307978678088982134850),(25,15772426393),(26,148380892491308591964679094607644648063010),(32,132506923622625),(38,183),(39,24846642980786600741089404717030222049638011224070),(40,74962034432809445953617934),(43,62871669594184056575180936),(45,1414162722144362522),(48,34155954825249060804501518),(49,14429593735),(50,1040445877024596103),(54,15772016779),(56,113811198918795),(58,4169401058206027333664),(59,1058472919918043271),(62,516155),(63,16175079631),(64,11585037196439035723823),(65,1126032413766205646),(67,3383358),(69,463901001343385614),(70,8154438276061863305367),(72,1540350375411466262),(73,16175161569),(74,111834493805477350249201714),(75,111230399767478023312253008),(76,2028471242300489109506482273075206),(77,614090802635468652944632037408),(80,126039740485744544300064794),(82,123709487775768),(84,1433753),(85,16644841629),(86,1286201),(87,16846364856),(88,1540297598852866070),(89,2028404387190879880142281521676302),(90,188022394642502),(91,16711950544),(92,6936682921528885657739),(93,534855083633868990706883903631),(98,12987052816778924843040),(103,1112518315006574667),(105,1396217599444344887),(107,6862873421734660751393),(109,132506252443860),(110,128658364358863),(113,74962034905761082764812440),(115,15772475607),(116,963870386017124486),(117,7896026203902222459014),(119,827011653689239581708784320526),(122,3506238),(125,1117021915305377992),(126,41210733370776321171916064775947599898),(128,995412625906122888),(129,972861642219094153),(130,508963937866727472),(131,103375185313602399407554632),(133,14429839495),(134,1612347497450889254),(143,11142315338119512449051),(146,12618036865563303231567),(147,6272532552837344190503),(148,132506251927705),(149,14832328853),(150,995414277253963912),(151,1085496717980680366),(153,1753174),(154,75566534731581140380541067),(155,55497297280407560090479289735984594958),(156,8117522258917835604108),(158,86321931640974),(163,113811198787734),(170,103367622153040725921095702),(172,1819509228529090594),(179,116008879775878),(180,14429667463),(182,16712122584),(183,2176963524517500731407),(186,128655344214191),(188,67706708789824578279391264),(190,69520835506133846053937167),(193,264949393987766175309473398790),(197,16711950551),(198,114363102011463),(199,846820506821127387566534443087),(200,9224214310052397531275),(201,32439284391951),(202,82467331956778),(203,129205167079563),(204,12483674283),(205,1585320401054597152),(206,1126029114626752651),(207,1585320401323098144),(209,14315123814493904764994),(210,1974425),(212,1414190210337841178),(213,1693419987324829752),(215,118208037208198),(216,123709555286161),(217,34088149114895),(218,1657386792527724592),(219,1657386792527921232),(220,1585320401323098192),(224,123709890945232),(225,14429839423),(226,14429937811),(227,135254427492505),(233,1657386792259289136),(235,102265051635847),(238,136904298438801),(245,127008761372879),(246,463901001410535438),(249,4990052188256627186035936224329745),(250,16711950489),(254,436899747295903776),(256,136904701657263),(257,13726043988679308509266),(258,279253966913945622),(259,4464503913093844582425),(262,16711950481),(263,544999332492329016),(266,1035913683047768091),(267,9150593984536695742522),(268,93696215411453014768295958),(269,122407908650548009959440401),(270,3539006),(271,187),(273,3440702),(274,3407934),(276,3473470),(277,8855274878243026100282),(278,27808503850348464511860761),(279,113809789436038),(283,136905708413144),(285,32340979549718945017839630),(287,1414163272303001642),(288,1414163272303001626),(289,1414163272302936090),(290,75264487703579775886540944),(291,1414162721943142426),(292,481935743167094846),(293,8855364996965891448886),(294,15101255888),(295,16175128784),(296,463919145969901630),(297,104580717400733504317603866),(298,6715263390865646919705),(299,481939041164967978),(301,3383355),(302,15100747921),(303,436897547735777312),(304,14429692049),(308,544999332425162777),(309,554653358258664498971074289696),(310,481941789675601958),(311,16846299368),(312,63778251751486),(316,1540263),(317,8855446057364291846193),(318,13577312602188029493265),(321,14794739153262386675778),(323,436899746759032864),(328,8265109704713872482328),(329,32439284351002),(331,9150269686871960772624),(332,2170472873465361570794935639359502),(334,247614002861602096447494873094),(335,128656753508527),(336,32989308665882),(337,355825057190625294),(338,481918149437308975),(339,2039984),(340,1040449725651321031),(341,639039),(343,9150638961153368858711),(345,123709488226508),(346,74357461319992925412966534),(348,118209245290641),(351,1058469621383405766),(354,128658498338991),(355,8671005660219421343883),(358,616568497505072731240250622158),(359,436893148279734301),(360,279249568330498086),(361,32989308706842),(364,14429659151),(366,8855450581309045489808),(368,247613398214211335395356065798),(373,3579064712150798041117),(376,3579064710501731868689),(377,1630361895557636173),(378,1532079),(379,24832032869),(381,1053968769124950074),(382,15200626076826045120544),(383,1080987069696835665),(384,9224435015574619824334),(390,1126023616465133777),(394,3394597274162481569814),(395,1085496718249115822),(397,1504261104783188038),(398,544992735422562360),(399,1504246261309030414),(400,1504245711217672206),(401,594273484292761436827306098750),(402,16376365243),(403,14832787606),(405,123709488242895),(414,50583373856794),(415,9150666047630171045977),(418,8855473062466562695215),(420,747786514375157185341655736334),(421,132505044361416),(422,70729872118832601561677962),(423,7140022271288687504652877993533472),(424,8486321995566612815926),(425,11142297321521979711530),(426,1121523866068074662),(427,136905372590225),(428,3800425643785434152982),(429,4868347825001918953402195382108247),(430,3948067150369588371518),(431,63777177845810),(432,481917599077490714),(434,4464634531777159290905),(436,1053944579198673062),(438,1932092624492707862),(439,8855256894083166822423),(441,247614305056154502556540813318),(443,481918149437284378),(444,123709890822301),(445,14430101639),(448,70730425516595134570414106),(449,9224457520926627954845),(452,34156102444237646553415709),(453,4464548962835691454496),(454,6715258910908740976686),(455,279253416822489110),(461,32040297801453765893636102),(465,94012204048410),(466,1540279456911474758),(467,1540279456911474710),(468,1117015860944019485),(469,1040450275608486038),(470,299615645461891783584133873686),(471,14429937839),(473,94018646532151),(474,8634085150470546735193),(477,1532061),(478,136904902049898),(480,123314123386405015691821122),(485,12618009843414642122777),(488,132506923507916),(489,1117015867454570701),(490,8195009592078263245186414760263714),(492,9113750042583590322314),(494,279255616248537110),(497,4746593934771483100679847805403183),(498,123709823770769),(502,136903762043084),(506,486447590540820522),(508,7600743172038122463310),(511,16711549081),(512,13893197963),(515,9150593986187239162008),(517,14228807831),(519,190221686292554),(520,190221686292506),(521,190221686226970),(522,190221015138330),(532,136904298856605),(534,14832697501),(536,16175079639),(537,128655209349148),(538,12215238719),(539,1558304301116940314),(540,2482238),(541,70730646787437730873163814),(542,12322888959833724805134),(546,1112516116586635318),(547,3947972561032108744751),(548,138000454697009),(549,12483674158),(550,13208413754460539248678),(551,12987016787981905428497),(552,886435798775119776134115835951),(553,995348849868914720),(554,594278926303777227467062198304),(560,194620672491619),(563,481917599413035034),(566,8154433776309922652310),(568,129207717535897),(572,3579082729848043708441),(573,111834272426525270594928690),(575,1013431426757615773),(583,6715258919705907961910),(584,1053968771675086944),(585,1621361843598311496),(587,75264524642109967430238414),(588,1504261104783187982),(592,108203325476540737525571663),(596,123709890961623),(599,1053921482944110608),(601,12282208403),(603,11745337483),(604,1053968768856514614),(609,1112518315006836906),(614,1053944579131490446),(616,12214288438),(626,12214329398),(630,15975159617400802197518),(632,8486322008206566809616),(634,6125881982250684735367682497757198),(635,12987016787981637378080),(639,16711647407),(646,1675405039931916340),(647,98416425255046),(651,8855473083357954695207),(653,126039741057701696976117786),(658,15200662114420969373776),(659,114363102445713),(660,100953939941889616323723278),(661,11745280145),(664,1396148323836420134),(666,12765628834749975322653),(667,16175079640),(669,1121531563520761913),(676,1540287703248658454),(681,1040455223813529757),(682,75566534713553545852207242),(685,103365838463119),(690,13208332681419566997542),(692,1396148323836420118),(699,14351864145614343323654),(701,1747451634491162658),(702,14942159955973048975366),(703,15089733908562725388294),(705,1040455773166624934),(707,136905708437720),(709,3547451),(710,11745411214),(713,1666385744035799095),(715,157),(716,3186967),(717,827013466192358640634691182646),(718,14942159969718018203654),(719,2089335797133173826439968242941962),(722,8855274904080005603375),(724,1666395639640449079),(727,132506855604330),(728,3187043),(731,128650914431082),(733,3547439),(734,8855446079355061403737),(736,123709286916303),(737,828748103611990154),(739,3547447),(740,516143),(741,16175161575),(742,499769),(746,14429569159),(747,14363025559),(748,100949475365906288218857486),(749,3187015),(750,2028448957264014187361744988487686),(751,2015467),(753,14942313105852063088706),(755,15052993570294320398402),(757,12987016787981905813536),(758,8523373161384344993938),(760,12550856851),(762,1040455223410786505),(763,3481935),(764,3514703),(766,3383639),(767,9150422813660022513722),(768,11745312914),(770,3514711),(773,91277847448039477437923375),(774,2039983),(776,963870386017198219),(777,3514715),(780,1053969871657287846),(784,15503581354),(786,1558298802350678045),(789,3449191),(790,8486511180284925698087),(791,16174743697),(794,702645114417979425),(795,3416427),(799,2039953),(800,132502963167313),(804,3481969),(805,14429839517),(806,123709018407069),(809,3449203),(813,188572418850842),(815,846823530685482184694020366358),(816,11208343687),(818,1163291),(820,8855139800492855271457),(821,4464621029226359275576),(822,8296332496021207130562548075782162),(823,1504253408134668358),(824,127008090284167),(829,10537255051),(833,96768768655505),(854,8264925057129149480993),(859,12349464721),(866,1558298802887548957),(870,12322933991431280402446),(874,123709823770777),(876,1008892084880891931),(878,12322906970383876218897),(881,102266796621887),(882,10201063448),(883,13577312604388730871887),(884,13892968595),(898,1085496167017078982),(905,1630361895893065770),(909,128655344140463),(917,1116978477548396571),(918,12550815898),(937,111225640025575111036100625),(939,14832836817),(942,7896044216647773003834),(945,136904298914000),(948,13652185023510446129202),(952,3481959),(953,100953940049993599566864398),(954,135254359793799),(955,11745304711),(956,119311240405195),(958,1080949679992873053),(960,13892788359),(962,190221350682650),(963,1108003719860527254),(965,15101263965),(966,7895909108658951888924),(968,16779108567),(969,14429667481),(970,14429659278),(971,8707800051580771631158),(972,84672663699510),(973,13892968602),(974,819733752497750062),(975,1008908581582118970),(977,3514721),(978,837755303000948879),(979,117570471080877648846643206),(980,9150620988537844391975),(981,3449143),(982,1080966172666945587),(984,11745288327),(985,10537361542),(987,123709890896079),(988,15101264079),(989,1040449725382910154),(992,15101190297),(993,1507503),(994,15101305032),(996,16174669994),(997,113809252540550),(999,123709823811729),(1000,15101264029),(1001,188022394642454),(1002,3449175),(1006,15101264017),(1010,123709286916241),(1011,9150593984536427307062),(1012,13893066891),(1013,1013409981984784438),(1014,14315123807345938333762),(1015,2015419),(1016,11745312907),(1017,10336018579),(1018,12550611091),(1020,96768768532615),(1021,12550627462),(1024,1414163272303042586),(1025,2892111),(1026,4169401060405654708286),(1028,3416411),(1039,11745312913),(1041,8486430115490425069607),(1042,123709488234700),(1044,10537320595),(1046,14429642890),(1049,614090803336724210853124178064),(1052,9150548933144977547322),(1053,3416435),(1054,91277847263391892178780174),(1055,1053969318881394863),(1056,828759648484114580),(1059,1008891537675518010),(1060,8633913992245169733770),(1061,1932092074401251350),(1063,1008919573410086987),(1064,102266795712559),(1066,118207299043466),(1067,13208332681418425950255),(1068,13892763783),(1069,1126029114626760843),(1070,1112518315744649355),(1071,1126029114626883693),(1075,9150287705671201398812),(1077,1666385743700254775),(1079,16712130787),(1082,13892796561),(1083,16645005529),(1084,11745443982),(1085,8633913992245169840270),(1088,16617114724944771795730637837180223498),(1093,13355929156955920621615),(1094,74357424376962983069401222),(1099,123709622509772),(1100,2040049),(1102,9150422813659485626426),(1103,135254360334537),(1108,188),(1109,132506252378321),(1110,10335953035),(1113,1540287703315832911),(1115,15101264077),(1116,1117016417008984216),(1120,15101296841),(1124,8117522241875204046988),(1125,1080981022584717456),(1127,123709823754385),(1130,1040450275608510671),(1131,16577749207),(1133,1108004270018027591),(1137,123709622419609),(1138,8633913996085943459883),(1139,1040449725517127830),(1140,114363102093451),(1141,500915750973232424705161973518060919259202),(1142,100949106403997718168330257),(1143,1126029114627186893),(1144,13892763793),(1145,1507473),(1146,1507485),(1154,1441849),(1155,16174760111),(1157,8634112112688173015079),(1159,74357424381469331744735432),(1162,136904701657304),(1163,9224471047120954818764),(1165,135255434215622),(1166,12617900177),(1168,16778748061),(1169,9224435015574619799756),(1170,13892722715),(1171,1396207697665654839),(1174,100949475365906288218857546),(1175,10537345171),(1177,1228939),(1179,128654538793103),(1180,1532057),(1184,123705595469969),(1185,203424885522482),(1188,61),(1194,16779256039),(1196,16779256023),(1200,1126034062026694813),(1203,1121523865061097589),(1204,1261583),(1205,2028456387322359833842423351623686),(1209,203426093613138),(1213,1253437),(1216,16617114724944771758837132096971137030),(1219,221207),(1221,123709823328401),(1222,137454792966301),(1223,1286297),(1226,16174776465),(1228,132506990542993),(1230,102265051529354),(1234,1040450275608019079),(1235,9224214310052061986962),(1238,1126036262123962585),(1241,1108004270019068057),(1242,14429692051),(1245,1441945),(1251,1121531562716496025),(1256,16712032487),(1258,1253521),(1260,136905708339416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404649 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c20982d70651 0xf4a09dc7570212 0x3f414587c5055a 0x424005813b0596) (w 0x139407a86130722 0x3f6087833c8017 0x7f40a587990d29 0x105c00584a90dea)) (q (w 0x1abc272839d077e 0x1a5423c86f48017 0x105c00583f107d2 0x2e35784e5077e) (w 0x12a437a83bf08a5 0x52c49c86948277 0x1abc25486f50276 0xefc20e81fc8277))) (q (q (w 0x7a637a814b09ca 0x1abc1f8869507d2 0xadc43b8324856f 0x3ea09dc4e50276) (w 0xade144828507d2 0x2a165c41d0d5d 0x7cc1a8400b8276 0xc3437d856d0a4a)) (q (w 0xcc42e086f1056e 0xefc06d84590dfa 0x96c37f83e109ca 0x19f409d86ed07d2) (w 0x2e44b800b119e 0x7a215bc285080d 0x1bf20f4c6af0016 0x1e54118848f0c5e)))) (q (q (q (w 0x67c0dc814d0cfa 0x1a5412d8617083a 0x1bb400586f503d2 0x2e35783bf0276) (w 0x134209dc0870c2d 0x1abc16581e981fa 0xb2e005800109ca 0x1fac1f282550d29)) (q (w 0x15fc2f3828f0de2 0x90c3c281fb0076 0x108420f81230542 0x1bb407e810f082e) (w 0x1bbc36386f7043e 0x8742c580f50c26 0x2604378403b8002 0x1bdc4c583e50d2a))) (q (q (w 0x13a121c0150d8e 0x1e7403f86fd03aa 0x164198896b0de2 0x1a54060814508b2) (w 0x164437786c70dee 0x19f400a80bd010e 0x94a027c0010486 0x1e1402787c108e2)) (q (w 0x43c20b841f00b6 0xec10f86ed01fa 0x162c3e980b5002a 0x3d410e86050c26) (w 0x427286af077e 0x2e16586f50016 0x1bec2b681f30b35 0xfac0008471135a))))) (q (q (q (q (w 0x4a437e83fd0dfe 0xc2419889410cfa 0x3d42fc88e30c9a 0xde436a86f109ca) (w 0x232201dc00b07f6 0x152027c28b0616 0x4c409f803d010a 0x25ac42c86f080ab)) (q (w 0x15408487b30f0a 0xe9c00a80bd0182 0xdc43028613074a 0xf841ca800101ea) (w 0x1b1c37b828906fe 0xec34a84e5077e 0x88a02ac00b08b2 0x402dc7d30faa))) (q (q (w 0x12f2042c0bd01ca 0x3063ba856d11ae 0x1be424485130909 0x42028251020a) (w 0x75411d86fb0182 0x1cc00e801f0026 0x1de4198814500b2 0x19f4460828b0612)) (q (w 0x1bc406d86fd0f9e 0x42422c80550b82 0x1ecc04281190dda 0xefc00584e50076) (w 0x7412c8138803b 0x154145830b0076 0x13c00584591182 0x2c460845900aa)))) (q (q (q (w 0x76005842b0076 0x9bc11882b709b1 0x12242b1855f0a82 0x884107831d0a0e) (w 0xee1df826704e6 0x97c19880750f2d 0x13e1df801d0dea 0x59402ac1db0d05)) (q (w 0xb242368798810b 0x30606c8757073a 0xa2c1cc81030201 0xc1c3ab80d90182) (w 0x1abc0a586f48183 0x9d206dc42d0f8a 0x1abc080c26703c6 0x40e0a7814b0cfa))) (q (q (w 0x52433e800b0361 0x40c37a842b0d5e 0x7a206dc69501b6 0x40e000841709ca) (w 0x3040a681c10de9 0x36c08189d50cfa 0x1abc4c780da8183 0x2c3ee40c18182)) (q (w 0x1a54357814b0dea 0x115a06dc10113aa 0x1abc0a686f50016 0x30406d867d0b2e) (w 0x36e3d9822e8183 0x22080c92f0f02 0x743e84103827a 0x1c1c3cf82868253)))))) (q (q (q (q (q (w 0x4e602e81ec8263 0x1cda09ec05903d9 0xea4361413f8c16 0x1c2a0b2c2870716) (w 0x246a0d8c07d05ea 0x220e0c5190552 0x35c383407780ee 0x76e07c805a81af)) (q (w 0x14ac033861100ad 0xcf44c3805a80af 0x225c02b8019086a 0x1f743f282d5077e) (w 0x1342cb84170f8a 0xc5202bc4270846 0x43c063822d01f2 0x30400c821f0cfe))) (q (q (w 0x81207cc149009a 0x1f40fb866b01e6 0x1a3410f867f03d3 0x9143458687052e) (w 0xacc21888250bea 0x105c0a487c501f2 0x3e6213804d0182 0x87c11381e90d61)) (q (w 0x91436086bd0d86 0xacc21888250bea 0x165c213804d0182 0x8120f4c0f90f8a) (w 0x1f40fb80c703b6 0x7a400c821f0d62 0x15c02680c101f2 0x3f434b40578b2e)))) (q (q (q (w 0x2943478019043e 0x165c20b80570dca 0x3e6110820480af 0x96407989950645) (w 0x19c35682a10166 0x1f40fb810900b2 0x1ac44788141028a 0x1acc35d81c501c2)) (q (w 0x5ec13b40f38296 0x50c01f81e30112 0x3cc004803f80be 0x22602680c100c6) (w 0x15a4079c1e31209 0x1ac43e986070b8e 0x6410f878d018e 0x30420b814b0112))) (q (q (w 0x2262cb8057009a 0x7dc0f180f904ed 0x87c063870700fa 0x22402680c10032) (w 0xf6444640f980ae 0x6641c080e708c6 0x29c423806700fa 0x5040a281c50212)) (q (w 0x18c416800911e2 0x1ab40b780b282f7 0x1c5439a804d0182 0x77c0e5416f80fa) (w 0x12442380bd02de 0x17c0a181450212 0x22407c806302f6 0x17e2cb8057082e))))) (q (q (q (q (w 0x87c34b86e501f9 0x17c34782910032 0x17e2cb8057082e 0x1a1434f81490d71) (w 0x165c02b805f0c6a 0x17e03e80fc80af 0x105c00c821f0e0e 0x4ac42040898d72)) (q (w 0x3640a0823104ee 0xf8a044c0570112 0x1d5c260808d05a6 0x3fc06880090096) (w 0xefc22581090256 0xbfc09d81b88097 0x50c068800900de 0x4b41df804b0282))) (q (q (w 0x5dc0f284350332 0x15442ac802b0152 0x9cc13b825904c6 0x1340608057082e) (w 0x53433f404b8112 0x8c402540898d62 0xb402b404b80ae 0x24dc0a1402d8096)) (q (w 0x4740c88197134e 0xdc432d87d28097 0x304198825e811b 0x3e600e86f5077e) (w 0x119424b88b30df1 0xc4c19b86fd07a2 0x400e86f5077e 0x63405a40fd87da)))) (q (q (q (w 0x226437e83470cfa 0x1bc41f6800101f2 0x97c11187d501fa 0x3041df801d0dea) (w 0x41c0f5800081f3 0x266207ec46f0de2 0xce437e867d09ae 0x68c2ed80fd066e)) (q (w 0x1f5423286ef0dee 0x7f412f83310446 0x3041df801d0dea 0x105c01d800a81fb) (w 0x139407c86ff03fa 0x3041df801d0dea 0x3e61dd800a8077 0x140c15082090a19))) (q (q (w 0x166406681fb0222 0xaf42f187ed0cae 0xdc405a8419002a 0x1f5412f81fd00b6) (w 0x3e437682230ca6 0x100c29080ed0b92 0x1bdc1df800107a6 0x7437a80c10dde)) (q (w 0x1b5c1778289050a 0x275415b40158076 0x1bc2066c03b003a 0xd1c19c86fd0696) (w 0xefc12f80cd0cfa 0xa1400e86f50182 0x102401740ed8076 0x95c1a184190ca6))))))) (q (q (q (q (q (q (w 0x12e412f81fd0446 0x1bec06086ef0dee 0x66c4018528805f 0x7ac378833900ba) (w 0x30423288e5005e 0x2632017c6e30dae 0xbc217854109aa 0x13a017c52105de)) (q (w 0xcdc37e84d703ce 0xec00e86f50182 0x3f425c8256809f 0xb5c17386fb11ca) (w 0x3e637186d70076 0x135437d88e507e9 0x1eec18886f9098a 0xd5c37e834101f2))) (q (q (w 0x14c198804f0de2 0x3b41df802f0cfa 0x2c21780150dc6 0x7437a803b0dae) (w 0x3041df86e304be 0x25a017c01d0dea 0xcdc27b861b0c92 0x12aa027c5430182)) (q (w 0x89431b82710812 0x131428380c103fa 0x1bc43dd84b90df6 0x1bf44b08533009e) (w 0x1bd414282890706 0xc1400a83bf003a 0x150c2b084d50612 0x2c217802f04ca)))) (q (q (q (w 0x14cc02782ab0076 0x7437a83bf12c2 0x9941c186fd085e 0x2c01785430512) (w 0x19f200ac03b050a 0x139412f8347019a 0x9941c186fd002a 0x3041df802f0a86)) (q (w 0xa1400e86f50016 0x42c00ac03b0512 0xbc25b81ae805f 0x40a017c0150016) (w 0x97c25b8777071a 0x3041df802f0806 0xa1400e86f50016 0x13940d6803b0512))) (q (q (w 0x31c02d4015802a 0xbe3298222803b 0xee38782eb0d81 0x13e039816b039d) (w 0x1e7c20e851b0d5d 0x14e112833d082e 0x25e383875d08a9 0x502066c33904d5)) (q (w 0x212c07a40ed8a1e 0x35c19c819a81f3 0x1f433f82ab0e0e 0x1b3419d813681fb) (w 0x185c07e80410e1e 0x180c2fe85090bee 0x1a5c44e80b104d2 0x19fc05e808f01a2))))) (q (q (q (q (w 0x207c0a0860100b2 0x1b2438482ab0286 0x1bb4099807d0e22 0x87c225895500fa) (w 0x19fc06b80cc81a3 0x1f438386ed0556 0x230420b808c819b 0x42415583131066)) (q (w 0x1a5c09980c7113a 0x334020807d0dda 0x3440548133010a 0x150410f844b12aa) (w 0x23624481d28083 0xbb2066c3b10bad 0x34620582890802 0x175c06882e91059))) (q (q (w 0x3943e5832e81a3 0x28c06880cd06fa 0x70421c83488147 0x13b2066c01308ca) (w 0x346168821d02fa 0x119a07ec1f70549 0x16ec0dd80590cca 0x7840098189043a)) (q (w 0x1bd403e873903a2 0x86207fc707009a 0x4241bb4103818e 0x96407e411d84b2) (w 0x1f439c801304ea 0x1c1c0ba804d0dea 0x3f607f827701fe 0x164033884f01dd)))) (q (q (q (w 0x1f439c80f50bf2 0x15a2077c71d0e0e 0x249c43d40ff817a 0x1c1c03e82230f56) (w 0x3ba095c04d0dea 0x3f4095873b00f2 0x3bc39d412b85ea 0xbd4095879b01fa)) (q (w 0x4b603e83dc81df 0x3be09580ef0285 0x3be07782210f85 0x1c6a095c137063d) (w 0x28c1d5413783c2 0xa0443540a391aa 0xbe03e802f04fe 0xbe017821f0e01))) (q (q (w 0x1bba09dc2bf112d 0xc02017c02f009a 0x141c29d416f8b82 0x5de1af820500b6) (w 0x184c0bf80cf0825 0x1bd407a83810526 0x233c44b40cf8db2 0x10d410f890682f7)) (q (w 0x70c371417d809a 0xeb20c6c21f009a 0x1a5c41c8227018e 0x1040d881d91376) (w 0x1b8c42880010e22 0x87c376817d0e1e 0x1834026807d031a 0x106026821f0dc6)))))) (q (q (q (q (q (w 0x64602681d90dc5 0x6c20cbc21f054e 0x89c06383ad107e 0x1c444dd86971072) (w 0x1b8c0008191032e 0x87c376817d0e1e 0x104026807d031a 0x1f63ae87068083)) (q (w 0x17720bec48b0355 0x103c20a80310cde 0xf341e182e10546 0xc6020802f06e2) (w 0xc8420a87a70c11 0x63601782e107be 0x5440ab85650da1 0x1041c5872682af))) (q (q (w 0x65e02080f48323 0x21a0cdc0410439 0x10412f41ab8082 0x6c60178880835f) (w 0x8920dcc0410409 0x16f417841bb8082 0x4aa0e0c6a70e76 0x4ae02080f50bf2)) (q (w 0xcf20e1c04103f9 0x25ec16941cb8082 0x143fd870f0212 0x76602686fd0fe6) (w 0x67e3be8669033d 0x16f401d85f10019 0x52439883710e76 0x1b040ec86a70d16)))) (q (q (q (w 0x18140488456801b 0x15a411685c5082e 0x1e2c208403b86e2 0x174c3028613004e) (w 0x9cc3a782591002 0x43c01d8221044e 0x250a013c3710dfa 0xee47381eb06ce)) (q (w 0x67c39d8025016d 0x89c3a789b50a2a 0x145c298821301ee 0x76435380130076) (w 0x171c043861703ee 0x1bf4112883b043a 0xe8c43c40258082 0x940a380790212))) (q (q (w 0x32012c04d0dfa 0x1b041b788f1004e 0x1a9c02680250e62 0x1bf2006c82903b2) (w 0x10410e85c70ad2 0x3405e80df015a 0x1640598012804b 0x1b04087899d0dd2)) (q (w 0x8e43a08007004a 0x3406f86fd017a 0x197a006c041005e 0x1cc41b780f50c0a) (w 0x1d3a012c0410416 0x1a9c01281dd0162 0x1cc41b780f50c0a 0x10410581d9136a))))) (q (q (q (q (w 0x9e02081c0804b 0x10a202dc04100b5 0xf143a7812b0662 0x50c02c805b079e) (w 0xdbc012868b004e 0x1b4c04789b50e62 0x1c940ec86a70e82 0x361058115001a)) (q (w 0x3600684b30df9 0x1b04087894905a5 0x3602686fd001a 0x96020815f0205) (w 0x34387811b0e59 0x46c003800501da 0x6f2002c00d0e1e 0x1040df400d8082))) (q (q (w 0x21e0208210804f 0x60a048c0410425 0x10410340ad805e 0x2ce020820e8163) (w 0x88a06fc0411009 0x10411440ed8082 0x3de020824881eb 0x23aa08ac02f0af9)) (q (w 0xbc141411b805e 0x51e01785e28257 0x15da0c1c02f0bcd 0xbc336419f805e) (w 0x6fe0208250837b 0x167a009c0410025 0x10413641c1805e 0x76e020827083b3)))) (q (q (q (w 0xb420eec041050d 0x1040d941e38082 0x796017859c8367 0xc720f3c0410cd5) (w 0xbc10d41e98082 0x1d6020807483db 0xd620f9c04109e9 0xbc1e041fd8082)) (q (w 0x81e0208256840b 0xd7a104c04106b9 0x104030420b8082 0x26e020809a80c3) (w 0x49a107c04106c9 0xbc14c41278082 0x10408242118082 0x84e02082f0820b))) (q (q (w 0xd601780410069 0x142017c02f0345 0x1041c540518082 0x59602081648347) (w 0x25a068c04101a1 0x10406640978082 0x14e0208052819b 0x5e207cc04101f1)) (q (w 0x10422a41798082 0x86e02083f48433 0x10ea10ec0411079 0x1041c742238082) (w 0x8a60208446844b 0x4c200ec0410039 0x10408141318082 0x5de02081768207)))))))) (q (q (q (q (q (q (q (w 0x3a2020c041019d 0x150404140cf809a 0x1e00380b88107 0xd8205cc5ed0145) (w 0xcc40ee40e983f6 0x4343b880f483f7 0x6f4337820481eb 0x18ca086c0c90742)) (q (w 0x6d42638493028e 0x13f41b6414783a6 0x31c10781b9032e 0x9641694205844e) (w 0x8fc01b8240845b 0x1a1c0a786a2845f 0x1c9c113869a8477 0x67e0cf857a8487))) (q (q (w 0x1da124c6610011 0xd410d40778dd2 0x50c12c855a84a3 0xa4c0fb8109047e) (w 0x1eb437e425382fe 0x3d40d9821084ab 0x6840c3819e81eb 0x42400982d30526)) (q (w 0x2fc0a2814100ce 0x1ac42b480bd0186 0x141c2858057064a 0x89c0cd80b30b8e) (w 0x219c35586bb0d86 0x3040a585970c6a 0x89c09640b3809a 0x14c40788090817f)))) (q (q (q (w 0x1adc00940c383ee 0x66c2e380c281e3 0xb4c2e681b88187 0x2f4084812d83ee) (w 0x68631f80b2833f 0x6ce0a2867b1059 0x240218267000d 0x6cc4da85150eea)) (q (w 0x2ce05981a10c6a 0x165c21f82910c69 0x29434f40b38166 0x504003882c814b) (w 0x14643ba400784ce 0x68431680c28343 0x2442a80730026 0x30408c81170e0e))) (q (q (w 0x2cc4da80a5009a 0x22b40044007800e 0x18c11c81c5108e 0x52401f868480e7) (w 0x2cc05280070d72 0x48c02085de807f 0x4c23382d30e72 0x20b40a288f100ce)) (q (w 0x1cc38386d9007e 0x1c35c81490d0a 0x2cc052804d0182 0x1f74254817a800f) (w 0x1ac2020c007007f 0x4b4033c67f0292 0x45c0218145017a 0x29402680c10212))))) (q (q (q (q (w 0x4b2039c0410166 0x3040908067021e 0x10405980a5009a 0x30e0398141017a) (w 0x6e4113818b0d85 0x134060806703ee 0xf8423f88c88243 0x7cc0af83448247)) (q (w 0x22ac44f84c3019a 0x116c2a9842506f2 0x16ec0918457116e 0x30406181210336) (w 0x6b405980a5009a 0x1c0a080bd0082 0x11c01e804500b2 0x1b0201ec0730286))) (q (q (w 0x1a1a022c68b0292 0x1eec346829703ce 0x116c18183bf07d2 0x11e195882508b2) (w 0x28c4ce813d0d79 0x79a039c5c107c2 0x1b0c35e80c3844e 0xc0c1df83e90f76)) (q (w 0x1cc412845908b6 0x114023814903aa 0x29402680c100fe 0xf402080070166) (w 0x1ec0eb8168808b 0x1040d68045133a 0xf610f8597007a 0x10636181490d19)))) (q (q (q (w 0x116003805708ad 0x158a023c24d000d 0x15e1078507045a 0x4242e380ff0281) (w 0x89c1df80570336 0x11c3ab830900af 0x1141f488970082 0x134060864b00ce)) (q (w 0xebc00380b3014a 0x1c01f803d0026 0xf63168224800f 0x10609785cb08c5) (w 0x2744dd82311081 0x10c3c08008808b 0xaa023c7930f2a 0x11c03d823111ea))) (q (q (w 0x1e5402180d9008a 0x11e003802b8f26 0x1ddc033c0450011 0x1e5402180d9008e) (w 0x19a023c0070f26 0x10c06c804700c6 0x1e00387930f2a 0x1dd2023c1d10691)) (q (w 0x8b2031c00307b2 0xc9c1dc40678212 0x1ee002800880e7 0x27636684af0641) (w 0xc03282b10699 0x13400e86fa8007 0x10fc00383b50032 0x1a9200ec9d50d4a)))))) (q (q (q (q (q (w 0x74344814f131e 0x52c4ea86a4803b 0x7435f814d0d12 0x19620e81dd003b) (w 0x6bc1a381a50e95 0x2ce4ea8689003a 0x1d1428084730121 0x14fc289850703ee)) (q (w 0x7440e984890a7a 0xe7c3a6823507fe 0x13437d801d0346 0x1d2c1a380b3077e) (w 0x19144ea8689034a 0x171c0dd883b0356 0x1ba400940cd8336 0x1d3400487230ea6))) (q (q (w 0xa3400f831f0e8a 0x16428c85150086 0x3644d98793076e 0x17e4066872f0f2a) (w 0xefc0d581970c8a 0x6943a583470166 0x7e4ea868906ce 0x146428982af0e5d)) (q (w 0x1e4c4d281668087 0x3363ca80d91366 0x1cbc1e4816d0e99 0x10e1df8043019a) (w 0x1d341e481c70e5d 0x46a066c3bf02da 0x1d1439f874d07ae 0x259a07fc3850e96)))) (q (q (q (w 0x7dc0e9820b0912 0x3fc11a83ff03a2 0x6943a58347089e 0x185c32283bf0086) (w 0x7400f81ab0166 0x2754344804d0df6 0x7fc02585c2803f 0x24843fa804d046a)) (q (w 0x2ec3c940438ada 0xf24397879501b2 0x3343fa80430e9a 0x19435f4043877e) (w 0x7c38681410232 0x1e04391833901aa 0x6ba025c9d50d12 0x243f487230672))) (q (q (w 0x1c34021804b0fea 0x2754344801d003e 0x6bc32081e8803f 0x1bec00e85b7044e) (w 0x1d2c00f86a5009a 0x1a241a3874b03c2 0x107435f8267123a 0x10e00e81c3035e)) (q (w 0x19435f826709fd 0x1d2c3a68723066e 0x7c35283db0b5e 0x5cc4ec404b8086) (w 0x12c03c858d0a2a 0xefc1da83db0e9a 0x7c352843f0086 0x14c411080ae8087))))) (q (q (q (q (w 0x14543f7870d12b2 0x171c37d874502be 0x37402180130336 0xd1c1de4043809a) (w 0xf2c14685270d12 0x65c0d786050662 0x1cbc35286fb003a 0x7c02183b5009a)) (q (w 0x1d41de4043887e 0x7c00e843f076a 0x1d2a025c0430e46 0x70c2f583bf046e) (w 0x12c28a8723003a 0x10e02181ab0c2e 0x8cc021841d0865 0x13405f86fa8087))) (q (q (w 0x7c35280430e9a 0x1c341dd86be8097 0x84c391404b8096 0x1a2408b800906f6) (w 0x1cbc4da82610282 0x1afc02580bd018e 0x1d341ed804d0df6 0x12e00f86a50086)) (q (w 0xf6c00e841d0385 0x1a9402580430e9a 0x440ec401d803e 0xe4103400f801e) (w 0x7dc0bb4011806e 0x41c2ed802e803f 0x6bc30280b5057a 0x1d1a01bc1970386)))) (q (q (q (w 0x11ea01cc72100ea 0x95404a404383ee 0x6ba025c1bb1076 0x12340c140658682) (w 0xdd41b582db037a 0x1f4c496833708ee 0x17e40ab8295024a 0x3b431581970c0a)) (q (w 0x544013409588be 0x85c10c402782a6 0x2ce1b980f8815f 0x1d243a683370411) (w 0x1c9a05dc7270e9e 0x85a066c5eb018a 0x4ea06ac3bf0146 0xc6a06ec0a3055a))) (q (q (w 0x3343a740f991b6 0x11ac37340c5818a 0x8f404840cd88d2 0x41e2a088ee81ff) (w 0x45e0c281a70959 0xf240aa84f70e8d 0x46e11587028233 0x243c2c3836712e5)) (q (w 0x3bc00941218a2a 0x4961fc87268247 0x1a5a09dc0d500b5 0x23041b14149840a) (w 0x8840dc414b88b2 0x7600e8738829f 0x208a032c3d700c9 0x22a08cc7a90232))))))) (q (q (q (q (q (q (w 0x2b2045c15f01fe 0x7e40f782510536 0x1c240af80910446 0x1c34376870b0d92) (w 0x5f2056c0ed0f56 0x1c843938243024a 0x152438140ff8e4a 0x40c38841258e16)) (q (w 0x19fa081c15f0d2e 0x6e38587030036 0x1c3c34b80c30e21 0xe6c2c940c38e16) (w 0xec09941538196 0x7dc23780bd02a6 0x7340b880f08077 0x1ae0d6806b03be))) (q (q (w 0x23c06480b90265 0x21a01dc0bd0076 0x2f4385815f01e6 0x1ae035801311e2) (w 0x39c4e8813b0265 0x2f40cd85c700d6 0x2f4492812d11e2 0x5d4078408f91e2)) (q (w 0x1e7c0fd40b98026 0xc00487b311d2 0x884043815f0e16 0x66c2e3870711e6) (w 0x27c05e80690172 0x2e423388f110ea 0x23e047801d124a 0x1e4374824910f5)))) (q (q (q (w 0x9ec09f409f8f36 0x9ca078c70701fa 0x42412c814101a6 0x2060fb84670102) (w 0x2201ac03510ad 0x1c2069c06d0f62 0x34c04f80498092 0x1e6c03c86e9028a)) (q (w 0x5fc42f81b480e3 0x16943878353068e 0x4c231870b025e 0xda069c67f0a82) (w 0x1e444e88133042e 0x16ec38480d308de 0x15040d586450336 0x19e43a986c281a7))) (q (q (w 0x14c411088f50d82 0x26d435e40f382be 0xba431280f30012 0x6641bd84c305ae) (w 0x4bc009804d0a3e 0x22c10a40f388c6 0x50c13380bd00b2 0x42420b855f0282)) (q (w 0x16a43c2840f0a0e 0x4d42aa82d706e2 0x118c07989590266 0x66c2e381970c26) (w 0x3b432981ab0c8a 0x22e2ef85410026 0x4bc2d8802f069d 0x117423083c70792))))) (q (q (q (q (w 0x4cc17b8593006e 0x22c237879113a2 0x65c3d1831301a6 0x129c03880ed0ca6) (w 0x4f40a2402f8a82 0xf409780bd04f6 0x7dc00984630e6e 0x7b40da403d8e0e)) (q (w 0x188c262873b04f6 0x117423084bf025e 0x164c2d481990a12 0x1e444e881330e7a) (w 0x1c1c342803d08de 0x1342a0802f0e6a 0x3b432981ab0c8a 0x502017c4a700e2))) (q (q (w 0x88405e827300ce 0x19e0fb85310122 0x17fa017c08f005d 0x15bc0d7851f0056) (w 0x1c3c382826f0662 0x12243858711089a 0x22e009804d08a2 0x51414e80bd0159)) (q (w 0xbf402c800f0832 0x169438781f3089e 0xa34160808b1132 0x1144385885708ea) (w 0x6ac189804d05f6 0x18ac2dd81970f46 0x20433f870901da 0x66c2e3858b0026)))) (q (q (q (w 0x4cc13c85828117 0xc4c0bc803704ce 0x24623787070e12 0x2441df891501a9) (w 0x20438384650116 0x162c0388013003a 0x23c017819b0b8e 0x4c078801c805f)) (q (w 0x50c08e827480e3 0x8740f1805903a2 0x22e0c4819b0b76 0x23e374806d0011) (w 0x1263cd804900ed 0x23c0f087f90289 0x165c357407780f2 0x155416b8625011f))) (q (q (w 0x177c01085410dda 0x21740a14091809a 0x177c231809100de 0x65c309804d0dea) (w 0x8a420682468123 0x2b60cd858b03e2 0x5640e081e501d1 0x132417280ad01a7)) (q (w 0x1bdc25c821b0962 0x5840dd86370d8e 0x4c472808b0df2 0x1bb4048801d053e) (w 0x177a048c04d0dfa 0x1bd437b8037088a 0x28c099846f009a 0x13406ac313002a)))))) (q (q (q (q (q (w 0x24543f340e98122 0x11940518133006e 0x1bd437b8313002a 0x3a400ac46f009a) (w 0x1dc18b40918122 0x47c0d440778122 0xb9405680d3022e 0x5842dd858b0c6e)) (q (w 0x22c0cd81bb040e 0x1b1c37b84b90436 0x4c472804d0df2 0x1bb403b801d053e) (w 0x35203bc02f009a 0x5403b804d005e 0xbfa00ac02f00ee 0xbe04d81dd0572))) (q (q (w 0x26d407081950f3d 0x14540bf8009005e 0x1b42ef810b07b2 0x18c2ea407788c6) (w 0x504053888c80c7 0xf64031800901c2 0x216c0ce406388c6 0x26e2ff82188123)) (q (w 0x1dc0cc809100c5 0x18e00a84630a82 0x1342ef860d0a3d 0x4242cb805280ef) (w 0x46403340a3809a 0x28c0a080bd024a 0x65c3d18605009a 0x28e2a0819b0b8e)))) (q (q (q (w 0x424029823311e9 0x7c0924053809a 0xdc40298141017a 0x4c0cc83d90146) (w 0x65c302846300ee 0x150404885410266 0x7e00a806308c6 0x20b41ec83b30281)) (q (w 0x18b4009806d0bbe 0x171c231804d00ce 0xb0c21e40638336 0x5140188059031a) (w 0x2f406580c70192 0x152414a81bf070e 0x18c09983710b52 0x1c1c36787370e3a))) (q (q (w 0x184c329801f0e6a 0x65c07685f90c0a 0x118c00a8083002a 0x157c3118768803f) (w 0x3240c38259022a 0x162c09682930482 0x7dc07686530336 0x44c08881b08063)) (q (w 0x106401b851b016a 0x18140dd82f90882 0x23d201bc417032e 0x6bc0b2810d029e) (w 0xbdc0a880370322 0x171c32980c500ce 0x66c07685f90f46 0x4cc05781f7032e))))) (q (q (q (q (w 0x39c4e8854108de 0x2440cc83d8806f 0x194c2c9845d0152 0x1cf405880ed0d3e) (w 0x4cc05781f7006e 0x177c2a080e713a2 0x7c2e5801f002a 0x26c16c8498803f)) (q (w 0x5a01bc7030236 0x122c20d841900ca 0x1c7c392872708be 0x5e076862b0e42) (w 0x2124031c0590931 0x65c2fc833702b6 0x1fc2032c10b00f6 0x194036c933033e))) (q (q (w 0x19c009802f002e 0x17e41ce80370102 0x66c2c585c7032e 0x25401c4017803a) (w 0x2ec0fb83c908f6 0x4cc02580af05ee 0x194c00e804d002e 0x5e00f801501da)) (q (w 0xb32017c0810025 0x4404c40398a2a 0x70c177812d0682 0xefc1f680bd035e) (w 0x141c1b38039111a 0x58c28085050216 0x204033845f0026 0x1c7c365872503ee)))) (q (q (q (w 0x162c2e387030e42 0x145407686530336 0xe41b382028023 0x3e40ed40398a42) (w 0x4ac32a80390a0e 0xe1417981210576 0x86408d85eb077e 0x17e4384870f05f6)) (q (w 0x3b432981970f46 0xe628a81bb0c6e 0x145403a83bf02d9 0x14036800880cb) (w 0x204009810b00ca 0x162c2e380110072 0x7c00e80170336 0x10c3814011802a))) (q (q (w 0x2ca01cc0ed0ca6 0x43433782e3001e 0x24b42ec85eb078e 0x1c3c10c811b052a) (w 0x1e8c2fc87090e16 0x3b43158157032e 0x16421e8146801f 0x42413b814303a2)) (q (w 0x4342b4812d0442 0x3342f58385078e 0x1e8c2fc8075066e 0x19140cd85c7032e) (w 0x3c02580438356 0x44099803902ae 0x7402680170a42 0x7c00a80ed0c56))))))))) (q (q (q (q (q (q (q (w 0x62401a888a801f 0x1cdc24880130c5a 0x1cd438386cf01de 0x3b4315801d009a) (w 0x7c00781bb0c6e 0x4601b80ae801f 0x4c0ad82c50901 0x171c232808100ce)) (q (w 0x4428c819b0b16 0x740cb85f9001e 0xcfa00bc015003e 0x6440d781a30086) (w 0x56c0a8805505fe 0x171c04080670026 0x17e4008819b0b16 0x5c099801d032e))) (q (q (w 0x25a2008c01f002a 0x19c409884990f66 0x5e38181970bf2 0xffc4e381d10119) (w 0x46c1df8017012e 0x191400e870f0432 0x74a00bc5130356 0x133201ac7250892)) (q (w 0xbfc01a831f00b2 0x121c02a8489051a 0x4c0ad895506aa 0x119400e808100ce) (w 0x162c2e381970bf2 0x144c0d586450336 0x7c00a8011002e 0x3bc017400f801e)))) (q (q (q (w 0x171c2c5800f0e0e 0x3e00f801d0336 0xaa008c1370025 0x4c42ff8267132a) (w 0x13e200bc0fd035e 0x5c1988319008e 0x4c22888570912 0x12ac0bf84c50f92)) (q (w 0x7402682df0e26 0x3b4315819b0b76 0x1c2c38181bb0c6e 0x85c0df401785f6) (w 0x1c0c38580170266 0x56c0f08368802f 0xae04080670026 0x162c2e3801d002e))) (q (q (w 0x93a00bc8990336 0x1c4409981a30662 0x126c137402f9132 0x3f401785190ade) (w 0x171c2c5802b002e 0x7c00a801d0336 0x744068400f801e 0x7e0af808a802f)) (q (w 0x13438188230115 0x1e4c3d287948057 0x13401085de805f 0x1bb4167808e8043) (w 0x3c00a86f50496 0x840204035809a 0x4ca01ac00f006a 0x4243d9878501ca))))) (q (q (q (q (w 0x1abc02c8143028a 0x184c1c482df0a52 0x1bc437681970bf2 0x1bd412586fd003a) (w 0xf6c1094037809a 0x8c44ca86950cfa 0x189435788f504ce 0x1bfc0cb861305be)) (q (w 0x1bd437680371132 0x3c01a801d0de2 0x32007c04d002a 0x1af402e81d502be) (w 0x3635a86c10cf2 0xbc3c980d90089 0x1c3c12e801a802b 0xd628f85de805f))) (q (q (w 0xde02680ab002a 0x248a020c1070565 0x22dc19881b7098a 0x122c0f383bf08b6) (w 0xb241db404388c6 0x232c18680bd01f6 0xfc12682dd0ad2 0x89c02180050e1e)) (q (w 0x10fc01b80a50a82 0x66c2e384630082 0x1ca002c1ab0c8a 0x5fc22b893307b2) (w 0x4b4149830d017a 0x1504388872b049a 0x3ec1ec87868087 0x2f4465817f1266)))) (q (q (q (w 0x15a401f824d0526 0x89c002870b042a 0x1040cd85c70086 0x165c231843f014a) (w 0x160268035006e 0x242c0334037801e 0x66c2c585c70102 0x30c1df87b88083)) (q (w 0xa7c00987c10082 0x6e020801a8087 0x2a40098041005d 0x10c05580150266) (w 0x122c07a8104805f 0x1b2438887030e1a 0x14439340458e12 0x1640e881d30916))) (q (q (w 0x94c0ad81270392 0x162c2e3804500ce 0x1160d586450336 0x1b0439285350e95) (w 0x184c20b80450e1e 0x1161268331032e 0x73c39380630e99 0x19c129805702b6)) (q (w 0x52c1df83090186 0x171c0cb85f908ae 0x294021819b0b16 0xcc401f843f005e) (w 0x10dc3a24047849a 0x11438582150e42 0x184c3258047082e 0x1142022c043032e)))))) (q (q (q (q (q (w 0x1c3c38587110916 0x3b4315804d0082 0x17c07b86be808f 0x20e422b87d1082e) (w 0x3fc1b8818f077e 0x11c00980450266 0x19740cb8605005e 0xbe021804d0356)) (q (w 0x72a01bc00f006e 0x91422b40438142 0x1d8c1f4803f008b 0x52c26a816e80a3) (w 0xc0202ac8cb0a82 0x118c02a85410046 0x8e10680b70052 0x15634b80c70249))) (q (q (w 0x56c3b98059039d 0x7dc033825308f6 0x12c00d801300aa 0x7d402883310266) (w 0x1341068029016e 0x171c0cb86050bf2 0x3b4329819b0b16 0x3c01b801b8046)) (q (w 0x21c11387108047 0x2a4009403780ce 0x19fc2d2813880ab 0x1143b140578e06) (w 0x1834009404587d2 0x50c0eb80ce80c7 0x694063869680cb 0x1a92036c70303fa)))) (q (q (q (w 0x694012c74d004a 0x66c2e3806d003e 0x1c2a036c1370026 0x4dc009806d0082) (w 0x10c403f83bf0266 0x8c00780930a6e 0x40c04580248083 0x960cd85c702be)) (q (w 0x8e01188990081 0x1f4a020c1490e21 0x1040fb822f0076 0x16ec2c58653004e) (w 0x65c0cd80ed0c0a 0x16400988a904b2 0x165c03283bf0092 0x4cc25387c10f72))) (q (q (w 0x20e4020402781ba 0x2c4347403b8266 0x7dc021872b021e 0x12609981bb0076) (w 0x150407380330b2e 0x1ce12981988067 0x4a03ac16b0025 0x21ec009407980f2)) (q (w 0x20e0d6855480f7 0x4a043c7770025 0x12dc009408d8402 0x2460d6835a811f) (w 0x4a042c0850025 0x1884009404f809e 0x860108012812b 0x1c201ec1ad0079))))) (q (q (q (q (w 0x27c0094071835a 0x1de03b8012812f 0x62009c29f0025 0x24bc06d4019800e) (w 0x1be03782c68133 0x3c003804d0069 0x26e02a823a806b 0x66c02b85c700cd)) (q (w 0x31c05f405782be 0x1d2438580190d46 0x1ac0848042813f 0x171c0dd854110ea) (w 0x10e00780190336 0x50422180bd00b5 0xdc416b8053081e 0x10c0318083007a))) (q (q (w 0x177c43781bb1012 0x64003804d00de 0xf62a08035001e 0x3611a88f50019) (w 0xd2021c00700ed 0x1b1400640538c7e 0x15c1b8870b0476 0x202402180530122)) (q (w 0xf40cd81bb0b76 0x3c00c804d1132 0xdc40bb400d806a 0x12c2508038806b) (w 0x26c076862b009a 0x6400380bb0172 0x440098123003a 0x4e031800d001e)))) (q (q (q (w 0xe6009800d008d 0xe40d28025013d 0x34009800f0032 0x23b400f867e804b) (w 0xea01cc1970bf2 0x204023803d834a 0x10e0cd858b0b8e 0xffa023c63f0049)) (q (w 0x1c2c11d8189002e 0x64026802b0072 0x35c0808088802f 0x1e0404c86bc8057) (w 0x7c278823b029a 0x1c400b802b0116 0x940cd85bb008e 0x74009800f009a))) (q (q (w 0x23c004400d801a 0x35c0448087125e 0x165c31a40098e0e 0x3c006808500aa) (w 0x2c402a869e8027 0x7dc00c80130e7a 0x3400780850012 0x23d4044400980c6)) (q (w 0x1c1c01d89d50462 0xe9a009c00f000e 0x4541ba86d90792 0x5040c080bd07aa) (w 0x424395823f045e 0xb4139803104b2 0x165c02489d50462 0x7dc033815102ba))))))) (q (q (q (q (q (w 0x2423785410026 0x66c2c585c7094e 0x3b432982f70faa 0x3c00c800d000e) (w 0x1c0a009c00d13a2 0x1e7c16f87b310b2 0x50408481cb0f0a 0x5e00c805b017a)) (q (w 0x162c4048081042e 0x1c0cd81bb0b8e 0x3c0048013003a 0x5c11a807c803f) (w 0x7400388f50102 0x20240cd858b0b8e 0x24009801f0376 0xc0754017801e))) (q (q (w 0x1a443a88f1046a 0x134383802b11e6 0x3c009801f000e 0x171c00e8081001a) (w 0x24009819b0b16 0x37c11a875c8007 0x1c0c044879f11e6 0x226400387070e1e)) (q (w 0xc00b800f003e 0x66c2e3858b0102 0xe0048013003a 0x13400180c1001d) (w 0x2610280008007 0x8c0018029004d 0x245c2b68486801b 0x2d41c9815b051a)))) (q (q (q (w 0xec2e087b700ce 0xefc00080e31172 0xa403f87b903d6 0x1814232804d0f82) (w 0x340cd85c7032e 0x192006c0030046 0x3e03c80970cf6 0xa403f80330009)) (q (w 0x81435240138006 0x104040874d002f 0x1f043dc800f077e 0x162c2e380070052) (w 0x6400180130336 0x14001400d801a 0xa002c0030126 0x6a002c0050066))) (q (q (w 0x144e880031132 0x3e001802f000b 0x1b400880430e89 0x340078537077e) (w 0x640038003000a 0x5434b40078046 0x1e1401b87b30002 0x42405e815b00ea)) (q (w 0x1640a1814500f6 0x2e433f833b0932 0x171c0cb86130bf2 0xb7c003804d0336) (w 0x3438180050e1a 0x4e19d86dc801f 0x19fc12e803f0075 0x65c2fc800f0026))))) (q (q (q (q (w 0x1c0c002870d0006 0x1a007c70f001a 0x122430c4015812a 0x2740ea827d051a) (w 0x2435240198d12 0x1f7412e803f077e 0x1c8c3a6874b0032 0x56c00a81930102)) (q (w 0x1914006806700e6 0x171c0cb85f90356 0x1c026819b0b16 0x1e0078003000a) (w 0x1c00184310079 0x1d340d280168013 0x41df80090102 0x1c00884310a6e))) (q (q (w 0x140cd858b0b8e 0x232003c003009a 0x1c3c381867f0026 0x17e4232800d0e1a) (w 0x1c106801b032e 0xd2004c003000a 0xad2007c6a5018e 0x56c0078081009e)) (q (w 0x240fb806700e6 0x66c00085c70b16 0x144c0fa8465008a 0x14006820d0036) (w 0x22640038003009a 0x75433e4005800e 0xcc40e980210fba 0x2c12d845b0c8a)))) (q (q (q (w 0x1bf4245804d0252 0x1bfc37c80030dda 0x14da003c04d000a 0x1400181290016) (w 0x1bc2003c007009a 0x115c20b87b90a6a 0x1bec09486af0016 0x260cb8613009a)) (q (w 0x1400186ed000e 0x1740304007809a 0x1bc4028867d0002 0xc014820d0042) (w 0x13437e80070df2 0x360038899000a 0x14419882090001 0xc01480b70de2))) (q (w 0x3437d80070df2 0x1c44c8005009a 0x39c02f8000800f 0x2c22b84170d5e) (w 0x1c376804d0252 0x6001804d000a 0x400180090dd9 0x10f804d000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h45 h55 h57 h59 h61 h79 h80 h84 h95 h96 h97 h109 h111 h119 h126 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404649 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1286 u81 81) u90 90) u121 121),Z2270,Z3719⟩,⟨Z377,(R u34 (R u1 Z1669 1) 34),(R Z2642 u119 119),Z3906⟩,⟨(R Z613 u80 80),(R u98 Z1932 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4051⟩,⟨Z1025,(R u34 Z2122 34),Z3328,Z1025⟩⟩,⟨⟨(R u65 Z128 65),Z1394,(R u45 Z2338 45),Z3765⟩,⟨(R u65 Z446 65),Z1770,(R u84 Z2691 84),Z3932⟩,⟨Z671,(R Z1984 u55 55),Z3071,Z4108⟩,⟨(R u18 Z1081 18),Z2179,Z3456,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1470 u61 61),Z2446,Z3817⟩,⟨Z516,(R u34 Z1802 34),(R Z2750 u119 119),Z3957⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2028,(R u127 (R u126 Z3152 126) 127),Z4145⟩,⟨Z1158,Z2224,Z3575,Z1158⟩⟩,⟨⟨Z330,(R u96 Z1529 96),Z2511,Z3861⟩,⟨(R u79 Z551 79),(R u45 Z1867 45),Z2872,Z4025⟩,⟨Z936,Z2057,(R (R u126 Z3227 126) u128 128),Z936⟩,⟨(R u96 Z1217 96),Z2250,Z3635,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),(R u45 Z2281 45),Z3725⟩,⟨(R Z400 u80 80),(R u98 Z1739 98),Z2647,Z3913⟩,⟨Z618,(R u98 Z1943 98),(R u57 Z2968 57),Z4057⟩,⟨Z1038,(R u98 Z2145 98),Z3337,Z1038⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R Z1420 u20 20) u32 32),Z2370,Z3786⟩,⟨(R u65 Z452 65),Z1780,Z2707,Z3938⟩,⟨Z703,(R (R Z2005 u111 111) u119 119),(R Z3093 u59 59),Z4115⟩,⟨(R u18 Z1094 18),(R Z2195 u59 59),Z3493,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1479,Z2456,Z3829⟩,⟨Z528,(R u98 Z1826 98),Z2757,Z3985⟩,⟨Z788,Z2039,(R u126 Z3209 126),Z4156⟩,⟨(R (R Z1177 u95 95) u119 119),Z2229,Z3582,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z335 79),(R u63 Z1566 63),(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨Z558,Z1894,(R Z2884 u55 55),Z4030⟩,⟨Z961,(R u45 Z2065 45),(R u63 Z3246 63),Z961⟩,⟨(R u96 Z1228 96),Z2255,Z3642,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1366 u59 59),(R (R u45 Z2299 45) u61 61),Z3738⟩,⟨(R u1 Z417 1),Z1752,(R Z2670 u20 20),Z3920⟩,⟨(R u45 Z637 45),Z1955,(R (R (R Z3015 u90 90) u114 114) u121 121),Z4063⟩,⟨Z1063,(R u98 Z2154 98),Z3392,Z1063⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R u84 Z1437 84) 96),(R Z2377 u109 109),Z3795⟩,⟨Z471,Z1791,(R (R Z2726 u55 55) u61 61),Z3945⟩,⟨(R Z719 u80 80),Z2011,Z3111,Z4120⟩,⟨Z1132,Z2211,Z3531,Z1132⟩⟩,⟨⟨Z261,(R Z1495 u95 95),Z2460,Z3835⟩,⟨(R u79 Z539 79),(R u98 Z1837 98),(R u126 Z2781 126),Z4005⟩,⟨(R u18 (R u1 Z833 1) 18),Z2043,(R u126 Z3213 126),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,Z2235,Z3594,Z1182⟩⟩,⟨⟨Z342,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2597,Z3884⟩,⟨Z571,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z4038⟩,⟨(R u84 (R u82 Z998 82) 84),(R u57 (R u45 Z2076 45) 57),(R u63 Z3269 63),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u57 Z1242 57),Z2259,Z3680,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1389 u95 95),(R u45 Z2330 45),Z3760⟩,⟨(R u1 Z424 1),Z1765,Z2679,Z3926⟩,⟨(R u79 Z647 79),Z1965,(R u127 Z3061 127),Z4099⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2161 98),Z3422,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),Z1447,(R u63 (R u45 Z2394 45) 63),Z3806⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1796 u97 97),Z2744,Z3952⟩,⟨(R Z723 u80 80),Z2020,(R Z3119 u128 128),Z4136⟩,⟨(R Z1151 u55 55),(R Z2219 u111 111),Z3542,(R Z1151 u55 55)⟩⟩,⟨⟨Z300,Z1500,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3849⟩,⟨(R u79 Z545 79),(R u45 Z1854 45),(R (R Z2802 u86 86) u114 114),Z4018⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2051,(R u126 Z3223 126),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2241,Z3613,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨(R u79 Z346 79),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2616 u55 55) u59 59),Z3896⟩,⟨Z584,(R u34 Z1916 34),(R Z2911 u128 128),Z4044⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2094,Z3318,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u57 Z1251 57),Z2266,Z3686,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1297 18),Z2271,Z3721⟩,⟨Z378,(R u34 (R Z1729 u2 2) 34),(R Z2643 u119 119),Z3907⟩,⟨(R Z614 u80 80),(R u98 Z1936 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4053⟩,⟨Z1027,(R u34 Z2125 34),Z3331,Z1027⟩⟩,⟨⟨(R u65 Z129 65),Z1397,(R u126 Z2367 126),Z3773⟩,⟨(R u65 Z447 65),Z1777,(R u84 Z2692 84),Z3934⟩,⟨Z687,Z1985,Z3085,Z4109⟩,⟨(R u18 Z1083 18),Z2185,Z3458,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1471 u61 61),Z2448,Z3823⟩,⟨Z520,(R u34 Z1810 34),(R Z2752 u119 119),Z3959⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2029,(R u127 (R u126 Z3154 126) 127),Z4149⟩,⟨Z1161,Z2226,Z3577,Z1161⟩⟩,⟨⟨(R u79 Z331 79),(R u126 (R u96 Z1530 96) 126),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3866⟩,⟨(R u79 Z555 79),Z1868,(R Z2880 u55 55),Z4026⟩,⟨Z937,Z2060,(R (R u126 Z3229 126) u128 128),Z937⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2252,Z3637,(R u96 (R u84 Z1225 84) 96)⟩⟩⟩,⟨⟨⟨Z88,Z1341,(R u45 Z2285 45),Z3733⟩,⟨(R Z401 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2652,Z3914⟩,⟨Z624,(R u98 Z1944 98),(R u57 Z2969 57),Z4059⟩,⟨Z1039,(R u98 Z2148 98),Z3339,Z1039⟩⟩,⟨⟨(R u84 Z175 84),(R u96 (R u84 Z1425 84) 96),(R u126 Z2371 126),Z3787⟩,⟨Z455,Z1781,(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨Z704,(R (R Z2008 u111 111) u119 119),(R Z3094 u59 59),Z4116⟩,⟨Z1100,(R Z2196 u59 59),Z3495,Z1100⟩⟩,⟨⟨(R u65 Z238 65),Z1480,Z2457,Z3830⟩,⟨Z532,(R u98 Z1827 98),Z2763,Z3993⟩,⟨Z790,Z2040,(R u126 Z3210 126),Z4158⟩,⟨(R (R Z1179 u95 95) u119 119),Z2230,Z3585,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u63 Z1568 63),(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨Z562,(R (R Z1900 u97 97) u109 109),Z2897,Z4032⟩,⟨Z962,(R u57 Z2067 57),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z962⟩,⟨Z1235,Z2256,Z3644,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1367 u59 59),(R (R u45 Z2300 45) u61 61),Z3739⟩,⟨(R u1 Z420 1),Z1754,(R Z2671 u20 20),Z3922⟩,⟨(R u45 Z638 45),Z1958,(R u127 Z3049 127),Z4081⟩,⟨Z1064,(R u98 Z2157 98),Z3395,Z1064⟩⟩,⟨⟨(R u1 Z206 1),(R u96 (R u84 Z1438 84) 96),(R u63 (R u45 Z2385 45) 63),Z3799⟩,⟨Z486,Z1792,Z2731,Z3947⟩,⟨(R Z720 u80 80),Z2013,Z3113,Z4122⟩,⟨Z1135,Z2216,Z3538,Z1135⟩⟩,⟨⟨Z288,(R Z1496 u95 95),Z2472,Z3837⟩,⟨Z542,(R u98 Z1839 98),Z2782,Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),Z2045,(R u126 Z3220 126),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1185,Z2236,Z3595,Z1185⟩⟩,⟨⟨(R u79 Z343 79),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2598,Z3885⟩,⟨Z572,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z4039⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u45 Z2077 45),(R u63 Z3270 63),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R u57 Z1245 57),Z2261,Z3682,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1390 u95 95),(R u45 Z2331 45),Z3761⟩,⟨(R u65 Z434 65),Z1766,(R u84 Z2680 84),Z3928⟩,⟨(R u79 Z656 79),(R Z1979 u55 55),(R u127 Z3062 127),Z4103⟩,⟨(R (R Z1072 u81 81) u86 86),Z2166,Z3427,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z213 1),Z1453,(R u63 (R u45 Z2396 45) 63),Z3810⟩,⟨(R (R Z510 u66 66) u90 90),Z1799,Z2745,Z3953⟩,⟨(R u79 Z761 79),Z2021,(R Z3120 u128 128),Z4137⟩,⟨(R Z1153 u55 55),(R Z2221 u111 111),Z3543,(R Z1153 u55 55)⟩⟩,⟨⟨Z303,Z1506,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3854⟩,⟨Z547,Z1855,Z2859,Z4020⟩,⟨Z917,Z2052,(R (R u126 Z3224 126) u128 128),Z917⟩,⟨(R u84 Z1214 84),Z2242,Z3620,(R u84 Z1214 84)⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨Z587,(R u34 Z1917 34),(R u57 Z2920 57),Z4045⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3323,(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u57 Z1254 57),Z2267,Z3688,(R u57 Z1254 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),Z2273,Z3722⟩,⟨Z383,(R u98 Z1735 98),(R Z2645 u119 119),Z3909⟩,⟨(R Z616 u80 80),(R u98 Z1937 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4054⟩,⟨Z1032,(R u34 Z2128 34),Z3333,Z1032⟩⟩,⟨⟨(R u65 Z130 65),Z1398,Z2368,Z3774⟩,⟨(R u65 Z449 65),Z1778,(R u84 Z2693 84),Z3935⟩,⟨Z694,Z1988,Z3086,Z4110⟩,⟨(R u18 Z1087 18),(R Z2191 u59 59),Z3488,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1472 u61 61),Z2450,Z3826⟩,⟨Z521,(R u34 Z1811 34),Z2753,Z3981⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2030,(R u127 Z3165 127),Z4153⟩,⟨Z1167,Z2227,Z3578,Z1167⟩⟩,⟨⟨Z333,(R u126 Z1536 126),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3868⟩,⟨(R u79 Z556 79),(R u45 Z1872 45),(R Z2881 u55 55),Z4028⟩,⟨(R u84 Z950 84),Z2063,(R u63 Z3235 63),(R u84 Z950 84)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2253,Z3639,(R u96 (R u84 Z1226 84) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1363 u59 59),(R u45 Z2294 45),Z3735⟩,⟨(R Z403 u80 80),Z1746,Z2653,Z3916⟩,⟨(R u45 Z625 45),(R u98 Z1948 98),(R Z2991 u62 62),Z4060⟩,⟨Z1043,(R u98 Z2151 98),Z3341,Z1043⟩⟩,⟨⟨(R u84 Z187 84),(R u96 Z1426 96),(R u126 Z2374 126),Z3789⟩,⟨Z459,Z1789,(R (R Z2722 u55 55) u61 61),Z3943⟩,⟨Z716,(R (R Z2009 u111 111) u119 119),(R Z3096 u59 59),Z4118⟩,⟨Z1129,Z2204,Z3496,Z1129⟩⟩,⟨⟨(R u65 Z239 65),Z1481,Z2458,Z3831⟩,⟨(R Z533 u15 15),(R u98 Z1828 98),(R Z2778 u62 62),Z3995⟩,⟨Z792,Z2041,(R u126 Z3211 126),Z4160⟩,⟨(R (R Z1180 u95 95) u119 119),Z2231,Z3591,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z1571 63),(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨Z565,(R (R Z1903 u97 97) u109 109),Z2901,Z4034⟩,⟨Z963,(R u57 (R u45 Z2070 45) 57),(R u127 Z3253 127),Z963⟩,⟨Z1236,Z2257,Z3651,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1387,(R (R u45 Z2302 45) u61 61),Z3756⟩,⟨(R u1 Z421 1),Z1763,(R Z2673 u20 20),Z3923⟩,⟨(R u79 Z645 79),Z1959,(R u127 Z3050 127),Z4085⟩,⟨Z1065,(R u98 Z2158 98),Z3397,Z1065⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1439 96),(R u63 Z2388 63),Z3800⟩,⟨Z492,(R Z1794 u97 97),Z2732,Z3949⟩,⟨(R Z721 u80 80),Z2016,Z3117,Z4133⟩,⟨Z1141,(R Z2217 u111 111),Z3539,Z1141⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R Z1497 u95 95),(R (R Z2482 u111 111) u128 128),Z3847⟩,⟨(R u79 Z543 79),(R u98 Z1840 98),(R u126 Z2787 126),Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),Z2046,(R u126 Z3221 126),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1192,Z2239,Z3596,Z1192⟩⟩,⟨⟨(R u79 Z344 79),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2604,Z3886⟩,⟨Z573,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),Z4041⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u57 Z2080 57),(R u63 Z3272 63),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1247,Z2262,Z3683,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1392 u95 95),(R u45 Z2333 45),Z3762⟩,⟨(R u65 Z437 65),Z1768,Z2681,Z3929⟩,⟨(R u79 Z658 79),(R Z1982 u55 55),(R u127 Z3063 127),Z4105⟩,⟨(R (R Z1074 u81 81) u86 86),Z2170,Z3428,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1464,(R u63 Z2399 63),Z3813⟩,⟨Z512,(R u34 Z1800 34),(R Z2747 u119 119),Z3955⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2025,(R Z3122 u128 128),Z4139⟩,⟨(R Z1154 u55 55),(R Z2222 u111 111),Z3572,(R Z1154 u55 55)⟩⟩,⟨⟨Z310,Z1508,Z2488,Z3858⟩,⟨Z548,(R u45 Z1860 45),Z2870,Z4022⟩,⟨Z934,Z2054,(R (R u126 Z3225 126) u128 128),Z934⟩,⟨(R u84 Z1215 84),Z2243,Z3632,(R u84 Z1215 84)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨Z601,(R u34 Z1922 34),(R u57 Z2922 57),Z4046⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3325,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z2268,Z3716,(R (R (R Z1283 u81 81) u90 90) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2275,Z3724⟩,⟨Z389,(R u98 Z1736 98),(R Z2646 u119 119),Z3912⟩,⟨(R Z617 u80 80),(R u98 Z1942 98),Z2965,Z4056⟩,⟨Z1037,(R u34 Z2131 34),Z3335,Z1037⟩⟩,⟨⟨Z146,Z1404,(R u126 Z2369 126),Z3784⟩,⟨(R u65 Z450 65),Z1779,Z2700,Z3936⟩,⟨Z695,Z1991,(R Z3092 u59 59),Z4112⟩,⟨(R u18 Z1089 18),(R Z2193 u59 59),Z3489,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1473 u61 61),Z2453,Z3828⟩,⟨Z522,(R u34 Z1813 34),Z2756,Z3983⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2031,(R u126 Z3208 126),Z4154⟩,⟨(R Z1176 u95 95),Z2228,Z3579,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),(R u126 (R u96 Z1542 96) 126),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨(R u79 Z557 79),Z1881,(R Z2883 u55 55),Z4029⟩,⟨(R u84 Z952 84),Z2064,(R u63 Z3236 63),(R u84 Z952 84)⟩,⟨(R u84 Z1227 84),Z2254,Z3641,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1364 u59 59),(R (R u45 Z2297 45) u61 61),Z3737⟩,⟨Z406,Z1751,Z2664,Z3918⟩,⟨(R u45 Z628 45),(R u98 Z1949 98),(R u126 Z3003 126),Z4061⟩,⟨Z1044,(R u98 Z2152 98),Z3359,Z1044⟩⟩,⟨⟨Z194,(R u96 Z1427 96),(R u126 Z2375 126),Z3794⟩,⟨Z460,Z1790,(R (R Z2724 u55 55) u61 61),Z3944⟩,⟨(R Z718 u80 80),(R (R Z2010 u111 111) u119 119),Z3100,Z4119⟩,⟨Z1130,Z2205,Z3521,Z1130⟩⟩,⟨⟨Z249,(R Z1494 u95 95),Z2459,Z3833⟩,⟨(R Z534 u15 15),(R u98 Z1836 98),(R Z2779 u62 62),Z3999⟩,⟨Z795,Z2042,(R u126 Z3212 126),Z4163⟩,⟨(R (R Z1181 u95 95) u119 119),Z2233,Z3593,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z341 79),(R u96 Z1643 96),Z2594,Z3883⟩,⟨Z567,Z1905,Z2904,Z4036⟩,⟨(R u84 (R u82 Z997 82) 84),(R u57 Z2074 57),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u57 Z1239 57),Z2258,Z3671,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1388 u95 95),Z2329,Z3758⟩,⟨(R u1 Z423 1),Z1764,Z2678,Z3924⟩,⟨(R u79 Z646 79),Z1962,(R u127 Z3051 127),Z4095⟩,⟨Z1069,(R u98 Z2160 98),Z3399,Z1069⟩⟩,⟨⟨(R u1 Z211 1),(R u84 Z1440 84),(R u63 Z2390 63),Z3803⟩,⟨Z498,(R Z1795 u97 97),Z2733,Z3950⟩,⟨Z722,Z2019,(R Z3118 u128 128),Z4135⟩,⟨Z1146,(R Z2218 u111 111),Z3540,Z1146⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R Z1499 u95 95),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3848⟩,⟨(R u79 Z544 79),Z1852,(R u126 Z2793 126),Z4017⟩,⟨(R u18 (R u1 Z840 1) 18),Z2047,(R u126 Z3222 126),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1198,Z2240,Z3602,Z1198⟩⟩,⟨⟨Z345,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z2615 u55 55) u59 59),Z3895⟩,⟨Z575,(R u34 Z1912 34),(R (R Z2910 u119 119) u128 128),Z4042⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u57 (R u45 Z2083 45) 57),Z3317,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u57 Z1248 57),Z2265,Z3684,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1393 u95 95),(R u45 Z2336 45),Z3763⟩,⟨(R u65 Z443 65),Z1769,(R u84 Z2682 84),Z3931⟩,⟨(R Z669 u109 109),(R Z1983 u55 55),(R Z3068 u121 121),Z4106⟩,⟨(R u18 Z1077 18),Z2174,Z3439,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1469 u61 61),Z2435,Z3816⟩,⟨Z515,(R u34 Z1801 34),(R Z2748 u119 119),Z3956⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2027,(R Z3123 u128 128),Z4143⟩,⟨(R Z1155 u55 55),Z2223,Z3574,(R Z1155 u55 55)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1526 u32 32) u62 62),(R u57 Z2499 57),Z3860⟩,⟨(R u79 Z550 79),(R u45 Z1866 45),Z2871,Z4023⟩,⟨Z935,Z2055,(R (R u126 Z3226 126) u128 128),Z935⟩,⟨(R u96 Z1216 96),Z2249,Z3633,(R u96 Z1216 96)⟩⟩,⟨⟨Z376,(R u34 (R u1 Z1668 1) 34),(R Z2641 u119 119),Z3902⟩,⟨(R Z612 u80 80),Z1929,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4048⟩,⟨Z1023,Z2117,Z3327,Z1023⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z2269,Z3718,(R (R (R Z1285 u81 81) u90 90) u121 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
