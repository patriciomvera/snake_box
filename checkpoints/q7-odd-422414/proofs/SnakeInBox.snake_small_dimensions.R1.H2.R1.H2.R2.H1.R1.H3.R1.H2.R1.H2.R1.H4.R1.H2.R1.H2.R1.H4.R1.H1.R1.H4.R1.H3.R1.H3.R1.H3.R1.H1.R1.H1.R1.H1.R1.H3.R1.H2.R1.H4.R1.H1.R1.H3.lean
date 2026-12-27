import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2491317 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 31339772796967) (lf 958565) (lf 3408231)) (node (lf 3422773267) (lf 1135011022429913260) (lf 9298240007368016167116) (lf 15704342544)) (node (lf 1288046537603203086) (lf 7315497035) (lf 1121530463204868280) (lf 16107044899)) (node (lf 129204227498123) (lf 52232641470487) (lf 3211559) (lf 15704342629))) (node (node (lf 10134610055) (lf 31339772813337) (lf 1908841) (lf 3408241)) (node (lf 17044108140563) (lf 125358554317000) (lf 13577380161132188991568) (lf 15435874328)) (node (lf 1384611) (lf 12322848423588720590862) (lf 139104597410012) (lf 16643981358)) (node (lf 15906349229) (lf 66526426882133) (lf 3473719) (lf 138554572243056))) (node (node (lf 5033517067) (lf 1116994424628740264) (lf 136904835670185) (lf 3473785)) (node (lf 117659959222418) (lf 127008023044231) (lf 203416228479026) (lf 16643981340)) (node (lf 56628003266567) (lf 16174948559) (lf 3293443) (lf 12483076154)) (node (lf 131953275011240) (lf 14832722075) (lf 3227973) (lf 131953275011240))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 1062978719843958954) (lf 3539327)) (node (lf 32437673631771) (lf 15638143177) (lf 66528306077785) (lf 16912449566)) (node (lf 12416524455) (lf 6241820755) (lf 3375385) (lf 13825253454)) (node (lf 819754100241744018) (lf 6376054863) (lf 3178833) (lf 819754100241744018)))) (node (node (node (lf 1204363) (lf 1396146674501828630) (lf 2007269) (lf 3211625)) (node (lf 10403094675) (lf 12617973936) (lf 1974507) (lf 229400)) (node (lf 1288081172555022350) (lf 14027432139) (lf 70926889492573) (lf 16912449571)) (node (lf 1053936882281627786) (lf 12617996333166656798742) (lf 3359023) (lf 16643981413))) (node (node (lf 13355901063) (lf 66524279136281) (lf 66527500755017) (lf 3539313)) (node (lf 47830836387863) (lf 47833655336967) (lf 13577380161131920359472) (lf 16912449560)) (node (lf 1482921) (lf 14027448519) (lf 1139544861982818492) (lf 113261912113206)) (node (lf 25841409253391) (lf 66526426865689) (lf 3359035) (lf 25841409253391))) (node (node (lf 11476885643) (lf 1414163272303001626) (lf 9150666052578913616040) (lf 3375485)) (node (lf 48929945346057) (lf 1646665) (lf 8121131061) (lf 376862)) (node (lf 127005875298439) (lf 1728595) (lf 3449251) (lf 131953878499386)) (node (lf 32439150206995) (lf 14765605018) (lf 3211591) (lf 32439150206995))) (node (node (lf 43432789794823) (lf 68723570860061) (lf 68726792478765) (lf 196624)) (node (lf 12550627475) (lf 58829174300683) (lf 13872528070710125199416) (lf 12215148598)) (node (lf 8560118009301034123400) (lf 14564368595) (lf 3359007) (lf 131955220676686)) (node (lf 4094074931) (lf 1810649) (lf 3342675) (lf 4094074931)))) (node (node (node (lf 1105927) (lf 101717107957911) (lf 56631493189671) (lf 3441003)) (node (lf 12013756563) (lf 811075) (lf 1925327) (lf 376856)) (node (lf 352291) (lf 15906513101) (lf 14020102025498824900700) (lf 548910)) (node (lf 4094009387) (lf 119311441649815) (lf 3506479) (lf 128658296356966))) (node (node (lf 22541666230281) (lf 11511308765289750364200) (lf 108807456308923179341512744) (lf 3473779)) (node (lf 47830836371475) (lf 98530627489893313900199942) (lf 16175145137) (lf 12214255644)) (node (lf 1876149) (lf 44535523155985) (lf 8658067569) (lf 126456051843126)) (node (lf 1360112928808026126) (lf 136903762043093) (lf 3506491) (lf 1360112928808026126))) (node (node (lf 24740957921293) (lf 103916399648923) (lf 58830516477995) (lf 3473789)) (node (lf 10330428896601853558792) (lf 4899528713) (lf 112434676557187076642734132) (lf 13825064990)) (node (lf 1384489) (lf 5839151123) (lf 3383707) (lf 14362001475)) (node (lf 3959873587) (lf 68725718556701) (lf 3244363) (lf 3959873587))) (node (node (lf 44531361882121) (lf 11658900734477227950124) (lf 139104396091627) (lf 1335312)) (node (lf 51129237069837) (lf 15772262603) (lf 136905641238745) (lf 13825761358)) (node (lf 58827831877675) (lf 16443449557) (lf 3490079) (lf 15369683030)) (node (lf 12416622771) (lf 1859683) (lf 3490135) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 101167352135830) (lf 1612345298024710182) (lf 3244397)) (node (lf 29139004497941) (lf 1876169) (lf 70926084186217) (lf 13825064984)) (node (lf 1400995) (lf 52232104534087) (lf 139104664527069) (lf 1876014)) (node (lf 12684992683) (lf 118761685926038) (lf 3391797) (lf 131957099724906))) (node (node (lf 1138699) (lf 16711622839) (lf 136904835915945) (lf 3375481)) (node (lf 118209782145171) (lf 127008023060679) (lf 6644457523) (lf 1875996)) (node (lf 56628003282983) (lf 62127843385361) (lf 3187075) (lf 138550679928886)) (node (lf 62125695688721) (lf 16711885013) (lf 3350935) (lf 62125695688721))) (node (node (lf 25839664226315) (lf 103366643826858) (lf 1630361895557480490) (lf 3408255)) (node (lf 10330573028832560971784) (lf 14564270279) (lf 1135043461982748852) (lf 15435874334)) (node (lf 3825606697) (lf 14430134419) (lf 3490065) (lf 16107044931)) (node (lf 102816619602099) (lf 2072797) (lf 3440975) (lf 102816619602099))) (node (node (lf 10035389090457605750792) (lf 139100906021045) (lf 139104396091597) (lf 13825064976)) (node (lf 10478164998020038606868) (lf 15772246155) (lf 136905574121688) (lf 1876131)) (node (lf 90067113590792198824411146) (lf 52232775721043) (lf 3227941) (lf 136353804124246)) (node (lf 12416622741) (lf 128658163130530) (lf 3514795) (lf 12416622741))))) (node (node (node (node (lf 1138823) (lf 31339772698647) (lf 1876195) (lf 3424615)) (node (lf 5570256915) (lf 1548473) (lf 8855504637150434525356) (lf 16107044880)) (node (lf 10551960965571011592206) (lf 6241787981) (lf 2072701) (lf 16107462768)) (node (lf 129205167022219) (lf 47834326425623) (lf 3162411) (lf 15705350250))) (node (node (lf 11208351879) (lf 66524279136309) (lf 66528037642343) (lf 3441009)) (node (lf 47830433718291) (lf 1630279) (lf 13577380161132188991536) (lf 15704342552)) (node (lf 1417379) (lf 12322848423038629232654) (lf 139104597409980) (lf 16912449582)) (node (lf 8707709976289488486540) (lf 48934106603545) (lf 3506487) (lf 138555109113976))) (node (node (lf 80396297311661228071944203) (lf 1531963) (lf 9150666052579048063144) (lf 3539321)) (node (lf 117659959222406) (lf 1035945575865450695) (lf 2007157) (lf 16912449564)) (node (lf 88859811120682653817520134) (lf 16174948557) (lf 3326211) (lf 15369453626)) (node (lf 1466419) (lf 14765670602) (lf 3260741) (lf 1466419))) (node (node (lf 25840603750411) (lf 1548349) (lf 1941613) (lf 3277185)) (node (lf 32437539397651) (lf 8560262142083443769480) (lf 70926621024345) (lf 376867)) (node (lf 15637749927) (lf 7852433491) (lf 3424537) (lf 15369617486)) (node (lf 837768498751226002) (lf 6376054815) (lf 3211601) (lf 837768498751226002)))) (node (node (node (lf 1335435) (lf 1396146674501730326) (lf 1892455) (lf 3342697)) (node (lf 10403111059) (lf 581699) (lf 1974503) (lf 245784)) (node (lf 10551960965571011592206) (lf 14832738507) (lf 70926889492541) (lf 16912769148)) (node (lf 1053944578863022218) (lf 12617996332616565440534) (lf 3408175) (lf 16644874360))) (node (node (lf 13356032135) (lf 66524279119897) (lf 66527500754985) (lf 3359091)) (node (lf 47830433718279) (lf 56630687948871) (lf 16175177937) (lf 245788)) (node (lf 1876137) (lf 936862535504150670) (lf 1056863) (lf 117659958689846)) (node (lf 1360113478899417126) (lf 66526426767385) (lf 3391803) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 1414163272302936090) (lf 1925227) (lf 3391869)) (node (lf 48929945329673) (lf 5436416071) (lf 8389566549) (lf 12214255646)) (node (lf 819747502366670982) (lf 5839167571) (lf 3482023) (lf 136351925076026)) (node (lf 3959857203) (lf 120960373571738) (lf 3342663) (lf 3959857203))) (node (node (lf 43433863667727) (lf 68723570810909) (lf 68727060930637) (lf 229392)) (node (lf 12550627467) (lf 12175202411205714526218) (lf 13872528070710125068344) (lf 12483584058)) (node (lf 1400875) (lf 14832804051) (lf 3408159) (lf 136353267253326)) (node (lf 4094107701) (lf 1810641) (lf 3539285) (lf 4094107701)))) (node (node (node (lf 4764803079) (lf 101717107859607) (lf 1612345848116297798) (lf 3457387)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 1892559) (lf 12214255640)) (node (lf 417827) (lf 15906611405) (lf 14020102025498824900668) (lf 13825065006)) (node (lf 4094042157) (lf 118211661586583) (lf 3522863) (lf 131956831289446))) (node (node (lf 40133852274697) (lf 12416639157) (lf 108807751456828358694338600) (lf 3539315)) (node (lf 30238650327047) (lf 98531217821732469624815622) (lf 132507057856721) (lf 12482723868)) (node (lf 1026919682631073954) (lf 44535523123217) (lf 8658034801) (lf 128655075131446)) (node (lf 1450033) (lf 14564384969) (lf 3522875) (lf 1450033))) (node (node (lf 42333143965709) (lf 103916399583387) (lf 1630362445917470794) (lf 3539325)) (node (lf 10330573011789929414664) (lf 5973352521) (lf 139104933028053) (lf 14362001438)) (node (lf 3288670247) (lf 12470386349580669698066) (lf 3391755) (lf 1876035)) (node (lf 3691405331) (lf 68725718491165) (lf 3293515) (lf 3691405331))) (node (node (lf 44533509398537) (lf 12685107381) (lf 139104127639757) (lf 376848)) (node (lf 51131384569883) (lf 13758980235) (lf 136905641238713) (lf 14362001443)) (node (lf 32438747488267) (lf 16443482325) (lf 3522847) (lf 126458199326806)) (node (lf 12685058227) (lf 7181492323) (lf 3539287) (lf 12685058227)))) (node (node (node (lf 4764917767) (lf 101167352037526) (lf 15638257831) (lf 3342701)) (node (lf 46731190542357) (lf 1745101) (lf 62129722695729) (lf 14362001432)) (node (lf 1466531) (lf 43435743043599) (lf 139104664527037) (lf 15435874350)) (node (lf 15906218155) (lf 118761685827734) (lf 3359031) (lf 136355146301546))) (node (node (lf 5033287691) (lf 136901614297257) (lf 136905372803273) (lf 3408249)) (node (lf 118209782145159) (lf 118210990497927) (lf 203417436569682) (lf 15435874332)) (node (lf 56628540153895) (lf 12396716465226540220488) (lf 3195139) (lf 12482797626)) (node (lf 62125695672337) (lf 16711885001) (lf 3547567) (lf 62125695672337))) (node (node (lf 43431850270727) (lf 103366643826842) (lf 15906726091) (lf 3441023)) (node (lf 1269787) (lf 15638012103) (lf 1117027413064843444) (lf 15704342558)) (node (lf 7046832169) (lf 117661972979858) (lf 3522833) (lf 16643981379)) (node (lf 102816485367955) (lf 16980353229) (lf 3457359) (lf 102816485367955))) (node (node (lf 1812127763) (lf 139100906021037) (lf 139104396091565) (lf 14362001424)) (node (lf 10478164998020038606860) (lf 1053955576194228362) (lf 136905574121656) (lf 15435874339)) (node (lf 90068884532266470469812234) (lf 48934106587159) (lf 3260709) (lf 138552827412566)) (node (lf 16443187381) (lf 827491) (lf 3162467) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 30239992635415) (lf 1908965) (lf 3457383)) (node (lf 5570453523) (lf 1548465) (lf 9298226494919463764140) (lf 16643981328)) (node (lf 1288081172555055126) (lf 7315529805) (lf 70926889558125) (lf 16643981347)) (node (lf 837764100167843978) (lf 12617996333166656897094) (lf 3244331) (lf 16107044965))) (node (node (lf 13355835527) (lf 31339772715033) (lf 62129454243913) (lf 3457393)) (node (lf 17044108140551) (lf 47834058006599) (lf 13577312604388730732592) (lf 16107044888)) (node (lf 1482915) (lf 114912858300615) (lf 139104597278908) (lf 102266795671606)) (node (lf 26941189349415) (lf 66526426882121) (lf 3522871) (lf 26941189349415))) (node (node (lf 10403045515) (lf 11584825526706189451290) (lf 8855486620552901755048) (lf 3187075)) (node (lf 31337759301653) (lf 963883583378350214) (lf 8389599349) (lf 286750)) (node (lf 100616656707719) (lf 16174948553) (lf 3350935) (lf 126456320278586)) (node (lf 32439284441139) (lf 120960373571738) (lf 3293509) (lf 32439284441139))) (node (node (lf 43432789794827) (lf 33539064504349) (lf 68727060930667) (lf 3309953)) (node (lf 32437673615379) (lf 1663051) (lf 70926621024313) (lf 1335342)) (node (lf 15637815465) (lf 5704933397) (lf 3391773) (lf 126457662455886)) (node (lf 1482805) (lf 6375989279) (lf 3244369) (lf 1482805)))) (node (node (node (lf 1335443) (lf 1396146124410372118) (lf 57731273482279) (lf 3359083)) (node (lf 12013723795) (lf 614467) (lf 1974479) (lf 286744)) (node (lf 1335331) (lf 15906480331) (lf 70926889361469) (lf 12214255662)) (node (lf 1417261) (lf 119311441748167) (lf 3440943) (lf 16912449637))) (node (node (lf 7305658333200028598407) (lf 66524279021593) (lf 66528037642313) (lf 3391859)) (node (lf 47832447000599) (lf 47834057990151) (lf 16175177905) (lf 1335324)) (node (lf 1482925) (lf 1712209) (lf 25636634718) (lf 12214640694)) (node (lf 1360113478899417102) (lf 12691900403601495457864) (lf 3440955) (lf 1360113478899417102))) (node (node (lf 13624500363) (lf 1414162721943142426) (lf 59930565173291) (lf 3416479)) (node (lf 48932092846101) (lf 5973286983) (lf 8389566517) (lf 12482723870)) (node (lf 1035927981128999074) (lf 47834460741651) (lf 3514795) (lf 138550948364346)) (node (lf 3557187603) (lf 14094516378) (lf 3162443) (lf 3557187603))) (node (node (lf 13825597578) (lf 68723570745373) (lf 68727060930605) (lf 245776)) (node (lf 102264984453258) (lf 12175328511995280900106) (lf 13872496542763149099064) (lf 1335363)) (node (lf 32438747504683) (lf 16443416787) (lf 3440927) (lf 138552290541646)) (node (lf 7852204085) (lf 1777873) (lf 3424599) (lf 7852204085)))) (node (node (node (lf 1543626759) (lf 100617327796375) (lf 1612345848116297766) (lf 3539307)) (node (lf 14161436819) (lf 1679561) (lf 131957100691662) (lf 12482723864)) (node (lf 811043) (lf 1695823) (lf 14020102025498824769596) (lf 14362001454)) (node (lf 7315267629) (lf 118761685926086) (lf 3277107) (lf 136354877866086))) (node (node (lf 11275411590) (lf 136901614297269) (lf 108807751488355205353373736) (lf 3342709)) (node (lf 47830836371463) (lf 118211393167559) (lf 132507057660081) (lf 13825064988)) (node (lf 1368103) (lf 62127843434513) (lf 1729453183732744304) (lf 131953610063926)) (node (lf 26941189365777) (lf 16711885015) (lf 3244349) (lf 26941189365777))) (node (node (lf 13691363466) (lf 102816351084699) (lf 1630362445917470762) (lf 3359103)) (node (lf 10330573028832560988180) (lf 7047159881) (lf 139104933028021) (lf 827422)) (node (lf 3825541159) (lf 14430150867) (lf 3375377) (lf 15435874371)) (node (lf 3959840787) (lf 1810645) (lf 3342667) (lf 3959840787))) (node (node (lf 10035244958226898321416) (lf 12685107373) (lf 139104127639725) (lf 12214255632)) (node (lf 10478020865789331144716) (lf 15772278987) (lf 136905641107641) (lf 14362632278)) (node (lf 58827831894059) (lf 9003002018649834406036) (lf 3178789) (lf 128657222615126)) (node (lf 16443154611) (lf 106993846205060452603936802) (lf 3277145) (lf 16443154611)))) (node (node (node (lf 4765048839) (lf 100617260679318) (lf 128108608413863) (lf 3285391)) (node (lf 12080816274) (lf 1876173) (lf 70926084153393) (lf 827416)) (node (lf 1859747) (lf 12322848423588720623686) (lf 139104664395965) (lf 15704342574)) (node (lf 12685025453) (lf 118211594469526) (lf 3408183) (lf 138554169589866))) (node (node (lf 2885902347) (lf 16711622837) (lf 136905372803241) (lf 3424633)) (node (lf 100065692762246) (lf 127008023109831) (lf 203417436569650) (lf 15704342556)) (node (lf 30239724199943) (lf 14027448525) (lf 3227907) (lf 113262180548666)) (node (lf 16174686381) (lf 14832787659) (lf 3178821) (lf 16174686381))) (node (node (lf 25840603766799) (lf 103366643761306) (lf 15906726059) (lf 3473791)) (node (lf 17044376608787) (lf 14564335817) (lf 1135041811574325428) (lf 16107044894)) (node (lf 7046897705) (lf 1744981) (lf 3391763) (lf 16912449603)) (node (lf 102816619585683) (lf 16980353237) (lf 3490127) (lf 102816619585683))) (node (node (lf 3422740499) (lf 16980091061) (lf 132507057627309) (lf 1875984)) (node (lf 10478164998020038557708) (lf 1679437) (lf 136905573990584) (lf 15436374118)) (node (lf 102815948431499) (lf 52232775721031) (lf 3309861) (lf 15435874405)) (node (lf 16443220149) (lf 860261) (lf 3342691) (lf 16443220149))))) (node (node (node (node (lf 1335431) (lf 1396146674501828646) (lf 1941733) (lf 3178857)) (node (lf 82814444134824463330082835) (lf 1515697) (lf 9298240007367613317292) (lf 16912449552)) (node (lf 1288081172555055118) (lf 7315628109) (lf 70926889558077) (lf 16644333688)) (node (lf 1053944578930204834) (lf 12617996333166656897046) (lf 3309867) (lf 16108003440))) (node (node (lf 11208417415) (lf 66524279136297) (lf 62129454243881) (lf 3482023)) (node (lf 30238650343447) (lf 56630151028807) (lf 13577380161132188794928) (lf 16643981336)) (node (lf 1417385) (lf 14027448523) (lf 139104060407996) (lf 12214362166)) (node (lf 26941189349391) (lf 66526426882073) (lf 3211577) (lf 26941189349391))) (node (node (lf 11476787339) (lf 1414163272303001642) (lf 9150634525732254580904) (lf 3219847)) (node (lf 31337759301641) (lf 1035941177416278150) (lf 8121131093) (lf 1335326)) (node (lf 127005875314855) (lf 1080978823360118984) (lf 3416479) (lf 128655343566906)) (node (lf 3691421747) (lf 14765670554) (lf 3342661) (lf 3691421747))) (node (node (lf 25840603750407) (lf 33539064438813) (lf 62129722712109) (lf 3342721)) (node (lf 32437673615371) (lf 58829174317131) (lf 13872528070710125199448) (lf 12214255651)) (node (lf 15637881001) (lf 102762974726248130400632852) (lf 3522845) (lf 128656685744206)) (node (lf 3825639475) (lf 14832836817) (lf 3162451) (lf 3825639475)))) (node (node (node (lf 89070240874630) (lf 101717107957927) (lf 57731273252903) (lf 3391851)) (node (lf 14161207443) (lf 680003) (lf 1925351) (lf 1335320)) (node (lf 319523) (lf 14832771277) (lf 68727329366077) (lf 12482723886)) (node (lf 3288703019) (lf 119311441748119) (lf 3457327) (lf 16913309820))) (node (node (lf 13745036271623) (lf 11511025036863824265240) (lf 66528037642281) (lf 3424627)) (node (lf 30238650327059) (lf 56630151012359) (lf 16175145169) (lf 376860)) (node (lf 1876141) (lf 62127843434573) (lf 8658067577) (lf 15369420854)) (node (lf 1360113478899384334) (lf 14564384981) (lf 3473723) (lf 1360113478899384334))) (node (node (lf 15944059559947) (lf 103916399648939) (lf 59930564976683) (lf 3441021)) (node (lf 48932092846089) (lf 7047028807) (lf 7852433461) (lf 548894)) (node (lf 1035920284480454790) (lf 5704933395) (lf 3547567) (lf 13825065027)) (node (lf 32439284424723) (lf 1810525) (lf 3195211) (lf 32439284424723))) (node (node (lf 13825597574) (lf 11658617006051033448476) (lf 110016824881924623227781164) (lf 286736)) (node (lf 33537051025421) (lf 13893214411) (lf 13872528070709319761976) (lf 13825064995)) (node (lf 58827026571307) (lf 14832836821) (lf 3473695) (lf 14362124374)) (node (lf 93091568025198314593337364) (lf 14765719760) (lf 3473751) (lf 93091568025198314593337364)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 1612345848116068390) (lf 3178861)) (node (lf 15944596496403) (lf 1745097) (lf 1974385) (lf 548888)) (node (lf 1368227) (lf 44535523139655) (lf 14020102025498287898684) (lf 827438)) (node (lf 11879686315) (lf 972895731106496662) (lf 3309875) (lf 138553901154406))) (node (node (lf 13423149193) (lf 12416639145) (lf 136904835915977) (lf 3252619)) (node (lf 47832447049751) (lf 113812943986823) (lf 1085497268139327664) (lf 14362001436)) (node (lf 30239724216359) (lf 62127843418129) (lf 3162371) (lf 136351656640566)) (node (lf 26941189333009) (lf 136903762043081) (lf 3277117) (lf 26941189333009))) (node (node (lf 1171471) (lf 846779546229620890) (lf 1630362445917274154) (lf 3383707)) (node (lf 10330573028832560988168) (lf 14027399367) (lf 139104664330421) (lf 1875998)) (node (lf 7046766631) (lf 14295916691) (lf 3457297) (lf 15704342595)) (node (lf 92484965266054652776169490) (lf 1810637) (lf 3359055) (lf 92484965266054652776169490))) (node (node (lf 10035389090457605750796) (lf 16980091067) (lf 130307900154029) (lf 12482723856)) (node (lf 10478164980977407000588) (lf 13893197963) (lf 136904835801273) (lf 1335397)) (node (lf 58827026554891) (lf 1761367) (lf 3195173) (lf 131955757547606)) (node (lf 12685090997) (lf 126459139874978) (lf 3318163) (lf 12685090997)))) (node (node (node (lf 13355786375) (lf 1515577) (lf 1044962122311188646) (lf 3375473)) (node (lf 1237015) (lf 1876181) (lf 70926083956785) (lf 1875992)) (node (lf 10773348927599370633250) (lf 12322848423588720623630) (lf 139104127525053) (lf 16107044910)) (node (lf 15906250925) (lf 1777753) (lf 3424567) (lf 136355548954736))) (node (node (lf 5033385995) (lf 16711622825) (lf 132506789159081) (lf 3449251)) (node (lf 117657878806662) (lf 118211393151111) (lf 203417436438578) (lf 16107044892)) (node (lf 56628540203047) (lf 14027448521) (lf 3260675) (lf 117660227125306)) (node (lf 16174686377) (lf 14832787611) (lf 3195205) (lf 16174686377))) (node (node (lf 43432789811215) (lf 846779546229620890) (lf 130307900137643) (lf 3506559)) (node (lf 17044376608779) (lf 15638077641) (lf 2039929) (lf 16643981342)) (node (lf 11879653543) (lf 5973385299) (lf 3424531) (lf 117661569302606)) (node (lf 837769598330101922) (lf 16980353229) (lf 3539279) (lf 837769598330101922))) (node (node (lf 5570224147) (lf 16980091053) (lf 139104127393965) (lf 15435874320)) (node (lf 17044242358287) (lf 5436448843) (lf 136904768684216) (lf 15704809578)) (node (lf 129205167038635) (lf 52232775720983) (lf 3326245) (lf 15436914790)) (node (lf 1499191) (lf 893029) (lf 3359079) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6b23d2c2dd0541 0x195c2ff47a780ba 0x1ea632b85688bff 0x15b23d5c63f0b19) (w 0x18f23d6c6030c7e 0x18fc31147af8c7e 0x153c321463d8c7a 0x16223d8c57309d6)) (q (w 0x108c27345898cae 0x154432a852c8f67 0x1ede32b86388f6b 0x16a23dcc6570ca9) (w 0x152c30245a98cae 0x18e23dec4190f77 0x1efe29687b98f72 0xf0a3dbc7b70b35))) (q (q (w 0xc243d247c185ea 0x1f1632b861e8f87 0x153c2b946558caa 0x15662fc85588f8f) (w 0x9723e4c13f0355 0x162430f47cb82d6 0x1f3e32f852c8f9b 0x15cc296854f0cc1)) (q (w 0x163c313856e8ae7 0x1e4c0a387348fa3 0x1f560ba81ac8fa7 0xe6a3ebc6c90d9a) (w 0x128a3ecc2d705ba 0x108c3edc4ef0c7a 0x41a3eec52f08ca 0x66c29147df8fa2)))) (q (q (q (w 0x16340d747e18332 0x1f9637a800e8fc7 0x176a3f3c5510c91 0xc8432e87e98c4e) (w 0x17e42ee47eb8a5a 0x167a3f6c5910bbb 0x1fc610587ef8a92 0x15ac3f9c64d0b55)) (q (w 0x1fde385800e8feb 0x171a375c6eb001d 0x1fe62bf82930a8a 0x1fee1eb833f0541) (w 0xa8232dc65b0a59 0xf223fec3df07ba 0x1b2a3ffc3db05de 0x152c2c7480183a2))) (q (q (w 0xa82402c1af1007 0xf8c3bd4807867a 0xf8c3af48098dc2 0xf84369480b8da2) (w 0x3a405c80b07ca 0x195c2cd46f98df2 0x1ec63d88100901b 0x15c4105854d0b45)) (q (w 0x101c2048520901f 0x204e31f85ec9023 0x205e1c488158ada 0x15a625487c50ad1) (w 0x18a23e2c7ef0ad9 0x3a40cc4a90a9e 0x189c32e46e98dd2 0x6bc40dc52d0b1e))))) (q (q (q (q (w 0x207e2a78592903b 0x1762410c5f3035e 0xc841c488239026 0x209e326864a904b) (w 0xa822a6c54d0ae1 0x1bd4099482987aa 0x16f414946f58ee2 0x101c20485229057)) (q (w 0x1e3c3858132905b 0x47c2a2857e8e17 0x151c31684be8a8b 0x20be17b83c88aff) (w 0x972418c08f078d 0x20d60be883381d6 0x9d4144819704b1 0x20e613b825a906f))) (q (q (w 0xe6241dc27704b9 0x46c10e483d86b2 0x1fcc2ce483f822e 0x210e10682491083) (w 0xf1a422c1d10491 0x195c2eb484787b2 0x212629786e08baf 0x15ba425c7c50201)) (q (w 0x213e190884d8fd2 0x1a923d5c7ab0b3d 0x13fa428c6a90a62 0x213c0844853876a) (w 0x1c5242ac6c90e26 0x1dc242bc6c907c6 0x1b4a42cc6d707c6 0x17b42b783890212)))) (q (q (q (w 0x16342c785490a96 0x216e40b81088b1f 0x1b4242ec6c90e2a 0x1b22412c6d3104a) (w 0xf0a42fc71307ca 0x108c20b486185ee 0x1b7c1f2876a90c7 0x1b7c1f1877890cb)) (q (w 0xe24190875e90cf 0x15242a585ed0bb6 0x2094084856d0ade 0x1b96372800e8bdb) (w 0x3a412c83f001d 0xfcc36d46f18de2 0x6bc3e88108907f 0x53e08b814e90d3))) (q (q (w 0x1aea435c1f503c5 0x21b63a286d901c2 0x15c62b885f90cbd 0x96232fc5730211) (w 0x13ea437c27303b2 0x1892438c4050812 0xc4424346258a96 0x195c3064873880e)) (q (w 0x92a43ac6390c1b 0x90243bc26902ea 0x18ba43cc127025a 0x16b62d6862f8c7e) (w 0xbea32bc6570c55 0x21ee1e383cd0616 0x18ca43ec4c50a29 0x1834324487f8a9e)))))) (q (q (q (q (q (w 0x220e32b861e9103 0x2216316864d0b39 0x221e0b581c304b1 0x1f9c315488984c6) (w 0x13ba445c5150fcf 0x101c242488d8c72 0x7c40fb825a911f 0x6c43d582069123)) (q (w 0x22563d581b09127 0x96c13081990311 0x22663228536912f 0x226e08f80010aea) (w 0x1b7a44ec16f02ee 0x1934316489f898a 0x228e32b86389143 0x1674275837f0411))) (q (q (w 0x18b42a885470c72 0x13aa1bfc52b0c56 0xe041bc82090f6e 0xdfe295837f097e) (w 0xe06316864d0c01 0x2315c89f0dc1 0x188229bc5390a6e 0x131425f4539904e)) (q (w 0x227e0e882468c5b 0x22962c585470b56 0x13ba3f8c2290fe1 0x11623dbc20b0f6e) (w 0x19342c548a787e6 0x74410448a98b56 0x53608b814c9157 0x6fc456c2810511)))) (q (q (q (w 0x22c60938129115f 0x22ce3a581750e41 0x6c245ac1d10499 0x153c2d948b7827e) (w 0x16ce09f84188a9f 0xfde08e840307ed 0x16822d4c5a90c91 0x118c28948b98a96)) (q (w 0x22f644284be9177 0x1482277c42309dd 0x16ac45a48bf8986 0x230623885208b57) (w 0x136a461c7fd0785 0x212c10448c586e2 0x1492425c229014e 0x3a41e348c783ea))) (q (q (w 0x184e31386129193 0x7d426d48cb8b5e 0x22e645c8604919b 0x149c29081fd09b5) (w 0x234613e8524919f 0x1152469c64d0c1d 0x1492465c24b1196 0xdb41ad48d584ee)) (q (w 0x236611b828891af 0x120a46dc2770a45 0x153c12344b5896a 0x1f363e681ac91bb) (w 0x16ae2c585470b55 0x179a46fc3730a4d 0x130c27545e78c8a 0x173632285cc91c3))))) (q (q (q (q (w 0x238e14982eb0b7a 0x1fea472c4c50ed9 0xd041f747fb87aa 0xf32474c3d911cf) (w 0x46444b48eb85ea 0x14ac277489784c2 0x23b6232851689df 0xebc1d982ef0541)) (q (w 0xad41d782a091df 0xd64478c39d0732 0xe6416c82c691e7 0xad41cd48f5873a) (w 0xc6420c48f78766 0x1524307860308b2 0x6c42c5858d0a8e 0x129a2a3c3f302ea))) (q (q (w 0xfa41cc460f88ca 0x180e31f860291f3 0xf0a47dc3d70541 0xac1ce48fd87ae) (w 0xdbc15048ff804e 0x8c015832a9203 0x169443f84c09207 0x23e647c83c690ff)) (q (w 0x128a482c30b078d 0x241e0d58415089a 0x24261d783b30541 0xa82485c2bf0739) (w 0x228c275490d8776 0x13ac45184be921f 0x123c1fb4911898a 0x7ec26e491388c2)))) (q (q (q (w 0x23ea48ac4f909fe 0xe9c275491787aa 0x210642082089233 0x13e248dc3250729) (w 0x128c28884210986 0x2476295861f0c92 0x187c2c68605120d 0x16842a885490a96)) (q (w 0x108c105859b0b3e 0x152609f852b0452 0x13e427e81670889 0x15260dc85488a97) (w 0x164a2a8c33f100d 0x5840a745939032 0x167e10e859b8432 0xe52302c68f001d))) (q (q (w 0x744420468f8652 0x22642de4807916a 0xbc2dec2930002 0x35c04d80970066) (w 0x73c44d481981aa 0x4840074841838a 0x22661a282a08243 0x241e27c84091229)) (q (w 0x972465c1751195 0x1fe408f491f84ea 0x24861b885208ff3 0x248e1a184ab0542) (w 0xb12492c36906b5 0xbc41e4492785b2 0xf64292492987b6 0x13e40b384fc9257))))))) (q (q (q (q (q (q (w 0x24be02e8674925b 0x24141e649318e1a 0x24412880ec920b 0xf8c05481049267) (w 0x14b43dc84ea926b 0x35a49bc4c50f73 0x92a49cc031045a 0x38449a893b8fea)) (q (w 0x24fe1da8398927b 0xbea4a0c1a10a41 0x250e1e383c30096 0x251610487c50211) (w 0x114a242c3130909 0xee4486494788ca 0x22661a18898921b 0x25260fa81fd04b1))) (q (q (w 0x41a4a5c0e10209 0x8222b8c52d0ae2 0x2054084494d8f8a 0x205c082494f870e) (w 0x25460af814e902f 0x19624a9c6590a59 0x192e296864b0c9a 0x144a2e3c5c70525)) (q (w 0x12cc27c46598c92 0x17c62fc85f08967 0x9342fcc54f0cc1 0x18f425049558a5a) (w 0x16924acc7b312af 0x82433085a58b76 0x256e05682290a5a 0x25761ca80290731)))) (q (q (q (w 0x257e4ae82c70729 0x152a4b0c39f0729 0xed41f74963876a 0x1efe3df87b292cb) (w 0x85c10c8027029d 0xc4c18883ee92cf 0x24341b6854a92d3 0x12cc1f7496b8542)) (q (w 0x195632a852c92db 0x8624b7c4230825 0x17041494971811e 0x25ce29c85108b83) (w 0x1a424bac36d09f1 0x23f24bbc70d0452 0x58c22248fd85e2 0x17162e2829292f3))) (q (q (w 0x104c20c81570869 0x25ee07583cc82af 0x8222fcc5f90a59 0x1efc38f497d816e) (w 0xe9c348497f8e36 0x260e09a82169303 0xa222fcc5f90491 0xf543e0498584c6)) (q (w 0x262615e8394930f 0xc824c5c05f020d 0x189c1cd85db0546 0x14b432f865d013e) (w 0x213c08345db80be 0x8e427e484f80be 0x78e08d81e2931b 0x136a0a5c1170295))))) (q (q (q (q (w 0x102426e44db8812 0x47608e83f889bb 0x6120f0c11b03c1 0x4640c341858232) (w 0x62608c8188830f 0x77a1fcc40909b1 0x4640c541df8236 0x120e20384828317)) (q (w 0x1112221c4050885 0x10142244445880a 0x121e20384868893 0x111a240c4070901) (w 0x46c4354447880a 0x21ae20488c489b3 0x1eca462c4091199 0xff421847b38a66))) (q (q (w 0xace14582b28863 0xbaa176c28d05d9 0x4440bd42eb851a 0x10ce1fe843282f7) (w 0x134221ac3fd0869 0x44c0eb44d18802 0x11be1ff846e83af 0x5e21a9c28f06a5)) (q (w 0x43c0a141798222 0xac614582b08287 0x12d21fac11507e9 0x44444e44b5880e) (w 0x23361f38922913b 0x2152427c3e5109d 0x215c42e485590be 0x17b640585ec90bb)))) (q (q (q (w 0x22a0c5410001 0x14ec00045438a86 0x14f629e80008a77 0x10a000c53f0001) (w 0x157404340438aa6 0x21e2af80868a7f 0x47a2a9c575023d 0x15e408f455d8aee)) (q (w 0x15d62bd811e8abf 0x7ba08fc57d023d 0x16fc14941ef8b32 0xa4e2e182928aef) (w 0x14b21b3c5eb06cd 0x197429645798cc2 0x15ee33185348a5b 0x14d22bec6650a69))) (q (q (w 0x19342b245358cce 0x10e32680428acb 0x7ba29fc64d0a7d 0x18fc2b141ef8c9a) (w 0x21e31f80868ac7 0x156a2abc6270aad 0x16ec2b3455b8b76 0x166632285fa8acf)) (q (w 0x173a2c1c6450b05 0x191c29d45bb8c8e 0x1576323855c8a77 0x14f22bbc6470aed) (w 0x18dc2af453d8c6e 0x16fe31b85c08abf 0x15d2000c61d0001 0x187414945758c3a)))))) (q (q (q (q (q (w 0x17062fb85d28527 0x17122a0c5f70a81 0x16e42a145c38bee 0x45e08b800e8a87) (w 0x3a092c125001d 0x464007410d821a 0x46e08d800e8233 0x3a091c123001d)) (q (w 0x1bdc00745b98dda 0x173e363800e8b8b 0x3a2e9c6fd001d 0x1ab400745eb8e06) (w 0x17ee383800e8bef 0x3a30ec6ff001d 0x1c099400f8ce2 0x2e0058132800f))) (q (q (w 0xfd2006c00d0265 0x472099c3fb0522 0xdb4462411d8806 0x100e18884b487eb) (w 0x46a25ac3451199 0x1fe2313c00b000e 0x1240c4463785a6 0x14047859e8c7f)) (q (w 0x6660cc81888c8b 0x191e0048093112d 0x129a326c2a30655 0xbcc0cc465d8caa) (w 0x6661e4826104b6 0xc8c330c84d020d 0x199608386c88cc7 0x1c7c4a386130a59)))) (q (q (q (w 0x68424146678e3a 0x2c42a146718a4a 0x1b9205ac109016a 0x1ab6005800d000e) (w 0x17c19a8661063d 0x1b1e13b85268cc3 0x1972376c21f1309 0xc241e1465d88ca)) (q (w 0x1f3c2a681048def 0x16c15783208dfb 0x8f411f86ac8dff 0x1c6441447038e32) (w 0x20a604f839a8e0f 0x2a43e785f1070d 0xe9c054894e918b 0x248e02f8108919b))) (q (q (w 0x251a4a7c3270785 0x13141f987b310ea 0x26161aa895e90eb 0xe644ae808b0dc9) (w 0xd541e183c70096 0x1c1c38c82a10dcb 0x1a4449a86c8931f 0xf1c06d85790f8e)) (q (w 0x1a4446286c89323 0x1c544c089910692 0x23163908707131e 0x23324c0c48b0e35) (w 0x263e34886c900be 0x263a4c9c5731315 0x123c4bf49958692 0x264438a4997898a))))) (q (q (q (q (w 0xa8446283af06d2 0x215a462c7070e32 0xebc42b49918dca 0x1c6415088c51322) (w 0x3844c548c58e0e 0x264633986af0d92 0x2666236846b0ff1 0x12823f5c2ab0fd5)) (q (w 0x12241a3499b8caa 0x12bc4ba499d87de 0x26741a384af9286 0xf0a4bac3b907de) (w 0x239c249832712d6 0xee438383ef12ea 0x1c1e38c82a1118a 0x149423a81f70d59))) (q (q (w 0x134c49684fd0a42 0x2a432f48c58e32 0x19c6338852092d7 0x36c1e3497589a6) (w 0xb9406d83c8933b 0x26862698520933f 0x268e1a482e50785 0x13f24d2c3490731)) (q (w 0x19124d3c21f0986 0x7f42934645812a 0x26ae0fe84da9353 0xe724d6c1c304b5) (w 0x26ac29349af8546 0x1c6435649ab8a42 0x26c61f984528d5b 0x248230dc5450c35)))) (q (q (q (w 0x1442490c9ab06de 0x56427449b3904e 0x14424dac42f0952 0x11e44a149b788ca) (w 0xec17649b988e2 0x182a4ddc321063a 0x13144db49bd8a8a 0x3ac17c83c8937f)) (q (w 0x270e172831e9383 0x7824e2c2c10735 0x98412e89c783e6 0x272e15d82a09393) (w 0x27361e4809306b5 0xa6c1eb82f111fa 0x27460488218939f 0x1a4433980a91245))) (q (q (w 0x15e43e387150d92 0x191e04a86469247 0x65c31f49d386b6 0x5fc12e49d584b6) (w 0x11ac25049d784ea 0xd0c383432f865e 0x26924ecc3ef068a 0xf5c4ec49a5813e)) (q (w 0xd2425f49db8e0e 0x36c0e183c713bb 0x87c4bb898b0432 0x24dc317854d013e) (w 0x131432d87cf0cbe 0x1b2402f87210e46 0xf5c4ed839f0ce6 0x70c4ee49778e0e)))))))) (q (q (q (q (q (q (q (w 0x277612d839913b7 0x262c131870f01b6 0x153404f85151322 0x1f3c32f862f104e) (w 0x19cc02f865b12a6 0xecc4ec83cf0d92 0x1c8c262892312ee 0xb941e449778e42)) (q (w 0x262c4cf831e9323 0x17742a686c900be 0x25dc38f83350f9e 0x1c1c1eb899f8ce6) (w 0xcd44da899893bf 0x1a4433989970752 0x1c4438b86af04d6 0x189432d87af0dc6))) (q (q (w 0x14444ef82c90a5a 0xf3c28a89bf0e3a 0x1c7c4a98827133e 0x1c8c39084c512ee) (w 0xc4414d89aa92ef 0x1b244c58672932f 0xf243e780db0a9a 0xa6c4bb89ab061a)) (q (w 0xbec1e449998e0e 0x250c1ad80090126 0x26d62ed86c8933f 0xecc1f78673065a) (w 0x25dc1ec89991246 0x25de15d839a9247 0x78a4ccc2390511 0x277e10e821b03e2)))) (q (q (q (w 0x2c61a880b10715 0xec61db83b10541 0x27120c2c0490309 0xdcc48a49e18176) (w 0xdbc18787a493c7 0xa5c21d89148f4b 0x279e21b891493cb 0xf0a4f4c4dd09f9)) (q (w 0x32408449cd939a 0x84c0a549eb80f2 0xe6c20f802702c2 0x135411a84fa8297) (w 0xae40a584fe8427 0x11d413d852693db 0x135413c852493df 0x149c129846093e3))) (q (q (w 0x94e178892908e6 0x96412e809103c1 0x27ce22e851b1253 0x108421d84a10e3d) (w 0x42402f867293eb 0x27de16d839b013e 0x27e614b82df1229 0xc7414b82e51399)) (q (w 0x1c544e782ab0e0e 0xc742ed8672863b 0x123c38d87cf0bba 0xc761f7832d0d92) (w 0x18a43e3898b0d91 0xf2421080db0942 0xa6c18489150ce6 0xcb438c89f90e0e))))) (q (q (q (q (w 0x1c74232892307de 0x276438f8723063a 0x276619a86728bb7 0x1a44fdc5430ba9) (w 0x2c419089bb00ca 0x27dc38a40658556 0x1c7c19789d900ca 0x1c4448a89e50842)) (q (w 0x1ed430f87230dc6 0x1f3c2f885dd0a9a 0xf5c38389e70e36 0x1c6449185db07aa) (w 0x5e2032c6c90896 0x27d2034c5530b06 0x279438f89d908ca 0x187c391871d122a))) (q (q (w 0xf541eb87070f6a 0x19438c89230bb6 0x1941ec831c80cb 0x19cc4da89cc8163) (w 0xfbc196829b0612 0x12ea0bcc06507b2 0xfcc18ec65b0c5e 0x13fc261814b0e36)) (q (w 0xb5c1a4899f09f2 0x1c1c4a1829705be 0x2c438e811d02f2 0xc5403283d907de) (w 0xd2448240659246 0x2a4082838701b6 0x1534348839f0d92 0x1c6448687cf0be2)))) (q (q (q (w 0x248c03283b50e2a 0x2c60ee821c80cb 0x13fa0bcc1fd09b9 0xcbe21c823b8476) (w 0x160e14b829b0e0d 0x176e184830b12c9 0x248e222812909b9 0x4124dac029124d)) (q (w 0xc341e149bb814e 0xc3c15049d98626 0x27de23d852293cf 0x27324fec2750511) (w 0x238a4ffc7c106d2 0x144422a84cb0082 0x199602b866491c7 0x104a500c2ef1399))) (q (q (w 0x134c2a54a0387e6 0x134c1504a05852e 0x282623a8522940f 0x1f061b9836d0f81) (w 0x28024bac9750541 0x11944714a0b8536 0x19438887170cce 0x254c46987b50c92)) (q (w 0xa82471c71f0e3a 0x27d24d0c7fd1342 0x37c05a49f585fe 0x71c25e40b5820e) (w 0x11cc4d54a0d899a 0x70c10c4a0f8542 0x284e2bb85c89423 0x285613f827d0d59)))))) (q (q (q (q (q (w 0x4ee215813b0829 0x422215c27704b1 0x2441e34a17816e 0x16562ca81d69433) (w 0x12fa470c21f11c1 0x11e44d54a1b8986 0x36c3324a1d8536 0x287e14d84828ccb)) (q (w 0x19924bfc4c512fd 0xf5c50045738ae6 0x1b2405481088ccb 0xed41eb89cc9443) (w 0x25fc3904a23921a 0x160c38c839f1446 0x1c6c1f9866705ca 0x1c8c248871d0926))) (q (q (w 0x25fe0328713091a 0xb2448389f511c5 0xf5c4df87070e42 0x18944bf83ef079e) (w 0x254c2968667104e 0x1c642c1855107e6 0x1c7423284930e36 0x1c4c246871f0922)) (q (w 0x283a333c72300ca 0x70c10b48e38ffa 0x27d626d892a92ff 0x26ac241812d0342) (w 0xcaa507c3d9121a 0x27341e1838d0ae6 0xfbc50782ef0ffe 0x154433383d90922)))) (q (q (q (w 0x19438987190b06 0x1960328713091a 0x13f22b9c4c31255 0x11e4503458389aa) (w 0x10f450a85270a4a 0xa22333c7190876 0x135427d4a078a36 0x6f40df87030d5a)) (q (w 0x1c0c50384fa941f 0x2512503ca0f08f6 0x153c1254a25814e 0x283c50384b6944f) (w 0xda44a146678cce 0x281e23c84710542 0x2a442e82ab1301 0x1a4433986c900be))) (q (q (w 0x1c7c39083b50e2a 0x21761cf85310a5e 0x1c7c38780e10cc1 0x9dc36486af0ce6) (w 0xb9418685270cce 0x24341da83b9139a 0x217439183d90e32 0x2482333c0650e26)) (q (w 0x1c3e1ec8719140e 0x12244a189950e29 0x19cc38782950766 0x199c39085330e3e) (w 0x1c4c42e872307b2 0xc244e6466780ca 0x265648683b50772 0x1c8438785330e3d))))) (q (q (q (q (w 0xf6433382dd132a 0x1c64389885d0e46 0x123438f466780ca 0x280242ec5310e1f) (w 0x24341da83b907b2 0x19438c885d0e46 0xcf448649958cce 0x1c84299870e9403)) (q (w 0x199e0328667132a 0x14c438f871913c9 0x194391852f0e42 0xf641ea83d70542) (w 0x1c3e333871907de 0x1c4c05482ab10a9 0x1b9438a89810d92 0x19cc364869100be))) (q (q (w 0x14c438f889907aa 0x199c03287190e46 0x2606387832d0e26 0x11824cac23f09fd) (w 0x3b41fb84950092 0x285413b83590872 0x149c4e683c90786 0xd1c14d89690612)) (q (w 0x52a503c3d905be 0x4744cf84950546 0x29c188847510aa 0x1c0c141870d0a4e) (w 0x13e427f84d30472 0x1a44387832d140e 0x19cc38986c900be 0x1c0e333898107b2)))) (q (q (q (w 0xd1426984b31341 0x260438188990686 0x12ce38786670e32 0x15bc1e187e91385) (w 0xcb44c78a210692 0xf64364805f0d22 0x19cc389852f0e46 0x19425987210e1e)) (q (w 0x1c0c37287148e07 0x1c8c38f83d91132 0x12cc390852f0a66 0x199c03287190e1e) (w 0xf6442e87228967 0x23144ba46e587de 0xf5438f85310e46 0xcf42a8833f0682))) (q (q (w 0x1c7a372c7190dca 0x14bc299872311d2 0x199c25986e50e42 0x67c291406580ca) (w 0x199e0d982888967 0x13ec372c37109b9 0x1c3613687f88e07 0x1c3e013808f022d)) (q (w 0x1cda42ac2690a2d 0x7cc130485d898a 0x2c37448c584ba 0x23a6003872f001a) (w 0x23ea4c0c2f513fd 0x24c1e148fb86de 0x2a442d40938792 0x23a639788e890b7))))))) (q (q (q (q (q (q (w 0x263e0ce819f0a4d 0x268612e809104b1 0x136a4e1c1b90359 0x98c1254a0786da) (w 0x232e13488ca941f 0x9a443b85a911d9 0x28563fe83c68b53 0x13e2510c135035d)) (q (w 0x248c2a549e393c6 0x220c2504923922a 0xe061c084ba9107 0x782510c81f1441) (w 0x118c2534a2983ea 0x2216442820a9457 0xe6a515c61f1455 0xf1a516c3950e1e))) (q (q (w 0x22e420c436f86de 0x228c25d48b98416 0x69422a48a38f66 0x1eec30984a3082a) (w 0x6b2517c52b0c4a 0x164c0d74a31903e 0x183c0ba87cc8b27 0x28ce11c84fe8f9b)) (q (w 0xa82328ca2f0ca1 0x23408d436f86de 0xf241b589e6946b 0xd6447a49e7879a) (w 0xdbe482836e946f 0x92a51cc1d1040d 0xda41cd4a3b9152 0x91a51ec2bf1216)))) (q (q (q (w 0x28fe0d688a99152 0x8322d5c5ab0359 0x1eae09f88b70f56 0x4a40b081e30431) (w 0x226a0b0c9df029e 0x12ea45bc1410272 0x16b425f4a4187e6 0x29160dc86769487)) (q (w 0xac2523c8710f15 0x6aa509c28b1426 0x7d42914a49903e 0xa441fd889a9497) (w 0x27ee4fd82ea87f7 0xe6a526c1bd13f9 0x13f2527c2e105b6 0x14740bc4a518506))) (q (q (w 0x8244d384be94a7 0x11824d3c7ef0c5e 0x295617883c90626 0x241a52bc1a1090d) (w 0x8c4ef4a59949e 0x22a40d84a5b82c2 0x297626284e89153 0xe741cc82b906dd)) (q (w 0x29861b5835a94bf 0x120a531c97b0792 0x4d44bf4a65833e 0x207c2a781ab048e) (w 0x299e04c80d892ff 0xcea534c80d0415 0x149a535c5770bc6 0xfcc22a4a6d88fe))))) (q (q (q (q (w 0x9ac44e4a6f82ea 0x29ce232851294e3 0x50a53ac1f303c5 0x226a0a1c53b0b02) (w 0x12f22c0c04f00a2 0x1ac3364a7787e6 0x17433c4a7980c2 0x19253dca790da2)) (q (w 0xed44054a7d90be 0x2a06155832094ff 0x197a541c3350951 0x2dc1c34a8580d6) (w 0x2a261eb83c8950f 0x38435a4a8b85e2 0x1afa546c73d0da2 0x2a3e3a486dd01c2))) (q (q (w 0xc8a548c0b71289 0x2a4e3b487930556 0x15e252bca5704b9 0x1c37548dd91ba) (w 0x1bae00687430016 0x173a54ac1e104b5 0x3436b80070016 0xdcc26d4a978dae)) (q (w 0x2a6e2938a998a46 0x27ba54ec1f704b1 0x27be13d84751532 0x136a54cc27b1251) (w 0x1f840cd88df91be 0x1f863f08188953f 0x2a8620f848f0239 0xfe254ec1f11539)))) (q (q (q (w 0x293c22348df91be 0x2a9601885809547 0x277a553c09503c5 0xc344844aa9800a) (w 0x2a564488a949557 0x1cc2556c4c50d0d 0xc4c2414aaf87e6 0x2ac61d386d28627)) (q (w 0x1492559c4650db5 0x2f2189c5230626 0x149a55ac39912ba 0xb844bc4ab78ffa) (w 0x13fa55cc4fb09fa 0x13741b8829712f2 0xc0c31b43719572 0x12840c9815903d6))) (q (q (w 0x14c425185130a22 0x18de21184a28607 0x202a55dc2770511 0x26a44604abd873a) (w 0x12c07649a988e2 0x12dc2458446957f 0x135413c85229583 0x2a7431f88909587)) (q (w 0x10ec3fe4ac589f6 0x27c426a86d7158a 0x13ea561cac308e2 0x10f44ca4ac5847a) (w 0x14640df84b6958f 0x2b1c3d2823f09f6 0x2aea3d2c43d0dae 0x22641f74ac9847e)))))) (q (q (q (q (q (w 0x2b360df8ac89597 0x2a5a567c48d133d 0x13e2561cac3159a 0x25b42944acd89aa) (w 0x1b5c3fe45298ffa 0x1354566843b11a2 0x23424b6cac7152e 0x10ec54b87fd09e2)) (q (w 0x2b364b686d7087a 0x2a5a562c4d51589 0x1e965668ac50f4a 0x2b3a562c23f09f5) (w 0x1b5c25b84790762 0x85c3654acf8912 0x1fcc12381c303a2 0x29ec13181ad0b16))) (q (q (w 0x6cc256815f0a4e 0x12343648175159e 0x134c36684890db6 0x2a5c25a8ac509ea) (w 0x2b344b68ac30dae 0x135446844b58f4a 0x104a25ac7a5096a 0x11944cd43818702)) (q (w 0xb8422447a58a62 0x11520b3c4f702ce 0xc43fc444982ea 0x8e44fe48d18066) (w 0x266e11c821692db 0x1ef61f987bd0a59 0x2b0e3a583a70d29 0x2b1639b83a70d25)))) (q (q (q (w 0xd1a566c1f5154d 0xfbc567c2970536 0x85a568c9e3122a 0x2b3410c4ad383ea) (w 0x2b5611c898d0732 0x2b5e1ca82db12bd 0x86c10b808d03c5 0x2b6e19683ee95b3)) (q (w 0x2b761ca82db09fd 0x1ca2207c40f035d 0x67c2014adf80d6 0x294e1b98a528807) (w 0x25e2242c4070909 0x14c43074979880a 0x189e00686268c1f 0x23b243ec52f10f9))) (q (q (w 0xf8c54348ed8a62 0x262e1f2898a950f 0x285a4f2c29913c9 0x4541fd4a1787c6) (w 0x27be09689ee87f7 0x281256ec3b715b9 0x14c42d44a05853e 0x2ae64388ab88b53)) (q (w 0x24da3dfc5330f7d 0xf9433049378a5e 0x23361f188cc8cc3 0x216a45bc10f116d) (w 0xee4511485b87c6 0x1b4001806e9447 0x30400280c280db 0x30629989be80df))))) (q (q (q (q (w 0x1f32061c3db04a5 0x66c24142538a62 0x26fe43c89fc8f9b 0x3b2375c7430dd5) (w 0x170a570c003000a 0xfcc20a4ae3869a 0x2b9e43c828895cb 0x2ba6119827d0511)) (q (w 0x2632575c2330511 0xaac20b4aed921a 0x78c002814e95df 0x1db4155879695e3) (w 0x85c0468a7495e7 0x4a456c4a758436 0x2bde11c8ad895eb 0x8ba57cc3350cd9))) (q (q (w 0x149a117c55d0b4e 0x108c3d14afb87b2 0xd1c1f74afd8f2e 0xdae14b829b06d6) (w 0x2b6251bc0b9146d 0x16c03c4aff828e 0x10ce4de843280b7 0x302580c15f15b1)) (q (w 0x2c0e3078621104e 0x8624b9c9730945 0x1b7a582c4fb03ea 0x2c1e210842309f6) (w 0x1c005800d0bf5 0x13143bd4b098f16 0x2c361b683989617 0x25b2587c7fd0a49)))) (q (q (q (w 0x1c0c5194b11837a 0x2c56045825a9627 0x4b4437863f04b5 0x8b43fc486f84e6) (w 0x2c661ec86c6962f 0x12da46cc1bf11b1 0x237c4fb4b1b87da 0x123436849f788f6)) (q (w 0x255e4ab84e8963b 0xbe4545848708c1 0x1e2c262878e890f 0x17ec26287f6963f) (w 0x2c7c003800b001a 0x2c8e02a81a29643 0x45a592c1d90c4d 0x2ca60058b27801a))) (q (q (w 0x1302595c36d09b9 0x2cb647683f30fce 0x1a2597c4c50f41 0x74c1fd40698322) (w 0x2cc648683ee8323 0x13a2599c3731245 0x2642c04b358846 0x2cde07d80f9012e)) (q (w 0x2ce606f80dd0a85 0x3ea4c8c99108ad 0x171a59dc03f009e 0x14e43074b3d8746) (w 0x3ac12b453991da 0x514592821884af 0x12443684b3f804e 0xfd41df85249683))))))))) (q (q (q (q (q (q (q (q (w 0xe7416c89009687 0x2a7449442d98732 0x2a6c50f84da9203 0x59455d4a1f8626) (w 0x8c010821a953b 0xb7c16e84fe8047 0xade15b832a968b 0x2a6a5a3c3b5017d)) (q (w 0x19b25a4ca1f033e 0x2e410c4b4b8372 0x86c0a38b24969b 0x1f9c43e4b4f8432) (w 0x14bc325887c96a3 0x20fc21184148c97 0x2d5621e8b1296a7 0x2d5e0a280bb0435))) (q (q (w 0x1b6a5acc2ab0da1 0x1b9427f4b5b8922 0x2d7611f843909f6 0x131421186510a25) (w 0x1eda5afc4650a62 0x1ede11483a7015a 0x1a2a5b0c27904b5 0x19425b1c69b07c6)) (q (w 0x11941f980c10846 0x195c2618a408ca3 0x1944353891d15da 0x8405e86690372) (w 0x23c1de84650656 0xe5435286910692 0x1244351848d11ee 0x1aa45b18909056a)))) (q (q (q (w 0xf541eb83d90542 0x124c35083cf0d3e 0x1a2a328c69f0ff6 0x19443fdc69907ca) (w 0x2c00686048ca3 0x2d9634f80070d3e 0x9324a0c9410a49 0xf0c06d83491486)) (q (w 0x1c30e4a438792 0x2d9e3c1800d0016 0x2da600680070231 0x3400580070de1) (w 0x4fc3944b6b8ec6 0xfa427f4b6d8eca 0xa2425884ad0a4e 0x106418d845896df))) (q (q (w 0x200c3dd86130362 0x4fc0ba82470b5e 0x174c5b38b6b07e6 0x122c244848d0d5a) (w 0x9dc375826303a2 0x291c006800b000e 0x2dbc13e827f09be 0x1ab410b88e88d5b)) (q (w 0x189c0068007022e 0x9fc26f8a470016 0x1af2356cb6f04fa 0x146c58d4b7181c2) (w 0x6fc21e84fb09fe 0xa0c356cb6f0d5a 0x10ec27b85289637 0x12da5b7c40509e6))))) (q (q (q (q (w 0x2dbc293828707d6 0x2b2a58dc6ad1636 0x243427c84d30a32 0x146658d840708f2) (w 0x13cc21d82830a51 0x101c23c890d0a32 0x2c8a21dc6ad1636 0x29c34d418b8316)) (q (w 0x5d43994519816e 0x2a439f45298e4a 0x1caa356c6950d9a 0x2c6e28c86930152) (w 0x4fc591c0a70d41 0x3e005800e96df 0x2c00680070ba5 0x4fc4344b738efe))) (q (q (w 0x1d1436680a700ba 0xc7a5bac6950cee 0x1b6a3f6c1ad0fda 0x2dde0ba868100ba) (w 0x1e52524ca490af1 0x198a5bcc737027e 0x14c4296466387ca 0x2df605b820a96f7)) (q (w 0x86a5bfc0e11375 0x10e44ca4b81967e 0x2e0e0358868932b 0x2e16204840509f1) (w 0x1f54399813f0f21 0x30c0c24b87835e 0x2341cc40c388c2 0x14c419a865c830b)))) (q (q (q (w 0x2e2e02e81069713 0x144a5c6c05d0da5 0x12fa5c7c465098a 0x143c25e49ad935a) (w 0x2e461a484ba8a1f 0x85a5c9c09f01a1 0x184c22a4b95964a 0xace2e582b2972f)) (q (w 0x197a073c0e70a6d 0x38435b4b99813e 0x289e51385789737 0x220622a88810a25) (w 0x19925cec2f51015 0x1fd408546658536 0x2cc29b4b9f8496 0x2e8e2a883ee9743))) (q (q (w 0x1cfa1b1c36309a1 0x17e2268c72b03a2 0x7ec2924ba583a2 0x14cc59a4ba78512) (w 0x1dcc24587769753 0x106416784349757 0xf5444c4bad882a 0x39607280e6975f)) (q (w 0x2e82073c4650945 0x4dc4204ba1815e 0x2ec60b68173027a 0x1ada5d9c05d0cf5) (w 0x4fc5d54bb584d2 0x1cac2d788030362 0x1b4c5cd824d1766 0x28fa5d5c72b03a2)))))) (q (q (q (q (q (w 0x19ec134805d0372 0x1b4c3bd8bab0d6e 0x202a5d5c72b03a2 0x2ed41244bb78922) (w 0x2e6c083856b0fe6 0x1cac5d981d10ef6 0x1dd45db87150da6 0x1c5439f8bab02ea)) (q (w 0x23760ba88dc9757 0x4ca5dac1b90c1d 0x13025dbc5530b32 0x18d409984bd06c6) (w 0xd8e2a985450b32 0x166603380630a81 0x212a31acb1b0da5 0x1b4c34d867b00ba))) (q (q (w 0x1de439586d31736 0x134639f84d10e2a 0x1534425cbb30201 0x1cac58d88ab0b46) (w 0x212a5d9c6d31736 0x21142d8854d1636 0x212e3698b9b0e56 0x5b4106813f06c5)) (q (w 0x16ac45087ef02ea 0x6e4080856b0ada 0x89433d81d100ba 0x212c0f5869b1636) (w 0x140c379876f1766 0x1cac21d877709be 0x1cfc26886d31736 0x6b2268cbab0e2a)))) (q (q (q (w 0x5d412345ab8fa2 0x2ae40fa83709097 0x7ec0fb85229757 0x111417084fc83ef) (w 0x11ba5d9c21309aa 0x234c22c461b8c36 0x2eb25dcc3f312a6 0xcc03c4bbb8c16)) (q (w 0x2efe0968ad8977b 0x2f060d7813515b1 0x2e8a5e1c36d1285 0x116c4e64bc5940a) (w 0x2f1e495852709a6 0x28ee0ba8a3b0fa9 0x6c25e4c4c50d85 0xe2a3e8c1090fa2))) (q (q (w 0x13fa5e5c28b051e 0x17c32f4bcd8882 0x2f4602e865e979f 0x2c925e9c05d0cd5) (w 0x13f25eacb11087a 0x2b7c3654bd794a6 0x2c6c056868a95bf 0x1ac0844bd986ee)) (q (w 0x2da25eec0a917b7 0x101c2914b698016 0x2f8659c85c697bf 0x268240ec13f1039) (w 0x2f8e0f080090312 0x7825f2c2ab0f79 0x45c10b4be79292 0x1b645f286da97d3))))) (q (q (q (q (w 0x2886510821a97cb 0x2fae5428a8d0df9 0x197c2bc809f1441 0x10041fe84e69443) (w 0x2fbe592896697db 0x2d860058b2516c1 0x2fc607580e90de1 0x3e003800d001d)) (q (w 0x13f25f9c1f50c4d 0x46c5f44bf589a6 0x22ce459879a97d3 0x198a5fbc81b0361) (w 0x8325fcc28b051a 0x342fb4895912a 0x17aa2fbc00b000e 0x2fee0058007001a))) (q (q (w 0x1c043c287590ff1 0x9640e1820c8ff3 0x2ffe1a585bc97fb 0x16b626085ad0499) (w 0x189a600c13f15c9 0x9dc4168a1f037e 0x301613f89f69807 0x1e6a603c0e1020d)) (q (w 0x30263ce87990876 0x302e13f827d1611 0x3036096827d0625 0x41c5a5cb4b0db9) (w 0x303e40f87c7035e 0x304639e87d50ecd 0x304e3a481750f31 0x3056094812d0381)))) (q (q (q (w 0x1b3437082530db9 0x22a60ba88a8982f 0x19e2522ca450e91 0x262a60cc7690372) (w 0x9a44224c1b81c2 0x19dc070866a983b 0x1cfa60fca8f0372 0xfcc2d64b9b9736)) (q (w 0x30860e1842a8b5b 0x19ea611c1651625 0x1e1c5fd4c2597a2 0x10bc087814297f7) (w 0x50e0dc84a9035e 0x10be3e3855b13d5 0x10aa2c1c2350b05 0x20b459289eb96d2))) (q (q (w 0x3e33e800e984f 0x1b82614c05d0ced 0x422615c6a917ba 0x19a2616c0a900ba) (w 0x41c49ac93500ba 0x19ec5c586d2985f 0x8dc0948c229863 0x1dec615876c9847)) (q (w 0x1de458585149857 0x291c3134c338ef6 0x30160968c04986b 0x86c1ce802b11e9) (w 0x4140358a8c873b 0xedc2224c378212 0x30e611c898d09f6 0x11840d0819f0511))))))) (q (q (q (q (q (q (w 0x122461c4c3b8302 0xb941e24c39891e 0x8e45828b12987b 0x30fe0ba8a48960b) (w 0x1e82620c49111e9 0x1ecc35d4c43926e 0x5d43ce4bc99792 0x2a143b44c458e9a)) (q (w 0x6c401e8106988f 0x1f3c2bc854d103e 0xac0b04c4980c6 0x312e1cd864513be) (w 0x4a457f4c4d8732 0x21c45888bee95ff 0x7644374c4f8472 0x21bc20d8b1290df))) (q (q (w 0x27a2628c48f0472 0x2c4c222829705c2 0x8e44b3844583b2 0x8dc0948b5493d3) (w 0xaf615e839a96ab 0x314e31380070b3d 0x2c9e0058007164d 0x231a446c7b51119)) (q (w 0x12cc18948c784fa 0x282613f8a088967 0x85c4b3815f0511 0x136c23f8bc298ab) (w 0x30e25e1c5250a4e 0x282226cc96709b2 0x237e13f847511be 0x28264358b0d09b5)))) (q (q (q (w 0xb642924b0d8a4a 0x57c5924c399412 0x20b455d82190436 0x8dc6294c5784ee) (w 0x316e10f8aba98b3 0x31765a58a7b0fad 0x249a62fcb55189d 0x702014c0290722)) (q (w 0x2e6c6184391833e 0x15c602e8570924f 0x31860ba897f0af1 0x318e2b587f310ed) (w 0x2662632c4631225 0x2a0a0fecc1503fa 0x2b62633c1b90caa 0x1a92634c87106e2))) (q (q (w 0xac0a74c6b8912 0x301e02e8c06829f 0x2bc64b38af115b1 0x1a0434184650c6d) (w 0x2cbc53b4c6d8d0e 0x2e3c3c84c6f8f32 0x28825c7c7930f2e 0x122c3524c7180ba)) (q (w 0x31d6246869898e7 0x17da3efc7df0359 0x29345f745f78d72 0x22ba5f7c277105a) (w 0x7f427d48af824e 0x18945da4c779626 0x1a14030876a976b 0x2f660ff8bd898f3))))) (q (q (q (q (w 0x3012540c3e11501 0x4b446f4c058876 0x2c560468b1491bf 0x2e0a5aec12916b9) (w 0x14cc31b4b8387ca 0x2f562028bd48c6f 0x27e25aac43b16a9 0xff421942998532)) (q (w 0x27de09689f68867 0x1a21b5c36906d5 0xf8c54840698222 0x2a460898bb093f3) (w 0x2d2a5d8c3e117b9 0xffc30d4bdd983e 0x210608988408c37 0x2c4a542c3e51509))) (q (q (w 0x21c41b84c1f8472 0x2d7e1f98b5e86e3 0x264a5d5c8711755 0xf845f2499387ca) (w 0x2d61f180b487c3 0x197214cc2dd0531 0x11cc06142dd8a62 0x27f40cb891e8187)) (q (w 0x2d746288b948cbb 0x1e7c6378792972b 0x624601825897cb 0x9dc4378a9b033e) (w 0x2da60cd8b6898df 0x29ba4f5c62713d5 0x30545754a6f88c6 0x65c0c44c7b84fa)))) (q (q (q (w 0x20b462c8c5698fb 0x21bc24589f704ee 0xe7262cc48904ee 0x314a553c219154e) (w 0x2a9c11b828317be 0x12b45254bdf9412 0x8cc13e8aeb0432 0x31642468c0517be)) (q (w 0x316611b8aba9497 0x6cc1968421096d 0xaac3ea8a810826 0x16640844c7f80c2) (w 0x8640eb809f0b2e 0x12f41a881c303ce 0x15e43e381ff063a 0x320610f865b0c5e))) (q (q (w 0x1aa2641c26b03ad 0x2ab4262805d12d6 0x30b436e4c858c56 0x302616c6a50d06) (w 0x1e445c78c2f01e6 0x30b457e8bc90db2 0xf4c1e8870c971f 0x1194060822b0a26)) (q (w 0x1b6c34586e10d56 0x25aa386c6c50d9e 0x19ac344896b80ba 0x30407985129793) (w 0x25ac35140f388ca 0x124c6154c878d02 0x2f2464380f31857 0x10b45c7870d185e)))))) (q (q (q (q (q (w 0x139c0ae8c2d0f7e 0x1f1c5f68c850f72 0x1ed42bc86390c92 0x1c3624786d8885b) (w 0x2e3e33f896b0d41 0x30b43df870d091e 0x10b42bc8c850f8e 0x8b42c08074885b)) (q (w 0x31c05280a10456 0x1ed461289370aaa 0x19ec3bb805d0372 0x1dbc3a886b70da6) (w 0x10b434d877b0de6 0x1a9c4b58778885b 0x10b4386c6df0d0a 0x70c1308ac2885b))) (q (q (w 0x12fc0b580db01c2 0x18bc1bd81ad185e 0x196c32f88030f8e 0x1740dc852d0af2) (w 0x1aa43528669098a 0x25ae1d386890d16 0x29419b8be11861 0x15e4612842f0f8e)) (q (w 0xea41d5805d0372 0x1adc369867b0eee 0x1a6c379876f0ea2 0x10b6386842d12d6) (w 0x85c368813507c1 0x20fc25e81c3091a 0x122c32d862f0db2 0xf8624487b9043e)))) (q (q (q (w 0x12f414781131901 0x10be32d862f063a 0x321c1f9848b171d 0x30bc070842f0912) (w 0x1f1c3dc83e11792 0xf862168579190a 0xf4c12d82630c95 0x36c07085c71586)) (q (w 0x12fc61780b50386 0x196c1bd854d0c5e 0xe941d0865f0f9e 0x1314346869d0d2e) (w 0x1aa41d3866900ba 0xf841d386890d16 0x6d406f889a816b 0x15342c080751862))) (q (q (w 0x29405080c70ab2 0x197c3e7822b045a 0x1d443b786f3126e 0xdee369867b00ba) (w 0xf4c25f8c831865 0x17a42e3859706a6 0x37c0708b390a82 0x18bc1d483ab1862)) (q (w 0x294050854d0c92 0x1f3c3da865b06f6 0x1b4c33d805d0cbe 0x1dbc3a88b0b0d6e) (w 0x2d434d877b0de6 0x1b6205ac70d03fe 0xa0c10c437b96b2 0xaac39e43a184b6))))) (q (q (q (q (w 0x238455d43a58e8a 0xf8613b8c6f1256 0x5d44aa84b908b1 0xb9402583e10d9a) (w 0xf641e383c301b6 0x18e436f83870692 0x184c3e785f10f6a 0x12f2025c6db0a5a)) (q (w 0x5ac21581c30ae6 0x129a1f0c27708aa 0x2d2c36e86d115f2 0x20fc36c848b0926) (w 0x21bc54d846307c2 0x1b42216c6db04ee 0x19b45a5848d18fe 0x15ce2ea82ea885f))) (q (q (w 0x6b4030805913f5 0x11242318301085e 0x1b3c362883f1772 0x1f3c2ee86d30cda) (w 0x184c3dd8579103e 0x16636d81750a5a 0x1b64245849318b9 0x187c21686cd00b2)) (q (w 0x184c2bc881f0f6a 0x1b6c32d862f0a5a 0xe9c02580ab0146 0x1b4c34580b50dbe) (w 0x2a6c23186368097 0x1b7c63d8b4b0dba 0x1b64244865504ee 0x2a0c5a04059891e)))) (q (q (q (w 0x8dc57f86d90846 0x1b743da8a970c3e 0x1642448c7b1696 0x19b405a804b11be) (w 0x300c62c404b8dbe 0x20ec12d8b690336 0x16613b8a9b105a 0xfbc1e183271285)) (q (w 0x24ac43588d712d2 0x9dc54d83d901d2 0x30c2055c86f00b2 0x36c3e7854d185e) (w 0x12c4378059085b 0x2f4433b45d5816a 0x1c3607086ad0bd3 0x15344938c2f1792))) (q (q (w 0x12c2ea889b8f9e 0x23861ec83ee8bab 0x136c1f787c1159d 0x1f061ec892b10d6) (w 0x9dc244896b98f6 0x30ba05ac0b50baa 0x1f3c5e4854d0e1a 0x12c05a889a8bab)) (q (w 0x2d6054894a8097 0x128c368846516b5 0x1b843368b4b1506 0x24341e78ada8e1b) (w 0x321c33288ed0f4a 0x17453d86870922 0x1924616870d0cbe 0x1f3c3da86250a9a)))))))) (q (q (q (q (q (q (q (w 0x86c131809f0a5a 0x108461181631332 0x21c462f8c7713d2 0x10ba3d2c04b0472) (w 0x5d4224897f08c6 0x31a2217c6db107e 0x1224561caed03fa 0x184c134842f139e)) (q (w 0x1aac40187e90f76 0x15e437086cd0db2 0x21c43d285d50a5a 0x39a217c04b0472) (w 0x31dc5a586dd0842 0x1b6c24586e10472 0x1e96247852d0c4a 0x21c40d9896d1729))) (q (q (w 0x30b421080e70472 0x30ac245823918ee 0x18942a687a5190e 0x12c247852d0f9e) (w 0x17543d240e7885e 0x39e025842f01ce 0x2c145ea8c511755 0x27c493821b0432)) (q (w 0x1743e7865f0a9a 0x8e407386d30cf6 0x118c58c40e78096 0x196c309862f07c2) (w 0xf8636d883f0a5a 0x1b4453d8af90fd5 0xf8636e83e10922 0x6bc217c49114f5)))) (q (q (q (w 0x14b40ba88030db6 0x2b6436681351492 0x1b4c36c8b4b07c2 0xc05f43e198f6) (w 0x19740c481dd18ae 0x10b413b883b04b6 0x124453d8a20885b 0xf8455d81b3085a)) (q (w 0x12c11c80e70876 0x10ec11c83e11136 0xc7a1f0c0e70096 0x129c3f48a31089e) (w 0x2be429685790c3e 0x1b7436d86d10f6a 0x124c0d98a7b1442 0x123c21d82391576))) (q (q (w 0x10b6073804b07c2 0x2d2c36d8c3f0d99 0x10b456c81351136 0x31ec11c83e1091e) (w 0x12e073804b0876 0x1b6c3668b4b18c1 0xf861348a3a81cf 0x5d460981b90d01)) (q (w 0x119432a8636885b 0x223449b8afc8bab 0x9d41398b088cab 0x3408b899a8f4b) (w 0x308c61a80070016 0x8e443884df04e6 0xcd45404117833a 0x1e5463c876b033b))))) (q (q (q (q (w 0x2f2c3a847eb8d0a 0x226e02580648ea3 0x18de31b863d0f65 0x1dcc23283f31101) (w 0x2c2c3bd87770eea 0x22060ee811a8c7b 0x228a32ac6551885 0x42ca48a387e6)) (q (w 0x165618184e88003 0x1db4579805f10b5 0x1dec37086870d52 0x1b624e7c3a7124f) (w 0x1d1435086bb016a 0xce42e140b58ee6 0x28ee02e86808673 0x31c436f4acf9442))) (q (q (w 0x31c43414af38d0a 0x31c436c4b418dba 0x175436d4b598cfe 0x2d646368c710dc2) (w 0x1ed430f8af31682 0x6cc14380650bab 0x2e3e0d98b4096b7 0x55402081eb00d1)) (q (w 0x114c22a851309d2 0x183441387af082a 0x187c31086230bfe 0x11941f984c50946) (w 0x1c8c38d871d0846 0x2e5638f87170e42 0x1a1c5568a730d01 0x2e6410c4a738372)))) (q (q (q (w 0x2f9434181c300ba 0x19242ea8b4b14e6 0x29ce4a988a10f6a 0x29cc3cf81b90d09) (w 0x17562ea828904c6 0x1b6402e80f3020d 0x13843c8867f0d76 0x192431c8a5d0846)) (q (w 0x13863e7854d0f6a 0x297620a801d1425 0x12a4541833712de 0x1a1c1f983ab0752) (w 0x1e743cb86a915fa 0x1ed430f84e10f1a 0x197a270c65b0c06 0xfcc02e831d134a))) (q (q (w 0x1e643c986dd0d06 0x2ab459a49a5965e 0x269427081b90cfe 0x1ed432a8639073e) (w 0x15ca270c21f06ee 0xcdc0bb81411672 0x6b40d78107128e 0x234c401854d05ba)) (q (w 0x1f3c0dc8b8900ba 0x1b7c34289530a5a 0x1e543cd83f30d82 0x1c143ad87a30f3e) (w 0x2d6c44d85d509c2 0x187c38644e180ca 0x1ed451084230ae7 0x6cc5c78b5915e6)))))) (q (q (q (q (q (w 0x1756270849114f6 0x1ed45108b070ae5 0xfe453d8b4116b2 0x1d4c2a043f984e6) (w 0x161c5f48011167e 0x4440c7817b090e 0x93c0ee81b11892 0x86406d807b026a)) (q (w 0x153404f81070436 0x14b43e7865f1006 0x29ec22583f70486 0x27f414483f91696) (w 0xfe627084910baa 0x1b7c36c84230e19 0x108c3bf44878dba 0x2c245908c5309d2))) (q (q (w 0x36c04f89d717f6 0x153424381070212 0x1ed43e7861f0c72 0x87c119823714f6) (w 0xfe6270849107f2 0x1e427480cf09cd 0x18a4311855b0f5e 0x192067c3351506)) (q (w 0x6e433f43f987f2 0x108c06745738f26 0x1bfc06e85808bab 0x156c2eb810300ee) (w 0x18a430f84c90f8e 0x17c19a84a9019e 0x1b745a986d8819f 0x175e15188288207)))) (q (q (q (w 0x195656c815f15e1 0xac237fc4c71425 0x26bc20b45cb8b96 0x78c09a8215012a) (w 0x1b0a386c1f315b2 0x86c04f86e11296 0x1f1c40f81ab026a 0x1d4c0dc86868ea7)) (q (w 0x9223a9c74d188a 0x25fa414c09f1422 0x20a44a549a582ea 0x1aec3a286d910da) (w 0xcde19b83389053 0x31c219cc05d0dbd 0x19dc3668065148a 0x1952508c3f9135f))) (q (q (w 0x49c1404a73982a 0xa2438689670252 0x1eec211870d94e6 0x9a44144af396f6) (w 0x1f1c2a78af30d76 0x28441fc889b0af2 0x2a3c4c586829053 0x12443b48a118dba)) (q (w 0x20a4579c5790f8e 0x1c32414c4e107f2 0x2bf43cb865b0c06 0xfe444d88290f42) (w 0x21b45c5867e9053 0x131427484230db2 0x1ed431c85790f8e 0x20a41fc821f00ca))))) (q (q (q (q (w 0x20a61fc84e115e6 0x1db2579c3cf0c95 0x1a1c070898b0922 0x1b0c2bc87c70dc2) (w 0x13841fc88290e9a 0x1b7c60d86849053 0x138436084910ed6 0xfe43a585790f8e)) (q (w 0x2e2436843f99052 0x138636d8b4b0cda 0x2882414ca7b0cbe 0x2d3c33e8b218372) (w 0x21bc075865d152e 0x5244128147091e 0x27c10c81dd0436 0x123c2498a7b1052))) (q (q (w 0x1a1a59ac06507f2 0x1c8c3708a791642 0xfe42498b350eda 0x2ab4079866a9643) (w 0x1f2c0d640f38d02 0x41c06d80f30372 0x207c3e3864909c2 0x124c53d85790f6a)) (q (w 0x37c0a147cb8506 0x207c30f80a1014a 0x1ed432f8993066a 0x29e437086870af2) (w 0x1d74361876d0d52 0x7fc59080650f96 0xfe424784930816 0x12fc0e183a08287)))) (q (q (q (w 0x262c06d88f90692 0x311c3e388a1013e 0x1b74341857912a6 0x50c59787690e3e) (w 0x50e44d83f90926 0x13846078bdd1441 0x86c09a8a7b0af2 0x15e21d0c829013e)) (q (w 0xe8624983a10ea6 0x207c3a9cb4b035d 0xe823e5c5790cbe 0x50c03283f9091e) (w 0x1e406486a28743 0x3cc19a8b89126e 0x19240838bdd151a 0x1ed427087c70ab6))) (q (q (w 0x3264148a7b0af2 0x1a1c079c0e11325 0x1d34361876d0dc2 0x87c24784930192) (w 0x50c1fc80650742 0xe8611b8afe8193 0x1a0a270c7f50491 0x19454786dd0ae2)) (q (w 0x305a064c1430192 0x2d2c33686d1066a 0x9220a1ca7b0db6 0x1b722b8c26901c2) (w 0x3bc29c48298286 0x156c4c5807701e2 0xcd430786290f8e 0x1b7c53d86850372))))))) (q (q (q (q (q (q (w 0x1e6c249876b0d82 0x1e8c390879f091e 0x1234064c0c907f2 0xf3c07583c681df) (w 0x236409082630c96 0x8644b38b4d0176 0x173c0be825681e3 0xe7c1cc895d0172)) (q (w 0x8dc14187b9152e 0xd24078821f0466 0x20fc25e84bb0386 0x254c45086d90c56) (w 0x3c6064889b0912 0x27c10c89db0739 0x254c4508a7b0cbe 0x226c03280ef098a))) (q (q (w 0xe7c4ee40ef81e2 0x27c06d84c5126e 0x123453d865f020e 0x3c4077821f0506) (w 0x254c45087cf0a9a 0x3be064889b00ca 0x130418e84c903ad 0x150447c85970692)) (q (w 0x1ec05280db01be 0x17432f8107013e 0x1b84354868707e6 0x1d743ce87970d86) (w 0x153445080ef0e12 0x7fc03287cf12a6 0x32444d84890486 0x36c1a48c3c80f7)))) (q (q (q (w 0x21dc18e845901df 0x15e42a783f302ea 0x2b3a078c95311a6 0x131425e883f07e6) (w 0x6cc5ac89531142 0x2bc40e181f30512 0x95e03288b112ce 0x1b6c1348af301e1)) (q (w 0x131436686d90d56 0xe762468c3681e3 0x3c41ce809f1899 0x1f3c2a68937073e) (w 0x3c612b821f00ca 0x1b0c3708c070d0d 0x1f3c2a680f10e9a 0x32444d848900ca))) (q (q (w 0x13340eb407b80f6 0xd241f984c1063a 0x12242cb88f90f36 0x36c07080df0a82) (w 0x41c04f80a1014a 0xce42a688a10cbe 0x1a9c34287cf12a6 0x226c0ff86c10dbe)) (q (w 0x1e8c3ad87050192 0x122c03d87950e42 0x8dc457407b8192 0x2d0c61c40c98252) (w 0x11fc5b4842b0422 0x2a6c5a4812713fa 0x20b44378059143e 0x2c1c633405984ee))))) (q (q (q (q (w 0x1b7436c866d0da2 0x33a078ca7b0cbe 0x1b2435786730846 0x1c4438d86910e26) (w 0x1c7c39087170dc6 0x257c14b84db01e2 0x20ec0a88b431212 0x117423981c10856)) (q (w 0x315c04f8c7b1536 0x9dc41681b3050e 0x226c02c849111be 0x8dc61340cf80f6) (w 0x237c0678abb15d6 0x1ec13b889b00b2 0x309c1198bee819f 0x33c13b88d913ee))) (q (q (w 0xf645e140cf80f6 0x75e1438a7281e3 0x75a12bc7d70db5 0xca41f7431d819e) (w 0x136c1b683dd072a 0x1254495832990d6 0x194025807b15d6 0x2f74513431d863a)) (q (w 0x31c219cc9a502ea 0xce43cc86810372 0xa0c2bc89af01ce 0x33c032831d04c6) (w 0x27c5f58a9681cf 0xa24575823717be 0x39c24888df03ae 0x1ec06780650096)))) (q (q (q (w 0x4d453d87ca83af 0xa0c5ef8a75013e 0x12c073849111be 0x75c13e80cf00ca) (w 0x175436840e780f6 0x1b7c36c868b0cda 0x75e53d8b4b0dba 0x7ba18ec5e90d99)) (q (w 0x72c132822b0132 0x1164180861b0992 0x6d40db81750892 0x1b6c345866d107e) (w 0x30dc12b86ab0d8a 0x125c281848d14f6 0x7be469848900ca 0xce636c894b0d75))) (q (q (w 0x7bc36f894b0d81 0x153440f831d0672 0x1f3c2bc8953013e 0x1ec032804b1496) (w 0x2aa025c0cf01ce 0x1ec025848f00b2 0x1bac13f80f0819f 0x3c640d8c5c81cf)) (q (w 0x207c0838bdd0359 0x3c43e785790a9a 0x3c60328a7b02ea 0x1b6c35e80f30d01) (w 0x124c07380f10ece 0x31ec025848f0742 0x12c24580cf00f6 0x1ee0528b388097)))))) (q (q (q (q (q (w 0x1040f4815300d1 0x144c25e841508aa 0x1c7423283f310ea 0x17fc2118717172a) (w 0x209c31c86570c1a 0x131438d87b30c76 0x20f2034c71f0e42 0xbdc24a40cf8172)) (q (w 0xcb432640e785f2 0x244c52a8a5681e3 0xfdc07580e70306 0x7742cd80b081cf) (w 0x97413d8b608163 0x3cc0be8b6081e7 0x96c0ee811881e7 0x1f64163415384ba))) (q (q (w 0x1340048a6283df 0x1e720a9c15304ba 0xb1e3cb8c45114e 0x58218ec09512e1) (w 0xd445ff439d8c8a 0xf760e588b686a3 0x202a1fcc3b513c1 0x2f121fcc3f90926)) (q (w 0x14e6405885907b2 0x308c10b82510511 0x8e443789e906e2 0x1234332890d0a72) (w 0x2b8442c880b0922 0x25a455b459787f2 0x166e56582a11246 0x166c55482510439)))) (q (q (q (w 0xd5401582bb170a 0xed41cc839b077e 0xae1fc85970176 0xfe636d83e30ee9) (w 0x1ada2cbc2ef1219 0x2e6c39f87770b52 0x8e4561459b87c6 0xc9e19383ee8b53)) (q (w 0x14e42d445d58792 0x21642468665121a 0x17a640584931016 0x27a2326c8590b51) (w 0xf544f182a10882 0x199448685390baa 0x21644058493091a 0x2a2229cc02b0bd2))) (q (q (w 0xd5415d82a10bb6 0xed41cc839b170a 0xae01585390176 0x1f74314821f12fd) (w 0x14ac404848704d2 0x5d436c86dd10ce 0x24941e342bb9696 0x14e640583d90baa)) (q (w 0x14e4404826916bd 0xfe40028ae10d56 0x1b64366880b0922 0x175601588670dba) (w 0x14e440482690c79 0x142958ae10d6e 0x5d439f880b0922 0x12342ea83e30e7e))))) (q (q (q (q (w 0xfe442b802b10ce 0x202c249880b0922 0xde41be83808a73 0x28bc32084e706f3) (w 0x2ac404862b08ca 0x215c1fc852b107e 0x202c24986d90846 0xdf61f186dd10ce)) (q (w 0x29dc10f81c318a9 0x28bc320863109d2 0x119421183f304c6 0x2c2c3b9877716be) (w 0x215c055837d1012 0xac433852b0926 0x202c29c848d07f2 0xde631583788157))) (q (q (w 0x2aa1bec4650c6d 0xcaa055c80b0922 0xa841c0c2ef14b6 0x23dc15f8a3d0aa2) (w 0x204405580bb000a 0x190229cc49507b2 0x1ecc1f98465145e 0x1e1c3c78b1f0846)) (q (w 0x1c1c3c5877f0f06 0x17561cf852b1212 0x142ea833d0701 0xafc1cd88f70056) (w 0x1d8a1c0c0ab0176 0x272a2edc6d707ca 0x24244ae839b06aa 0x1b641f287648bd3)))) (q (q (q (w 0x1db460c837c8c7b 0xf943b3876911ca 0x25721bec39f1052 0x219405d837d1896) (w 0xe0442f863d0056 0x1621bec0ab0a72 0xe061be80ab0056 0x1f6c0d6844d0981)) (q (w 0x190c40f84230a56 0x113627786390cae 0x11340dc8aad14ed 0x113627786390cae) (w 0x195c226862d0f39 0x2f92226c4ef0c72 0x14e62958b2f121e 0x1a629580690e45))) (q (q (w 0x14e422689110f2d 0x2844fd444d8a56 0x6b4080894702ee 0x18c440f87c70c26) (w 0x6e41f984c10c66 0x1e7c3cd86a70dbe 0x1d6c34287950f46 0x70c034844d0e0a)) (q (w 0x15c011821d043e 0xf24195890301b6 0xbf41eb833d05de 0x90c01580110baa) (w 0x23dc18a838106fa 0xe6c1cf890b0692 0xafe05580bb057e 0x1da21bec8e514ed)))))))))) (q (q (w 0x12521c0c6dd07ca 0x18b416342bf857e 0x162c0e188d31142 0x6cc14381af0432) (w 0xf24172830d096e 0xd0c4328a7b15c2 0x176c2f483d7143a 0x2a8c09a82bf091a)) (w 0x23fc1a4802b028a 0x2ac00280bb13be 0xb1e15f848d10be 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,98967590600720),(17,101167351849095),(20,119310837670039),(21,136901479686239),(33,126033247002113479417102347),(37,136351723815006),(44,76473708756678423097073847),(45,82209907568657337390530567),(50,770094),(52,5111781310923889784435450845806638),(54,1687695),(55,14362787991),(61,1012654900665982930794295009303),(67,127242468005662085500534803),(73,14765605011),(85,117660026200159),(88,8486344547652093501574),(90,10552573555736385994846),(96,14020088512500718198876),(97,76473229078266168074403995),(100,1135039609732260009),(103,118761685704851),(114,117570471193471488694116358),(115,9298240006268235767947),(119,120951849705499),(120,932356183070220359),(121,76472970648196653763477643),(129,108207716346633456483352606),(134,80273610948643),(139,9298280513373228949681),(140,94018043199622),(141,98416089710726),(142,1917155),(143,14905419600110310195234),(144,92918531571846),(145,95117554827398),(146,99515601338502),(153,194620672491619),(157,13208413748962376736809),(161,623994323983012606581114527774),(165,70126220951342823417364665),(166,126456052383911),(167,126457193234599),(169,7896053243094253125766),(171,7302553858654636807934968194465862),(176,8486340044052466122886),(179,131957033476281),(188,138554908508349),(189,10994736881380184383498),(194,972895731106341011),(195,128655344107691),(196,128654404575370),(197,584378428230265306628943618186),(200,245128752427216087019908317190),(204,8634067131126584328346),(206,100949475365900790123339790),(235,614090803521155579906609242142),(239,102266796671155),(240,100067639189650),(241,102266662445202),(247,69521167669158457826787462),(251,139104060121269),(254,1121531013497282741),(265,1139547610493149365),(279,247605237042488134778759692312),(285,1121523865061089449),(297,309519165923712734181814820878),(299,11142887365091176726542),(329,14794739153262386675778),(332,138555176919241),(344,12027664488512367419398),(345,15053002578592818323462),(347,7674777890850203615367),(349,23021416407075630648846101378639745863754270883869),(350,1040450275608486038),(351,8855491124149508694111),(355,8634112156677228781663),(364,8412710711340798935190),(366,4612194984015461744688),(373,1486230763086635018),(374,1486246156249423882),(385,34714767393885933500583382057903757640672481845282),(393,9335151511563211866284),(398,116010826260627),(403,120960776265931),(404,9335169528709225504948),(407,1121523315305275561),(411,122407908650548009959440401),(412,10552573494157560471574),(424,2028456387020017684960776139390982),(425,1522263958689046546),(433,503638508511075218679651362702857299361826),(435,130568268577384601418874900),(437,131955691249870),(439,1026940026146586778),(440,76171514195260712118812839),(444,5111781269815578276115596257714206),(445,1035941169831927838),(446,916151798998420677817390448690),(447,36574286115857430265389106),(448,131955220676703),(456,131957301584040),(462,8486452635694632452230),(464,127006076756137),(466,8486430117690052501562),(472,1121521666105204940),(494,17115838850117075753968011585983234058),(496,309517350763951759375514943502),(506,136355885244595),(507,1884387),(508,128657222615135),(509,29922832695026112912244742),(513,130307833077937),(519,91277773661069779199713294),(533,139100771729578),(534,72544183090806216125177899),(535,15770968079),(536,13282160193960348811304),(537,297137347494716228791800496162),(538,13282196226605859799080),(541,16980582641),(545,1117024664621465768),(546,5111783786803820587637561634480296),(547,1117020816129196200),(548,13355929156955920621615),(567,13429788193594314162220),(576,1135039063399416012),(577,1080994218401956012),(578,1135037413930541228),(579,911200040391341654886695952414),(599,5050916749138479476598237398941900),(601,9335151511563211866289),(602,1139547611097038878),(616,117660227911766),(620,5050901892648897629855638854369426),(621,136355885252788),(622,138554908508340),(624,1292566082363998234),(631,113643491664804369251631160),(647,13651153624428450390066),(652,117651435413527),(660,8633913996085943459883),(662,28455207006),(666,1837539574789636208),(667,14351864145614343323654),(669,14499438098204019736582),(670,14647012050793696149510),(671,126033542186047456325828627),(672,14942159955973048975366),(673,15089733908562725388294),(674,15089887040847405711394),(675,264950301752163646343785791502),(676,20106865613482366968483541180318138385),(677,75264635363109006095352008),(678,3514655),(679,3547451),(680,125358554357967),(681,14315123789751604543522),(683,3481873),(684,3514641),(685,3547409),(686,14499591230488700059682),(687,14647165183078376472610),(689,3449113),(690,3416349),(691,3547421),(692,10589007621190972997680),(696,11585118260681968443421),(697,1080990361251618863),(698,14794739135668052885538),(699,14499591248083033849922),(700,28992077918),(701,1801510777770672240),(702,1819525176280154224),(703,229255959691314),(704,16616688715103144019930474951534026758),(705,1139547609419407541),(708,3383599),(711,91584026465658455854333966),(713,316946806048744545341571121166),(714,2329674612335321987952040174553594976192864104722763104290),(715,1121521666105139403),(716,122406174417886809864421391),(717,4868308199432877824541074250915871),(719,1035928531555762310),(722,3547447),(724,623997044287575777868181356727),(725,1292559484488859662),(726,32342566073298122984210458),(729,13208332681418425950255),(732,80273610948675),(733,3219787),(734,2028448957264014187361744988487686),(735,14647165200672710262850),(736,3318091),(737,14942313105852063088706),(738,80273610948709),(739,15052993570294320398402),(741,15052930516600733884422),(742,3187019),(743,80273610948638),(745,1035908187906162790),(746,41875712499088505114644722312174698591),(747,118761684787223),(749,15369617503),(750,3514703),(755,3187027),(756,1026938926231896199),(757,1080944184179867760),(758,64685131804301781553561614),(760,3514711),(763,98967590600732),(764,4722789854223926706202),(765,1116972981198831736),(767,3383655),(769,3449191),(770,80273610948632),(774,3383659),(775,13577366650333239574576),(777,3481963),(781,307042983687456028022492430370),(782,1053922586415644778),(786,3481969),(787,1026919683100868776),(789,138555109056542),(790,1666400589724663858),(791,3449203),(794,117659958689815),(795,36574286196933771584536624),(798,126457662455903),(799,128654404575387),(802,126457998663827),(803,128657021952147),(805,563016480183779388),(806,5111783786803820709245746891120735),(808,14831837208),(810,8486340044604436807857),(811,3383667),(812,15200693646216236204092),(813,28186771550),(814,102816686645402),(815,576512431430483982),(816,4169319985712931749905),(817,2914918868503522131982),(818,14362992845),(819,12617973809),(824,9335151511563212128460),(839,972895731106586831),(854,117660226895895),(867,139104060407995),(882,138554908549300),(884,819735405792378934),(885,837768498281513018),(886,11811659833),(888,927821796849270862),(890,963869287847886934),(891,120960373629133),(892,125903880405126),(894,576512431430516758),(895,2454461270237363581950908420382726),(897,9298280537014742220980),(901,1135006073687965820),(902,59488064572875845557940296177144365159),(903,116009685147786),(936,1540348726613663766),(937,11142914310272211730446),(978,1116996623987441784),(979,11142049619144025038865),(980,3383583),(981,31131869222130632009891854),(982,2941215),(983,3449209),(984,2596448045819016524291616008224782),(985,13872496542763753201752),(986,27717009502),(987,38690090808156164995727385),(988,4722911482202540408888),(989,3481959),(990,4722848424660931493926),(991,4464634545523806421080),(992,9335169525961788457140),(993,1026940026280878283),(994,2547999),(995,3547423),(996,11142297321521979711530),(998,1080994218401956011),(999,28723642462),(1000,28411490944058791454490638),(1001,8855198355534348337206),(1002,11142315338119512449038),(1003,11142671148878353645582),(1004,118211527385238),(1007,28411527860067136033734670),(1008,1139544861848199306),(1009,1891538234929102862),(1010,963850593868234838),(1011,3121523),(1012,3481935),(1013,827018908129880212049360511023),(1014,232756908816962640674497576974),(1015,3449143),(1016,15532703475857474396182),(1017,3416379),(1018,2580767),(1019,1134987379708313724),(1020,594245071879327059109264850984),(1021,13825204248),(1022,139103523545288),(1023,139102114128026),(1024,100059517968414),(1025,3481903),(1026,1914056233065955342),(1027,2176968032516248387606),(1028,138552827412575),(1029,14362984543),(1030,3383607),(1031,1292563883072208918),(1032,16980418780),(1033,3449175),(1034,2810143),(1035,28413003779752411055472662),(1036,3122240455364105195389349438561857214248787978),(1038,38689426680315922522431502),(1039,3547439),(1040,1544761063621574670),(1041,2810191),(1042,824241204979908742),(1043,3416445),(1045,14315123807345938333762),(1046,16980418748),(1047,120960171851915),(1048,120956615057555),(1049,103366643761291),(1050,103366643785867),(1051,102816686686381),(1052,139100771729562),(1053,139100771664026),(1055,128649773473822),(1056,2028404386284037923462673126735878),(1057,18136064257745605194104854),(1058,1414163272303042586),(1059,16980263066),(1060,138547123134494),(1061,11585037196439035723823),(1062,2744607),(1063,2951834874649078087697),(1064,138554572283928),(1065,136904768676024),(1066,114852675792881974466011165),(1067,14362075182),(1068,15369683039),(1069,3247018808625449869326),(1070,1116992771535577142),(1071,13825204270),(1072,120960373612683),(1073,13208413754460270542886),(1074,136353267253343),(1075,136353804124255),(1076,28411527860064937010446350),(1077,136355885293748),(1078,126456320278555),(1079,128655411306677),(1080,16711983288),(1081,1135039063399211180),(1082,37783396483988588098945098),(1083,94905289007684416478355482),(1084,136351858475181),(1085,1053957775351300234),(1086,1711436585998450748),(1087,170980635459634),(1088,842273747645841542),(1089,13688060625574446301264),(1090,1670866251771330582),(1091,103366642786347),(1092,102808431255595),(1093,13688060632172052840508),(1094,4722911475605470642232),(1095,1135037413930401964),(1096,102816753819802),(1097,16926990841658739207225358),(1098,16624574905800796888285198),(1099,1053945129088532618),(1100,132506453704913),(1102,2170465435547780508135207559380998),(1103,1414163272303042602),(1104,3416435),(1105,36574286196933221828722770),(1106,1364623676401967146),(1107,1630361895893024810),(1108,32340979549720044529565710),(1109,1396148323836420118),(1110,9297996783847455719596),(1113,1117021362931564587),(1114,1414162722278686746),(1115,2089335797133173826439968242941962),(1116,31133455732197912253612054),(1117,14020592919508079771708),(1118,170981843419186),(1119,139104060407925),(1120,1139544862318485724),(1121,1139536064144818376),(1122,102816485294234),(1123,139102986346675),(1124,120960373448851),(1125,309517654766519280688571850778),(1126,4464503924087350042638),(1127,9335169523762295701716),(1128,16617053857904990317674203731435069449),(1129,3416427),(1130,139104597278907),(1131,134704537428114),(1132,132503769112745),(1133,139104597409979),(1134,38689574254271261716135983),(1135,139104865837229),(1136,16980312272),(1137,9335169523212539822280),(1139,132505916866767),(1140,819754099772031030),(1141,129206710821018),(1142,14020088508102268911676),(1143,1026940026482188491),(1144,8412683686994054316182),(1145,8412683685344585105555),(1146,8486470663288824971398),(1147,118211393167510),(1149,125359158403272),(1150,15772303565),(1152,846779546699481258),(1153,936862535503896711),(1154,14094540954),(1155,1135044010866049236),(1156,125358889951436),(1158,136904500256972),(1161,129758144315562),(1162,9298280537015480680660),(1163,15302631624),(1164,113643749955257344492765209),(1165,7969961829225159319755),(1166,8356969316130658788217708012601392),(1167,102815948423322),(1168,1139547061006074073),(1169,623997044287575777868986876104),(1171,9298194958725478842456),(1172,846779546498138282),(1173,16980541628),(1174,136905573990569),(1175,819684822149750799),(1176,100059182260239),(1177,103915862581386),(1178,10551929449170048598031),(1179,563016480183746616),(1180,84629271881429188815798289),(1181,1292566082363932698),(1182,26296350451642499535708185),(1183,136903627784342),(1184,139104597278893),(1185,1053963273178300620),(1186,28411823044005510452002830),(1187,13356005721448725102666),(1188,134702725243050),(1189,10551960980964509982742),(1190,1292563883072307222),(1191,120960373629135),(1192,126455716831366),(1193,27918336094),(1194,4722789853673566847002),(1195,316949224343254284145827381304),(1196,2596448045819939095722619451408464),(1197,38690090763120168722120729),(1198,118761685926023),(1199,8486475169637500305608),(1200,118211594469465),(1201,75264635363109006095343816),(1202,136903963369680),(1203,1035929081647349928),(1204,15906570445),(1205,9335169525961788457143),(1206,1121499123834814637),(1207,13208413754460270772294),(1209,316950433269073898775002185776),(1210,626472924366164552817562976456),(1211,972895730502123655),(1212,1080992019110232231),(1213,115462278439051),(1214,11437373169657520209951),(1216,1058466873275498703),(1217,101167352135719),(1218,8486475169637701632200),(1219,129206912172239),(1220,1040450275608510671),(1221,1288072926217846801),(1222,136905573990583),(1223,139102986313901),(1224,13356433585953380851754),(1225,576504185093308433),(1226,136904701575337),(1227,1139547059932242125),(1228,136901815623856),(1229,136901480038566),(1230,14765670427),(1231,8634067136076064604364),(1232,103366643761299),(1233,14764630091),(1235,127248629965811031174692886),(1236,1139543212648267957),(1237,1139547061006074068),(1238,13651437394089686761554),(1240,1630362445917511754),(1241,15385161086953331720284),(1242,977398780709626007),(1243,114852675792886373922201692),(1244,9335137999114122969294),(1245,10551960978765486702617),(1246,13318999609771288756258),(1247,1116995524140335277),(1248,129207381745803),(1249,11142342353119804006414),(1250,1040450275608019079),(1251,103916064104594),(1252,842273197286178962),(1254,120960642089162),(1255,623991300930593772975472435225),(1256,828762947153215635),(1257,1053959974777675963),(1258,8633923006042299834539),(1259,129205167038618),(1260,15906521293),(1264,1040450275608289415),(1265,9298280537015480721624),(1266,1135044011470029001),(1267,1026935627563204762),(1268,76171514195260712320164008),(1269,9335079424828491792552),(1270,75264192600716640591208649),(1271,1139547060938694829),(1272,1139547609687875765),(1273,76473598062703729834377396),(1274,1139547059395199156),(1276,3209985700644520189966),(1278,102816686669997),(1279,8670960625872885375178),(1280,1121521666105155791),(1281,1612347497450889286),(1282,9335174029561080512725),(1283,136355885244596),(1284,1117027412192166038),(1285,120960642048205),(1286,1666400588180938805),(1287,1414234190802927642),(1288,1288161447306461263),(1289,247614002861602096447494873094),(1290,1139536064144801946),(1291,1288077325875011598),(1292,120960373383315),(1293,203426093482034),(1294,1139547061341618381),(1295,76473708756678421285077164),(1297,136904500256970),(1298,28411823044005510452027406),(1300,134702389682322),(1301,15201184540224685473840),(1302,972895730300936330),(1304,1950085030084952078),(1305,136904768684215),(1306,98416425255046),(1307,8486470661088258187398),(1308,1396148323836420134),(1309,1053900590075338767),(1311,18136064235226508149735438),(1312,1666395640982986834),(1313,8117477183332565794858),(1314,1080966169043017775),(1315,15369437304),(1316,4722789847626051567654),(1318,132503702012077),(1319,128107534688406),(1320,136905573990589),(1321,16443482301),(1324,76171514087166076603932822),(1326,487301631484064890391735115939970007236679),(1327,8523422700980447428758),(1328,121510397894802),(1329,7896116293487090090123),(1330,1080994218401956017),(1331,84628054252211733247762440),(1332,1860017436120891414),(1333,277328795044833386145847509058),(1334,1139531665762648237),(1335,13356510121308186959919),(1336,170158963913317241869693041469126936248326),(1338,851282596503937190),(1339,1666395640982986802),(1340,5301985295),(1341,13824811023),(1342,1687598),(1343,136903761969247),(1344,12322888959833724805134),(1345,111225898279992691517685777),(1346,576504186167091222),(1347,12617969311018801094687),(1349,15772262554),(1350,113262180548635),(1351,131953878499355),(1352,247607957310063223079140941863),(1353,6774919088359350094984720541106190),(1354,6936818046562150334610),(1355,98967590600734),(1356,9334894774494990540970),(1357,1139547061005811892),(1358,1139538811380236457),(1359,9335169497370795024555),(1360,127558852591782),(1362,136123913954110099019494177768791812939782),(1363,569517405434975541838115930262),(1365,1067478470576758987),(1367,1035927977034801206),(1368,963836846683701273),(1369,1053911039865626654),(1370,972895731106365586),(1372,9187577558973266985127),(1373,139100771778736),(1374,945869184734249055),(1375,111612913737874),(1376,74962293209714411527602344),(1378,1116992769119412278),(1379,136905372663977),(1380,1139547607473193129),(1381,1085492869287575764),(1382,134704335896755),(1384,76171514195261814583525582),(1385,1103483076057931942),(1386,9187451444436852465814),(1387,8597218685024632193230),(1388,837770698043064486),(1389,14765719633),(1390,1121514518809747640),(1391,927841582420713487),(1392,12483518599),(1393,1002761658176755697778466242579),(1394,1612347497450889254),(1395,1116996073896149165),(1396,139100503318704),(1397,103366375415984),(1398,1121530462936334519),(1399,13208337187767973437478),(1400,8486340044604436807848),(1402,837770698042974374),(1403,1121498574079033510),(1404,62127843434526),(1405,16980476092),(1406,9298276032309361516649),(1408,6863017558368784359593),(1409,37783396483988587360682032),(1410,1135044010865778838),(1412,1116991675178483832),(1414,76473708666595983377203350),(1415,1139544861445783740),(1416,1121528810917257389),(1417,9298280537012527620276),(1418,103366643605651),(1419,164713282643592123120496281013406914592793),(1420,16980476091),(1421,117659958239255),(1422,16173875230),(1423,138555109974133),(1425,1035883993079472151),(1426,8412557571359201657000),(1427,1026919682631073959),(1428,8412526040113757872262),(1429,138554908500148),(1430,309519165923816335117468008498),(1431,1135039055613829232),(1432,1121521666306474188),(1433,5111783788315346990716298077077704),(1435,3166841946425577600608726120151796729356886022),(1436,123615100178952994481725446),(1437,85837127731351193309552651),(1438,1010189298486272970121208676377),(1439,68915671629080378624761991),(1441,9335169510015715664027),(1442,136903225057464),(1443,1121515614361501830),(1444,76473708756678421285077169),(1445,131944684052510),(1448,1670904189352116284),(1450,136905372393641),(1451,968375087236718727),(1454,138555177099433),(1457,14362075160),(1458,98967590600728),(1459,1053941280395296874),(1460,1067478468093370536),(1461,927840490828922958),(1462,8486430115490425069607),(1463,8485749997727039873047),(1464,1053900590880645147),(1465,1035926881885814886),(1466,69520097240006852000219183),(1467,1053874751552184335),(1468,9150620988537844391975),(1470,11437373169657520111647),(1471,86441664356074460052430873),(1472,68915671629080378624622727),(1473,2914801762269296582678),(1474,16711983320),(1475,747786514375139103323181146126),(1476,37783101309054662545375249),(1478,963817602411536399),(1480,203423812059234),(1481,10330856755609085313032),(1483,1914089222441812010),(1485,963872580610285595),(1486,129206979223647),(1487,232750863449850680044907839502),(1488,117570471175457090184601610),(1489,1026941675816779983),(1490,4722789854223926747162),(1491,1139531664621740208),(1492,13872496542763753201720),(1493,76171514195260712118804647),(1494,891425031574052344718489354278),(1495,132506453778641),(1496,10551929466763308425241),(1497,626472924366146514227314466984),(1498,128452980529038364334481425),(1499,262474119626695491017844785186),(1500,4722848424660931526698),(1501,1010267275345448851108805279782),(1502,82209907541635740163252238),(1503,837770698043007142),(1504,747772005568207843111886774286),(1505,626472621913285657784195907757),(1507,9335174026811630338236),(1510,1121515067961442473),(1511,4722789864667407892497),(1513,25840603856911),(1515,1121517817747185848),(1516,5838921751),(1517,10551960991960700018710),(1518,1080966168439021595),(1521,70729097265500719469191340),(1522,916151800548483178192161341490),(1523,9039746869315570581650),(1524,828762946549137542),(1528,927844337978490958),(1529,1103507265045233832),(1530,1139547609419653304),(1531,4722789847075960176654),(1532,355821206282387470),(1533,1080962878159519856),(1534,93698687838172068329078806),(1536,13208350699117684908079),(1538,16980517037),(1540,1053910490579599466),(1541,1139547057851531384),(1542,1139544862251368629),(1543,130875074833803194793148430),(1544,747786513489713412628992614414),(1545,8855491099955487432747),(1546,16107610289),(1548,1080977165501472815),(1549,10551893426970099425297),(1550,11585118260682303971354),(1551,1135044010865778868),(1552,139100771663923),(1553,1135044007577395369),(1556,837701419682488335),(1562,6789212565475876470904),(1563,86445796998725565218545686),(1565,8670987639222298845323),(1568,8671005660769378549894),(1570,9298212957725321977899),(1575,9187564042673941045416),(1577,69521647167396488500543638),(1578,1035931280737755314),(1579,9334894775594703487126),(1581,139100771713081),(1582,91282754745903668275830814),(1585,86745039725285669549088794),(1586,129206173646957),(1587,38689795660254835544285201),(1588,623997044287575754777094971572),(1589,15771500568),(1593,15503065112),(1594,16173875224),(1595,9298280541413795365047),(1597,139104328540341),(1598,128654740119690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2491317,get4 s2491317 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2491317 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8dc560847d18a5 0x2e0214ac295050e 0x2ec4378295149a 0x17a41a1802b058e) (w 0x12342ed80ab0176 0x59c10d402b857e 0xb0408e841f0916 0x2ec015814913c2)) (q (w 0x12442ed402b8156 0x17a45708a8a8293 0x2ac05d802b0292 0x5260a485e882cf) (w 0x314c14ac4771225 0x874119823704aa 0xa5215fc29d0436 0x2ec10c8b3f04aa))) (q (q (w 0x5fc14a42c7853a 0xb1c1198c5282ff 0x2a2c14e82bf028a 0x2ac05d82f102fe) (w 0xac0b381490056 0xac24780ab0176 0x1fdc4db861c8057 0x1bc2055c52b0bd6)) (q (w 0x1db20a4c5cf07ca 0x1aaa0b3c6e107ca 0x20242cd86cd0576 0x98413a818882ff) (w 0x21d436e415382a6 0xf8c2e742958db2 0x2ac40bf429d8fca 0xf3c51a81530b36)))) (q (q (q (w 0xf1c1ec88090ca2 0xfe414e808b011e 0x5fe43388570056 0xaee3b983e30db1) (w 0xafe3bb83e30db9 0x19940bf81530c99 0xf1c1ec8a351016 0xac14e808b011e)) (q (w 0xa54211837882a7 0x166c43386d3107e 0xf6417288090c9a 0x2441e383cd079e) (w 0x215c2cf86450162 0xaec40586650056 0x1652058c3f9057e 0x18343d7861f0c92))) (q (q (w 0x21d44a383a90c22 0xfcc23284230a56 0xa740a980b082ff 0x2c640584910056) (w 0xf6443088d70ce1 0x54e004880b0cca 0xa5600480eb14c5 0x2401580bf02c1)) (q (w 0x2c440582f7052a 0x120c07687fe8163 0x49421583290a42 0xf6408c81230236) (w 0x2b6a092c02b0292 0x494058429d873e 0x28142a88964824b 0xac0a48125076a))))) (q (q (q (q (w 0x4961ec88110162 0x24c47a82ef11e1 0x204409280b906b2 0x496058802b07b2) (w 0xf0c1aa838f1745 0xa8c1a48960858f 0x1ebc4b78a4109ce 0x192432785ff0cae)) (q (w 0xca621183f30a56 0xb1c30282e502fd 0x16e42e2810d0df2 0xf3c41284c50056) (w 0x1fdc26283290156 0x2ae015861d0bd6 0x15441aa891b0785 0x266a086c3b512ca))) (q (q (w 0x248c16d8a2d0236 0xed408683d513c6 0x1be40a480ab0bf6 0x494058802b0ba6) (w 0x1e3c43a878a8157 0x23cc3bf87870f06 0x17520bfc2e505de 0xecc0bf809307ae)) (q (w 0x33c47a839f076a 0xac05580b906b2 0x522055c1250162 0xd6462041258922) (w 0x2c401581250172 0x3ac0b040ab8156 0xac17b82c70792 0x4961ec88110012)))) (q (q (q (w 0xe3c48489d91241 0x2f0a0bfc3d91022 0x26ac241812d0342 0xde61ec894306aa) (w 0xf640bf83ef132e 0x3ac0f1899a889b 0x25e417984d50792 0x28cc16f897512c6)) (q (w 0x242268a7f12ca 0x2ac09283d91022 0xac1ce444d8162 0xde417983c901d6) (w 0xac22688f507b2 0x11de05880ab024a 0x29fc4b281ef0735 0xf64092844d08ee))) (q (q (w 0x49605580b10056 0xfcc23288cb0e31 0x1e0c3c787430d72 0x36c163877f0f0e) (w 0xf2407581610792 0x49400480b10056 0xb8a0f7c0ab05ee 0xa2201ac443006a)) (q (w 0x172a140c2810caa 0x4044b7801d1672 0x18bc3e387bb0fc6 0x13040dc86330c62) (w 0x1b0c391868707e6 0x1e5c384875d0dc2 0x192432b862c858f 0x1e8a163c2c711da)))))) (q (q (q (q (q (w 0xb1e1638795165a 0x1e6c3ce8b510c59 0x1e844458be485c7 0xb8c163879f165e) (w 0x97413082630386 0x4a409382370502 0xefc02b8047006a 0xad41ca832b0692)) (q (w 0x154415089090592 0x2ac1bb802b0a56 0x2c404f83cf062a 0xb1e19480c0808f) (w 0xb8e3c78b1f0f16 0xca63bf87870f06 0x11e1e780b1008e 0x245422089e90b51))) (q (q (w 0x11c1da8b850542 0xf5c05582f7024a 0x11e05881ef07aa 0x1e0c17183b51709) (w 0x23dc150877f0f0e 0xf3c1eb83d5008e 0x11e09280b103de 0x24240f7c2f30785)) (q (w 0xfcc4a34443871e 0x1194250861f0c1a 0xf943b3444d8a56 0xd2452044778db6) (w 0xb9430f83c30cae 0x108c262844d0942 0x14e623b84650a56 0x219414c89851245)))) (q (q (q (w 0x176c1f7832d0a72 0x16560b383810c7a 0x176c05580b10886 0x228a2cdc047024a) (w 0xe7c1da8865098a 0x23d41a485950b3f 0xe04058802b0b36 0x18f423b812502ce)) (q (w 0x1314163459b808e 0x14443f38a40858f 0x130c57645a98a56 0x278c56b83490b52) (w 0x176c1eb890908ca 0x166c1e782c710ca 0xe04092816708ee 0x11e02380b10c7a))) (q (q (w 0x1f1c09a81010ea5 0x8dc3148a75103e 0x108c00587c10942 0x28cc53d886518f6) (w 0x27c1f7832d05be 0x217c1ce89090542 0x244c231847508e6 0xf241aa80db0092)) (q (w 0x14ac1ec89c10786 0x18f42ed82f90056 0x2ac02384910702 0x13144ab41258162) (w 0x30ec432821f0846 0xcb443982a10532 0xe7422183ef12d2 0xd54024891308c6))))) (q (q (q (q (w 0x14ac4e083c30792 0x176c17c83f70056 0x4940b383810c7a 0x2c405580470922) (w 0x13a410f870c8b37 0x192432785ff0f5e 0x16e6211852b0a22 0xd409482370501)) (q (w 0x60402483cd0726 0x18f42dc84631226 0xa8448483cf0702 0x5842ed83d507ae) (w 0xbe42cd800901ce 0x59c43284c50056 0x2ac0238491024a 0x15a408040358162))) (q (q (w 0x75c1f28a8d1832 0x131401a832d14f6 0x18f429588650846 0x124442f81670702) (w 0x240738161013e 0xac02381250156 0x60611c84d8806b 0x6020ebc52b12e5)) (q (w 0x39c01a89e30882 0xf5c1ea89090542 0x12442ed81250b36 0x2ac00480b1008e) (w 0x2c7c2328958806b 0x108c29587830f1e 0x11944418a40808f 0x21ac49540ab8a56)))) (q (q (q (w 0xf64490812d0342 0x2c44c084828163 0x39e33283d91242 0x49614d830d1399) (w 0xd20c0c299068d 0x13664058281891a 0x15a617980eb0791 0xfbc221890902c2)) (q (w 0xac51b81490bb6 0x402221c4d90502 0x1cf454688770fea 0xf722cdc6d10d6a) (w 0x212c224819501c6 0x153c30687d7166e 0x194c324881f0ace 0x151c28a81410272))) (q (q (w 0x1aac366866d04d2 0xf9436a86cf0d8a 0x27c3fd8a7b0b36 0x52401c852b02c2) (w 0xfcc42f802b146e 0x131424484770c7a 0xa0426c803502ce 0x98c4458a768273)) (q (w 0x14ac130825d0386 0x76446c862687bb 0x192443e826304b6 0xf341a48a410cae) (w 0x3ac1ee804d02fa 0x279443284c50272 0xf540b389090542 0x110c1e783d907ae))))))) (q (q (q (q (q (q (w 0x176c01a848908ee 0x136451b81490c7a 0x2612026c02b0502 0xa042ed88991212) (w 0x1341a1834509b2 0x1362498035806a 0x2c0a441399016 0x16418683a10126)) (q (w 0xac46780b118f6 0x24241d78035091e 0x1342ed813907de 0x30641f0873c80b3) (w 0x50c1f28a8d0d6a 0x59c53d84770702 0xa061ac88c88287 0x50a1eec5690292))) (q (q (w 0xd442f848f00b2 0x176c1f7890907ba 0x1660158139009a 0x5ac14189830361) (w 0x29ec0a1826104b6 0x207c32b862d0386 0xefc06086530c92 0xa8415c83950692)) (q (w 0x176c09c803507d2 0xf5c1e784770702 0x1341ec816707aa 0x1cf41f286cc87c3) (w 0x7be0f789428887 0xd424783e110bd 0x1344328059009a 0xa8421b89e280b3)))) (q (q (q (w 0x25941ec83d707aa 0xd402c83b5170a 0x122c01a40598272 0x1cf202cc0590273) (w 0xf8636886b50ae2 0x136633c83e50cd9 0xbe64a182f90785 0x4d415c82df083d)) (q (w 0x207c2b481af068e 0x129c12986290886 0x119426c8a7b0372 0x123c42f8477023a) (w 0x14ac1f680cf0292 0x202c02c832d006a 0x59c09c83810056 0x118c51988ce84a7))) (q (q (w 0x14ac25484a70842 0xd5426c81b9065a 0xfb4067814903de 0xac02c85db091e) (w 0x94c42f81390702 0x3ca0f7c0351016 0x15a40758379065e 0x18a440f87d50886)) (q (w 0x136453d81b903de 0x1641f680cf0292 0x4e41c0802b0bb6 0x94c42f848f08ee) (w 0x2482015c0351016 0x33e1da89090622 0x6e4581848f08ed 0x136414c886510be))))) (q (q (q (q (w 0xf5c1ea81670542 0xe0401583cf07b2 0x16419680350bb6 0xf8c33d402b8272) (w 0xd615f81b91696 0x16639f83e30d99 0xaa09cc3551311 0xf94394402b809a)) (q (w 0x107a026c02b0d96 0xb040f7c421026a 0x6e41ee84a3035e 0x217c26c8a7b0286) (w 0x190c320881f0c4a 0x59c262846509d6 0x176c484839f0a56 0x219440587fb0452))) (q (q (w 0x94e1c08477009a 0x16bc053880318b9 0x90c0ba88b5100e 0x2d0c21542c1809a) (w 0x15a40c483e584ee 0x36c42f82c10886 0x26ac18689d90792 0x47424582530162)) (q (w 0x176c48483af08ee 0x21941f787fb0452 0x123c026880b12ca 0xffc44e885e84a7) (w 0xb94008845308b2 0xa3c22183c307ba 0x71c0e881d30692 0x195c09d8a771482)))) (q (q (q (w 0x13ac31c85ff0c1a 0x14ac50e8167098a 0x8a42ed8909073e 0x259443283ef0ff6) (w 0x11dc1f9804d1016 0x1d8450942c18c7a 0x21d4165831706c2 0xddc29c82c70b3e)) (q (w 0x742ed890905fa 0x18e42ff841512de 0x1fec114839f09de 0xfcc211804d1016) (w 0x100437f43ff88ee 0x128452083190596 0x2af4231834908a6 0xffc0b3817f1356))) (q (q (w 0x25bc20a82a3003a 0x17fc30686570c4a 0x108c27786390c82 0x11dc1f982c10702) (w 0xebc1cf83770a56 0x8a42ed890905fa 0x259443283ef0ff6 0x94c31e804d1016)) (q (w 0x82c0538486803b 0x1694312885f027e 0xe0427786430c82 0x18f400e88e30912) (w 0xecc3fd822904a6 0x14ac1f7839f075e 0x2594432804d0bb6 0x1bdc4a1401d9016)))))) (q (q (q (q (q (w 0x140c0a18a7c82ff 0x202c0bf83551132 0xde20a1c2430bb6 0x24aa129c9ab12d2) (w 0x162c13188a11436 0x29ec0dc87d5147e 0x1340e884d902ea 0x11dc0a1816714fa)) (q (w 0xd5444c83810692 0x176c00e880b02fe 0x217c5da86408287 0x1fec262822909d6) (w 0x14ac1cf83b510ca 0xb061c0804d1016 0x6b425f88890a25 0x188440f8657104e))) (q (q (w 0x6e430786290c3e 0x2194262885f14f6 0x119426c832d0a56 0xc662ed88990702) (w 0x1b543678aa50d55 0x6e4080807900ee 0x71c0e9885f14f6 0x269c3e3855b0226)) (q (w 0x27c3fd86290c46 0x444e284a101b6 0xc241ee84210792 0x165418c818115a2) (w 0x14ac28184650582 0xd2423b832d009a 0xd5426c88990702 0x742ed880b02fe)))) (q (q (q (w 0x1b1a160c1430886 0x176c00e80cf12d2 0x1f3421543199016 0x27c40f083190d8e) (w 0xb040b380cf04a6 0xd6401581430886 0x202c0bf83551132 0x270a0a1c01d0bb6)) (q (w 0x190c42f881f14f6 0x136448984eb02d6 0xc4426282290702 0x1f0c43287fb1132) (w 0xe7c1da83af1212 0x1342ed880b0a56 0x5220bfc143003a 0x5261e382f90116))) (q (q (w 0x22641aa895d0732 0x94e2ed880b0686 0x25741cc88fd0291 0x5ac48941499016) (w 0xb0618489691486 0xc4602682290ff5 0x4fc27487af0fc5 0x18f453d81b90846)) (q (w 0x1314188848f10be 0xe04026852b10ca 0x50c0bf84d904a6 0x123c4914319803a) (w 0x5241aa83190532 0x176c405817f04a6 0x5fe2818143003a 0x108c2648115176d))))) (q (q (q (q (w 0x13040ad81bb07fa 0x228425384a1097e 0x22ac2d0859d0c4a 0xc4423187d9013e) (w 0x14ac43289ab11c6 0x1364405844b065a 0x45602681d10bb6 0xa664b488bf0581)) (q (w 0x87c45584c31179 0xb7c5a2809f09f2 0x45414c82a10fb2 0x94c1c0804d03a2) (w 0x33c0a483550692 0x176c00e817f02ce 0x1b1a08ac80b0286 0x4fc0d785891456))) (q (q (w 0x217c31e8a7b0372 0x136408a8443091e 0x59c06782530702 0x74196814302fe) (w 0x1342ed880b0a56 0x45605386a2803b 0x1a2a0a1c0a70f61 0x11c3c341498452)) (q (w 0xbbc2ea40478efe 0x3b20bfc4930766 0x29c44242538486 0xfcc09f84bb0452) (w 0x1cd459786dd0d4a 0xa6601587930f32 0x19d423281b90c6d 0xb06399885d0e62)))) (q (q (q (w 0x1a8426282290285 0x4020a1c52b0db2 0x195c0818a41022a 0x190c31c87c70bfe) (w 0x4fc0a184c50f66 0xac14c82c10286 0x2012081c0570926 0x404342856f0372)) (q (w 0x1b7c3538b79014e 0x40601587370f3e 0x1aa405385490d0d 0x1b843ce87390f2e) (w 0x1a408082990206 0xcac02b804504a6 0xf241a4838d01b6 0xac0bf80930786))) (q (q (w 0x12344b28493073e 0xf940764069803a 0xe3419580450312 0x23bc04983c30792) (w 0x259403488110162 0xfbc00e8491003a 0x1b2c1f1872a808b 0x21d415d40698056)) (q (w 0x40624682bf0926 0x19944868867073e 0x1141fc880910b2 0x40e1e182e5003a) (w 0xda44e682e50201 0x2434433839f0206 0x202442c801d0cca 0x27fa080c04507f2)))))))) (q (q (q (q (q (q (q (w 0x39a081c01d173a 0x24340818101091a 0x74022866510b2 0x124c023404587de) (w 0xed4484878b0922 0x22c0764047873e 0x744a780448203 0x1dfc21180aa8207)) (q (w 0x1e3c3c58b1f0f06 0xd241aa85510f0e 0xd0419684930206 0x432081c01d008a) (w 0xcf40238103170a 0x114248832d0682 0x2b9c2414047803a 0x40e13b86c70806))) (q (q (w 0x25d4430802b0202 0xcf41a0833f130e 0x33c1e18325072e 0x20442a88355078e) (w 0x11e00e8045008e 0x72067c4c51011 0x268c05541018926 0xafc1968423089a)) (q (w 0x202400e80450682 0x11c1fc8867019e 0x2ac08082ba8157 0x2ae00e8491008e) (w 0x43633d83e30cd9 0x1854355854f1839 0x1641f1883f128e 0xfe4034802b09a2)))) (q (q (q (w 0x16d41e9826e822b 0x6ec08f855f0b86 0x14441478113038e 0x290453b860f0a26) (w 0x1834317861f0c92 0xff421384250c22 0x14ac1f9844d128e 0x7e404e414388ca)) (q (w 0x1084261850106ea 0x90c464844d0286 0xf0c06d82e5022a 0xafc034832d078e) (w 0x4342a8835d0682 0x740228a011012 0xaec1fc80ab10b2 0x152a04ec0470202))) (q (q (w 0x40404e835711ae 0x28042a88341067e 0x11c42c801d008a 0x27600e84910156) (w 0xdd4261814906fd 0xf8c0e880ed0112 0x1a401584d100b2 0xd0407388670aa2)) (q (w 0x11c42c809d008a 0x2a5a02cc3c7003a 0x40c02c408980ba 0x11c0a9833d0056) (w 0x740228341013a 0x154419e867106da 0x216404e80450682 0x74248801d008e))))) (q (q (q (q (w 0x164248897480b3 0xcf40238859013a 0x740228341067e 0x1a41148b62803b) (w 0x11e5ec8634808b 0x10dc23285a90c79 0x13fc1c083490986 0x21944f28add09fa)) (q (w 0x59c00e83cf0622 0x7bc2744059843e 0x193c2d287af0416 0xe6c060809f0ca6) (w 0x14ac24582b90702 0x11dc026801d079e 0x217a04ec167098a 0x27c15188b9027e))) (q (q (w 0x242402682d9072a 0x18f400e83d70bb6 0x4fc53d81ae8157 0x108425b81b310be) (w 0x118c40f863909d2 0x29042d486330cae 0xb1c1c080ab0692 0x131402683cf0a56)) (q (w 0xfcc00e83d902ce 0xf6404e84770c7a 0x176c48483d50542 0x22aa04ec01d07ae) (w 0x2a5422181d110fe 0x16a426184fd14a2 0xd641df809f07e6 0x293c232863d0692)))) (q (q (q (w 0x24541c0843715ae 0xac04e886513ca 0x4740b3804d079e 0xf54150847700b2) (w 0xf641eb85db1212 0x22f41064059803a 0x217c221813f03a2 0x7d431e809f04b6)) (q (w 0x5e426e8437149e 0x13fc1a483bf0986 0xc444328add09fa 0xa84484804d07b2) (w 0x176c00e83d507ae 0x175c431409d843e 0x17fc42f813f0416 0x13a432186390b4a))) (q (q (w 0x18f424483810846 0x2424026852b091e 0x27402c85db07ae 0x741ec8167098a) (w 0x4fc53d81b08157 0x6e448e40e7809a 0x5ac230846309b2 0x1684406880301ce)) (q (w 0x27c42f813f0416 0x293c31e83f7077a 0x24541c0843715ae 0xf3c055886513ca) (w 0x24241ec8167009a 0x741ea83d70542 0x13604e80590bb6 0x1663c182e30efd)))))) (q (q (q (q (q (w 0xcac04ec0210179 0x23dc1ca8359077a 0x2422055c2a1056a 0xf5c1ec83cf0652) (w 0x124c24883b5003a 0x162073c04d091a 0x12440558787170a 0xf3c015848d0926)) (q (w 0x39c1ea83d707b2 0x741f5801d009a 0x134246880a809b 0x116026804480b3) (w 0xfe431d84651365 0xaec211849109d2 0x202440583cf0a56 0xafc00e83d9019e))) (q (q (w 0x1640228493009a 0x75a022c04d1016 0x13f426181790cce 0xfe42328421079e) (w 0xafc40589150922 0x114433890d13ca 0xf541eb88590542 0x741ec804d1012)) (q (w 0x11c534891c80b3 0x87c42b813f006a 0x12441fc846500b2 0x245415f84370576) (w 0x114433890d13ca 0x202403483cf0056 0x2164150880b07b2 0x13400e83d507ae)))) (q (q (q (w 0xae1de832a803b 0x238a01acb330a95 0xcaa022c3af1022 0x264468404d8782) (w 0x1c9202cc0d501ae 0x1a639986b110ee 0xfb41a289851131 0x33e16b83948157)) (q (w 0x1e82073c01d0f69 0xe6a080c5330a5e 0x1e7a010c0250042 0x2fda012c52f0a62) (w 0x1b72081c01d027e 0x4043d1410d9566 0x7440781048203 0x50e05d8976822b))) (q (q (w 0x54e3b585330ed1 0x59e3cd85330f31 0x5fe36f85330db9 0x1e4a0ddc1bd096d) (w 0x20620ebc7950a66 0x1ff20f7c4e509c6 0x9408041f98766 0x4060358102804b)) (q (w 0x94e33f813f0ce9 0x2f6a0c2c1851569 0x1cd436e86a5014e 0x4fc39a426f803a) (w 0x40436e42998f26 0x26fa080c7930e6a 0xad613b83130966 0x422082c01d0209))))) (q (q (q (q (w 0x741c24109803a 0x41e00e81068573 0xe22085c01d0215 0x741c542bb803a) (w 0xb0600e8386857f 0xc82163c01d063d 0x7419142df803a 0xc4600e865e85c7)) (q (w 0x21a218cc01d0b1d 0x744a2431f803a 0xc8e00e89368643 0x256a192c01d1295) (w 0x743dc4329803a 0xcfe00e8578867b 0x254a1a0c01d0cb5 0x743e74357803a))) (q (q (w 0xde600e852c86eb 0x1bf21bfc01d12a9 0x740324381803a 0xe1600e8a9280cb) (w 0x1efa1c3c01d0f79 0x744dd4389803a 0xe3600e87ec8717 0x192a1cbc01d16e9)) (q (w 0x742fc43c1803a 0xf7600e8b7e87a7 0x23721f1c01d1711 0x7416e43e5803a) (w 0xfe600e8b9e85bb 0x29221ffc01d1771 0x7440e4401803a 0x110e00e8bce884f)))) (q (q (q (w 0x2892226c01d181d 0x745d24477803a 0x12a600e87de890f 0x1f42264c01d18cd) (w 0x7405a44d9803a 0x138e00e888c816b 0x1d42272c01d186d 0x7402544eb803a)) (q (w 0x13be00e88168097 0xce227cc01d17b5 0x4fc18f401d803a 0x140605484ee8673) (w 0x10f411f8703158d 0xaea288c43b0252 0x11c365452b8be2 0xb8c1f040479636))) (q (q (w 0x17cc2f7854f0fd2 0xaac1f042b98572 0x2d63e3854f016a 0x22a43c882ab0ecd) (w 0x27c356821b026a 0xae405a85f30582 0xae61cb8724816b 0x2b409f88210575)) (q (w 0x6ee23e81ba872f 0x19f21f0c815057d 0x1cbc0d9839700c2 0x1d8c60f84b70556) (w 0x101c3bf87710d3e 0x23ec21d8131080a 0xe7c1da83bb07ce 0xe5e032848b091a))))))) (q (q (q (q (q (q (w 0xf9e20987ad1761 0x2e1423ec9e5122d 0x12ba1cbc43b072e 0x2e1456583ef0536) (w 0xdea14dc489091a 0x164418c854d09ca 0x134402382b9170e 0x1b940fa894918aa)) (q (w 0x6cc143828509f6 0x10ec0dd84b70312 0xa160328a7b073e 0x313c4b381c30169) (w 0x2d603280470706 0x1a603488450749 0x9cc5f882ab16e5 0x1bc0168069106e))) (q (q (w 0x36c4998967029a 0x204c1608349120a 0x4242b5856d0fe6 0x194288837b016a) (w 0xb8c368406984c6 0x17bc3e387e90212 0x2bc205ac2bb0be6 0xa1e627896703e6)) (q (w 0xa1c02380690169 0x274c46440698a22 0xb403487e509a2 0xa24143814d00de) (w 0x29ec14284f70962 0xd0c01b892700da 0x267c172830d05e6 0xed41dd89cd0586)))) (q (q (q (w 0xe5c14d839f0772 0x1224245851100ca 0xfba016c43b091a 0x26744224037922e) (w 0xafc36586cd0692 0x1f1c2a788130212 0xaac54085df0bb2 0x1b6449e86ba80d3)) (q (w 0xfba036c6a10e8a 0x9cc58a40b597ae 0x266c59f80bf001a 0x2d544388b250432) (w 0x19ea0a6c2391622 0x14c43854285971a 0x8fc11e828797f6 0x14145c883cc8537))) (q (q (w 0x228422c845505ca 0x17c08442bf91a6 0xbce02e81088587 0x19218cc5d705bd) (w 0x27c16143838372 0x8d456984fc872f 0x45e13b8116874b 0x4d43e383970435)) (q (w 0x1ac54185930c52 0x12be42682de872f 0x422258c0e1020d 0x13de02e84e58b56) (w 0x14160018009017d 0x20e1b080830b79 0x86a219c15d0865 0xe6c27f82db12f2))))) (q (q (q (q (w 0x14e63e3833e8a5b 0x28cc02545478216 0x152e54881ae8a93 0x1e9a2adc17506fd) (w 0x21340ce45678372 0x1361f5804c8af3 0x213a1f0c3e10215 0x12d436f4589866a)) (q (w 0x163e1f9879a896b 0xb0a2cac1af00c9 0x1d22257c05f095e 0xf644cf459b83a2) (w 0x167e1ef8a1c8b3b 0x2b722d0c0a9095d 0x5ac4e445a9843e 0xb1c426898a8b57))) (q (q (w 0x16e615585a08b6b 0x1f1c2dec0db020d 0x172e02e81068b8b 0x174e1d380a90581) (w 0x29b22eac5310ed9 0x15fc1ab45d784f6 0x176e3f483788aff 0x17a610d89b509fd)) (q (w 0x17be3698285020d 0xde22f9c23d0511 0x39c32c45f98c26 0x26fa2fdc4650a62) (w 0x1240d681890366 0x10ac12d880302d6 0x11dc08481c30ade 0x1cac34d80470452)))) (q (q (q (w 0x1c5426882770ef2 0x11c18840498da6 0x1c5414286d30a62 0x183602384e48bff) (w 0x9dc60a892902d6 0x6e42ff877b1576 0x1c5424b867b050a 0x7822ffc4d10da6)) (q (w 0x5ac480460f812a 0x134413b85ff09ca 0x1c5433d81b9050a 0x187654f89008c23) (w 0x184636980470c21 0x207c33d85670da5 0x1dec2988715067e 0x17fc480816b0c22))) (q (q (w 0x17fe2ff828309a2 0xfbc29284d30aa1 0x118c46d461187b2 0x4b426a83128c47) (w 0x9e44a485228c63 0x7de0fb8a9a84f3 0x17ba291c2290679 0x122c3b945ef81b6)) (q (w 0x6cc33d8061084e 0x1c542ff87770e56 0x300430183408c67 0x121409246358eea) (w 0x6844944125911e 0x11540b58125025a 0x1dd41f984d108c6 0xde4309848b0ee6)))))) (q (q (q (q (q (w 0x4962ff87770912 0x1d7c0928633096d 0x1dcc31a8421091a 0x122439587150916) (w 0x19ea092c5ff0eee 0x1d7c0d9842700c2 0x13462458773091a 0xf641e485bd0da5)) (q (w 0x118c22982e50636 0x1d7c09284d1096e 0x1dd41c383f3091a 0x1dcc31a8421027e) (w 0x1f1c39587150916 0x12241bc8613067e 0x279a092c5ff0eee 0xb1c17285ef068a))) (q (q (w 0x494196867b00c2 0xcfc1ba87c70bba 0x1ddc3b8848d0ebe 0x1de2092c7150bfe) (w 0x1221a2c52f005a 0x10ec38a82850912 0x17fc3bb83450ef6 0x18fc12c4049824a)) (q (w 0x212436f412584b6 0xd1607084a8850b 0x1b2c33a8c1b0d61 0x6c42168a4489a3) (w 0xbfc17545bd835e 0x7e60fc89208bdf 0x41a2dac05f0b69 0x14ac1ba45ff8a72)))) (q (q (q (w 0x1c7a319c2ab0a57 0x18d636e868300ba 0x238231bc3f30f25 0x94196863b873e) (w 0xfbc1d980448c7b 0x59c28083d90eee 0x9419682e9062e 0x1cc62d80d6808b)) (q (w 0x1cd231fc4e50366 0x27c05383f5043a 0x3b431f890311aa 0xf2404983c30bd6) (w 0x1143b4871f07b2 0x10c2b182e50c7a 0x13c083856b0ada 0x1afc196803901be))) (q (q (w 0x1b7434186a5004a 0x87c53340458c6a 0x6dc0da8abb023e 0xf22320c1b300e6) (w 0x12a2321c0db07b2 0x1c042b1871f0c82 0x282449546418f0a 0x98c0e182190466)) (q (w 0x19043a4824b049a 0x2a405387770e6a 0x1a0c35286bf013e 0x41c2b6856b0fe6) (w 0x190636e82e50c86 0x1c7a322c26707f1 0x47c32287490c7e 0x190440c89390456))))) (q (q (q (q (w 0x1e1438087590a82 0x1a0c352879f0d7e 0x41c3d4856105fe 0x18fe36e82e50c86) (w 0x1cc320c4a90e3d 0x158404b80a101a6 0xfe2050c1070f52 0x2aec144874904c6)) (q (w 0xfe610f86410366 0x18fc05286419032 0x1e1438087590142 0xbfc34186a50d7e) (w 0x190c08387a90ac2 0xcb431d86dd05ca 0x18fe0228635004a 0x29401783f901ad))) (q (q (w 0x35e083856d0ac6 0xfe63b4849102cd 0x1916182833108ae 0x1e1438087590c81) (w 0x1906083856d0ac6 0x160407a819300e9 0x8ac06280c7023e 0x6d438f40c5845a)) (q (w 0x1cc06c8099023e 0x12a40db87850e02 0x191432080c50e3e 0xe7c05080d70a82) (w 0x158c2ab83d907de 0x15b42b7856511a6 0x1c043ac81070ad6 0x9435f832d0f0a)))) (q (q (q (w 0x1b7434186a50f3e 0xfd412d40a18c6a 0xf6413b88d5078e 0x31e06d8a8f018b) (w 0x31c022863f0141 0x25244354045804a 0xf0c55f83c68143 0xe14484877681af)) (q (w 0x1e1c247849108e6 0x18fe609871e8327 0x149429380a10326 0x5ac083856f0fd2) (w 0x304c0c989208143 0xfbc05082770e3e 0x15bc3f4832d07b2 0x64e36e80c7020e))) (q (q (w 0x27c09a81ef082d 0x452320c219042e 0x1cd411480a7027e 0x1e4c3b483170c82) (w 0x1d64609848f0922 0x1c7c17f87850e02 0x9dc3a482490386 0x59a08ac2630506)) (q (w 0x94209845112d6 0x6bc38f46418f26 0x1902322c1b3026a 0x2d242488769062e) (w 0x86c04f81ef18f6 0x1a0c3c287010eb2 0x943cf86a50d7e 0x2062320c28905fe))))))))) (q (q (q (q (q (q (q (q (w 0x1d6411480a70c7a 0x158c35f87850e02 0xbfc06381070ada 0x1a943cf80450326) (w 0x18d401286dd0d06 0x87c31d88188c7b 0x1e1438087590c82 0x64c08a82ff065a)) (q (w 0x1fcc2b685630c06 0x18d406381070ad6 0x1a0c35f86a50f3e 0x11431e87350dba) (w 0x11441fc463b804a 0x4d420b8415062e 0x1c043ac81ef0c76 0x180c2b186bf0f0a))) (q (q (w 0xbfc06381070ada 0x1a943cf80450326 0x18d401286dd0d06 0xfa41cd41ef8f26) (w 0x18fc23a814f0a4e 0x1ddc119823717f6 0x27c0548219043a 0x4540b5842b03de)) (q (w 0x158c30180450326 0x41c2b587f30ada 0x1e7c0128635018e 0x1b7434186bf0d4a) (w 0xa220f7c63d0e6a 0x24aa107c20f0c8a 0x1ff458643f987ea 0x11463c3849511ee)))) (q (q (q (w 0x1ddc05483a71031 0x237c10f821108a2 0x1904119823717f6 0x18f439a81ef041e) (w 0x200c3c287010eb2 0x64c08a82ff0ade 0x15b42b18603008a 0x31c083856b0fe6)) (q (w 0x1a943cf80250c6a 0x7be36e86830d7e 0x10ac1ec83f90785 0x7bc247871f1826) (w 0x1afc0c982e5022a 0x180c2b1856b0fe6 0x1e7c06381070ada 0x18d401286830d4a))) (q (q (w 0x456022816b0dba 0x9dc3a481730e3d 0x1041ec83ef0142 0x940638045022a) (w 0x11636e8635065a 0x28604d836101ed 0x216c17e82cb0b86 0xe7c48680a90582)) (q (w 0x15f44b283ef0eee 0x1e143ac850307b2 0x137c352832d0f0e 0x1594341804f008a) (w 0x41c2b688130ad6 0x1b7431a86bf01be 0xc40ac8074818f 0x9b404d87f900b2))))) (q (q (q (q (w 0x1d6407d80f704d6 0x1c7a08ac7850e02 0x23f40b9c79902ee 0x243405482c10692) (w 0x25941f78777073e 0x15ac021832d0f0e 0x41c2b68813009e 0x266439a419381be)) (q (w 0x33403a89f90366 0x12440b940758196 0x1d408a83310ed2 0xefc4ae87770152) (w 0x268412e81c30236 0x245c3a482c904b2 0x3ec07b826304d2 0x1e840c983cf07d2))) (q (q (w 0x1143528787018e 0x15b42b185650072 0x10c0b5856f0aae 0x1a0c02781070ad6) (w 0x1b7435f80df0c6a 0x32e60a8288818f 0x33616982cb10b5 0xcb43c382fd1661)) (q (w 0xb0403880a081f7 0x170c04d83a301a6 0x1ddc05480cd01f6 0x1e842be83d912ca) (w 0x1a0c19687850eb2 0x11426f86a50d7e 0x204c2b1856b0aca 0x1b7431a81070ada)))) (q (q (q (w 0xe7c05480d282e7 0x64e4b283ef0eee 0x7be05483a301a5 0xd9c06c83490b51) (w 0x3662b685630f8e 0x2b741cc821f1725 0xb4e1df89ac841f 0x1ddc06c835f041e)) (q (w 0x64c1f4891703de 0x98c13485070e92 0x26c07b80f900e2 0x1a0c196878707a2) (w 0x22842b286a50d7e 0x41c2b685630ad6 0x1e4a06cc6dd0c6a 0x25c21b8543055e))) (q (q (w 0x87c48b80d309fe 0x27c08a881900e2 0x25941da839b079e 0x1e1c3808777075a) (w 0x1a9435f8683065a 0x15ac2b280c709be 0x15bc2ab856d0ac6 0xa4c2fa85c7020e)) (q (w 0x178c19d86630546 0x1140b980d90aee 0x18d436e87850eb2 0x10dc48b8192822b) (w 0x3441cf821f09fe 0x34e054878701a6 0x1c407b850d01e9 0xe1429b809701a6)))))) (q (q (q (q (q (w 0xc543318115055a 0x15dc41585e30676 0xcb43c287010eb2 0x31c35286bf0d06) (w 0x15b42b1856b0aca 0x18d4083856f0fd2 0x1140b980d90dba 0x36648b896481a7)) (q (w 0x1e1c16480cd0eee 0x26c43c94115865a 0x1da424884930f32 0x45406983050662) (w 0x18d4083856b11a6 0x11435286830dba 0x9cc5e68bfa81a7 0x45612e891f0506))) (q (q (w 0x27c05488f70eed 0x115c30a87c70212 0x12443cc811502d6 0x1da448b86a50dba) (w 0xc1419880fb121a 0x3ee341878705fa 0x16fc017809b03dd 0x5ce2f085e50a6e)) (q (w 0x1c42728a7101f9 0x26c0f7803100e6 0x171c3cc871f07a2 0xe1459c848f0a6a) (w 0xcec18a82e3055a 0x15942b187e902e6 0x4242b5856d0ade 0x1c043ac80a9019a)))) (q (q (q (w 0x137c35286830f0a 0x3ec35f80dd018e 0x1b7431a804501b6 0x154a039c0d3151e) (w 0x1c7a063c26b04da 0x132c25d841109b2 0x1e4c1578b390b8e 0xe541a48907086e)) (q (w 0x1c043ac82e30546 0x1fa416487a10f0a 0x296404f81090ade 0x1e64453879281fb) (w 0x1da20b9c4910926 0x234c0b988a101fa 0x296404f81090ad6 0x245c1ea811502d6))) (q (q (w 0x1ddc4b283b507b2 0x36c54780fb00e6 0x18d4196878701a6 0x1ce02286bf0dba) (w 0x174438f81410a79 0x104c20b83f305da 0x178a069c7010eb2 0xbfc2f7833b0b76)) (q (w 0x13740c1886e81f7 0x296427e85eb017a 0x3443bb821f06b2 0x4242b6856303de) (w 0x26c00880a5005e 0x1c043ac85bf0a7a 0xf3435286dd0f0a 0xf2448b82c907aa))))) (q (q (q (q (w 0xafc30040a58f0e 0x10dc3c980d307e6 0xbb43d089070842 0x3ec18b80a50ba2) (w 0xf54164811502d6 0x190c1e483e9122e 0x36c06e80df151e 0x1a0c36e86350f0e)) (q (w 0xbfc17280450d7e 0x280c3c940a580e6 0x241c18b8421086e 0xbfc1ec85ef05da) (w 0x180c03983bb052e 0x18d405281070ada 0xeec19683ef0dba 0x1ff401a40d1808a))) (q (q (w 0x3ee249876881a7 0x17bc03940fd8666 0x14041cf8036822b 0x36436e87870eee) (w 0x1e1c0688115062e 0x1cc02286a5065a 0x10dc4834037814a 0x1ddc4b283b5122e)) (q (w 0xf4407b807103de 0x3f42df835d0136 0xcb43c387850eb2 0xbfc35286bf0d06) (w 0x158c2b5856500e6 0x18d405281070ada 0x15f428185d10dba 0x34602284df0b82)))) (q (q (q (w 0x364107834905a5 0x1d243bb8965076a 0x98c134850703de 0xf4407b80f900e2) (w 0x1d6419985bf0136 0x1afc19687870f0a 0x158c2b588a10aca 0x1c631a81070ada)) (q (w 0x1ddc4b283b50069 0x1c419d82c9019a 0x15f42f0850301a2 0x1e1c2e885c10b9a) (w 0x137c3528683065a 0x29403982ff008a 0x34a01ac6dd0c6a 0x3dc04d8a6b0592))) (q (q (w 0x1d644b283b5079e 0x11435287870f0a 0x41c2b5856505fe 0x13c36e8635014a) (w 0xd401b86830d7e 0xb02038c073065a 0x33453580a10746 0x1d6403887770152)) (q (w 0x1cc17f86a50f0a 0x15b4409856b0aca 0x1b7431a80a5020e 0x1afc01a8037009e) (w 0x12e403a40718d06 0x2cec07b815704c6 0xfbc2bb83cf0c12 0x14041f0839f0746))))))) (q (q (q (q (q (q (w 0x137c3c287590152 0x15b4301856b0aca 0x13c083856f0aae 0x12a40db87f880eb) (w 0x1c7c04c809b04da 0xf6459d80f70f42 0x1d43bb8965079e 0x1e4c0388333062e)) (q (w 0xbfc02286a5065a 0x294083856b0aca 0x1cc02086dd0c6a 0x1afc01a8037009e) (w 0x123c3cc40458d06 0xdc02280fb05d2 0x17aa01ac073006a 0x116201bc0b90176))) (q (q (w 0x207c19f40458bf2 0x1212039c1af00e3 0x12f203ac1a10a3e 0x7441bf409b8a0e) (w 0x6b40848b4a8143 0x1a12052c81f0f8e 0x15c2066c6690452 0x114c3ab40d18fea)) (q (w 0x21ea069c28d0522 0x36600480e90c8e 0x2a6a07bc05d0951 0x1ac17140fb84f2) (w 0x45602e831e81fb 0x2cac1ad836909f9 0x67c22d848282e7 0x64e29383c3061a)))) (q (q (q (w 0x9442208917078d 0xa2461a8c1f02e6 0x2ec26f896d1576 0x7740ec821110e2) (w 0x19843b641a19102 0xcfa0f7c7a10d0e 0xa941a8420f8a62 0x1e6427782c102ee)) (q (w 0x1e143bb87590ed2 0x4142b688130222 0x13943e381ef041e 0xf8c36841ef820a) (w 0x1b74370866d0db6 0xbf41f7839f03de 0xf0c4a182e50612 0x10dc06d8a7b122e))) (q (q (w 0x111432e8493091e 0x307c0b98c23000e 0x2ec0a68011013e 0x22040ee81d900ca) (w 0x68410888710366 0xf6446b819282e7 0x5340ee81731256 0x68408b88810176)) (q (w 0x15445008a04822f 0x5ce1ef85d6829b 0x2c4c21e8a4d0c4d 0x10ec108887103b2) (w 0x6861d880be8327 0x13c42398aa10929 0xa41ed85250a4e 0x45a014c0030342))))) (q (q (q (q (w 0x2a7407941ef9066 0xa427f81ef04aa 0x21c408b821503ba 0x25ea014c1930422) (w 0x10e424a41ef871e 0x7641088b130326 0x20d431340298052 0x21c408b81d90052)) (q (w 0x60c41940298422 0xa52014c1170052 0x13f40d0830b03de 0x60e438800314a6) (w 0xcbc27e80f31655 0x27041e384950342 0x76443880030ad2 0x64c01482510306))) (q (q (w 0xa60ee8211022e 0x13f2079c3b917e9 0x213407e4183968e 0x1a3c05f41a189f2) (w 0x60c5a380b51656 0x77408b80290006 0x111205ac1d90422 0x2d414481650926)) (q (w 0x84401481931626 0x2d1c30840b583b2 0xc0ee80b504ee 0x8444388029022e) (w 0xa604f83108007 0x1d3436184b10dc1 0x2fe0548108816b 0x45e2b788031781)))) (q (q (q (w 0x27c10c81c307a5 0x64e53d831e8307 0x76616582cf0941 0x1320f7c90d09fd) (w 0x25440a786c70046 0x49c249891f13d2 0x20c2011c23913fa 0xfa4026cb470116)) (q (w 0x124c4b381630a92 0x854013804b0472 0x3460688324829f 0x83e4cc8c1515b1) (w 0x29d40a7804b0472 0x53e0a7804b0472 0x9460d58b770b79 0x212c1248b710db5))) (q (q (w 0x9ae128858b0fe6 0x9b602583b515a9 0x19dc36686ad0229 0x1adc02e80be8523) (w 0x2fe355866b0d12 0x1ddc33d81b904d5 0x153449a81b08527 0x9142d785b11006)) (q (w 0x9ac5a5842d17ba 0x1c412842458526 0x91413189990366 0x8640e1813500ca) (w 0x8e40a7821b04da 0x291414840718096 0x4d40328071048b 0x9b402582390436)))))) (q (q (q (q (q (w 0x12c2038c491029e 0x1ad43688a7b022e 0x306439e804b0472 0x12c208bc06500e2) (w 0x1b445468a7b09c2 0x8e414482630d6a 0x305408b414f8e7a 0x1c402581c3029e)) (q (w 0x64c368411780ca 0x266c04f8135029f 0x8e460c81170432 0x1c603280710096) (w 0x45e5fd85331611 0x2b3428e8a1903c5 0x57c0a382891572 0x8dc094821b0432))) (q (q (w 0x53e60c814e8327 0x2ae411d851d0099 0x57c0a381630512 0x2b640c98237028a) (w 0x22b2026c2370252 0x8dc093812902be 0x8dc0268af50327 0x78e2ea8768809b)) (q (w 0x94603288b30acd 0x19445981b901ed 0x1b0436f80e10922 0x9ae299874b0d0a) (w 0x6cc3f98a0f0511 0x2a3c25884a90ad6 0x5d40bf805d0d7e 0x1a0c248816700ca)))) (q (q (q (w 0x1340a9826b0e92 0x75a026c071046e 0xdc2498039116e 0x115201bc7590f0a) (w 0x12e402c84590602 0x1ddc1d388cd0696 0x87404f81d5006e 0x87c0f481c3026a)) (q (w 0xa24125824d0362 0x1fcc46985631006 0x15ac2b6856f0366 0x1afc54784b10952) (w 0x1e143a4870102ce 0x1244609879f0eb2 0x63413f86a500ba 0x31ec0328bfb0d06))) (q (q (w 0x12c43604037804a 0x94402e85910a9a 0xdc299874b0d0a 0x54c0bf849100ca) (w 0x34201bc04d00e2 0x266c10d81c3013e 0x318c08340d18472 0x18d435f86dd151e)) (q (w 0x2bc210ec7490f42 0x1943cc821d18f6 0x1343b484910926 0x2bc210ec0370472) (w 0x9ae11c8c7b0926 0x5d43b3848f15e1 0x1b445468a7b0952 0x31ec135873d1832))))) (q (q (q (q (w 0xdc11c804d00ca 0x9ae26a8c0c809b 0x6bc09a8a75041d 0x17405a856f1006) (w 0x1a1c03281b90dc2 0x8e410e8531009a 0x1c2a01bc071006e 0x2fa026cb090a5e)) (q (w 0x16442a680718962 0x123401b40bf835e 0x42403886ac841f 0x3de07080f680e3) (w 0x2364293847b16d5 0xf641258ae904c6 0x1fcc4018c110366 0x29ec258856b0ade))) (q (q (w 0x5d435a86d1151a 0x19401b84890ece 0x1daa10ec20f0e7a 0x1d9a148c04b0a5e) (w 0x15ac3f988770912 0x1b445468a7b0962 0xdc10e876d0d6a 0xde107873d00ca)) (q (w 0x11120c1c1830701 0x8e44cc8c551846 0x7de0cd81f6841f 0xf6405883270785) (w 0x7dc215883b1686 0x31ec11b811704ee 0x2d22058c04b004a 0x2c40fbcabb0f82)))) (q (q (q (w 0x54c012827718f6 0x25e2058c0370096 0xc10d4153883a 0xa4e11c821d9336) (w 0x8e45d5841b1609 0xefc16c875e852b 0x53c36886990152 0x65c32e85270046)) (q (w 0x315c55d8173033e 0x194001829504ee 0xa4c09a823910e2 0xdc2011c0370162) (w 0x124c437812504ee 0x86404f814f0922 0x8e40328023106e 0xdc0588293026a))) (q (q (w 0x2ca4244886e8047 0xa4c5888b3f16aa 0x8c01b823910e2 0xafe24480228163) (w 0x8c058848d0521 0xb2c246876c8597 0x2c9409242cb8046 0xb2c13b88d9105a)) (q (w 0x8c01b8a4d057e 0x30142468b6a806f 0xdc11b82330046 0x1234148876c806f) (w 0x8e0588023006e 0x267a01bc3db1415 0x2c650e894306da 0x2b2a148c12d1531)))))))) (q (q (q (q (q (w 0x120a15fc3d91212 0x2c3a165c7cd0522 0x2852169c29709a6 0x2da2171c29706aa) (w 0x1451b42ed880e 0xb4e14f82d285ff 0x10b217cc86105f1 0xa7c17143058486)) (q (w 0xb8e5c289e2853f 0x1202061c2f10185 0xa3c04142cb8596 0xa3e14783508107) (w 0x9213dc27b0c39 0x8d45d9429b8536 0x9ee096827a846b 0x4fc178c4230f6d))) (q (q (w 0xc2e1fe84148613 0xf22193c879106d 0x7e61ec81f91556 0xda429084ab07dd) (w 0xf644a1859d0162 0x8c18a84df0b3e 0xafe1aa82be8163 0xf6440889430162)) (q (w 0x137c2cf8023062a 0x12c4070893a8163 0xcce1428a79065f 0x12c032802304c6) (w 0xe40ea88b68677 0xd44537818a86a3 0x1d743ce806507ae 0x62e1ec874d0f1a)))) (q (q (q (w 0x1321a8c9cf0ef5 0x2bac12681b10316 0x6cc3f988d31006 0x3dc070856b0ade) (w 0x1a1c13382650962 0xcec199828514f2 0x8c064874d188a 0x122c3cb86c300ca)) (q (w 0x12c1ec80250a5e 0x9742e286148317 0x99e231819b08aa 0x9740d180eb00a9) (w 0x14bc1a886a880ab 0x50c41a81228347 0x236402683e90346 0xa840128023062a))) (q (q (w 0x14bc1eb83d50f1e 0x12da091c3d90096 0x1c2c19dc1bf087e 0x364091807504ea) (w 0x2ebc245818b10de 0xc54297878f0542 0x941eb83d50046 0xcea091c04b07b2)) (q (w 0xf9a03ac7a500ea 0x4640a187790556 0x12dc02a842102fa 0xf5c1ea82a10046) (w 0x6f41f4878b175e 0x12c01282850d4e 0xcc4147405587b2 0xaac2dc80a907c2))))) (q (q (w 0x46c1cc80110ef2 0x36c1df80eb0422 0x99c12e825902ee 0x29e434280550336) (w 0xfa452686a7050a 0xfcc03a88d9009a 0x8c18a886f01b2 0x1e6c3c4870500ca)) (w 0x122c3ca82c9175e 0xf5c1ea878b0542 0x12c1ec80250246 0xab)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(1,1121499123834839191),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,98967590600720),(14,1288155944110743574),(16,118761685377159),(17,1499214),(18,138555110064257),(20,83021718085646),(21,8154411254464099434638),(22,2040049),(26,131950053294161),(27,139102583906509),(33,126033247002113479417102347),(34,576519582752784426),(35,14362787863),(36,14362787926),(37,16644497536),(38,9298276004824792498305),(42,1117021365280923831),(44,25577393810344079191474197003519500690074068238353),(45,82209907568657337390530567),(50,46),(52,36557542862912773065380845341366206478),(54,8486339999518016634922),(55,14362787991),(56,10552501482739856564238),(57,576487143736918030),(61,1012654900665982930794295009303),(65,2028471242300489109506482273075206),(67,127242468005662085500534803),(68,6641602578033477296143),(73,14765605011),(77,13651171647623052894258),(78,100065692762255),(80,576493191587774490),(82,15975961257584382623758),(85,8892366596801054777550),(88,1139543212580855929),(90,1288168044376326158),(95,64679708281381981761298446),(96,14020088512500718198876),(97,9335110971468037849243),(98,139104865443994),(99,117270416639030957860732957),(100,1135039609732260009),(101,131954013307061),(102,136343267500048),(103,972895731106586825),(104,75262384527007905401266205),(105,199027308986435),(107,120960373440658),(114,117570471193471488694116358),(115,3383424),(119,120951849705499),(120,932356183070220359),(121,139104932765880),(123,17833426938439130755080209),(125,9335169523759611076778),(126,12322780866295170981919),(128,594280738806801738289658585130),(129,4722830383870988599310),(130,157232243359766),(131,157232243359758),(132,157232243326990),(133,1288046537603203086),(134,1080992561818869790),(138,1771099121151404851217),(139,9150666023438097121409),(142,1917155),(143,14905419600110310195234),(144,92918531571846),(145,1117021365280891001),(146,1053945679448522924),(153,194620672491619),(156,1040450275608535247),(157,13208413748962376736809),(164,66524279136286),(165,70126220951342823417364665),(166,76473745650164372365517007),(167,8855364939787931009046),(169,1080992017096958119),(171,7302553858654636807934968194465862),(176,8486340044052466122886),(179,1117024664687747178),(185,139101979762861),(188,138554908508349),(189,10994736881380184383498),(191,136355549028382),(192,9298280541412252041420),(193,55617339787097661344309274),(194,972895731106365619),(195,128655344107691),(196,128654404575370),(200,245128752427216087019908317190),(201,1135009372961054887),(204,8634067131126584328346),(206,100949475365900790123339790),(208,2914918868504595914774),(209,9298194958725478883449),(221,1085495067505434797),(235,1117024664419311718),(236,13577380161132188737607),(239,102266796671155),(240,100067639189650),(241,1135039061318180942),(247,1121523865866567864),(251,76473708756653132450562228),(252,9335169519363510952090),(254,1121531013497282741),(263,76171514195260712387305655),(265,1139547610493149365),(270,1121499123901980838),(279,247605237042488134778759692312),(282,76473745650164369345388712),(285,1121523865061089449),(290,8855401027959316144166),(296,747790745763099755052945104913),(297,1035927973007777808),(299,11142887365091176726542),(309,1139547611030438069),(310,968376186748190848),(311,10552618574135507410991),(316,1139540460647653546),(317,9335169496821374828717),(320,120960708993171),(322,138555109154846),(323,9298239976027773534337),(327,247614305056154502556540813318),(328,1139513522277163178),(329,136901748514982),(330,76171514195234873259909270),(332,8855473083357954695207),(333,1135039059909247105),(334,14764679249),(335,139102651064474),(344,12027664488512367419398),(345,15053002578592818323462),(346,76473708774696121416507574),(347,7674777890850203615367),(348,8486340043496535490607),(349,1540279456911376406),(350,1040450275608486038),(351,9335137994165985108172),(352,1540279456911474710),(353,1288072926217814033),(355,1504246261309063182),(357,8855504637148823773366),(361,139104932765884),(364,8412710711340798935190),(366,563012083009585200),(367,1504246261309030414),(369,1135044010866090200),(373,1486230763086635018),(374,130304208887976),(376,316949224232528772159135596569),(377,1288055334031769617),(380,120960373588107),(383,1035946125621125267),(385,34714767393885933500583382057903757640672481845282),(386,8855491030132271210539),(388,316949224232528772159135670297),(389,1612345298226266150),(392,70370824732686),(393,9335151511563211866284),(396,100953275899579284265820174),(398,116010826260627),(399,1771099121151404851214),(400,2066283061724846407694),(401,68727597629496),(402,1288061931101593622),(403,1116995524140351661),(404,4722911466257004249113),(407,2213875024314985848846),(409,5111781277370479033834910672830493),(411,122407908650548009959440401),(412,31131869213123432016953358),(414,576527280542253112),(415,3539072),(416,3440768),(418,17833426938439130755080206),(425,1522263958689046546),(427,3408000),(433,503638508511075218679651362702857299361826),(437,131955691249870),(439,1026940026146586778),(440,76171514195260712118812839),(442,3506304),(444,3473536),(445,1035941169831927838),(446,916151798998420677817390448690),(448,70370824765462),(449,7583703057),(451,576519583088295974),(452,544999334170386520),(453,1288059732078313497),(454,24181431311148993462222862),(456,131957301584040),(459,250478230740642524210951840706574749523985),(462,8486452635694632452230),(464,127006076756137),(466,1121515066753458342),(480,68727597662268),(489,576493741612089370),(494,10551803352778528759833),(497,4612194984014454849553),(498,4722848401019082522671),(506,136355885244595),(507,1884387),(509,29922832695026112912244742),(511,576519583088328746),(512,576487143736950822),(513,130307833077937),(519,91277773661069779199713294),(531,4722830383871055749134),(533,139100771729578),(535,15770968079),(536,13282160193960348811304),(537,297137347494716231541116469282),(538,13282196226605859799080),(541,16980582641),(545,576504185093275665),(547,1117020816129196200),(548,13355929156955920621615),(550,15975961257584114221070),(567,13429788193594314162220),(571,2066283061724846432270),(574,9298280541963283046616),(577,1080994218401956012),(579,576493741612130330),(599,2951834874649078054929),(600,1288061931101593614),(601,9335151511563211866289),(602,1139543208419590174),(612,4722875446807444709393),(616,1288129554288173110),(620,1734183115005848895502),(621,136355885252788),(622,138554908508340),(625,576527279736946744),(626,1771099123350428106766),(629,188030850195478),(635,1771099123350428106769),(636,1288072927291629590),(642,14362534027),(647,13651153624428450390066),(648,16712081577),(652,117651435413527),(657,4722911482202137485337),(660,8633913996085943459883),(661,576509136654090262),(662,616566683599771424286001520790),(666,1837539574789636208),(667,14351864145614343323654),(668,2351232),(669,14499438098204019736582),(670,14647012050793696149510),(671,126033542186047456325828627),(672,14942159955973048975366),(673,15089733908562725388294),(674,15089887040847405711394),(675,576477796478664718),(677,50180385245266858240042181398203031566),(678,3514655),(679,3547451),(680,125358554357967),(681,14315123789751604543522),(683,3481873),(684,3514641),(685,4722848400468722704410),(686,14499591230488700059682),(687,14647165183078376472610),(689,3449113),(690,3416349),(691,11142342353119804121105),(692,120960037904523),(696,11585118260681968443421),(697,1080990361251618863),(698,14794739135668052885538),(700,86744596985428897320542222),(701,1801510777770672240),(703,70376529477682),(704,16616688715103144019930474951534026758),(705,1139547609419407541),(708,4169319983513908494353),(711,1117021358502240355),(713,316946806048744545341571121166),(714,166029477330958),(715,1121521666105139403),(716,122406174417886809864421391),(717,1080966172666945587),(718,9335106461271810752716),(719,139104865886413),(720,26297088411492833627938833),(722,3547447),(725,842273196212371499),(726,32342566073298122984210458),(729,13208332681418425950255),(730,2951834876848101343249),(732,31133049948876929690181649),(735,14647165200672710262850),(737,14942313105852063088706),(739,15052993570294320398402),(741,1288055334031802385),(743,80273610948638),(745,12618117929806504124441),(749,2744448),(750,3514703),(755,3187027),(756,616564265157791339876579729574),(758,64685131804301781553561614),(760,3514711),(761,136901815607472),(763,98967590600732),(765,563013732679901244),(767,70370824765454),(769,3449191),(770,80273610948632),(774,64684246180424114579431438),(775,116010692018355),(777,3481963),(781,307042983687456028022492430370),(785,139104597008493),(786,3481969),(787,1026919683100868776),(789,138555109056542),(790,1666400589724663858),(791,3449203),(792,9335174029561348718773),(793,4722830402015615115286),(794,16107044879),(795,1080990361923182691),(799,1080992565912535083),(802,11142914381749125251086),(803,128657021952147),(814,102816686645402),(816,4169319985712931749905),(819,12617973809),(824,9335151511563212128460),(854,117660226895895),(867,139104060407995),(884,819735405792378934),(885,837768498281513018),(886,11811659833),(890,963869287847886934),(901,1135006073687965820),(903,116009685147786),(980,3383583),(981,31131869222130632009891854),(983,3449209),(989,3481959),(992,9335169525961788457140),(994,2547999),(995,3547423),(996,11142297321521979711530),(1001,8855198355534348337206),(1002,11142315338119512449038),(1004,118211527385238),(1008,1139544861848199306),(1012,3481935),(1013,827018908129880212049360511023),(1015,3449143),(1016,15532703475857474396182),(1017,3416379),(1020,594245071879327059109264850984),(1022,139103523545288),(1024,100059517968414),(1025,3481903),(1032,16980418780),(1033,3449175),(1036,3122240455364105195389349438561857214248787978),(1039,3547439),(1041,2810191),(1043,3416445),(1046,16980418748),(1047,120960171851915),(1051,102816686686381),(1052,139100771729562),(1053,139100771664026),(1055,128649773473822),(1056,2028404386284037923462673126735878),(1057,18136064257745605194104854),(1058,1414163272303042586),(1059,16980263066),(1063,2951834874649078087697),(1064,138554572283928),(1065,136904768676024),(1066,114852675792881974466011165),(1069,3247018808625449869326),(1070,1116992771535577142),(1077,136355885293748),(1078,126456320278555),(1079,128655411306677),(1080,16711983288),(1086,1711436585998450748),(1091,103366642786347),(1096,102816753819802),(1097,16926990841658739207225358),(1098,16624574905800796888285198),(1099,1053945129088532618),(1100,132506453704913),(1102,2170465435547780508135207559380998),(1103,1414163272303042602),(1104,3416435),(1106,1364623676401967146),(1108,32340979549720044529565710),(1109,1396148323836420118),(1113,1117021362931564587),(1115,2089335797133173826439968242941962),(1117,14020592919508079771708),(1120,1139544862318485724),(1121,1139536064144818376),(1122,102816485294234),(1123,139102986346675),(1124,120960373448851),(1127,9335169523762295701716),(1129,3416427),(1130,139104597278907),(1131,134704537428114),(1133,139104597409979),(1137,9335169523212539822280),(1139,132505916866767),(1140,819754099772031030),(1141,129206710821018),(1142,14020088508102268911676),(1146,8486470663288824971398),(1147,118211393167510),(1152,846779546699481258),(1154,14094540954),(1156,125358889951436),(1158,136904500256972),(1163,15302631624),(1164,113643749955257344492765209),(1172,846779546498138282),(1173,16980541628),(1174,136905573990569),(1175,819684822149750799),(1176,100059182260239),(1183,136903627784342),(1184,139104597278893),(1185,1053963273178300620),(1187,13356005721448725102666),(1190,1292563883072307222),(1198,118761685926023),(1199,8486475169637500305608),(1202,136903963369680),(1203,1035929081647349928),(1204,15906570445),(1206,1121499123834814637),(1207,13208413754460270772294),(1210,626472924366164552817562976456),(1214,11437373169657520209951),(1218,8486475169637701632200),(1220,1040450275608510671),(1221,1288072926217846801),(1222,136905573990583),(1223,139102986313901),(1224,13356433585953380851754),(1225,576504185093308433),(1226,136904701575337),(1228,136901815623856),(1232,103366643761299),(1236,1139543212648267957),(1244,9335137999114122969294),(1246,13318999609771288756258),(1251,103916064104594),(1252,842273197286178962),(1254,120960642089162),(1256,828762947153215635),(1258,8633923006042299834539),(1259,129205167038618),(1260,15906521293),(1269,9335079424828491792552),(1270,75264192600716640591208649),(1271,1139547060938694829),(1272,1139547609687875765),(1273,76473598062703729834377396),(1274,1139547059395199156),(1282,9335174029561080512725),(1283,136355885244596),(1286,1666400588180938805),(1288,1288161447306461263),(1291,1288077325875011598),(1294,1139547061341618381),(1295,76473708756678421285077164),(1297,136904500256970),(1300,134702389682322),(1302,972895730300936330),(1304,1950085030084952078),(1306,98416425255046),(1308,1396148323836420134),(1309,1053900590075338767),(1314,1080966169043017775),(1315,15369437304),(1318,132503702012077),(1319,128107534688406),(1320,136905573990589),(1321,16443482301),(1326,487301631484064890391735115939970007236679),(1327,8523422700980447428758),(1328,121510397894802),(1330,1080994218401956017),(1335,13356510121308186959919),(1338,851282596503937190),(1340,5301985295),(1341,13824811023),(1344,12322888959833724805134),(1345,111225898279992691517685777),(1346,576504186167091222),(1347,12617969311018801094687),(1349,15772262554),(1351,131953878499355),(1352,247607957310063223079140941863),(1355,98967590600734),(1357,1139547061005811892),(1360,127558852591782),(1363,569517405434975541838115930262),(1367,1035927977034801206),(1370,972895731106365586),(1372,9187577558973266985127),(1373,139100771778736),(1376,74962293209714411527602344),(1378,1116992769119412278),(1380,1139547607473193129),(1381,1085492869287575764),(1382,134704335896755),(1388,837770698043064486),(1391,927841582420713487),(1392,12483518599),(1393,1002761658176755697778466242579),(1394,1612347497450889254),(1396,139100503318704),(1399,13208337187767973437478),(1400,8486340044604436807848),(1403,1121498574079033510),(1404,62127843434526),(1405,16980476092),(1406,9298276032309361516649),(1408,6863017558368784359593),(1412,1116991675178483832),(1415,1139544861445783740),(1418,103366643605651),(1419,164713282643592123120496281013406914592793),(1420,16980476091),(1422,16173875230),(1425,1035883993079472151),(1427,1026919682631073959),(1435,3166841946425577600608726120151796729356886022),(1438,1010189298486272970121208676377),(1442,136903225057464),(1443,1121515614361501830),(1445,131944684052510),(1451,968375087236718727),(1454,138555177099433),(1458,98967590600728),(1459,1053941280395296874),(1461,927840490828922958),(1462,8486430115490425069607),(1463,8485749997727039873047),(1465,1035926881885814886),(1468,9150620988537844391975),(1470,11437373169657520111647),(1473,2914801762269296582678),(1483,1914089222441812010),(1485,963872580610285595),(1488,117570471175457090184601610),(1489,1026941675816779983),(1491,1139531664621740208),(1492,13872496542763753201720),(1493,76171514195260712118804647),(1494,891425031574052344718489354278),(1501,1010267275345448851108805279782),(1502,82209907541635740163252238),(1503,837770698043007142),(1507,9335174026811630338236),(1513,25840603856911),(1518,1080966168439021595),(1521,70729097265500719469191340),(1522,916151800548483178192161341490),(1523,9039746869315570581650),(1524,828762946549137542),(1529,1103507265045233832),(1532,355821206282387470),(1533,1080962878159519856),(1534,93698687838172068329078806),(1536,13208350699117684908079),(1538,16980517037),(1540,1053910490579599466),(1541,1139547057851531384),(1542,1139544862251368629),(1545,8855491099955487432747),(1546,16107610289),(1549,10551893426970099425297),(1552,139100771663923),(1556,837701419682488335),(1562,6789212565475876470904),(1586,129206173646957),(1588,623997044287575754777094971572),(1589,15771500568),(1593,15503065112),(1594,16173875224),(1595,9298280541413795365047),(1597,139104328540341),(1598,128654740119690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2491317 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c45982690665 0x48c3d186c100aa 0x12c1ec802300ca 0x12c1ec80250912) (w 0x16e414e885a80ab 0x16b203ac05f0556 0x35c0e180e10692 0x21bc4b3874b1166)) (q (w 0xbfc3608b090466 0x12243cd83150ef2 0xa14342879500ea 0x122c01180550d4e) (w 0x2fa206cc04b004a 0x8dc064856916ae 0x111c0dd80d88233 0xfbc48483b30232))) (q (q (w 0x1d43bc82ff0f16 0x1a9c14286850f2a 0x12c012848b00aa 0x1de40558023062a) (w 0xc54245879500ea 0x1e2c01280550046 0x1a1402582850d4e 0x6cc3ea87228157)) (q (w 0x12c245802481b3 0xa5c4c281a28237 0x1e3c01183151596 0x29bc56041238a5e) (w 0x68c1f680c90766 0x48c3cb8023062a 0x1d3402a80250236 0x36402580ab0a5e)))) (q (q (q (w 0x14bc3a688030c26 0x15bc032804b0156 0x1d3436180e1020e 0x2ac297868700be) (w 0x1e72064c04b0046 0x2ac29780c90912 0x14bc370804b004a 0x132064c04b0156)) (q (w 0x464223886f0376 0xbfc48483b30912 0x48c06481a307da 0x2ac297878f0236) (w 0x12c0118315004a 0xafc46b404d80aa 0x8c18a84791372 0x15436388d51022))) (q (q (w 0x2ae02680c501d2 0x5cc21583f51285 0xc5408b82ed13de 0x1b1c46a804b0046) (w 0x326055804d00aa 0x31ec064823703ed 0x2ae02682770156 0x15041fd830b023d)) (q (w 0xb7c0e581d5055e 0x1fcc30187e90492 0x15b42b7811102da 0x2f745fc84d90ad6) (w 0x2e0c03584f9148a 0x4d4032832d0072 0x98c53a83ef0242 0x149404f838f0176))))) (q (q (q (q (w 0x136c1ad8aa703ae 0x544094804b0742 0x2ac06b836b046e 0x8c18a804d00aa) (w 0xe411b831c8073 0xf1c04589d08177 0x8dc01c80bb0193 0x154064403980aa)) (q (w 0x11fc17d40bb863a 0xa0c006852708ea 0x2404980bb0466 0x1544088023062a) (w 0x1d2a05dc039009a 0x2a3c29986c101c2 0x1a1429986828193 0x8cc14189f481b3))) (q (q (w 0x8c18a836b009a 0x12c299825081d3 0x231c32282168233 0x136c4a0411b95d2) (w 0x154025811b022e 0x3a408c8117809a 0xc5406b836b0072 0x262c2b7880300be)) (q (w 0x12c064802301b2 0x3a605d80ab00aa 0x302c4958c7b09b5 0x8c18a836b009a) (w 0x8cc14187c08233 0x3a408c8533022e 0x262c02f856f1006 0x35c1b580c901b2)))) (q (q (q (w 0x8c18a80390176 0x2ac02680550096 0x2ae50e89428073 0x1e5415f80750ef1) (w 0x2c42cf86a70d0a 0x122424580ab1022 0xc5402a804d0072 0x122405840398046)) (q (w 0x13401c86df02fe 0xe8436c40398096 0x1a1c29786848097 0x1940dc831e809b) (w 0x17c54b4055813e 0x20b44f54075801e 0x14cc35f40ab84ee 0x14cc3a540b18d82))) (q (q (w 0xcd42dc40bb8e92 0x8c35486e10d0e 0x2c6457840c98a62 0x32413f82890722) (w 0xe411c812d024e 0x2b2456c40d78816 0x13fc007816502c6 0x19a442d839f0b06)) (q (w 0x8e4011833515f2 0x57c0e040e98072 0xe411c821d1576 0x2d942dc800e822f) (w 0xe40118235152e 0x8e458041198816 0xe208dc1290072 0x12740d7412195ee)))))) (q (q (q (q (q (w 0x48409a841700ca 0x180c08b81190252 0x2a042ef85d9103e 0x3a601182ab01d2) (w 0x352064c0d70192 0x169c2e182310746 0x16042ae811f012e 0x1c2a06bc05100a6)) (q (w 0xc406b81e516ba 0xab4152807900ee 0x15bc2d085630aae 0x42419a83830ada) (w 0x1aa437086870152 0x1d74384878d0f2e 0xe426f802303fe 0x165208cc0c90a62))) (q (q (w 0x48e56c8121826a 0x42408b856f1006 0x2a5a0a1c0390472 0x50a025c1170096) (w 0x19fc35080a90706 0x12e02581170742 0x291c61a8b27042d 0x50e01c823909be)) (q (w 0x10dc587404b8096 0x1354109827d046a 0x137c523804b0252 0x464025c0390472) (w 0x133c25f40c98192 0x150c2c085c70396 0x14fa08cc04f00a6 0x28c071809703aa)))) (q (q (q (w 0x14c027828f0232 0x1dc15682a50062 0x1b1436a82df00f2 0x1a2c57c86cf0cda) (w 0x15342ee824500e2 0x162c2c888a10ab2 0x2c6456c8135035e 0xa2403283910366)) (q (w 0x4b41bb802304fe 0xe411c80c9024e 0x150c59e80d48147 0x99412481c903ce) (w 0x26604c80a901c2 0x2643a681210439 0xc4029804f01ae 0x155c401807900ee))) (q (q (w 0xab415287f30ac6 0x16842b5856d0ade 0x2a419a83830212 0x1e3435486e10d0e) (w 0x7fc051875d0e12 0xe411c84df0046 0x1541cd404f8a62 0x8e410e8135076a)) (q (w 0x67c57d40558072 0x45c13f8abb0133 0x28e01c82390ef6 0x1b82064c2db02a5) (w 0x15410a817d0856 0x3241cd8a2d0016 0x263427f81fd02c6 0x137c52380a3076a))))) (q (q (q (q (w 0xe411c821d0a62 0x106c001852c80ab 0xed408b84ff106e 0x8e410e80a30d0e) (w 0xe29880550072 0x59456c841b15e1 0x8e41da84ff0b06 0x4b409140558072)) (q (w 0x28e0d980390472 0x8d42a2840b0565 0x28c08d86f503ca 0x4c168803100a2) (w 0x155c401807900ee 0x12c419a85890ade 0x1b4c34d867b1736 0x15439f876f0de6))) (q (q (w 0x13c00180230366 0x2ba457b40138072 0x6e405f40c98072 0xed433d873f0da6) (w 0x4d40b180650476 0x2ba413f81430192 0x13c00180131332 0x6cc2ca40138072)) (q (w 0x85c09a81790512 0xa8c1ca836b159a 0x15bc4c6884f1006 0x2d41da80e1066a) (w 0x1dec37086870e9a 0x8c18a80030026 0x13c29880390472 0x13e53d80648027)))) (q (q (q (w 0x4c06bc023062a 0x8c03080648027 0x1442ba40e38d06 0x1e403b81e50062) (w 0xa2405181b30286 0x50a018c0390472 0xc6018827f04fa 0x58c3bb83b50475)) (q (w 0x1e4c06480519502 0x1fa401883a10236 0x1a0c2b785571006 0x28442bd80350d4a) (w 0x1e1401c84df0046 0x4c07185030e02 0x42403d81068063 0x137c29a86a50dba))) (q (q (w 0x153428187010eb2 0x4d403281af0b22 0x6cc00980e3043a 0xe411c80311576) (w 0x27c14a82188063 0x8e45088109043a 0x8c341805f0072 0x1443e940778dba)) (q (w 0x25b44cc827317f6 0x4d403281af0366 0x8e401181ff043a 0xc741e240518072) (w 0x8e41f48b470116 0x106c4b3407b8072 0x864013807b09fe 0x3442b881930386))))))) (q (q (q (q (q (q (w 0xb1c17280510e92 0x15bc3f988030fd2 0x1a0c02f80770ad6 0xc43d080350dba) (w 0x4c01c82390046 0x1b0c29886be8027 0x3a41da86b6804f 0x51c0b186bb0476)) (q (w 0x19ac02f80390286 0x1b0c63d86ab0046 0x152018c5310026 0x2e0c05486b70006) (w 0x9fc14480650366 0x19ac361805f0062 0x8e401186890d56 0x14c409a80130072))) (q (q (w 0x2efa001c0130d7e 0xc601c82930472 0x12bc35b82ab0095 0xcd406486ab00aa) (w 0xc435f866b01ae 0x27c14980130046 0xe411c80030436 0x1b4a001c013004e)) (q (w 0x4e011867b0886 0x19fc43689930db1 0x8c00180130c66 0x4e01c83b5073e) (w 0x27c10c8bab0435 0x4e01c82390026 0x1eec04f8aef0039 0xde410c81350a9a)))) (q (q (q (w 0x31a40fa83a506ea 0x10844c680230006 0x4c01c823909fe 0xa6014826c803b) (w 0x8c02f89931736 0x14613481828097 0x19ac343805581c2 0xc00e82390096)) (q (w 0x1324032401d8072 0x13fc210801d0cda 0xe400180130472 0xc01440138046) (w 0x1cfc2bc82c2803b 0x1b3402f801d0d5a 0x8c00986770e8a 0x1b7454780508027))) (q (q (w 0x7635f87490f42 0xc01c82390026 0xc11c801c8027 0x123c086401d8072) (w 0x1aac37082690a26 0x18843e388270586 0x130c2108a830c52 0x263427f8383013e)) (q (w 0x8e401183b504da 0x7400980030072 0x123c16e86da8053 0xcd400986e10706) (w 0x2a82025c023003a 0x2fc21081350bd2 0x17c03281b9072e 0x8e418a80290096))))) (q (q (q (q (w 0xcd400980390006 0x31da009c023003a 0xc03283970842 0x8e400e8383066a) (w 0x4c01186cd0072 0x1a1c02a866c8027 0x8e4009866b0cee 0x31da009c0390006)) (q (w 0x87420d80390472 0x7601c82390026 0x74009820f0071 0xa413983708053) (w 0x8e4009821d003a 0x22c1b740138072 0x291c2828b470e1e 0xed41dd814509be))) (q (q (w 0x9fc0a181630476 0x2aec0648ae91332 0x7601c82390026 0x5841ce809106dd) (w 0x5141dd801d0432 0x3240a181630476 0x26645748abb04fe 0x4c11c84df148e)) (q (w 0x8d4578401d8072 0xa601c82390236 0x57c26a80990285 0xa410e82771572) (w 0xe40098239003a 0xfa420d84fe803b 0x9dc0af83910a4e 0x4c01c8239043a)))) (q (q (q (w 0x29ec0394029803a 0x1940d98003062a 0x702001c1350046 0xa408d80030062) (w 0x9fc1d081428007 0xc4cc8ae91576 0xe411c8013003a 0x4e2ed819c8007)) (q (w 0xe001802d0071 0x189a00ec2ab0341 0x29c26c4023918e 0x1b7403587688053) (w 0xeac1158b168063 0xc02440398752 0x14626285fa8097 0x15636f81490d95))) (q (q (w 0x1ce53d840f05bd 0x1de0bf805d01b1 0x211203dc3d9131d 0x15ac3f988ab0dda) (w 0x9a04cc56d0fde 0x297420940a3805a 0x5740aa84148153 0x1d1c1f98744817f)) (q (w 0x34655787328193 0x5ea06bc60b0869 0x17436e40e38b0e 0x2e8427c40e98d06) (w 0x33e067895e822f 0x352017c02f00b5 0x253202cc05906ca 0x16e053838b0452)))))) (q (q (q (q (q (w 0x15bc401854b01ed 0x29c27c40d58962 0x7341a784c08233 0x185c30c85370b7e) (w 0x56c24d846f0c36 0xb3c01d8019032a 0x207c57281b10802 0x22841bc87bb067e)) (q (w 0xfcc022830106ae 0x4861cf85228237 0x14dc1e780c710f9 0x37400c8349078e) (w 0x4242e980db01be 0x1f1c2f8822d020a 0xdd429583230c92 0x1cb435880e7067e))) (q (q (w 0xe7c09086e70e4e 0x118c46740c78006 0x2a44b787fd03b2 0x131c30f87bb0d52) (w 0xe240738379098a 0xddc34e85330846 0x242417e83b3073e 0xed435383af0d3e)) (q (w 0x1a841f9848d0d4a 0x1a6424986a30d32 0xe22054c6990922 0x1a7c47186a9098a) (w 0xebc1d9839f0d4e 0x123c63583b50d42 0x48e0dc83e28243 0xfd446141298cd2)))) (q (q (q (w 0x9dc0b9830d024a 0x1aa43fe82b50d8e 0x1a8c34f80030252 0xecc24586a50d22) (w 0x2a434f8909076a 0x17ec63941298242 0x1a8c1da86a7098a 0x9a434441438242)) (q (w 0x4a434a8143028b 0x51e1da81f88287 0x1a4c34881750141 0x1aa40a380db0006) (w 0x4a434a86a30286 0x31ca050c69f0242 0xed435380a10a66 0x1aa43fe88d48143))) (q (q (w 0xe7c1c484c3098a 0x1a9c352869f0766 0x4a605086a1076a 0x1514233817108a9) (w 0x184c4b782a70b8e 0x180c0f680bf098e 0xd04271838906f2 0x108c1f981290d2a)) (q (w 0x1a5c34686a50a66 0x242417e839f0d3a 0x2a409086a30d3e 0xed435380a10d42) (w 0xecc3fe8a1c8243 0x1a7c09083b51212 0x1a4403084268253 0x50e00186930366))))) (q (q (q (q (w 0xa2425b82631175 0x139c21086690286 0xcf431c8649043e 0x1a84054839f01ce) (w 0xebc09088990142 0x4a4354852f0d3e 0x1aa426283b50d4e 0x2861da86a70252)) (q (w 0x154a054c4c50d4d 0x6d40bb868b022e 0x1a3403084270206 0xc349869d0d2e) (w 0x1f1c3488c750cd2 0x1a8c354852f067e 0x1a9c11182270d42 0x33a08bc0030d26))) (q (q (w 0xfbc067cacb06aa 0x98c28a83cf091a 0x81c0e18327024a 0x192408b8691027e) (w 0x1a4c19f80e70b4a 0x14bc050869f0006 0x1aa405486a10d4e 0x51428a40a98912)) (q (w 0x306c3454117879e 0x239c34c86890cd2 0x39c3e38649022e 0x1aa429780a1067e) (w 0x131405486950d4e 0x2592054c6a70d52 0x2a4050869f019e 0x2a4050869f08fa)))) (q (q (q (w 0x1812054c48b091a 0xbe41cc895d0116 0x2b2c1a18355053e 0x28434f83d907de) (w 0x109c35040a98152 0xcd40dc8592819f 0x1a4409f842300be 0x123c24886a10d32)) (q (w 0x1a9429980030d26 0x36c06241178152 0x14e435485cb0243 0x1a8c353853305ba) (w 0x4a605486a50372 0xcd434c8493019d 0x14cc02e81b90252 0x2a435280030d26))) (q (q (w 0x1a2c03286a7022e 0x27cc16540cf8cd2 0x1b1c46a89f112d2 0x28408bc3d90006) (w 0x1a62094c0cf0152 0xef41618021056e 0xe5404f808f017a 0x1f1c48b82db149e)) (q (w 0xc34f82e3067e 0x1aa429880a1019e 0xfac05486a50252 0xb0a010c68b0cd2) (w 0xb72067c05f0632 0x1a6424886a30706 0xdd43e385dd019e 0x1a943548531067e)))))))) (q (q (q (q (q (q (q (w 0xfbc19681290152 0x284010868b0cd2 0x2f657080bc8043 0xe6c1ca808f0792) (w 0x213c2da82a305ca 0x1a24334868b01c2 0xc19686990142 0x602067c0210d2a)) (q (w 0x2a4067830f07b2 0x1aa42988546819f 0xa8c1cd809f07b2 0xcd402f80e1109e) (w 0xfbc34486690d16 0x1a940508699019e 0x17e01086950152 0x33e298826907a5))) (q (q (w 0x74406783d90d51 0xc34980a90d4a 0x28434580e107de 0x4a601086950d12) (w 0x53435481d1019d 0x38400186930d4a 0x17c09486890d16 0x8434a869f0152)) (q (w 0x17c09485510272 0x19202fc0a10d3e 0x14cc19f87c70b96 0x384334805f0d4e) (w 0x8434a86890d16 0x2c6202fc0a90d4a 0x28600182910336 0x494067c45f1399)))) (q (q (q (w 0x24a446a84d30d8e 0xf644f882770006 0x117c1e541298142 0x183c12a80090312) (w 0x27c449481291452 0xc1ec88d50d8e 0x2aea094c0a104ee 0xc4948901182a)) (q (w 0x221c190413984ee 0xbc433f414389ca 0x19a434280d904a6 0x1a82074c0e900ba) (w 0x50c5bc813f0452 0x1b620a1c0e9063e 0x1b7436f817f0612 0x2df20a2c68b0d96))) (q (q (w 0xa2409f87ef043e 0x4240d985730ada 0xc0a280e90286 0x128c261862281d3) (w 0x15bc3d7862509ce 0x108c29981b90ada 0x19d439a87310212 0x3a456289310e6e)) (q (w 0x1240328047028a 0x3a6001812904ee 0x216c155848d0e51 0x2b1449886930e62) (w 0xc07481290092 0x5ac3f78bfc8287 0x4fc08484d90ada 0x51e2468a7a828b))))) (q (q (q (q (w 0x12240924145828a 0x17411484770386 0x5143ca867f0d42 0x4a405082770286) (w 0xc023806501d2 0xaec246837a8287 0x4fc10585a30be2 0x12d436c8055074e)) (q (w 0x11c0a1868b0d96 0x4a4050804900ca 0x1cd202ac0e90006 0x1daa074c6a5015a) (w 0x7d41894143891a 0x1520a2c125143e 0xf6401140558916 0x4e412a80c48047))) (q (q (w 0x33a062c0550252 0x24ac58c87c109ae 0x49412c827707b2 0x4a40508277018a) (w 0xc494405580aa 0x49412a82788143 0x6fc24484ad0156 0x38461440ab84ee)) (q (w 0xc445e983810622 0x4fc26f8362818b 0x6a4085856b1142 0x5b409b855301ca) (w 0x1e04548813d0222 0x90c29481750eae 0x92404d800300ca 0x42c2b587f31142)))) (q (q (q (w 0x154c2fe80e50266 0x6a40b681110a8a 0x2a4409f813d026e 0x14a40ba87570f02) (w 0x26e00180650486 0x422067c02d0f31 0x28ec05388ab0f8a 0x8a436d80030e66)) (q (w 0x22cc35180030e66 0x1b6a067c747019e 0x70c06d86a300b6 0x140c215883b1812) (w 0x1e6a02dc0030e66 0x16c3ce852f005a 0x16e0b58799019e 0xc13b86311251))) (q (q (w 0x11dc110809a819f 0x28ec05380d5063e 0x1af434083050db6 0x1e0400187330d46) (w 0x1e7406787470eae 0x16c24b81670a62 0x13e4370405b82d6 0x208c160409b8f52)) (q (w 0x170c227834d058e 0x10cc08f889d094a 0x1e440c80330442 0x15542b0861f005e) (w 0x18419a82fd0136 0x1aa434381ef015a 0x14c43c6875d0e72 0x5dc0b781110006)))))) (q (q (q (q (q (w 0x1ea4137402f89be 0x9d4143409b8006 0x1a1c2988682815b 0x74c0e3889c81cb) (w 0x82c1048137027a 0x1ce429887348253 0x8f406541338006 0x15b43f781288197)) (q (w 0x32c05041398212 0x14c43c640a182d6 0xcc57141498f0a 0x88403c811f113a) (w 0x5bc08886a5006a 0x1b8429886dc8067 0x11c053802080f3 0x14c460087928043))) (q (q (w 0x1e5c0dc8338829b 0x10840a681538f42 0x16c1da84ff132a 0x4242b686030266) (w 0x536072807900ba 0x2eb20a9c05d02a5 0x1514305815d87e6 0xa643c9820b0442)) (q (w 0x26540a985310d4a 0x52426f816f0222 0x15b430187ef02a2 0x84072805d0212) (w 0x9d4143813300f2 0x33c02d80a104e6 0x1fe20afc00302d6 0x21444e82a90696)))) (q (q (q (w 0x694019416182de 0x8840b0820d027a 0x5bc08886a500b2 0x124c01781e28067) (w 0x6e40a9840b0872 0x2a1c17e80330a62 0x57c1cf890d0576 0x155c0a6804909d6)) (q (w 0x15bc2b187ef1026 0x54401081090ada 0xa0c13982870256 0x1e402e80a104ea) (w 0x4cc05180e50292 0x5ac02d8003019e 0x1cd42998736805f 0x26845f340338006))) (q (q (w 0x9415a82770856 0xbe0b58003005e 0xd8419b8bbd0b85 0x9c407a80f900a6) (w 0x16dc04b80dd010e 0x88408f8575113a 0x5bc0ba811108ee 0x4f409b856d0a62)) (q (w 0x155c2b58565063e 0x17405381090ade 0x14c100812880a7 0x42418f856d0fde) (w 0x291436680a700ba 0x304c34a86b30cee 0xbc29487410e76 0xbe02d81750006))))) (q (q (q (q (w 0x22cc02e82290271 0x1cec01686950cee 0xbc02d81750e82 0x1fbc094805a80a7) (w 0x16602e81090ada 0xc5bc815d0f29 0x15b430184970916 0xbc114805d0212)) (q (w 0x5bc11085450c16 0x44402c822500b6 0x3ea02cc02f005a 0x1d6c297875d04ee) (w 0x5ac0698463005a 0x21e2b588d3005e 0x8a43c68c2108ed 0xb43c440978a5e))) (q (q (w 0xbc0b58059012e 0x14c02e8109010e 0x21e016802e80b3 0x25e354852f0d4d) (w 0x28652680ab1575 0x20ec0e18321043e 0x16404380970856 0x14c017816b00ba)) (q (w 0x1fbc066820880b3 0x70c06d81050ada 0x21e215883b0876 0x164043802d0099) (w 0x14e017816b00a6 0x9dc41d89010141 0xb439b852f0e72 0xc39280598006)))) (q (q (q (w 0x21c0108052810f 0x5ac02d8175005e 0x14c05386950006 0x16c0ba802f010e) (w 0xc480405382d6 0x6fc01140a184ee 0x10ac0508a4d1576 0xb436686d7050a)) (q (w 0x5ac02d8175005e 0x10245f9402380a6 0xbe0df81bd1256 0x14e39c852f0e6d) (w 0xa1402684f7014e 0xbc001802d012e 0x17a017c1b30046 0x824024805b814e))) (q (q (w 0x6b42c687ef12fa 0x1a52050c00300ba 0x13dc07b80a70042 0x4cc013807901ca) (w 0xbc0d980230006 0xc60a81de8147 0x13dc06c40ab805e 0xc0bf80330042)) (q (w 0x183c0c240cd8366 0x12cc0fa80cd076a 0x8c00180ab00aa 0x2f8a017c0a3005e) (w 0x7c400181df04f6 0x15458a893e8147 0x77c0f0860f0146 0x1a92051c1f10006))))))) (q (q (q (q (q (q (w 0x28402e81b908ee 0x1b6409f88928143 0x48439240ab88ee 0x1b2c33a84d11316) (w 0x28c14440cd8006 0x11dc02940a3805e 0xa14026809700ba 0x28407240cf8006)) (q (w 0x33c016813300f2 0x8c144821f0143 0xbe051802f0386 0x1e4a051c27703bd) (w 0xb12067c7970a62 0x2b200fc169003e 0x7cc00181df16ba 0x17407240ad804a))) (q (q (w 0x24fc02480b7112a 0xc0f0860f011a 0x4cc01281f30386 0x2b4067813f00f2) (w 0x2b601780230266 0x19ac33b80e11085 0xc26c805d1262 0xc05180ac81a7)) (q (w 0x1832056c02f03e6 0x2b207ac00300ba 0x2de426c40f9805a 0x134053822900ba) (w 0xc050809700b2 0x14e001805280b3 0x77c12780590509 0x8c00180f90916)))) (q (q (q (w 0x2b401781f30386 0x1b63d5806c80b3 0x7cc00180a300b1 0x174014402f805e) (w 0x14c0268285027e 0xa6011802d012e 0x122c3cb852f0f29 0xcba014c029005a)) (q (w 0x29c34a404d80ba 0x13642458b6c80a7 0x1a6453d86d1014e 0x123401180030e52) (w 0x25e13b812480b3 0xa22051cc050249 0xf22056c0030482 0x2c17d83d901da))) (q (q (w 0x2b207cc315001a 0xa207dc0290876 0x3ec01483d9174e 0x242426b859c81f7) (w 0x3e41ec892b07de 0x11e407d8403024a 0xa4017840708f6 0xa207cc059062a)) (q (w 0x3a07cc0f915f6 0x1bac54b80fb809a 0x9dc13f827d0bee 0xa401180f904c6) (w 0x4fc24586d881f3 0x4140e888a8820b 0xc36586db0d9a 0xa453c827704c6))))) (q (q (q (q (w 0x464066410580b2 0x1644023854d0152 0x10ec00181b109b2 0x46402f80708153) (w 0x227c245874480e3 0x4fc038856b0fe6 0x19d402686b08243 0x4140548121010e)) (q (w 0x98c13b818714f2 0xa402c80230006 0x13b2043c0f9024e 0x1cc41f7840d073e) (w 0x130c24584ab08aa 0x87c293852508c6 0x10ec39b81bf0512 0x234c3d783d90006))) (q (q (w 0x2a4066856b0ada 0xc399806b0876 0x3e401480590046 0xba402140cd810e) (w 0x7140e788410b02 0x1aec43681b50412 0x1e443be87550e8a 0x544001825316de)) (q (w 0x2a409e813f021e 0x15b43f7856b043e 0x1c42b78803035a 0xbc0938289024a) (w 0x3e404380cd037e 0x8c02c806b0052 0x74405540298916 0xa24345821f14f6)))) (q (q (q (w 0x1b2c09286cd0916 0x49c0df80870052 0xc02c831501f2 0x262014c02f0046) (w 0x12c40dc86a5014e 0x5fc06c80e101ee 0x49401980bb0162 0xbc0118127047e)) (q (w 0x52a021c2890052 0x12542ce897505ae 0x4741f78ba312d2 0x2b416984f509e6) (w 0xf64495852703f6 0xa402cc289105a 0x275421540438086 0x1a24053810880e3))) (q (q (w 0x21e00186b10d56 0xf24293830d14c9 0x200204cc0db07b2 0xc04c824d0216) (w 0x2a408486cc8153 0x1c9402986cc8153 0x6cc1a240538006 0x26412688010046)) (q (w 0xc04380a900a6 0x15342c587f30052 0x8c0d981ad0b22 0x10e017804300e2) (w 0x1e40b2885301e9 0x8c14d81c101ca 0x14e0d98029004a 0x2d425885310e91)))))) (q (q (q (q (q (w 0x1e62038c079004e 0x1c2043c79d0a62 0x1534029819704b2 0x8c0d981ad0b22) (w 0x2660148043005e 0x1644010854d00e1 0x8c00181b109b2 0x8601480790266)) (q (w 0x1c6284850b166d 0x1c422a81c70321 0x21043a4825b01b6 0x1e8401a82c705d2) (w 0x78c2b287590d4a 0x177c30a856b0372 0x29408484e50926 0x4fc09e8205019e))) (q (q (w 0x9c0898021026e 0x1e4050818d01ca 0x264144821f0536 0x10c0998149010e) (w 0x10e014802f0046 0xe7c40c809b0ac1 0x9cc5fd8027132a 0x3940a4802504ea)) (q (w 0xb9c17486a50eb2 0x43c10082050b36 0x266099813f019e 0x12415180e90bd9) (w 0x10e41cf83b5083e 0x9d41398bfb132a 0xfc404c82470e92 0x8c001845708aa)))) (q (q (q (w 0x4d4043802504c6 0x78c099813f019e 0xa401a88d30fe6 0x36c48b8198810f) (w 0x265403883bb121a 0x9d41398bfb004e 0x43c0a48025005e 0x4fc067813d026e)) (q (w 0x1d643c380e50266 0x9601487a10d4a 0x21c012889f0e91 0x124c02182630046) (w 0xa4099813f019e 0x1e2012c7f30aca 0x16442a681330232 0x14c40dc86a9035a))) (q (q (w 0x124c0f18023004a 0x394099813f019e 0x6e413740258052 0x942c5856b035a) (w 0x78c011800301ca 0x4cc09f80cf0926 0x2a82010c0210052 0x6b409a81b3003e)) (q (w 0x384365401f8362 0x91c0e886b10006 0x288a012c0030496 0x291419a838d05ca) (w 0x943a4873d0cee 0xeec00f858b0fe6 0x4ac11f8995076a 0x9dc13180290046))))) (q (q (q (q (w 0x7e24980430042 0x6b4151849f05bd 0x4d440187e91542 0x74412388a90b5e) (w 0x2fec4748b6716d6 0xc249801f0dd6 0x9dc13180290046 0x10c010827d04fe)) (q (w 0x74409f88a8803f 0x1bac4748b6716e6 0x94c0dc8298804f 0x8c00181b1035a) (w 0x1264600402f8052 0x1c94064874508aa 0x180c01287490e8e 0x162c2c687f311a6))) (q (q (w 0x8c001801f005e 0x8413b82630052 0x165c511401f8086 0x8fc07983d91746) (w 0xa40018495004e 0x9f413f827704c6 0x7c20280430042 0x2c07d85ce804b)) (q (w 0x1bac2fb800d000e 0x7c20280250872 0x9fc13b82630046 0x1e021802104fa) (w 0x8c06c804d02fd 0x1c05d80b10052 0x10c131802104ee 0xa403b40078052)))) (q (q (q (w 0xdc241400b800e 0x13fc1da83e90a4e 0xa24029816514f6 0x2c11f80070052) (w 0x39402e8078801b 0x1b2c45287c8803f 0x6e402e82b90db2 0x74406940218006)) (q (w 0x19a433a8677014e 0x9dc010866d04a6 0x18d453d8493003e 0x8c001800d04c6) (w 0x3a006c0070052 0xa400f826b0112 0x2e006800b000e 0x7c13f812700b1))) (q (q (w 0x1ec01480070016 0x1c014800b003e 0x9240f58362800f 0x38406a816d0412) (w 0x1a543f988a10fde 0x4dc09f856b0ada 0xc7c50b853100aa 0x11c02e81b909ca)) (q (w 0x1a2c35288510092 0x17c34686690d12 0xc34986970d3a 0xb426f80070896) (w 0x3624780068017 0x104163849103c5 0x157c2c281d102f6 0x1fa4106820b03ce))))))))) (q (q (q (q (q (q (q (q (w 0xd40db81b50fde 0x13642b6856f0e02 0x4fc0848531063e 0x1e406780a702a6) (w 0x112c0a480e5003e 0xed408b401f800e 0xae2010c02d00aa 0x211a011c003148a)) (q (w 0xc49f8ab50116 0xb4006800b003e 0x2f43ec4025876a 0x11cc22d82a10792) (w 0xf641ac89650a4e 0xc1da8a05004a 0x7c0038021105a 0x96016800b001a))) (q (q (w 0x7c01283d9178d 0x1c016800d0016 0xfa428e8a50804b 0x1b644368660804f) (w 0xa63c987650cfe 0x1a400e8af9151d 0xa409f814f1086 0xc1fb846105ca)) (q (w 0x1b200eca7b000e 0x8c0e8801d02d6 0xc023804914f6 0x146c4868a50803b) (w 0x1244010801d08e6 0xa0c4388263000e 0x2c006801f004e 0x30c545401d805a)))) (q (q (q (w 0x25945a2834707ee 0x9fc1418027003a 0x7c0038491004a 0x2e016800b001a) (w 0x1cc1728c650949 0x1ca43308589062e 0x5ac07080070922 0x1b2c33a81b901ee)) (q (w 0x102c00187310e4a 0x742478730803b 0x15bc31288030fd2 0x24c401087250962) (w 0x1cd409986b10d96 0xb400380030016 0x7605381148017 0x26a200fc5330d49))) (q (q (w 0x7c353402187b2 0x15b43f8879e803f 0x7405381090372 0x4fc06c817f00ba) (w 0x34005803303ae 0x1c0058489003e 0x2e02d8518800f 0x17fa003c00700c9)) (q (w 0xdd2006c00700d6 0x1845b6401d800e 0x1c273401f84a6 0x9600384e88047) (w 0x145a013c007094d 0x1c2894029800e 0xbe0038514805b 0xca2019c0070621))))) (q (q (q (q (w 0x1c0734035800e 0x106003833e806f 0xd5a021c0070681 0x1c1bc404d800e) (w 0x166003838080a7 0x2462030c007070d 0x1c1f24069800e 0x1c600383fe80db)) (q (w 0x109a039c0070801 0x1c5424077800e 0x1ee003848680f3 0x40a043c00710a9) (w 0x1c0804089800e 0x11600380448117 0x4a04cc0070afd 0x1c2ad4013800e))) (q (q (w 0x28600385228137 0x31a052c0070235 0x1c06240a9800e 0x2ae06d807a800f) (w 0x2b602983f3172d 0x1b6436d883f0891 0x2d62118ae48163 0x1ba204dc1d10135)) (q (w 0x159a05dc2810ad2 0x1cd440f80db0b56 0x1ca42458041001a 0x1b2c33a80650926) (w 0x1cbc48480bb000a 0x167c0a240bd87d2 0x30e471817304ee 0x12f406f80dd0001)))) (q (q (q (w 0x122436580d10b96 0x8ac2a6862f0e6a 0xc8c00e80430712 0x44061873910ba) (w 0xebc02f80bb0cea 0x1c9c37389090766 0x90c358839f0e5e 0xed439b806507d2)) (q (w 0x112008c0bd0e62 0x24c4258405f82d6 0x742a686cb0177 0x4600887250d62) (w 0xc9436540bd808e 0x742a680550e4a 0x30e05e80110d62 0xf1c06d80590d95))) (q (q (w 0x24341eb82c10692 0xe7c00e85f10e5e 0x4402380110092 0x21740548692818b) (w 0x1ce405e80c50e6e 0x1b2c00880490186 0x2a602e80768023 0x77a05ec4f510d5)) (q (w 0x7c414440c383e6 0x31e23280ac818b 0x2a2064c1b300ed 0x2dcc00780a98372) (w 0x4bc09581310926 0x12343c380030e5e 0x4bc0958a9700ca 0x2c019400f8262)))))) (q (q (q (q (q (w 0x4bc0958131152e 0x4c403a80030e5e 0x3c3b1812f0256 0xae01583ee801f) (w 0x1a02037c00300dd 0xaa03ac6db05e6 0x27400783550aa2 0xe4c1c78003011e)) (q (w 0x4fc030402b80de 0x10400f8a3080df 0x3c3fe401f80e6 0x2760078626811f) (w 0x297a066c00f06dd 0x3c16c40cf801e 0x3e007891681a7 0x3564c4802b0579))) (q (q (w 0x14c3f480fd0d9d 0x1d5a06cc28d0516 0x124c248875500de 0x1c4414580d90e9e) (w 0x1bc001872680df 0xd6405c80ce80df 0x24c07640b985fe 0xb3401140938792)) (q (w 0x17a011c4290826 0x1cd202fc9a107e6 0xe2c35240d98006 0x1b7406d801d0a9a) (w 0x33206ec0030e6a 0x1e7c27d84fd05c2 0x2540e180dd006a 0x7c43bb87350d4a)))) (q (q (q (w 0xbfa01ac00303be 0x140048a35019e 0x32206fc0dd012a 0x33c3c9828914f6) (w 0x30c0ef81f100ca 0x37401a80df0e6a 0x2540028009146a 0x1e4c31f8070806b)) (q (w 0xf3417288eb0f32 0xd424980dd012a 0xa64304815c806b 0x13345ae855d0f26) (w 0xa4017879f08d2 0x54449482630782 0x1e143808bfb0312 0x1e8403280370c92))) (q (q (w 0xa602987bb0f32 0x9d402f84930f25 0x23ac3cc80090052 0x241416588db01ba) (w 0xb940ee88c9079e 0x23ac01a81db079a 0x34a014c09501ba 0x24144648005146a)) (q (w 0xd406e80950012 0x1b740188a16805f 0x1cd4032801d0a9a 0x1ddc01a802903ba) (w 0x12443234029805e 0x124c31b84c0805f 0x2284001873503a2 0x1d241a48799009a))))) (q (q (q (q (w 0x26a017c491005e 0x1940018735151e 0x37401788eb0f32 0xa444b40358e92) (w 0x23ac464800914a6 0x97401780dd006a 0x1e4c1f9804502d6 0xd41e682e50926)) (q (w 0x37401788eb0f32 0xdcc02a84dc805f 0x76c01480951192 0x28d406788f4806b) (w 0xd404a80050012 0x37412d80dd005e 0x9840b5808a806b 0x1da406e80cf0172))) (q (q (w 0x2dc06c405f805e 0x1e404f805f0eee 0x19401787690dba 0xc50b873480bf) (w 0x1ddc03280310dba 0x742a6805f06b2 0x294c1e3402f805e 0xd401780950052)) (q (w 0xfcc3cc402981ba 0x1a941ee86be805f 0x1cd400e854d0dba 0xa601487490006) (w 0x14f2018c06f1139 0x1bc2a0403580de 0x1c6037854280bf 0x14ea03cc06f0a6d)))) (q (q (q (w 0x1bc45b408b80de 0x27e0378302812b 0x2e8205cc06f0b31 0x1bc01c40c380de) (w 0x603780008073 0x2f2037c06f0149 0x9dc05140a583f6 0x2f619682dc8147)) (q (w 0x20ba007c8f7001d 0xbdc1e6800914c2 0xf34015800e8193 0x3e17b882f0192) (w 0x19da015c81f0081 0x172c49886810136 0x19400e854d020e 0x3c07580db0006))) (q (q (w 0x26c36640c98922 0x124406486cb0db6 0x3ac06d80650006 0x1eec029400f801e) (w 0x1e42a9409b95ca 0x32603780ac80f3 0x47a067c40d0979 0x22c2e440b98172)) (q (w 0x3561cf80d48117 0x5e00b801900c1 0x6601e803f0089 0xfe0ac81550355) (w 0x6c206cc31b128d 0x12a06ec111021e 0x30c2a9404b81aa 0x37e177867081ab))))))) (q (q (q (q (q (q (w 0x1482070c3b713d9 0x130c1a4867113b2 0xbaa072c4bd0982 0x39e05680450602) (w 0xac2074c48d15bd 0x2dc05980af0116 0x63c02f80e28117 0x3fc0448077007a)) (q (w 0x1c9201ec0af0166 0x1ac205bc0030016 0x1c05b800b0176 0xc00e854d00ca) (w 0x2c41f9850e800f 0x1bc2d940b78db2 0x1b6405883f3027e 0x13446980430c06))) (q (q (w 0x1be0ba86c50daa 0x2c63b2837d0ed5 0x74403680b700dd 0x13446980430c5e) (w 0x192036c6cd00ca 0x33c012406f82ea 0x2de0e884c51472 0x2ee17a800f0125)) (q (w 0x33e5a58a7b00ed 0xf6405d80e380ca 0x39205dc0070db2 0x1b341ec883f03a2) (w 0x18bc00386d9000e 0x38a05dc0bb0086 0x38e00386d90922 0x1ec4a380ef0981)))) (q (q (q (w 0x10c317883f03a2 0xf3c36d804d11a6 0x4343558269010e 0x1b3436e86d90dc2) (w 0x38c01b8649000e 0x2ac423407b8176 0x23042938a0704c6 0x1b3423883d90042)) (q (w 0x1b436d4021800e 0x8603d8021000e 0x18bc3458229016d 0xdc02185a50c72) (w 0x1b6437086df0082 0x8601080070d9a 0x1b6c0e8806f048d 0x1aac13480410a9e))) (q (q (w 0x10ec00386e10d9a 0x1ec010806d8912 0x95a037c48f0043 0x1ee0328b4b14f6) (w 0x8a405080690095 0xf6406f80928097 0x12c261862b001e 0x1b7c34580370c72)) (q (w 0x10440f807b000e 0x12e010806f000e 0x12a034c4930041 0x1ea010c0210916) (w 0x1a4003806f0056 0x1c365802100da 0x4fc10640078006 0xae01787928043))))) (q (q (q (q (w 0x1e5c3b680130d0d 0xbe4de84348027 0x1a025c43701c1 0x28a418940698486) (w 0x1be06386e080db 0x1a03dc273000d 0x964003408784aa 0x28612e80068127)) (q (w 0x1a055c25f000d 0x98400340b784b6 0x37e13b80068177 0x1a070c275000d) (w 0x275c00340e38c8e 0x3ae464800681cb 0x1a076c9a1000d 0x20ec00340ef8d8e))) (q (q (w 0x3d655d800681e7 0x1a07bcac9000d 0x236c00340f99122 0x3f632e800681f7) (w 0x1a07fc897000d 0x9e400341019252 0x4164e480068207 0x1a084c291000d)) (q (w 0x1a4000410b9072 0x15602a80068003 0x1a051c0a3000d 0x25c003410d918a) (w 0xf6034803c800f 0x1f403f80d10981 0x217425d4069815e 0x1e5203ec0d10e72)))) (q (q (q (w 0x31c39c407f8b1e 0x1b404940978e62 0x181c0ab406d81da 0x1b6a049c0c30116) (w 0x782037c6d900de 0x1cd2057c9c7018a 0x1b7204bc733012e 0x14439a406f80de)) (q (w 0x14639b87330e72 0x1534083801500b1 0x159c1294015803a 0x7c0d88b4b0532) (w 0x7e029880314f6 0x31f43f080a501e9 0x241cc88f50922 0x784307808d000a))) (q (q (w 0x7a052c10b00aa 0x7e0b580650922 0x3ac48280d30091 0x183c046821f12fa) (w 0x3fc07e81c303c2 0x1bc04b800f0312 0x10c3f780a502d6 0x3e00f8495003e)) (q (w 0x1fac1e783c10025 0x177453d802901d6 0x23447a8049003a 0x124413180050c1e) (w 0x19408081050176 0x1a12002c00f01e6 0x4e36f87950152 0x1e5c3ce8afd1801)))))) (q (q (q (q (q (w 0xf041e780ea803f 0x1445f28013003e 0x2ec13180e30386 0x3c0798101020a) (w 0x10c31780530f76 0x1ce2002c065000a 0x11040664013803e 0x3ac52984fb125a)) (q (w 0x2ec04e860f047e 0x7e0728101020a 0x1ce43cb80470041 0x3ac48288ed01a6) (w 0x11c03a40218052 0x24141e780d30042 0x192400e854d01d6 0x19402187ef006e))) (q (q (w 0x38c0e1808d04c6 0x3cc08081050176 0x160078005003e 0x3e54d819b143d) (w 0x7e019803d020d 0x78424480090311 0x14079810b180a 0x8624480048013)) (q (w 0x742a680dd003d 0x81a00fc0531006 0x47a014c1c70446 0x300402f813b07fa) (w 0x2cc0bb816f07e6 0x374044801f00d2 0x14c3dd88030066 0x1fbc09f80290c5e)))) (q (q (q (w 0x1bbc05c403d8086 0xc40568073032a 0x1d841f981d30276 0x1ac24687670162) (w 0x1eec014803d00ce 0x10c31787ef00a6 0x2eea023c065027e 0x2cc0ad817700e2)) (q (w 0xcc03b808900d2 0x4fc20a80430c5e 0x50a028c0530f76 0x1fc3cd805100d6) (w 0x19424b80470e0a 0x181c2f38352808f 0x2641af82d50862 0x80c1028323004a))) (q (q (w 0x131401b8639026e 0x89c0ad802480bf 0xa40d781b10062 0x285c03480b300be) (w 0x18e400e854d0066 0x1fbc0298803006e 0x1e443be80430c5e 0x12343b24025898a)) (q (w 0x1e5c012805f80d6 0x125c03280470f2a 0x11a401d8078804b 0x2240568045002e) (w 0xc41578b1c802f 0x12f401481d3002e 0x20fc09f813b0b66 0x18ac36f86db0dc2))))) (q (q (q (q (w 0x9436286d50db2 0x18bc3f780530f76 0x20a012c0650086 0x7a41e0802d060e) (w 0x182000c0850002 0x6400081410036 0x742a68033020e 0x10c31784bd0c92)) (q (w 0x18e402987bb0046 0x217439980e9006e 0x1f439c80d10e6e 0x1b9c39687310d96) (w 0x84021862f004a 0x6004800500ca 0x37400f83f300a1 0x5a00fc0531006))) (q (q (w 0x79c05f80178062 0x164105820d0102 0x300403082cf0126 0x1db43b086ef07e6) (w 0x1ac031848d0ece 0x125c09f801f00ce 0x1fbc02987bb09be 0xca00fc0650086)) (q (w 0x7c02f801f1646 0x5bc017401f80ca 0x8e03b808902b6 0x16cc1678a0d028e) (w 0x1b6c370883f1802 0x7c36286d50db2 0x14c02187bb0c5e 0x2424b80650042)))) (q (q (q (w 0x7e002800109be 0x12f40e180e1016d 0x1cb40c68095099a 0x35a010c0430c5e) (w 0x6c167815b00e2 0x6e030809b035e 0x6c010851111d1 0xcc08380690032)) (q (w 0x1ce437384df092e 0x14c401801d0a9a 0x34439880430c5e 0x1b2c24480e90e66) (w 0x1940048001003e 0x117407d4001800a 0x2633387c8800b 0x19fa00cc0531006))) (q (q (w 0x200c00c87930ace 0x1b6200cc07b00a6 0x3e40b580190012 0x200c000807b021a) (w 0x432004c06500a6 0xe4117401982d6 0xd7c04f846b08da 0x18b45d48389007e)) (q (w 0x1b9c39b885d0846 0x1439c84fd0e5a 0x2dc0b581c303ea 0x79403d810d01f2) (w 0xdc32486390c3e 0x10c31780531006 0x2439887350022 0x3032002c0650002)))))))) (q (q (q (q (q (w 0x1e096800703ea 0x832004c0c70d01 0x5ac05581c30016 0x1eec00980a90012) (w 0x1ec02187ef00a6 0x5a004c13f000e 0xf409d81d300ce 0x1e84015879917ca)) (q (w 0x2438087850f3e 0x18bc02987bb03ca 0x2642004c0070086 0xf3c23280530c26) (w 0x1e4c3cb87910182 0x1e5400c80370c92 0x1f22004c0070012 0x1ec2f981b30032))) (q (q (w 0x1ec06580088017 0x46167808a8013 0x4fc05a800b0dbd 0x2436c86dd0db6) (w 0x2602987bb1006 0x1c04b816b0141 0x194002800900f6 0x4fc03940058002)) (q (w 0x14c40181ac8013 0x4e24480048017 0x17ca00bc92f0359 0x5a00cc1b300f6) (w 0x1b2c03d80a102d6 0xa2200bc0531006 0x6e0d9807b01f2 0x5bc0bb813701a9)))) (q (q (q (w 0x200c00581af0066 0x17433f401f80a6 0x1df437d81e5003e 0x436c87910036) (w 0x1da00fc0650026 0x14032801f028e 0x1400080250032 0x5ac07940058026)) (q (w 0x7c002801b0012 0x5a002c0650002 0x403280050036 0x153421781068003) (w 0x19400080db003a 0x1b2c24880ce800b 0x19424480050db2 0x15342e5867e800b))) (q (q (w 0x2606d8065003a 0x300403084250115 0x4e09f86810cde 0x3402987bb0d4a) (w 0x18c02c80a70b96 0x36c00e854d020e 0x16cc0088414802f 0x14c3dd87010056)) (q (w 0x123400b4019827e 0x19400080050012 0x30040088060802f 0x4fc00b87670dde) (w 0x3402987bb0012 0x1534083806300b2 0x406d8005003a 0x74c018400980ca))))) (q (q (w 0x8c262813b097a 0x10c3178a0d0112 0x300409f8061059e 0x1132008c0530f76) (w 0x4fc020800101b6 0x5e03280090db2 0x15c0d380bd0655 0x1bc4a382e5002e)) (q (w 0x14c309848d0dba 0x18415186e1107e 0x1b6409f80050db6 0x4200dc0650012) (w 0x1b54362849714f2 0x19409f8061055e 0x23 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436529818),(1,183),(2,15772467382),(3,139104328958133),(4,126456051458079),(5,26391433527310),(6,43433863667738),(7,76473708756678421285077163),(8,596724881815483406079922462750),(9,487323231641827912905649256461077311520778),(10,2080587783),(11,1080990366620377102),(12,326709956828209172255523977056475930615818),(13,1135033563827585079),(14,428),(19,1657386792527724592),(25,2080555022),(26,1787947744971800582),(27,413),(32,432),(33,420),(36,14362787926),(37,1121523315976626377),(38,416),(39,1687567),(41,424),(42,2072790),(44,2080587798),(45,118201191227415),(48,58830784872486),(50,46),(52,111834272426507666664382483),(54,76473413581726354997870762),(67,12013887643),(71,16980353224),(75,76171182126845787447410730),(81,139104396066994),(87,100067572056210),(100,2515283741154743727621145616498722),(104,1053968768856514614),(108,896306371543924375888534757391),(111,2072765),(115,99740328185363323681062922),(119,16980476124),(120,932356183070220359),(123,139104932462761),(128,103366308298922),(129,139104060088490),(131,157232243359758),(132,139100436144298),(142,1917155),(145,4612194984014454841361),(240,100067639189650),(374,130304208887976),(497,4612194984014454849553),(678,3514655),(741,1288055334031802385),(769,3449191),(777,3481963),(791,3449203),(989,3481959),(995,3547423),(1055,128649773473822),(1129,3416427),(1187,13356005721448725102666),(1291,1288077325875011598),(1341,13824811023),(1445,131944684052510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2491317 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x4436e80d9002d 0x14c309801b0da2 0x1b6c03086e1107e 0x2436c813f000a) (w 0x12b4081400980ca 0x24404381e1015e 0x32403040118146 0x440098018802f)) (q (w 0x19fc03180530f76 0x1642e5800d020e 0x19402087c701b6 0x37c084806c8027) (w 0x4fc00b816b0022 0x1b6436286d50db6 0x400485030026 0x39a004c00500ca))) (q (q (w 0x37c003810102d6 0x1ccc39880d10022 0x1a401a85d1001a 0x18c021862f00b2) (w 0x1b9c02087c7020e 0x19400486cb002a 0x46002800101b6 0x9c17280f10831)) (q (w 0x11944a381a9034e 0xdc30f8735012e 0x13446980430c06 0x15c399873101a2) (w 0x1ca4008848d0e72 0x24365800d020e 0x1406d80410f8e 0x3ba000c0650002)))) (q (q (q (w 0x6cc07b82ed011e 0x5ac007800b0096 0x15406f80070202 0x16032811d0002) (w 0x13c002848b0001 0x424780010926 0x1e2478000800b 0x285c024805b0065)) (q (w 0x19453d801d0a9a 0x19b45a583e28013 0x1b6c37086d10dba 0x24002800700ca) (w 0x424980010916 0x1940918674800f 0x1ce439987350e52 0x1c000848b091e))) (w 0xc0008493000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h80 h87 h95 h96 h97 h109 h111 h112 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u96 (R u80 Z813 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2491317 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1343,(R u34 (R u18 Z2561 18) 34),Z3786⟩,⟨(R u1 Z423 1),(R Z1551 u78 78),Z2800,(R Z3913 u72 72)⟩,⟨(R (R Z745 u16 16) u31 31),(R u34 Z1911 34),(R Z3123 u128 128),Z4009⟩,⟨Z1059,Z2183,Z3500,Z4143⟩⟩,⟨⟨(R u65 Z125 65),Z1397,Z2647,Z3827⟩,⟨Z513,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2880 u55 55),(R Z3934 u76 76)⟩,⟨(R u82 Z901 82),(R Z1983 u55 55),(R (R Z3224 u125 125) u128 128),(R Z4032 u87 87)⟩,⟨(R u82 Z1120 82),Z2226,Z3577,Z4164⟩⟩,⟨⟨(R u1 Z213 1),(R Z1444 u76 76),Z2693,Z3862⟩,⟨(R (R Z561 u76 76) u79 79),Z1792,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3959 u78 78)⟩,⟨Z936,(R u112 Z2045 112),Z3325,Z4057⟩,⟨(R (R Z1231 u72 72) u87 87),(R u109 Z2311 109),Z3635,(R (R Z1231 u72 72) u87 87)⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z3886⟩,⟨Z621,(R u98 Z1839 98),Z3085,(R Z3980 u79 79)⟩,⟨(R u82 Z998 82),(R u34 Z2122 34),Z3432,Z4106⟩,⟨(R Z1285 u121 121),(R u63 Z2399 63),Z3689,(R Z1285 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨(R u65 Z437 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u127 (R u119 Z2834 119) 127),(R (R Z3918 u76 76) u78 78)⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1932 98),Z3191,Z4015⟩,⟨(R Z1072 u87 87),(R Z2195 u59 59),Z3536,Z4149⟩⟩,⟨⟨(R u65 Z129 65),Z1404,Z2655,Z3832⟩,⟨Z519,Z1755,(R Z2884 u55 55),(R Z3939 u76 76)⟩,⟨(R u82 Z907 82),(R u119 Z1990 119),(R Z3229 u128 128),Z4038⟩,⟨Z1141,Z2239,Z3589,Z1141⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1470 u31 31) u61 61),Z2699,Z3873⟩,⟨Z574,Z1799,(R u57 Z2969 57),(R (R Z3963 u79 79) u87 87)⟩,⟨Z963,Z2064,Z3333,Z4061⟩,⟨Z1241,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3644,Z1241⟩⟩,⟨⟨Z318,Z1510,Z2762,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u109 Z663 109),Z1868,(R Z3093 u59 59),Z3984⟩,⟨Z1021,(R u98 Z2145 98),Z3460,Z4110⟩,⟨(R u18 Z1293 18),(R u112 (R u80 Z2474 80) 112),Z3706,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨Z88,Z1370,Z2610,Z3805⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2846 119) 127),(R (R Z3922 u76 76) u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R Z3198 u61 61),(R Z4020 u87 87)⟩,⟨(R u18 Z1081 18),Z2205,Z3542,Z4153⟩⟩,⟨⟨Z158,(R Z1416 u32 32),Z2670,Z3839⟩,⟨Z525,Z1768,(R u119 Z2892 119),(R Z3944 u78 78)⟩,⟨(R u82 Z914 82),Z2015,(R u63 Z3266 63),Z4044⟩,⟨(R (R Z1155 u31 31) u55 55),Z2252,Z3595,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z261,Z1479,Z2719,Z3877⟩,⟨(R Z586 u16 16),(R u34 Z1803 34),Z2991,(R Z3969 u79 79)⟩,⟨Z970,(R u57 Z2080 57),Z3341,Z4081⟩,⟨(R u57 Z1248 57),Z2348,Z3665,(R u57 Z1248 57)⟩⟩,⟨⟨Z366,(R Z1522 u32 32),Z2781,(R Z3899 u72 72)⟩,⟨Z680,(R u109 Z1886 109),Z3111,Z3994⟩,⟨Z1032,(R u98 Z2157 98),Z3465,Z4117⟩,⟨(R u82 Z1316 82),Z2488,Z3722,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1390 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨Z471,(R u98 Z1737 98),Z2870,(R Z3928 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1969,Z3220,(R Z4027 u87 87)⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3564,Z4158⟩⟩,⟨⟨Z194,(R u96 Z1427 96),Z2682,Z3858⟩,⟨Z554,Z1780,(R u57 Z2932 57),(R Z3954 u78 78)⟩,⟨Z924,Z2030,Z3318,Z4049⟩,⟨Z1192,(R u112 Z2261 112),Z3613,Z1192⟩⟩,⟨⟨Z303,(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R Z591 u16 16),(R u98 Z1827 98),(R Z3013 u121 121),(R Z3975 u79 79)⟩,⟨(R u18 Z981 18),(R u109 Z2103 109),Z3397,Z4095⟩,⟨Z1262,(R u112 (R u109 Z2358 109) 112),Z3683,Z1262⟩⟩,⟨⟨(R Z378 u16 16),Z1533,Z2793,(R Z3906 u72 72)⟩,⟨(R Z694 u16 16),(R u109 Z1898 109),(R (R Z3118 u123 123) u128 128),Z4004⟩,⟨Z1044,Z2171,Z3491,Z4122⟩,⟨(R u82 Z1328 82),(R (R Z2539 u97 97) u121 121),Z3763,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1349,(R u98 (R u82 Z2577 82) 98),Z3787⟩,⟨(R u1 Z424 1),(R u96 (R u80 Z1644 80) 96),Z2802,(R Z3914 u72 72)⟩,⟨(R Z746 u16 16),(R u34 Z1916 34),Z3177,Z4010⟩,⟨Z1069,Z2185,Z3517,Z4144⟩⟩,⟨⟨(R u65 Z126 65),Z1398,Z2652,Z3828⟩,⟨Z516,Z1746,(R Z2881 u55 55),(R Z3935 u76 76)⟩,⟨(R u82 Z902 82),(R Z1984 u55 55),(R (R Z3225 u125 125) u128 128),(R Z4033 u87 87)⟩,⟨Z1126,Z2227,Z3578,Z4167⟩⟩,⟨⟨Z218,Z1447,Z2695,Z3864⟩,⟨(R (R Z563 u76 76) u79 79),(R Z1793 u97 97),Z2965,(R Z3960 u78 78)⟩,⟨Z941,(R u112 Z2051 112),Z3327,Z4058⟩,⟨Z1235,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3637,Z1235⟩⟩,⟨⟨Z314,Z1500,Z2753,Z3890⟩,⟨Z624,Z1850,Z3088,(R Z3981 u87 87)⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3434,Z4107⟩,⟨(R Z1286 u121 121),(R u63 Z2401 63),Z3690,(R Z1286 u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1366 u31 31) u59 59),Z2594,Z3800⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2837 119) 127),(R (R Z3919 u76 76) u79 79)⟩,⟨(R Z750 u31 31),(R u98 Z1936 98),Z3192,Z4016⟩,⟨(R Z1075 u87 87),(R Z2196 u59 59),Z3538,Z4150⟩⟩,⟨⟨(R u65 Z130 65),Z1410,Z2656,Z3833⟩,⟨Z521,Z1763,(R u119 Z2888 119),(R (R Z3940 u78 78) u79 79)⟩,⟨(R u82 Z909 82),(R Z2006 u111 111),(R u63 Z3235 63),Z4039⟩,⟨(R (R Z1151 u31 31) u55 55),Z2243,Z3591,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1471 u31 31) u61 61),Z2700,Z3874⟩,⟨Z580,(R u34 Z1800 34),(R u57 Z2971 57),(R Z3964 u79 79)⟩,⟨(R Z964 u87 87),(R u57 Z2067 57),Z3335,Z4063⟩,⟨(R u57 Z1242 57),(R (R u109 Z2327 109) u125 125),Z3651,(R u57 Z1242 57)⟩⟩,⟨⟨Z320,Z1519,Z2767,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u109 Z664 109),(R Z1874 u45 45),(R Z3094 u59 59),Z3986⟩,⟨Z1023,(R u98 Z2148 98),Z3462,Z4112⟩,⟨(R u18 Z1299 18),(R u112 (R u80 Z2476 80) 112),Z3715,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1375,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2849 119) 127),(R Z3923 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R Z3199 u61 61),(R Z4022 u87 87)⟩,⟨(R u18 Z1087 18),Z2211,Z3543,Z4154⟩⟩,⟨⟨Z159,(R u96 Z1421 96),Z2671,Z3841⟩,⟨Z529,Z1770,Z2897,(R Z3945 u78 78)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2018,(R u63 Z3269 63),Z4045⟩,⟨Z1182,(R u112 Z2254 112),Z3596,Z1182⟩⟩,⟨⟨Z262,Z1481,(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨(R Z587 u16 16),(R u34 Z1810 34),Z3003,(R Z3970 u79 79)⟩,⟨(R u18 Z971 18),(R Z2086 u45 45),Z3363,Z4088⟩,⟨(R u57 Z1251 57),Z2349,Z3668,(R u57 Z1251 57)⟩⟩,⟨⟨Z372,(R u96 Z1527 96),Z2787,(R (R Z3900 u72 72) u87 87)⟩,⟨Z681,(R u109 Z1887 109),Z3112,Z3995⟩,⟨Z1037,(R u98 Z2160 98),Z3467,Z4118⟩,⟨(R u82 Z1319 82),(R u57 Z2499 57),Z3724,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1392 u95 95) u123 123),(R u119 Z2627 119),Z3817⟩,⟨Z472,(R u98 Z1739 98),Z2872,(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1971,Z3221,(R Z4028 u87 87)⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3572,Z4160⟩⟩,⟨⟨(R u1 Z207 1),Z1429,Z2690,Z3859⟩,⟨Z558,Z1781,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3955 u78 78)⟩,⟨Z926,(R Z2032 u48 48),Z3319,Z4051⟩,⟨Z1198,(R u112 Z2266 112),Z3620,Z1198⟩⟩,⟨⟨Z307,(R (R Z1496 u95 95) u125 125),(R u119 Z2729 119),Z3883⟩,⟨Z618,(R u98 Z1828 98),(R Z3015 u121 121),(R Z3976 u79 79)⟩,⟨(R u18 Z983 18),(R (R Z2114 u97 97) u121 121),Z3399,Z4099⟩,⟨Z1267,(R u109 Z2363 109),Z3684,Z1267⟩⟩,⟨⟨(R u1 Z417 1),Z1535,Z2794,(R Z3907 u72 72)⟩,⟨(R Z695 u16 16),(R Z1901 u97 97),(R (R Z3119 u123 123) u128 128),Z4005⟩,⟨Z1048,Z2174,Z3493,Z4123⟩,⟨(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3765,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1355,(R u98 (R u82 Z2583 82) 98),Z3789⟩,⟨(R u1 Z426 1),(R u96 (R u80 Z1646 80) 96),Z2804,(R Z3916 u72 72)⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1917 34),Z3188,Z4013⟩,⟨(R Z1070 u87 87),(R Z2191 u59 59),Z3521,Z4145⟩⟩,⟨⟨(R u65 Z127 65),Z1402,Z2653,Z3829⟩,⟨Z517,Z1751,(R Z2882 u55 55),(R Z3936 u76 76)⟩,⟨(R u82 Z903 82),Z1985,(R (R Z3226 u125 125) u128 128),Z4034⟩,⟨Z1130,Z2231,Z3579,Z1130⟩⟩,⟨⟨(R u65 Z231 65),(R Z1468 u31 31),Z2696,Z3866⟩,⟨Z568,(R Z1794 u97 97),(R u57 Z2966 57),(R Z3961 u79 79)⟩,⟨Z951,(R u112 Z2054 112),Z3328,Z4059⟩,⟨Z1236,(R (R u109 Z2324 109) u111 111),Z3639,Z1236⟩⟩,⟨⟨Z315,Z1506,Z2755,Z3891⟩,⟨Z630,Z1852,Z3089,(R Z3982 u87 87)⟩,⟨(R u82 Z1009 82),(R u34 Z2126 34),Z3452,Z4108⟩,⟨Z1288,(R u63 Z2402 63),Z3691,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1367 u31 31) u59 59),Z2598,Z3801⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2840 119) 127),(R Z3920 u76 76)⟩,⟨Z830,(R u98 Z1937 98),Z3193,(R Z4017 u87 87)⟩,⟨Z1076,Z2198,Z3539,Z4151⟩⟩,⟨⟨Z139,Z1414,Z2664,Z3835⟩,⟨Z522,Z1764,(R u119 Z2889 119),(R Z3942 u78 78)⟩,⟨(R u82 Z910 82),Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4042⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2244 u48 48),Z3593,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1473 u31 31) u61 61),Z2707,Z3875⟩,⟨Z581,(R u34 Z1801 34),(R u57 Z2972 57),(R Z3965 u79 79)⟩,⟨(R Z965 u87 87),Z2068,Z3337,Z4064⟩,⟨(R u57 Z1245 57),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3661,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z1520,Z2768,(R (R Z3897 u72 72) u79 79)⟩,⟨(R (R Z665 u78 78) u79 79),(R Z1877 u45 45),(R Z3095 u59 59),Z3991⟩,⟨Z1025,(R u98 Z2151 98),Z3463,Z4113⟩,⟨(R u18 Z1303 18),(R u112 (R u80 Z2479 80) 112),Z3719,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1381,(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R u119 (R Z2855 u87 87) 119),(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,(R Z3200 u61 61),(R Z4023 u87 87)⟩,⟨(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3559,Z4156⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1424,Z2673,Z3849⟩,⟨Z530,Z1777,Z2901,(R Z3949 u78 78)⟩,⟨Z917,Z2021,(R (R Z3290 u32 32) u48 48),Z4046⟩,⟨Z1185,(R u112 Z2255 112),Z3601,Z1185⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1490,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R Z588 u16 16),(R u34 Z1813 34),Z3004,(R Z3973 u79 79)⟩,⟨(R u18 Z972 18),(R u109 Z2091 109),Z3392,Z4091⟩,⟨(R u57 Z1254 57),(R u112 (R u109 Z2356 109) 112),Z3670,(R u57 Z1254 57)⟩⟩,⟨⟨(R Z374 u16 16),(R u96 Z1528 96),Z2788,(R Z3901 u72 72)⟩,⟨(R Z692 u16 16),(R u109 Z1892 109),Z3113,Z3996⟩,⟨Z1038,Z2166,Z3488,Z4119⟩,⟨(R u82 Z1323 82),Z2511,Z3729,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1393 u95 95) u123 123),Z2630,Z3823⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u98 Z1740 98),Z2877,(R Z3932 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1979 u55 55),Z3222,(R Z4029 u87 87)⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3574,Z4161⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1433 96),Z2691,Z3860⟩,⟨(R (R Z559 u76 76) u79 79),Z1789,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3956 u78 78)⟩,⟨Z934,(R u112 Z2039 112),Z3321,Z4053⟩,⟨(R u96 Z1223 96),(R u109 Z2307 109),Z3632,(R u96 Z1223 96)⟩⟩,⟨⟨Z308,(R (R Z1497 u95 95) u125 125),(R u119 Z2730 119),Z3884⟩,⟨Z619,(R u98 Z1836 98),(R Z3016 u121 121),(R Z3977 u79 79)⟩,⟨(R u18 Z985 18),Z2117,Z3403,Z4101⟩,⟨Z1273,(R u112 Z2367 112),Z3686,Z1273⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1539 96),Z2795,(R Z3911 u72 72)⟩,⟨(R Z697 u16 16),Z1905,(R (R Z3120 u123 123) u128 128),Z4006⟩,⟨Z1057,Z2175,Z3495,Z4141⟩,⟨(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3774,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3793⟩,⟨Z429,(R u96 (R u80 Z1649 80) 96),Z2805,(R Z3917 u72 72)⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1922 34),Z3190,Z4014⟩,⟨(R Z1071 u87 87),(R Z2193 u59 59),Z3524,Z4146⟩⟩,⟨⟨(R u65 Z128 65),Z1403,Z2654,Z3830⟩,⟨Z518,Z1752,(R Z2883 u55 55),(R Z3938 u76 76)⟩,⟨(R u82 Z906 82),(R u119 Z1987 119),(R (R Z3227 u125 125) u128 128),Z4036⟩,⟨Z1132,Z2233,Z3582,Z1132⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u31 31) u61 61),Z2697,Z3868⟩,⟨Z573,(R Z1795 u97 97),(R u57 Z2968 57),(R Z3962 u79 79)⟩,⟨Z952,(R Z2060 u72 72),Z3331,Z4060⟩,⟨(R u57 Z1239 57),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3641,(R u57 Z1239 57)⟩⟩,⟨⟨Z317,Z1508,Z2757,Z3892⟩,⟨Z632,Z1855,(R Z3092 u59 59),Z3983⟩,⟨(R u82 Z1011 82),Z2140,Z3458,Z4109⟩,⟨(R u18 Z1290 18),(R u112 Z2472 112),Z3697,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1369,Z2604,Z3803⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2843 119) 127),(R Z3921 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3195,(R Z4018 u87 87)⟩,⟨(R u18 Z1077 18),Z2200,Z3540,Z4152⟩⟩,⟨⟨Z146,(R Z1415 u32 32),Z2665,Z3837⟩,⟨Z524,Z1765,(R u119 Z2891 119),(R (R Z3943 u78 78) u87 87)⟩,⟨(R u82 Z912 82),Z2014,(R u63 Z3265 63),Z4043⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2250 112),Z3594,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z249,Z1478,Z2710,Z3876⟩,⟨Z585,(R u34 Z1802 34),(R u57 Z2975 57),(R Z3967 u79 79)⟩,⟨(R Z966 u87 87),(R u57 Z2074 57),Z3339,Z4079⟩,⟨Z1247,Z2329,Z3663,Z1247⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z1521 u32 32),Z2779,(R Z3898 u72 72)⟩,⟨Z679,(R u109 Z1880 109),(R Z3096 u59 59),Z3993⟩,⟨Z1027,(R u98 Z2154 98),Z3464,Z4116⟩,⟨Z1311,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3721,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨Z460,(R u98 Z1736 98),Z2859,(R Z3926 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,(R Z3201 u61 61),(R Z4026 u87 87)⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),Z3560,Z4157⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u96 Z1425 96),Z2681,Z3854⟩,⟨Z531,Z1779,(R Z2911 u128 128),(R Z3950 u78 78)⟩,⟨Z922,Z2027,Z3317,Z4048⟩,⟨Z1188,Z2257,Z3602,Z1188⟩⟩,⟨⟨Z300,(R Z1494 u95 95),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨(R Z590 u16 16),(R u98 Z1826 98),Z3010,(R Z3974 u79 79)⟩,⟨(R u18 Z974 18),(R u109 Z2097 109),Z3395,Z4093⟩,⟨Z1256,(R u112 (R u109 Z2357 109) 112),Z3680,Z1256⟩⟩,⟨⟨(R Z377 u16 16),(R u96 Z1530 96),Z2789,(R Z3902 u72 72)⟩,⟨(R Z693 u16 16),(R u109 Z1893 109),Z3117,Z4003⟩,⟨Z1039,Z2170,Z3489,Z4120⟩,⟨(R u82 Z1325 82),(R (R Z2538 u97 97) u121 121),Z3756,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1394,(R Z2644 u123 123),Z3826⟩,⟨Z512,(R u98 Z1742 98),Z2879,(R Z3933 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1982 u55 55),Z3223,(R Z4030 u87 87)⟩,⟨(R u82 Z1115 82),Z2223,Z3575,Z4163⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1438 96),Z2692,Z3861⟩,⟨(R (R Z560 u76 76) u79 79),Z1790,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3957 u78 78)⟩,⟨Z935,(R u112 Z2042 112),Z3323,Z4054⟩,⟨(R u96 Z1226 96),(R u109 Z2309 109),Z3633,(R u96 Z1226 96)⟩⟩,⟨⟨Z309,(R Z1498 u125 125),Z2736,Z3885⟩,⟨Z620,(R u98 Z1837 98),Z3071,(R Z3979 u79 79)⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),Z3405,Z4103⟩,⟨(R Z1283 u121 121),(R u112 Z2369 112),Z3688,(R Z1283 u121 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1541 96),Z2799,(R Z3912 u72 72)⟩,⟨Z735,(R u34 Z1906 34),(R (R Z3122 u123 123) u128 128),Z4008⟩,⟨Z1058,Z2177,Z3496,Z4142⟩,⟨Z1341,(R u34 (R u18 Z2560 18) 34),Z3784,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
