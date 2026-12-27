import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577925 : Store4 := (node (node (node (node (node (lf 90119) (lf 1417361) (lf 68727060930637) (lf 10604027934)) (node (lf 87420906365067) (lf 101717040857256) (lf 1056863) (lf 15369453626)) (node (lf 50029859659795) (lf 1679437) (lf 3350935) (lf 138554572243056)) (node (lf 56628003282983) (lf 16980353229) (lf 3473791) (lf 56628003282983))) (node (node (lf 2617368583) (lf 133602945179827) (lf 16175177937) (lf 13825064995)) (node (lf 44532435656719) (lf 68723570860061) (lf 3547567) (lf 15705071722)) (node (lf 85837127663781805736280076) (lf 43435743043599) (lf 3359067) (lf 85837127663781805736280076)) (node (lf 8486322021408760414342) (lf 1876069) (lf 131951059927056) (lf 8486322021408760414342))) (node (node (lf 2885804043) (lf 93091568025198314593337364) (lf 66528306159701) (lf 16912769148)) (node (lf 12013756563) (lf 680003) (lf 3178785) (lf 13825409102)) (node (lf 87421510402190) (lf 14027448465) (lf 3457387) (lf 87421510402190)) (node (lf 58827026554891) (lf 128108608413863) (lf 1875992) (lf 58827026554891))) (node (node (lf 112710479093899) (lf 100617327796375) (lf 1990843) (lf 12214362166)) (node (lf 12282159251) (lf 13893165191) (lf 3277107) (lf 16242221170)) (node (lf 1400995) (lf 14161600663) (lf 3408249) (lf 1400995)) (node (lf 1941677) (lf 131957033566376) (lf 10469810204) (lf 1941677)))) (node (node (node (lf 1138823) (lf 1974417) (lf 130307900154029) (lf 131951999451166)) (node (lf 113810124972175) (lf 1414163272303001642) (lf 8658034801) (lf 133053390143546)) (node (lf 50031738707987) (lf 7315496973) (lf 3227973) (lf 50031738707987)) (node (lf 56628003266567) (lf 6376087631) (lf 85771570872336) (lf 56628003266567))) (node (node (lf 10134610055) (lf 6863008549520194945170) (lf 64329148424243) (lf 1876003)) (node (lf 1204243) (lf 12685107357) (lf 3424537) (lf 16241942642)) (node (lf 990895282651873420) (lf 12322848423038629232654) (lf 3539291) (lf 990895282651873420)) (node (lf 1384615) (lf 958565) (lf 10469212184) (lf 1384615))) (node (node (lf 5033517067) (lf 12416622741) (lf 112434528969722038816768052) (lf 13087653934)) (node (lf 29139004497941) (lf 1728707) (lf 3326245) (lf 15435874394)) (node (lf 87421510402190) (lf 16174948497) (lf 3375473) (lf 87421510402190)) (node (lf 102816082649227) (lf 1044962122311188646) (lf 16241279000) (lf 102816082649227))) (node (node (lf 25839664226315) (lf 100617260679318) (lf 70926889558077) (lf 12214640694)) (node (lf 12282159239) (lf 7047028807) (lf 3408183) (lf 16913309820)) (node (lf 1384611) (lf 12765570287955625001034) (lf 3539321) (lf 1384611)) (node (lf 166029410254862) (lf 1630362445917470762) (lf 131951865233436) (lf 166029410254862)))) (node (node (node (lf 1204363) (lf 63225610018867) (lf 9298240007367613317292) (lf 11677319203)) (node (lf 113811198697611) (lf 12685107379) (lf 3260675) (lf 13826023502)) (node (lf 102815008792731) (lf 14832771277) (lf 3293511) (lf 102815008792731)) (node (lf 127005338443943) (lf 1802448) (lf 100065222246416) (lf 127005338443943))) (node (node (lf 13355901063) (lf 1482805) (lf 1666395090623021106) (lf 15704809578)) (node (lf 3422773267) (lf 12684992669) (lf 3391773) (lf 16913031292)) (node (lf 18144022454287) (lf 114363102445710) (lf 3260771) (lf 18144022454287)) (node (lf 1908905) (lf 2007269) (lf 11677319192) (lf 1908905))) (node (node (lf 11476787339) (lf 1499191) (lf 1693423836756607080) (lf 15369355310)) (node (lf 1237015) (lf 1876173) (lf 3244331) (lf 983130)) (node (lf 18143888220177) (lf 63228026183699) (lf 3482023) (lf 18143888220177)) (node (lf 8633913990596238000266) (lf 66528037642343) (lf 10469269532) (lf 8633913990596238000266))) (node (node (lf 43433863553039) (lf 31339772715033) (lf 14020102025498824900700) (lf 131953610063926)) (node (lf 10330428900450345598996) (lf 58829979639883) (lf 3522871) (lf 15436021862)) (node (lf 1482921) (lf 1810525) (lf 3391869) (lf 1482921)) (node (lf 11745452175) (lf 15772442827) (lf 10603487262) (lf 11745452175)))) (node (node (node (lf 1597587) (lf 63225610002451) (lf 1657395039200706664) (lf 12482723875)) (node (lf 113811198828687) (lf 846779546229620890) (lf 3416479) (lf 1597541)) (node (lf 102815008776331) (lf 14832738445) (lf 3408207) (lf 102815008776331)) (node (lf 127005338427527) (lf 106994141352965631956762658) (lf 9664413712) (lf 127005338427527))) (node (node (lf 40133852274697) (lf 4094107701) (lf 133605898215603) (lf 16241680498)) (node (lf 10403094675) (lf 1548473) (lf 3440927) (lf 126457662455886)) (node (lf 10551960966121102983182) (lf 62127843434513) (lf 3424615) (lf 10551960966121102983182)) (node (lf 58827026571307) (lf 1612345848116297766) (lf 1597464) (lf 58827026571307))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 2072819) (lf 133052584837166)) (node (lf 30238650327059) (lf 56630151012359) (lf 3440943) (lf 15704342629)) (node (lf 352291) (lf 5704933397) (lf 3424627) (lf 352291)) (node (lf 7315365933) (lf 66527500754985) (lf 102265050841116) (lf 7315365933))) (node (node (lf 25840603750407) (lf 66524279021593) (lf 16980484317) (lf 12482797626)) (node (lf 50029859676187) (lf 113813212455051) (lf 3440955) (lf 15704457322)) (node (lf 1876149) (lf 51133398229021) (lf 3359103) (lf 1876149)) (node (lf 1433769) (lf 62129722712141) (lf 102265185058846) (lf 1433769))))) (node (node (node (node (lf 286727) (lf 1974445) (lf 68727060930605) (lf 15369224222)) (node (lf 113809185431691) (lf 1531963) (lf 25636634718) (lf 126456320278586)) (node (lf 32437673615371) (lf 5436448843) (lf 3547567) (lf 16241328242)) (node (lf 56628540153895) (lf 14832738461) (lf 3506559) (lf 56628540153895))) (node (node (lf 4764852231) (lf 102816485367955) (lf 16175145169) (lf 13825761358)) (node (lf 10035389081661512728584) (lf 68723570745373) (lf 3383707) (lf 16107044931)) (node (lf 846763051944411276) (lf 12322848423588720623686) (lf 3391835) (lf 846763051944411276)) (node (lf 1384489) (lf 827491) (lf 133050571571216) (lf 1384489))) (node (node (lf 5033287691) (lf 12416622771) (lf 66528306159669) (lf 100067235512366)) (node (lf 14161240211) (lf 811075) (lf 3178789) (lf 138552290541646)) (node (lf 10671571094) (lf 132505178595473) (lf 3539307) (lf 10671571094)) (node (lf 58827831861259) (lf 127008828350631) (lf 15435874328) (lf 58827831861259))) (node (node (lf 95118293082253) (lf 101167352135846) (lf 1925307) (lf 13087719478)) (node (lf 100615985488007) (lf 15503777927) (lf 3326259) (lf 983141)) (node (lf 1466531) (lf 14094483606) (lf 3424633) (lf 1466531)) (node (lf 1433647) (lf 1925227) (lf 15369207836) (lf 1433647)))) (node (node (node (lf 1204359) (lf 1080959579624636560) (lf 139104396091597) (lf 133051511095326)) (node (lf 113811198713999) (lf 1414163272303001626) (lf 3162371) (lf 12483231802)) (node (lf 50031738707979) (lf 14027432139) (lf 3293509) (lf 50031738707979)) (node (lf 88859811084653856798556166) (lf 6376087583) (lf 86871082516496) (lf 88859811084653856798556166))) (node (node (lf 11208351879) (lf 8929061901273753084066) (lf 1666395641519816786) (lf 15435874339)) (node (lf 3422724115) (lf 16980091067) (lf 3490073) (lf 983107)) (node (lf 990895282651824268) (lf 114363102478534) (lf 3318163) (lf 990895282651824268)) (node (lf 12416524455) (lf 1876195) (lf 10603446296) (lf 12416524455))) (node (node (lf 9597722763) (lf 16443187381) (lf 134706416615604) (lf 113261375242286)) (node (lf 46731190542357) (lf 1859779) (lf 3162407) (lf 15704342618)) (node (lf 18144022470681) (lf 1080978823360118928) (lf 3408241) (lf 18144022470681)) (node (lf 129204361715851) (lf 127558852591782) (lf 983064) (lf 129204361715851))) (node (node (lf 43431850270727) (lf 1515577) (lf 68727329366109) (lf 15369420854)) (node (lf 819742003734659206) (lf 7047094345) (lf 3424567) (lf 128658296356966)) (node (lf 1417379) (lf 12765570287955625000986) (lf 3187075) (lf 1417379)) (node (lf 166029410222094) (lf 1630362445917274154) (lf 133051376877596) (lf 166029410222094)))) (node (node (node (lf 1335435) (lf 63225878454323) (lf 1974385) (lf 11678277678)) (node (lf 96217938911367) (lf 12685107371) (lf 3293443) (lf 737347)) (node (lf 102814874558611) (lf 15906513101) (lf 3342663) (lf 102814874558611)) (node (lf 127005875314855) (lf 1859683) (lf 102264245534736) (lf 127005875314855))) (node (node (lf 13356032135) (lf 3825639475) (lf 16309313747) (lf 16107044899)) (node (lf 5570256915) (lf 16980091053) (lf 3490077) (lf 13825163342)) (node (lf 18144022421519) (lf 113813011087502) (lf 3309923) (lf 18144022421519)) (node (lf 15637881001) (lf 1892455) (lf 12214255640) (lf 15637881001))) (node (node (lf 13624270987) (lf 31339772698647) (lf 13872528070710125199416) (lf 126455514972206)) (node (lf 30238247673875) (lf 15302492354) (lf 3309867) (lf 16912449626)) (node (lf 1297054836638056464) (lf 16309182611) (lf 3539313) (lf 1297054836638056464)) (node (lf 8633913991695749628042) (lf 62129454243913) (lf 10940022812) (lf 8633913991695749628042))) (node (node (lf 25840603750411) (lf 66524279136297) (lf 14020102025498824900668) (lf 133053121708086)) (node (lf 10330428900450345598984) (lf 50033081278475) (lf 3211577) (lf 138553901154406)) (node (lf 1876137) (lf 68725718605909) (lf 3416479) (lf 1876137)) (node (lf 11745419407) (lf 1062978719843958954) (lf 10940039198) (lf 11745419407)))) (node (node (node (lf 873787397950750854) (lf 92484965266054652776169490) (lf 1657395039200706640) (lf 12483584058)) (node (lf 6420178585566483398790) (lf 1548349) (lf 3449251) (lf 1876163)) (node (lf 837755303000948874) (lf 15906480269) (lf 3457359) (lf 837755303000948874)) (node (lf 127005875298439) (lf 8634112179769926238370) (lf 15369109520) (lf 127005875298439))) (node (node (lf 11275411590) (lf 7852204085) (lf 1099011914909499570) (lf 983075)) (node (lf 12013707411) (lf 1540280) (lf 3473695) (lf 128656685744206)) (node (lf 10551960966121102950414) (lf 14027448525) (lf 3457383) (lf 10551960966121102950414)) (node (lf 58827831877675) (lf 1612345848116068390) (lf 13825064984) (lf 58827831877675))) (node (node (lf 15944059559947) (lf 1396146124410372118) (lf 2072811) (lf 11677925422)) (node (lf 30238650327047) (lf 12027628456416746422278) (lf 3457327) (lf 15705350250)) (node (lf 417827) (lf 1728711) (lf 3342709) (lf 417827)) (node (lf 1417387) (lf 66528037642313) (lf 13087506460) (lf 1417387))) (node (node (lf 43432789794823) (lf 11511025036863824265240) (lf 16980484285) (lf 13087752250)) (node (lf 50029725442067) (lf 129206375243915) (lf 3473723) (lf 138554169589866)) (node (lf 1026919682631073954) (lf 68725718605853) (lf 3383707) (lf 1026919682631073954)) (node (lf 1433745) (lf 62129722712109) (lf 13087522846) (lf 1433745))))) (node (node (node (node (lf 548871) (lf 1384593) (lf 110016382146554406048989228) (lf 126454441230366)) (node (lf 87420906365063) (lf 33539064422427) (lf 8658067577) (lf 128655343566906)) (node (lf 50029859659787) (lf 7315497035) (lf 3178821) (lf 138554706460786)) (node (lf 30239724199943) (lf 16980353181) (lf 3539327) (lf 30239724199943))) (node (node (lf 4764917767) (lf 102816619585683) (lf 132506990739664) (lf 737315)) (node (lf 14026940559) (lf 12685107381) (lf 3375377) (lf 16107724912)) (node (lf 990878240020267148) (lf 12322848423588720623630) (lf 3473755) (lf 990878240020267148)) (node (lf 3825541159) (lf 860261) (lf 9664659472) (lf 3825541159))) (node (node (lf 2885902347) (lf 12685058227) (lf 68727597867093) (lf 102266258800686)) (node (lf 14161436819) (lf 1630403) (lf 3195173) (lf 827482)) (node (lf 10671571086) (lf 16174948557) (lf 3260781) (lf 10671571086)) (node (lf 90067113590792198824411146) (lf 127558852821190) (lf 15704342552) (lf 90067113590792198824411146))) (node (node (lf 918828891648401546) (lf 101167352135830) (lf 138554707361978) (lf 113261912113206)) (node (lf 10671546503) (lf 1035941177349128326) (lf 3506485) (lf 1876088)) (node (lf 1859747) (lf 51133398278171) (lf 3449251) (lf 1859747)) (node (lf 25841409253391) (lf 59930564976683) (lf 126454307012636) (lf 25841409253391)))) (node (node (node (lf 1335431) (lf 1466419) (lf 8855504637150434525356) (lf 10604183582)) (node (lf 96217938911371) (lf 1414163272302936090) (lf 3187075) (lf 138550948364346)) (node (lf 87421711769747) (lf 14832738507) (lf 3342661) (lf 87421711769747)) (node (lf 88859811120682653817520134) (lf 6375989279) (lf 9663963152) (lf 88859811120682653817520134))) (node (node (lf 13355835527) (lf 8929043885775664726162) (lf 1666395641519816754) (lf 15436374118)) (node (lf 3422740499) (lf 12685058205) (lf 3522841) (lf 1597560)) (node (lf 1302559) (lf 936862535504150670) (lf 3514795) (lf 1302559)) (node (lf 15637749927) (lf 1908965) (lf 286744) (lf 15637749927))) (node (node (lf 10403029131) (lf 12685058197) (lf 138554908639412) (lf 11677679662)) (node (lf 99516339626131) (lf 11953940565911115726914) (lf 3326247) (lf 16107044954)) (node (lf 18144022470673) (lf 1728595) (lf 3441009) (lf 18144022470673)) (node (lf 6862972516324592599178) (lf 127008761233574) (lf 16912449560) (lf 6862972516324592599178))) (node (node (lf 25840603766799) (lf 31339772813337) (lf 68727329366077) (lf 126456051843126)) (node (lf 31338296188951) (lf 1663051) (lf 3473719) (lf 131956831289446)) (node (lf 1482915) (lf 12765570287955624935450) (lf 3219847) (lf 1482915)) (node (lf 1360112928808026126) (lf 1630361895557480490) (lf 10469965852) (lf 1360112928808026126)))) (node (node (node (lf 1597579) (lf 32439284424723) (lf 62129722695761) (lf 12214255651)) (node (lf 113810124955783) (lf 12550824091) (lf 3326211) (lf 1597530)) (node (lf 102814874558603) (lf 14027432077) (lf 3342667) (lf 102814874558603)) (node (lf 100617059360903) (lf 63229100089443) (lf 13087408144) (lf 100617059360903))) (node (node (lf 7305658333200028598407) (lf 4094074931) (lf 16309313715) (lf 16107462768)) (node (lf 5570453523) (lf 16980091037) (lf 3522845) (lf 13825253454)) (node (lf 17044242358287) (lf 1712209) (lf 3342691) (lf 17044242358287)) (node (lf 1400875) (lf 57731273482279) (lf 12482723864) (lf 1400875))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 1693423836756607032) (lf 128654538260526)) (node (lf 30238650343447) (lf 1630279) (lf 3359023) (lf 15435874405)) (node (lf 1335331) (lf 133055068520594) (lf 3359091) (lf 1335331)) (node (lf 4094009387) (lf 62129454243881) (lf 95667980976156) (lf 4094009387))) (node (node (lf 43432789794827) (lf 66524279136281) (lf 14020102025498824769596) (lf 12214796342)) (node (lf 1269787) (lf 99740291179273090748661770) (lf 3359035) (lf 131957099724906)) (node (lf 1482925) (lf 51133398294557) (lf 3441021) (lf 1482925)) (node (lf 96218677297294) (lf 1941613) (lf 95668115193886) (lf 96218677297294)))) (node (node (node (lf 1105927) (lf 92487031301390908245950482) (lf 1657395039200673872) (lf 1597475)) (node (lf 7600842263877932630150) (lf 68723570860085) (lf 3482023) (lf 15436636262)) (node (lf 1286173) (lf 1695823) (lf 3490127) (lf 1286173)) (node (lf 6715398561535624495238) (lf 8929260084949279064226) (lf 126453501706256) (lf 6715398561535624495238))) (node (node (lf 11275468937) (lf 7852236853) (lf 2007157) (lf 1335416)) (node (lf 10403111059) (lf 581699) (lf 3490079) (lf 131955220676686)) (node (lf 10551960965571011592206) (lf 132505178595533) (lf 3359083) (lf 10551960965571011592206)) (node (lf 32438747488267) (lf 1612345298024710182) (lf 737304) (lf 32438747488267))) (node (node (lf 24740957921293) (lf 101717107957911) (lf 2072763) (lf 138550143057966)) (node (lf 100615985488019) (lf 12027736542807803314182) (lf 3506479) (lf 16108003440)) (node (lf 811043) (lf 1728663) (lf 3252619) (lf 811043)) (node (lf 1548461) (lf 66528037642281) (lf 113260167282716) (lf 1548461))) (node (node (lf 43433863536647) (lf 12416639157) (lf 139104664395965) (lf 113262180548666)) (node (lf 50031738724379) (lf 129206509461643) (lf 3506491) (lf 133057014022256)) (node (lf 1368103) (lf 68725718556701) (lf 3408255) (lf 1368103)) (node (lf 1974447) (lf 68726792478797) (lf 113260301500446) (lf 1974447))))) (node (node (node (node (lf 9518817198302440800262) (lf 1974441) (lf 132507057873101) (lf 128653464518686)) (node (lf 96217938927759) (lf 32439015923739) (lf 8658067569) (lf 131953878499386)) (node (lf 50031738740763) (lf 7315628109) (lf 3195205) (lf 16912449656)) (node (lf 56628540203047) (lf 138553297830044) (lf 9663873040) (lf 56628540203047))) (node (node (lf 4765048839) (lf 133602945163411) (lf 1990771) (lf 1335386)) (node (lf 936828446616682632) (lf 12685107373) (lf 3408153) (lf 16241279043)) (node (lf 990895282651873428) (lf 12322848423588720590862) (lf 3490139) (lf 990895282651873428)) (node (lf 7046897705) (lf 893029) (lf 138548129792016) (lf 7046897705))) (node (node (lf 5033385995) (lf 12685090997) (lf 68727597867061) (lf 11677491246)) (node (lf 15944596496403) (lf 1663171) (lf 3309861) (lf 1876058)) (node (lf 10671538318) (lf 14027432081) (lf 3285391) (lf 10671538318)) (node (lf 129204361732267) (lf 127558852821158) (lf 16107044888) (lf 129204361732267))) (node (node (lf 1171471) (lf 101167352037526) (lf 2072701) (lf 12214550582)) (node (lf 12282224791) (lf 5436416071) (lf 3359031) (lf 16912449637)) (node (lf 10773348927599370633250) (lf 50033349713947) (lf 3473785) (lf 10773348927599370633250)) (node (lf 166029410254886) (lf 1630362445917470794) (lf 128653330300956) (lf 166029410254886)))) (node (node (node (lf 1597575) (lf 32439284441139) (lf 9298226494919463764140) (lf 138549069316126)) (node (lf 113810124955787) (lf 1414162721943142426) (lf 3195139) (lf 13825065027)) (node (lf 87421711769739) (lf 15906480331) (lf 3211591) (lf 87421711769739)) (node (lf 100617059377319) (lf 1810641) (lf 10939924496) (lf 100617059377319))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 1666395641519685682) (lf 15704342563)) (node (lf 5570224147) (lf 16980091061) (lf 3375389) (lf 16912449603)) (node (lf 18144022454295) (lf 114363102478478) (lf 3162467) (lf 18144022454295)) (node (lf 1515689) (lf 1941733) (lf 1335320) (lf 1515689))) (node (node (lf 10403045515) (lf 16443220149) (lf 66528306077753) (lf 11677769774)) (node (lf 12080816274) (lf 1679555) (lf 3162411) (lf 16241279066)) (node (lf 18144022437905) (lf 63228026200147) (lf 3457393) (lf 18144022437905)) (node (lf 8633859947400709554314) (lf 1908841) (lf 86871887822876) (lf 8633859947400709554314))) (node (node (lf 43432789811215) (lf 66524279136309) (lf 68726792364093) (lf 128655075131446)) (node (lf 31337759301641) (lf 50033081294923) (lf 3506487) (lf 133056342933606)) (node (lf 1417385) (lf 12765570287405265141786) (lf 3375485) (lf 1417385)) (node (lf 11745452199) (lf 15906726115) (lf 138548935098396) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 63225878470707) (lf 13577380161132188991568) (lf 12215148598)) (node (lf 113811198697607) (lf 12550758555) (lf 3350935) (lf 1876035)) (node (lf 102815008776339) (lf 15906611405) (lf 3359055) (lf 102815008776339)) (node (lf 127005875364007) (lf 106993846205060452603936802) (lf 113259361976336) (lf 127005875364007))) (node (node (lf 13745036271623) (lf 7852171315) (lf 16309182643) (lf 16241279011)) (node (lf 10134659219) (lf 9298010295745849426076) (lf 3408159) (lf 15369617486)) (node (lf 10551960966121102983190) (lf 62127843434573) (lf 3359079) (lf 10551960966121102983190)) (node (lf 32438747504683) (lf 1612345848116297798) (lf 548888) (lf 32438747504683))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 1693423836756508728) (lf 131953073193006)) (node (lf 30238247673863) (lf 56630151028807) (lf 3408175) (lf 15436914790)) (node (lf 319523) (lf 6241820755) (lf 3391859) (lf 319523)) (node (lf 7315234859) (lf 66527500755017) (lf 100066027552796) (lf 7315234859))) (node (node (lf 43433863536651) (lf 66524279119897) (lf 14020102025498287898684) (lf 138550679928886)) (node (lf 32437673631771) (lf 129206509478091) (lf 3391803) (lf 133056611369066)) (node (lf 1876141) (lf 68725718605901) (lf 3539325) (lf 1876141)) (node (lf 1433773) (lf 68727060930667) (lf 100066161770526) (lf 1433773)))) (node (node (node (lf 1543626759) (lf 102816619602099) (lf 16175177961) (lf 1597603)) (node (lf 1187857) (lf 68723570860077) (lf 3514795) (lf 15704342595)) (node (lf 85837127663781805736280084) (lf 44535523106831) (lf 3539279) (lf 85837127663781805736280084)) (node (lf 8486285992611741450374) (lf 8929278099347788546210) (lf 128652524994576) (lf 8486285992611741450374))) (node (node (lf 1138699) (lf 7852171285) (lf 68727597867123) (lf 16912449571)) (node (lf 12013723795) (lf 614467) (lf 3522847) (lf 133054732320846)) (node (lf 87421577519247) (lf 16174948559) (lf 3391851) (lf 87421577519247)) (node (lf 58827831894059) (lf 128108608643271) (lf 827416) (lf 58827831894059))) (node (node (lf 86321394720907) (lf 101717107859607) (lf 1990891) (lf 102266795671606)) (node (lf 10671546515) (lf 15503843527) (lf 3522863) (lf 16241279077)) (node (lf 1368227) (lf 1630359) (lf 3375481) (lf 1368227)) (node (lf 1417357) (lf 128108541542568) (lf 10469720092) (lf 1417357))) (node (node (lf 43433863667727) (lf 12416639145) (lf 1139544861982818492) (lf 12482986042)) (node (lf 32437673615379) (lf 1053954476615417994) (lf 3522875) (lf 16107110512)) (node (lf 30239724216359) (lf 68725718491165) (lf 3441023) (lf 30239724216359)) (node (lf 16174669969) (lf 68726792478765) (lf 10603937822) (lf 16174669969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14da384c06d03d1 0x15942b145378af6 0x158c2b2854c8e17 0x13562bd84d48ac7) (w 0x120a386c3d108a1 0x157a387c4a30af2 0x15ec2bc47118af6 0x1c5629b855e8e27)) (q (w 0x131a38bc57b09e9 0xb340b3850b0a56 0x14ee24e853a8e33 0x6ac132471b877a) (w 0x1c4e389855e8e3b 0x1c44273471f8906 0x1c860d683e08e23 0xcc4391c30b05a5))) (q (q (w 0x1c9e2bd85488e4b 0x128425f45798af2 0x1ca60c381e6897f 0x120a395c4d50a91) (w 0x12f424f872d8b06 0x136c2a884ba8e5f 0x1cce08381388e63 0x7a2392c7250665)) (q (w 0x17d42fc8735837e 0x1ce617c832a8e6f 0x11ca39dc24b0899 0x1cf62428447053a) (w 0x106239fc3dd0831 0xfdc1e884570ac6 0x4e23a1c4850e83 0x90c11447458e62)))) (q (q (q (w 0x1d2619f84248e8f 0x5123a5c197078d 0x154428d474d8132 0x14723a7c5810a37) (w 0x1d4626e851d8a5a 0x14823a9c49b09d5 0x127c27e45218af6 0x1d5e2b984f68eab)) (q (w 0x1d542934759896e 0x1a54313801a8eab 0x1d6e290856e8c4f 0x1d7632086b10035) (w 0x186e33d861b0035 0xada3afc10d021e 0x1d8e15d876183ba 0xcaa3b2c4970a19))) (q (q (w 0x15fc241476785be 0xb4a24dc49b0aff 0x127426d47698702 0x135626a856e8ed7) (w 0x139a3b6c33b05a5 0x1d4c25c44e78af6 0x198c30b801a8edf 0x136c2a885808ee3)) (q (w 0x1dce0f584db8906 0x7ac26fc4a109bd 0x1dde2b985708eeb 0x5123bcc49f0979) (w 0x5ea3bdc119011e 0x190432e877d83ee 0x1dec00d477f8dd2 0x185e33186170cca))))) (q (q (q (q (w 0x12f40f5849f09b9 0x1dfc0fc865c893f 0x1e0628282cc8eff 0x1906374864102f5) (w 0x125e0b384970991 0x1df2264c08d0289 0x58c134477d83f2 0x45c313478382be)) (q (w 0xb241b147858232 0x2640a44787858a 0x1e2e3ab84e88f13 0x148a3c6c57b0a2d) (w 0x1214307478f8ae6 0x1e4e16f83308f23 0xe423cac51b0975 0x26419d832f061a))) (q (q (w 0x57c0b182628f2f 0xcac029809a8f33 0xc34169479b8662 0x1e7e195879d858e) (w 0x91413147a18722 0x1e9619d87a08f47 0x1e640cb87a30ef9 0x192c1c685f48efb)) (q (w 0xb1416583cc8f33 0x18341c586d08f47 0x1ea61e883ba8f4f 0x184e30986490035) (w 0x1e0e3c387830035 0x188e34886230035 0x4ea3d5c3950c0d 0xfca3d6c1eb0e62)))) (q (q (q (w 0x71e17b81c70812 0x160a0cfc15f033d 0x4ea204c4bd0a5a 0x12742a744bd8e5e) (w 0xebc18984108a9f 0x14f62bd853c8b07 0x158e20b856308ad 0x1ebe15081bf0519)) (q (w 0x1ec60b781750501 0x15522acc5650ab1 0x61c36445558af6 0x157c22b457b8cce) (w 0x1ed61d7840e8f67 0x12041fb83d10ac5 0x1ede3bb85608ac7 0x122a3dcc45308e2))) (q (q (w 0x1c26187bb8ad6 0x6e40e087bd82ce 0x1f0622084548f7f 0x155a3e1c43f0c19) (w 0x1f0c30745578ae6 0x123424580068f87 0x96438884568917 0x1f160ed81d0891b)) (q (w 0x13dc3e3c57309ad 0x1a2c0df865a8f93 0x1f3610b828e8f97 0xef2250c4a109fd) (w 0xeac1ce44ff830e 0x1c5c2b7439d82ca 0x1f4604a81468f9f 0x145a3e9c3d108ad)))))) (q (q (q (q (q (w 0x85c21845178e4e 0x15402881448e4f 0x1e2e3c582888fab 0x13ec3ebc5510a81) (w 0x1f6e0df83ea8fb3 0xfa23eec5730a7d 0x10323ecc28d0fb2 0x128414444218842)) (q (w 0x1cae39581e88fbf 0x95229fc7c70a7d 0x10fc36147c7830e 0x25404c86128fc3) (w 0x1f4e24087d28fc7 0x11da3f2c17d04b1 0xfdc20d47e787ee 0x14e62b285388fd3))) (q (q (w 0xcca38ec71d033d 0xcc1b147eb85be 0x26419747ed805e 0x10940d883de8fdf) (w 0x1fce17083628fe3 0xee23fac20d04d1 0xed41f447158e2a 0x135c2a0841903ce)) (q (w 0x128c24c849d0a92 0xa3427a84f709f6 0x6fc24082a107ee 0x12763ba85688933) (w 0xfaa251c0c30285 0x135423b44f58fae 0x12040df83f703d2 0x13de0f0858289ab)))) (q (q (q (w 0xcaa2c1c0990665 0x12743e947f7867e 0x6b40ce449d830e 0x127434e87a3078a) (w 0x198c2dc86ad04ea 0xb1430f878701ce 0x5400c86130596 0x1a941998067001e)) (q (w 0x127616285830fee 0x9a23e9c1ab033d 0x16bc00d471d8e3a 0xb1c24e45af8b72) (w 0x1adc1c486c6893b 0x5c40ba820a8ff3 0x81401d80a68ff7 0x1412053c0810077))) (q (q (w 0x141616680070f76 0x32c0638039006e 0xe60a880f101e6 0x1d1c11482450575) (w 0x83c10a87bc81e3 0x11f4127844c81e7 0x1b041c486d088fb 0x5a60b4801a8f77)) (q (w 0x1ff631383890c45 0x1ffe15d81af0501 0x1992400c0810289 0x16f2401c6670712) (w 0x51a402c5bb0712 0x20260a28807817a 0xe6a405c1dd0575 0x23c0a3439b8756))))) (q (q (q (q (w 0x203e0368590901b 0xf0c1ce48118c86 0x20562b984b69027 0x115240bc3470721) (w 0x10fc389c4830e26 0xda43c7857c9033 0xbcc28243698906 0x1dbc09d42ef85de)) (q (w 0xc5c20742f384ae 0x206e1fb83e6881f 0x148a40ec107026d 0x41c1b6881d102a) (w 0x20561a282d28a47 0x207e17880f906d9 0x103e21281e1081d 0x14962a085510a49))) (q (q (w 0x1c8c169831307e5 0x154607b81368a83 0x20862c3814d0b51 0x7d2411c2df06c5) (w 0xac3cd48258352 0x102409c479b8662 0x140428a44098906 0xbd600382f5092a)) (q (w 0x126e12b849b09d5 0x95a275c72f026d 0x6a40cf45158ede 0x209e15a82ba8edf) (w 0xaea414c57d0905 0x15cc2be482b8552 0x20b6241857d8ae2 0x1434166482f88e2)))) (q (q (q (w 0x20c62b784728a1b 0x20ce241857d08ed 0xa3c41ac4a10b09 0x1f3c23b48378906) (w 0x13c628184f09073 0xcaa419c2a11065 0xcca41dc32f005a 0x20f63f982e10052)) (q (w 0x15f6241857d08e5 0x20ea41fc2a10515 0x15c423b4841867e 0x13c412d45718ae6) (w 0x1c7e38f870c9087 0x98c132802f033d 0x211e18b8390908b 0xeda2bcc5790905))) (q (q (w 0x9fc131484987a2 0x142628482cc9097 0x1c861e287210799 0x1972426c107051d) (w 0xcd41c8484f88b2 0x214e083836c90a3 0x1332285c50b0599 0x149a266c2cd0eca)) (q (w 0x20d424145278a5a 0x194c38f86568ecb 0x1d963b2828a906b 0x21560a1804f028d) (w 0x120a42bc06f0979 0x1bc09c474f8e9e 0xe76165839c90b3 0xe6a409c2c51025))))))) (q (q (q (q (q (q (w 0x58c117439b82ca 0x6760af819c845f 0x8b21cfc165073d 0xb241aa422d82c6) (w 0x7360b081cc86ab 0x73a0e8c16103a1 0x57c0d041cf82c2 0xb9616282e48343)) (q (w 0x8a2115c1630455 0xec439d422982c6 0x11361d8844c8e77 0xbfa0e9c16103a5) (w 0xebc20642ff858e 0x1c8e1638722881b 0x10421f0c3ad07c1 0xeb41ef4411875e))) (q (q (w 0x1d1e0b1874687bf 0x112a3f1c08f0fc5 0x5843e2444b8762 0x1c36244870c8f8b) (w 0x112216ec2bd05b9 0x56c10e44498752 0x86e0ad821a843b 0x712202c3a70809)) (q (w 0x55c0c641c582b2 0x62e0ab818a831b 0xe6216dc2bd05b5 0x5741cb439982ba) (w 0x10861d78420872f 0x1cfa40ec38b1039 0x58c078473f8912 0x1df615c877c81e3)))) (q (q (q (w 0xb4a17ac2bf05e9 0x5643df485b8f0e 0xbbe15f82ee8f7f 0x1a42ec14f1039) (w 0x125400344938926 0x123e2478006892b 0x59a003c491000d 0x13140b344918986)) (q (w 0x59e26381668987 0xb32120c4e50481 0x161424142cd8a0e 0x120e2c08482898b) (w 0x12a2258c5730961 0x14b425544a98aca 0x12ce29684b28957 0x12d2256c5030959))) (q (q (w 0x15ac29744b58a06 0x132e2b584ca898f 0x123a267c56b099d 0x15b4261448f8ada) (w 0xb362b682cc8987 0x14c2272c55d0a11 0x151c2a245038a8e 0x1e2a380068a0f)) (q (w 0x124a284c52b0a21 0x14ac28544938a56 0x138e28084e28a17 0x6a24ac5010929) (w 0x5b400d415f82be 0x5960b2801a82db 0x6a0aac1550035 0x58c00d416182c2))))) (q (q (q (q (w 0x5ae0b5801a82c7 0x6a280c5f30035 0x18e400d45118c5a 0x14b631a801a8a57) (w 0x6a297c5d30035 0x18c400d45318c7a 0x6e2c7801a8a8b 0x5ea006c00d02f5)) (q (w 0x5c0bd40138026 0x5ee30f817a802f 0xe5a1ccc2c30731 0xe8c1cc43978586) (w 0xe5e1d183968733 0xe7a2a3c2cb0735 0xec423e439f8756 0x596165816488fb))) (q (q (w 0x5ea0aac61d02a9 0xc4c210417b8d36 0x14062fd85008843 0x14aa288c69d0a21) (w 0x1a94296452b8d52 0x14be2ed852e8a5b 0x1512298c6ad0a61 0x165400d45458d42)) (q (w 0x148e1c585228037 0xcaa2aec2d10f49 0xfdc427456585aa 0x117c32a83d1082e) (w 0x15b60f087b48ad7 0x3f441f45738fe2 0x97612e87468b03 0x1616324865105a5)))) (q (q (q (w 0x163e009800d02c5 0xcd41a2856b0cad 0x17541c183910ad7 0x20a42a787570b02) (w 0x3043f145d38906 0x1e841af81470286 0xe2c32585f50676 0x83432885d30712)) (q (w 0x1164230865d0c8a 0x1614324839b0876 0xe6e329845f0c9a 0xe0c1b580fd0ba9) (w 0x149c2b5839106e2 0x196c241872d0a9e 0xd6c198456b869a 0xd4c2fa833b0fc6))) (q (q (w 0x15ac1c4838b0c96 0x196c1cd84610c8a 0xe6e32685850ca6 0xda22b5c78f1051) (w 0x1214427436985e2 0xe6e1cd85d38cb6 0x17ce1eb83d90e31 0x113439d824f0575)) (q (w 0xcb21cdc39b08b2 0x15e420d461f85aa 0x18c620587f08c5b 0xca431ac7950271) (w 0x19c07a81448c73 0x1a6e02982fe8c7b 0x10923cac3310656 0x1f5c24147a58ada)))))) (q (q (q (q (q (w 0x1ed632a86571036 0x3f423b875b06d9 0x1c8241fc2a106f6 0x14741c9832305aa) (w 0x1ed6328872d0f6a 0x43c0a2804b0249 0x207e1bd881e909f 0x4a405b824d019d)) (q (w 0xc9205bc143024a 0xe0c40b41258e9e 0x1d3e02881ce849b 0xbb417887670c95) (w 0x5c006861290bf 0x18d419246138026 0x2186005811a8c6b 0x51c0a18855013a))) (q (q (w 0x1bc19c863490c7 0x21961c083908c6b 0xe6c22f885f0ca9 0xdb242fc5850622) (w 0xdc442f88678ad6 0x19141c185d501fa 0x1ed22eac58508c2 0xd1419d864b05e2)) (q (w 0x19542c2839b066a 0xe4422c865d08be 0xfdc41f45d58baa 0x18b61fb862c8c8b) (w 0xd8a2eac5d50c99 0x1f8c06f87b586a6 0x17d419d82df0662 0x19341c4838b0c96)))) (q (q (q (w 0x217e17183628fc7 0xe6c2c287e30ba9 0x1756242865a8737 0xaea1cdc5d30735) (w 0x153c20e45d384d6 0x1604214836a8fc7 0x2140a3486988ea 0x3be07780a290d7)) (q (w 0x21b620184010e31 0x82a437c44f0839 0x115a438c2bb03ba 0x11442a4855f10de) (w 0xa6c15d486f8abe 0x15e62bc841690e7 0x21a220bc3f7082d 0xdaa434c37b01fa))) (q (q (w 0x33a43ac0f906f6 0xd8a05cc1290172 0xb41b1412985aa 0x9ac439847490ef) (w 0x10fc41488190eee 0x100c38c487986e2 0xa6c23a847306e6 0x9e413b83db0576)) (q (w 0x2064437877704d6 0xd1432b88290e1e 0x16c443c8391066a 0x1844323864f087e) (w 0x196432d85850602 0xf4443742798736 0xc8c16a87210ca6 0x195c396870f0a3a))))) (q (q (q (q (w 0xe7c19a834505e2 0x192422d83910caa 0xe041cd865b0ca2 0x192c13c865d0b0a) (w 0x194430942798c9a 0x8c16e4611855e 0x21e61c984308c27 0xc8a43dc3f708e1)) (q (w 0x217a309c3250c26 0x10fc43d485f81d2 0x93e127844c90fb 0x8b243fc0d106c5) (w 0x3041324881848a 0x221640a83909107 0x120a13cc31d04f1 0x672443c3d10fc6))) (q (q (w 0x22261e383c50066 0x9a41338243045d 0x38e071819b1117 0x1092446c31105a5) (w 0x133c0e2488f880e 0x156421544cf8922 0xf3c1dd48918afe 0x225607a84ea9127)) (q (w 0x4da447c815111d 0xa84434489781aa 0x226616f83c490d3 0x226e06f810d0285) (w 0x208a44ec29b0ba5 0x10fc23a489f81c2 0x228e1a683629143 0x1842166c2cd0a1d)))) (q (q (q (w 0x60c1dc46118566 0xb541db43d987b2 0x229e015819c914b 0xf4438785490831) (w 0x22ae18784249153 0xb4a456c2f70655 0x1a6c19848af867a 0x51234dc2df0ece)) (q (w 0x22ce19988b180ae 0x1e922b6c30f0ad9 0x15b43f848ab9156 0x86e270821a8adb) (w 0x208a175c2eb076d 0x67205ec0c3017a 0x10fc41a48b58352 0x22de3b68390906b))) (q (q (w 0x192432882790c96 0x22ee06e81429173 0x161645c83830b09 0xb7c32d87f11069) (w 0x194413c864b0eda 0xe1c2ae83170c92 0x9e4325876d0722 0x161432e86490ca2)) (q (w 0x1d563aa828c8b0b 0xe6e2c2839b0cb1 0xe6c2c2c7690721 0x192c32486510eda) (w 0x19c196427984f2 0x20d610682628737 0x9e2308c6110575 0xbca2eac65d0baa)))))))) (q (q (q (q (q (q (q (w 0x122432d42f381aa 0x161213cc2790cae 0x17562ea86510c92 0x175432886491029) (w 0x1284146427984f2 0xb4c18b84248bab 0x22e60d883e08c93 0x21b245ec089028d)) (q (w 0x1dc245fc447088a 0xa8423b48c1821a 0x231617087249187 0x231e1ed83dd10d9) (w 0x2302464c0e5028d 0x41424948c1821e 0xe0c16948cb8202 0x5c0098770919b))) (q (q (w 0x10fc21548cf8cd6 0xac0f988b491a3 0x233e00688ce916b 0x234e41281a103e9) (w 0xf1a3e2c7c503e9 0x116c33b48d58322 0x236620382d291af 0xcc246dc1110289)) (q (w 0xc2c17f48dd8132 0x46408b877091bf 0x233e33588ce91c3 0xaea471c3410721) (w 0xab446748e5855a 0xc5c3f848e78562 0x23ae07e87ae91d3 0x23b607c838b0271)))) (q (q (q (w 0xa843d787cf0fcd 0x23c60be81ea91df 0x5f424648f389be 0x12361e283cd079e) (w 0x1caa47ac4df03d1 0x1f32395c7e9037e 0x2fc0b147cd836a 0x6840b781d091ef)) (q (w 0x234c02a87c511a6 0x68646f833082df 0x1543e248df8b06 0x1c8c19847c583ea) (w 0x23e61ff84728e47 0xd8a47dc10f0289 0x57c0fa48fd85ca 0xb1c2c148ff82c2))) (q (q (w 0x1644694583858a 0x2406198832f05be 0x189a459c08f1165 0x672481c0e501be) (w 0x24161e283cd035a 0xfaa3e4c7c90519 0x37c0a1453f8a7e 0x242616f83cc920f)) (q (w 0x992485c2df1209 0x67c0b881ab045e 0xa8441c490d9116 0x20e624088eb06f6) (w 0x6060c481810f79 0xb3615e82cd05b5 0x79a217c557085d 0x85c12a490f89be))))) (q (q (q (q (w 0xeb444c86d69223 0x1c8c3f549138756 0xd6c392472385be 0xb0c1d187bc8e4b) (w 0x245e16f83ca922b 0xb9248cc187072d 0x222a172c363005a 0xf3248dc90d0056)) (q (w 0x20d2016c02b005a 0x12840f3828902fa 0xa74144483589be 0x10fc369491d841e) (w 0xfdc239491f8d9e 0x16c02e87bc9243 0x3ec063811e80b7 0x3ee1ca842c80bb))) (q (q (w 0x248e038807f0b15 0x248c2fe806d0b2d 0x1e663cc8278924b 0x7b2493c3390839) (w 0x1fc25e492989b6 0x1dce0c387729257 0x17723e3c7c704f1 0x24b633e85fd01ee)) (q (w 0x1a1c30480f70bd1 0x1f7e3ef84c4925f 0x134e0e2849309a5 0x14aa498c1fb0b45) (w 0x24ce3708013001a 0x24d60fc81f70019 0x24de0fc81f70b1d 0x1a04009800d0c35)))) (q (q (q (w 0x4c00686269273 0x191617886449277 0x8b249cc0171271 0x140249ec29908c2) (w 0x24fe301800d0026 0xbc43f485170649 0x5c49f45178672 0x30445d493f8c06)) (q (w 0xb541e6494184d2 0x251642f82e49287 0x251e08b8681002d 0x20fa4a4c0e7028d) (w 0xbc0a3494b85e2 0x253e06b8038929b 0x254624b85350731 0xc92191c2f10645))) (q (q (w 0xc54095495385e2 0x164a4aac3830722 0x45c483495783f6 0x25660738782920f) (w 0x1e0a0cac19504d1 0x256e0738081010a 0x25761b1846106a9 0x1bda4afc7e10d7d)) (q (w 0x10fc3674961887e 0x2596121829892c7 0x23224b3c3950cd9 0xa9415d49698126) (w 0xa94111829892d7 0x7c40fb81f9002e 0x49c18c806492db 0x1f7440d496f8246)))))) (q (q (q (q (q (w 0x11841cf83c692e3 0xd1c169497388c6 0xfcc22f839c868f 0x25de1e8841892eb) (w 0x4961c482f10249 0xdb24bcc2f10bfd 0xfdc2bc497b85e2 0x6cc1f04579890e)) (q (w 0x25fe0df83e892fb 0x22e1a0808b065d 0x1c6e1ca871b0905 0x2502433c0fd10cd) (w 0xbc437d494181ba 0x98c05f822e9303 0xab449f498384ce 0x24448049858562))) (q (q (w 0x81c101893e9203 0xcfc1a48924930f 0x262e22f860a9313 0x26364c1829104c5) (w 0x233a44bc14b112d 0x233a4c7c2070406 0x19b2467c201040a 0x1fc332499187a2)) (q (w 0xe7e165839e9327 0xd52210c1e10841 0xe2c42949958186 0x1fa624387e890a7) (w 0x22822c7c0170b1d 0x121c3f348a1890a 0x65607481948fcf 0x216243ac38b10e9)))) (q (q (q (w 0xe2440f4859871a 0x1cce1c58732903f 0x236248ac15d1229 0x2c0714997875e) (w 0x2406004890081c7 0x134a477c48711dd 0xb2439244d382b2 0x251601489448e4b)) (q (w 0x29a38fc4890e3d 0x121440c40a78012 0x18d61c686349033 0x231a436c3a710d9) (w 0xe9c45f48c7874a 0x231600788c4917f 0x17ca0c0c1570301 0x3b407745f3874a))) (q (q (w 0x3be244886e81db 0x21f22c7c17b0b1d 0xe241b4486f8912 0x21f604c88de86d3) (w 0xbfa395c4870e55 0x1a0449c405780ae 0x21de014887685ff 0xab4066810d12dd)) (q (w 0x39446040cd8022 0x24e61ca83b891bf 0x1c624b7c00910c1 0x91413243f987f2) (w 0x8bc005819e9333 0x2676122898d1337 0x22ea4cfc02904cd 0x5ec0af49a1821a))))) (q (q (q (q (w 0xf841e349a38026 0x269e0608142934b 0x9ee26184f304f5 0xe42261c37110a1) (w 0xf4438344f38f3a 0x220c45d49a98de6 0x23447d40dd81ba 0x22ee0ed81cc9107)) (q (w 0x2632035c06b0145 0x21c0a340a38352 0x26ae15088a0931b 0x1c0a4d6c2af0575) (w 0x1be24d7c6ef07a2 0x14424d8c6eb07a2 0x7dc49a8013002e 0x5c298493583f2))) (q (q (w 0x26ce372800d0026 0x6bc0fb89b584fa 0x26e60738786936f 0xfb24ddc08d028d) (w 0x9f415d49bd85e2 0x149629283ec937f 0x1ba24e0c2a302cd 0x270e37286e1087e)) (q (w 0x14c43ae843f1265 0x270c0068013002e 0x4c00b81649387 0x26924e2c3ab001a) (w 0x87c2c749c7832e 0x272e00b815e9393 0x1afa4e6c17b0026 0x1bf24e7c5a30672)))) (q (q (q (w 0x1b424e8c701087e 0x1b3a4e9c5ed06f6 0x15da4eac5eb06f6 0x75426744b5896a) (w 0x15de21f8674899f 0x16a4ebc3d108a5 0x48408f80c70192 0x31e23185f880b7)) (q (w 0x276615481130531 0x267a4edc0e104c9 0x64c4e4499f8056 0x22824eec26504ce) (w 0x181a4efc485105a 0x85c12b49e188be 0x1cb428e832893c7 0x1f263e481e893cb))) (q (q (w 0x13542e28975036a 0x241c2da82a101fa 0x19c04785c70b5e 0x170441d832f0fe2) (w 0x16ac3f785b10ece 0xc5c1c185a90716 0x16f440282d30f3a 0xe3c1b885b90b82)) (q (w 0x13543b485cc89ab 0x16ba26ac5b90b82 0x342e08013002e 0x342a245af8b82) (w 0x279e36d80170026 0x27a600b800d02c1 0x5c009800d0c45 0x3dc2ef49eb8d6e))))))) (q (q (q (q (q (q (w 0x27be09c873313db 0x14fc39a49f1893e 0x137c39a453f837e 0x27d61ca86c893e7) (w 0x148a4fbc10713d9 0x1c435f452385e2 0x11fc125844a93f3 0x13403249fb88b2)) (q (w 0xe42093c12b024e 0x41c2e749fd8842 0xe2c2fe49ff81fa 0x3e42ec4a018712) (w 0x19bc4a986649407 0x116c4fe89fa92a7 0x7a4398873293f7 0x27f6009801a8e63))) (q (q (w 0x4c00b800d0a21 0xe3c2124a058dae 0x11e615c89fb08f2 0xabc23d874913d5) (w 0x81c23c83890576 0x113c1dc49fb8406 0x1d4c29c842d1222 0x79c26b84d90aae)) (q (w 0x6fc10b8395030e 0x19fc33386d10d92 0xbfa503c6cb0d9e 0x26b44f34a09935a) (w 0x24ce00b89329417 0x6fc4ff89890f91 0x7a43a88324941b 0x166c009811a8ea3)))) (q (q (q (w 0x19c0388809028a 0x27ac1788a0d0ea2 0x10940df8335067e 0xad4157847b05fe) (w 0x184410482bb0536 0x11e4103820303fa 0x281c4fd8a0b08ba 0xe7c22e88890c22)) (q (w 0x81c23c845908b6 0xaea4fdc1fd0406 0x1164503c845133a 0x117423c820703fa) (w 0x279c50684249417 0xa6c15a82af08f6 0x184422d8a090576 0x11e4103820303fa))) (q (q (w 0xd7c132447b88ba 0xaec06e82af045e 0xe7c1e2847908ba 0x11ec504c45908b6) (w 0x2824503447b9416 0x81c23c845908ba 0x27b41464a0783fa 0x1d5c15d829b056a)) (q (w 0x17fc036873509ae 0x19fc2cc81bf140e 0x1174308847b0d96 0x824103847908b6) (w 0x1b4398447983fa 0x11e623c89fa88f7 0x1bc2308c90f0989 0x13124f6c675030e))))) (q (q (q (q (w 0xe3431c49f393e6 0x27ee24384828c73 0x50a503c0f7112d 0x282e0a28a098052) (w 0xea40d2823b02cd 0x283e03f87ac941b 0x87422484e30ab5 0x61c3754237846e)) (q (w 0x138e1fb897e8893 0x156e24383390c59 0x4e23aac75506d9 0x11ea508c10700da) (w 0x14cc1cc447b837e 0x10fc22389509427 0x7a4010818c942b 0x6c44d2418d83ce))) (q (q (w 0x9bc24b4a17878e 0x113c239427384e6 0x11b420c444f8832 0x21c0a2446d88a6) (w 0x28663eb83e8810f 0x122a50dc10f1001 0xf3c1e34a1d8206 0xfdc50c89fa943f)) (q (w 0x17562ea84c49443 0xf9623b83e506d9 0x1d6614687590279 0x122a511c54f13f5) (w 0x77c0914a2581b6 0x11fc22d8420944f 0x1cbc42c44218722 0x25fe1cc897e90b3)))) (q (q (q (w 0x96a3c5c78b04a9 0x2872514c1ed026a 0x6140bf849101fe 0xa2448e8a29053e) (w 0x128427884df106e 0x364512491d898a 0x6140bf80f2943b 0x1f7a512c1b7037a)) (q (w 0x110c21647df837e 0x28ae2998167072e 0x28b603c80730925 0x1d62517c3490721) (w 0x6fc144475980fe 0x3d43fa828e9463 0x79c033817d0282 0x137c25081bf0e6a))) (q (q (w 0x91412382628283 0x1fd603f873283cf 0x260a3edc2f10fb5 0x6fc3e4418f831e) (w 0x17ac21f85ee8f93 0x28d604888249467 0x232a51bc09703e9 0x6743d148cb80f2)) (q (w 0x264c2fb419d801e 0x5ec00989e89327 0x24ce370893293d3 0x1b3251cc15f04c5) (w 0x1a7a51dc5e901f2 0x28f6160869306d2 0x23b2479c8f304cd 0x41c2754a3f897e)))))) (q (q (q (q (q (w 0x131406888f29483 0x8343b248f3897a 0x1acc07e85dc9487 0x291e0c98982948b) (w 0x29261d483a508a1 0x23b2525c2f10b3d 0x5c4fe4a4d8ef2 0x58c51c49fd801a)) (q (w 0x1f2e3e586f89473 0xaf615e82bf0c71 0x1d9231cc8c70839 0xfdc35e4a4f842e) (w 0x5c2974a518d76 0x14b2529c013001a 0x2956009800d002e 0x1b1431286930e31))) (q (q (w 0x42408584928d8b 0xe6e19a839a8217 0x213238cc17d1285 0x1494429484d837e) (w 0x76c4f44525837e 0x27a60c389389287 0x10c252bc07f0d75 0x4e21b3c3ed06ce)) (q (w 0x28fc2944a5981ee 0xbc407c8634947f 0x181c508859e8c6b 0x28442cb4a5b8d0a) (w 0xabc4d94a118bfa 0x1cd435d4a5d8566 0x28fc40f4a5f8cfa 0x19f403f85f8947f)))) (q (q (q (w 0x183c395860894c3 0x1cbc4f74a638bf2 0x29960be83ca8e5f 0x1f9a52dca5b0d95) (w 0xd6411b4a678ade 0x21d443484750156 0x1e3c3bb811f0b02 0x23b425b84b10eae)) (q (w 0x2ae150806d029a 0xaec10082051369 0xd6600b893a846f 0xd6243ac6dd14a9) (w 0x166c4fe43598d8e 0x80410488749277 0x295652886c293fb 0x260a534c8191265))) (q (q (w 0x33c0914a6b83ce 0x29be372858e94db 0x29c615882ad06b1 0x29ce495892d09d5) (w 0x4ec09b807f1259 0x289e1588a26925b 0x268a53ac1e310e1 0x268e10082bb055a)) (q (w 0xb7c48984330e41 0x164a219c3b31046 0x4dc0368599020e 0x3a40b24a778276) (w 0x20c3f54a7981c2 0x29ee49284bc8107 0x29a63208a691365 0x79c15d4a7d8402))))) (q (q (q (q (w 0x244c457879a94ff 0x1e6e3c383b305be 0x2a0638088190df9 0x2a0e16f89130e41) (w 0x2a1634681bf0df5 0x1e0a541c3b31505 0x291a445c88b0336 0xb544514a4782e2)) (q (w 0xeb41e248a381a2 0x2a0654086fe950f 0x4c0bd800d1395 0x1ece38787b29397) (w 0x1e6e48482090f35 0x1aca544c41f08f1 0x4dc03f8a61020e 0xf443d94a8b8276))) (q (q (w 0xa8403687c8951b 0x1bd449785e90b42 0x1842547c7010d0e 0x18e420d4a91837e) (w 0x15f61fb857c8c73 0x17b436880f70155 0x2ae383868b0b4a 0x260a549c7570f5d)) (q (w 0x25da4cdc8451336 0x167c2d08a9587ee 0x1b5c1fb88a8952f 0x163c43a89e70c82) (w 0x78c422822114de 0x1bd44e880fa9153 0xfdc4b049d18dfa 0x1bac21f892092c3)))) (q (q (q (w 0x248637686f30dde 0x177a204c0f70811 0x20ba537c551103a 0x1b44794a9987ee) (w 0x2a760d883c69537 0x1d140f44a9f8326 0x294e2f18a528e8b 0x28e2550c0fb0dad)) (q (w 0x2a7a17ec2c705fa 0x1f540e64a39886a 0x2a7e102817a8fab 0x2522458c0811161) (w 0x267c3c1495b92b6 0x179c3ed85dc933f 0x10e41e44aa38bbe 0x27405e87828873))) (q (q (w 0x67c4a04aa5809e 0x13c08d419f8016 0x67c0738143028e 0x14c4546852c954f) (w 0x21a43684aa98a22 0x1a2c38385ed0e06 0x222c08781429557 0x51a445c9a101ce)) (q (w 0x2ab60738143154a 0x246c0a34aaf81c6 0x1b02558c0e7033e 0x168a559c5a500e2) (w 0xa540a449f993f2 0xa560cd802d04d2 0x27f2506c1571419 0x1b5c49a49fd840a))))))))) (q (q (q (q (q (q (q (q (w 0xc8e1c48322926b 0x332447c2d1111d 0xe3450740cd82ea 0x25de2448976941f) (w 0x133a123c2471331 0x57450a44cf82b2 0x28560ad8a249333 0x267231ac14d0c69)) (q (w 0x56c079499d8522 0x24ae1c6892a81e7 0x21624f2c38913c9 0x121431c4859871a) (w 0x16e0a8805a8c73 0x25ea447c2cf111d 0xea44cc497b8712 0x18b6243862c9333))) (q (q (w 0x50c14a81190f05 0x2a8214ac0e7120e 0x163c4f389331386 0x27443764a25841a) (w 0xa9405149d18dfe 0x21da051c2bb10e2 0x76c0e74aa186aa 0x2ade13e89ac956b)) (q (w 0x2ac448d827f01b9 0x267a48dc0e7028e 0x50c0a3804f01ba 0x23ac2ff499f81ce) (w 0x25aa475c4610bf2 0x291c4384ab184fa 0x2aee1bd89de9573 0x3f42f74abd8542)))) (q (q (q (w 0x19fc1bd85d8957f 0x2b0e027809c9583 0x26a24ecc22513b1 0x1622562c7b31032) (w 0x5344764ac7829e 0x17bc565c06d1593 0x2b3630785a70da6 0x168c3678acb0bd5)) (q (w 0x41c3e44acb8c16 0x208641085aa959f 0x2b46307814b0bdd 0x2b4e304814b0bd1) (w 0x2b5615382a51365 0x26ca2a8c14b0aa1 0x2b661008ad7855a 0x2b1e410814b158d))) (q (q (w 0x260c00680171345 0x2b0c0a1400d856e 0x112c2104ac3828e 0xc0c16184cc95b7) (w 0x1fa427183eb031a 0xf6c22283f7037e 0x29244d483dd07a2 0x157c2a487b30e26)) (q (w 0x1dac41487dd0e1e 0xfdc4bb418d8906 0x1cf41d189508607 0xe8e1fb84e30e7e) (w 0x23ba266c3390e55 0x1c10d473d81fa 0x1ecc56289ae800f 0x254621f85cc8437))))) (q (q (q (q (w 0x11dc239837b1465 0x26fa4b1c47312c6 0x271c1d589c50efa 0x2a023bec1f703f2) (w 0x7f413c49af8436 0x2b1642e86089467 0xaec0fc81f715ad 0x7dc156887495af)) (q (w 0x183256ec2bb03f2 0x168256fc5a51536 0x2a6e4fe86091536 0x25864bb89610e3d) (w 0x1732569cad30b8d 0x2b4c4b08ae195a2 0x190410280a295c7 0x24845718a9b12c2))) (q (q (w 0xaec15382a50536 0x28e387856f0a92 0x1834102814b15bd 0x28c2e58ad50bda) (w 0x26ba051c99f0576 0x2540b5492184d6 0x50c2ad81190d82 0x1ab40cf80e7028e)) (q (w 0x1de447686d0833f 0x67c306872d00da 0x26cc11b85a502a2 0x1bfc2e586f90bda) (w 0x9fc15c89210e0e 0x133a051c0a304fa 0x114c0d280490472 0xee41f383e908e6)))) (q (q (q (w 0x14dc29e87770e16 0x10642a4854b0a9a 0xf441fb8395087e 0x197432986590caa) (w 0x67e32b864f0cb6 0xb4c4ec80cf12a9 0x29a437286ad03b6 0x9ac13e827f135e)) (q (w 0x67c05182a90576 0x9c16640a38506 0x53c2d240278772 0x241c1aa82e4833f) (w 0x28a166c0e7028e 0xb32051c46108c6 0x28c07381470132 0x279c1818874859b))) (q (q (w 0x25ac267c1f9126a 0x14f60fb870f0a92 0x98c112821f126d 0x26a41ca83b902fa) (w 0x1ac438086fb0de6 0x15fc29c87050dd2 0x53c0688894843f 0x2b542d282650532)) (q (w 0x1b940fc81fb1392 0xe541fb83e9036a 0x1bc42e586f90c1a 0x87c29e87030dfe) (w 0x1f7416680a303ee 0x7dc267421f9052 0x114c1e88a04859b 0x7dc267c8751386)))))) (q (q (q (q (q (w 0x9ac387855f0146 0x26dc10f827f04fa 0x118c23080a3043e 0x260c0d4899a8147) (w 0x21d451182cc843f 0x7dc0fc81e30efe 0x14f60518464859b 0x98406281290775)) (q (w 0x9144c1822f02fa 0x2a144398834818b 0xe0c15b41298d1a 0xaec1c881dd05a6) (w 0x1a8436d841d066a 0x8bc0b888a8845f 0x4a418182bb03ba 0x1c3c2a484c507a2))) (q (q (w 0x39c42e860e8253 0x99436985cd01a2 0xb340fd82210b4e 0x8be26284bf0d1a) (w 0x344073885d0c0d 0x2a5c13286cb0b8a 0x1a1416681fb0442 0x4a413c822f0606)) (q (w 0x131438784bf0a92 0x20d2094c53d0146 0x8be0df83a3053e 0x344073885d0c09) (w 0x167413286c90b86 0x9e449a81fb0442 0x12fc3158427045e 0x1c3c2a787d70ade)))) (q (q (q (w 0x1a0c37589fb098a 0x14f405181290de6 0x8be0df88348253 0x39c562426184f2) (w 0x99436685c701a2 0xb340fd82210b42 0x21cc11743a38d0e 0x12fc37a83a304f2)) (q (w 0x28c0948687098a 0x63437541298a7a 0xb3413c8a8d0d06 0x9f413580a304a2) (w 0x2524304418d8252 0x9e439a806700da 0x137c10085a103ee 0x1bd43438875098a))) (q (q (w 0x4a413e827f031a 0x274c46141298146 0xa6c130418d8bda 0x1a2c26282bb15ae) (w 0x138c1da861084c3 0x7dc20c82790f96 0x98413e827f1366 0x153c3eb856f031a)) (q (w 0xfdc34589fb0e1e 0x63638386ff0df2 0x19c03689490c19 0x4a40c686f084c3) (w 0xbdc16941298146 0x5b417d82d2831b 0x258c1fa83f3058e 0x7bc0bc870f0ade))))) (q (q (q (q (w 0x9144ed8845032a 0x29ac0ee81a9056e 0xe7409482bb0536 0x656094845f0146) (w 0x9942e680d10aa1 0x267c15d860f018a 0x13142bf84bf0a72 0x117c34686f30bde)) (q (w 0x28c0ca87011352 0xdc44ef40c58252 0x117c49080c4832b 0x5c40c740c58252) (w 0x270c38f8a04831f 0xac4156821f03f2 0xb3605180c50576 0x86e166826b0435))) (q (q (w 0x2b74166c2ad043d 0x86c49080a30576 0x2e44aa40c5818a 0x31205cc2d30706) (w 0x2aaa062c12908be 0x1c3c2b784c50942 0x31405188290f1e 0x2b5c16682ba8437)) (q (w 0x53c39986d0859b 0x9e448d860d00da 0x172c10081f70b4a 0xb3413e827f1366) (w 0x1a2c26284bf0436 0x4a422f80c50146 0x162c2ad85fc8147 0x5f44d240c58c0e)))) (q (q (q (w 0x1314094c4df03d6 0x216210dc925073e 0x206456542fb81ee 0x291a1d1c4c5097e) (w 0xce453143b584fe 0x2494303858b0bfa 0xa8407b828a8777 0x17fc1bd873c8833)) (q (w 0x14f62fc86070b9e 0x6c44ee835f0791 0x77443881730326 0x270c2be454b8576) (w 0xa6c2a5820513ce 0xe7c15d82a503ba 0x152a2a6c0a308c6 0x27f42a54551840a))) (q (q (w 0x19022bec2bb054a 0xe7c2be854d0aa2 0x7740518463054a 0x2a44303454d8576) (w 0x52c47945518bf2 0x15f62ec85b514c2 0x137c1178a5703d5 0x17240a585ea845f)) (q (w 0x15f411784c48c9f 0x9e41cf8a830aa2 0xbf40418a788aa3 0x2aec2ff40839506) (w 0xbf6307860b0b9e 0x1b0c2ee88690d65 0x15bc3c781eb00fe 0x1c3c41484df0942))))))) (q (q (q (q (q (q (w 0x15f4539864f098a 0x3442a8808305fa 0x66c122824713b6 0x9e453582b702fa) (w 0xa6c0ee854d1572 0x20e051899f0576 0x256c55283551289 0x39c4838143028e)) (q (w 0x1824062860e848f 0x169c31a86d2818b 0x9fc10d454d8d86 0x2a0c123808304f2) (w 0x29f40518463073e 0x20c13f827d04d6 0x154603f87c88437 0x27ac17f82a101ee))) (q (q (w 0x15f61008a5313ce 0x9ac0718a7d1559 0x86c041827f04fa 0xb2c16940e38146) (w 0xb7c4898a830aba 0xa8417e46538766 0xbf630785f90b9e 0x2b1c1d1872f0d19)) (q (w 0x9ac329892505fa 0xbfc55e83588747 0x80432aca531266 0x1cba32bc27f04fa) (w 0x1b0c2e6814b00fe 0x194c32b868d0bde 0x9e407182fd0746 0x20e05180830436)))) (q (q (q (w 0xe1a071c53d0c11 0x86e16f88e30aba 0x16d433e814b141d 0x12dc54986ba85fb) (w 0xe8e07b892d141e 0x52c2e285510b75 0xbf617e80f70746 0x150c55183f70bd1)) (q (w 0xbf42ec85e7045e 0x3dc3ac422f81c6 0x17bc542860f0d86 0x34410d822f0d1a) (w 0x79c3fd826502fa 0xa6c0ee82b70442 0x9e422f899f0576 0x8be027886083cf))) (q (q (w 0xf0c15bc73b0875 0xd4c4a0822706c6 0x51c027822f0f06 0x10ca117c0e70286) (w 0xbf616f83cb04be 0x164a1d1ca7b01c5 0xf0e342867d0ab6 0x34413484351349)) (q (w 0x5f44f843a38746 0x2b1c54783a30786 0x183a1d1c92501c6 0x1c0437d85ef0a9a) (w 0x15f407143a38746 0x38e13c827f04fa 0xe8c07182010c81 0x9fc11783e105fa))))) (q (q (q (q (w 0x118413c81e704fa 0x28c04180e388be 0x14b2041c0a30efa 0x6c31185450ab6) (w 0x21620f3c35510be 0x1b0c2e685a7029e 0x29b407a811503ce 0x3140ef81db13b2)) (q (w 0x91c13f827d0416 0x29f415484630576 0xaec135827d04fe 0x1184154839f1506) (w 0x31604180a308c6 0x271415881df0171 0x23c44d287a30756 0xed455c827d03cf))) (q (q (w 0x194c49284db04f2 0x20c062888b04f2 0x26fc49f43a38146 0x1fc3ba43c3930a) (w 0x5f454186b7098a 0xab453589c5001a 0x3610083b50576 0x9ac13e89c30e25)) (q (w 0xe8c10083c3001a 0x20c05183b51116 0x9a2006c0c504f2 0x66c171897d0872) (w 0x43c0a3878310ee 0x39c4cf89a10286 0xe8e1dd86088337 0x169c369814f0e61)))) (q (q (q (w 0xeee3468a850b9a 0x21c40c98a391095 0xbf61f082fc8327 0x164c33e85170cfd) (w 0x2b3c4f344358d0a 0x10e614d82b114e2 0x33c26dc95505a5 0x33e12f80e10f46)) (q (w 0x5dc06787870171 0x10d421c820b03be 0xbf41d1892504fa 0x117c0cd819304fe) (w 0x24941dd82790146 0x64c13f82fd0746 0x9e4051845f0336 0x1b340a7847a8173))) (q (q (w 0x1a1c37a85c70b42 0x9fc17e83a30172 0x66c22f82790326 0x163c13140b98146) (w 0x3a407082ad1346 0x244c17e84330576 0x33e10082050766 0xbfc4f5807f0871)) (q (w 0x64e10082bb055a 0xfdc03f82f10a7d 0x19044f389eb06b2 0x64c13e82ff10ea) (w 0x81410083c3019e 0x3422f819b0172 0x20c05180c504f2 0x343be80a2801b)))))) (q (q (q (q (q (w 0x1fa40948552801b 0x16942a5833904fe 0x1fc37f84630df2 0x2b52041c6c10cb6) (w 0x18340418237040a 0x118c1cf8a83048e 0x1dac0f38aaa8107 0x12ec3ab878f0eee)) (q (w 0x41c0a78139096e 0x9842e58aaf0c1a 0xed455c85a504fa 0x1b4438380830d16) (w 0x2e600680a30cb6 0x172a062c2b9133d 0x1fc39780cf8296 0x1a2c2f6821b0d82))) (q (q (w 0x28c11b80c50c1a 0x2e411b8ad9001a 0x1c1c0518083076a 0x1b02041c00d0cb6) (w 0x133419a82ed0ece 0xfdc130872b0a7e 0x267c0cd822e8173 0x28c0718082818b)) (q (w 0x169411b820515b2 0x118437c868b0172 0x28c32d808308be 0x1df400686ff0e0e) (w 0xa94512400d8146 0x29a2041c2bb108a 0x20c051c26b04fa 0x81c10188290aae)))) (q (q (q (w 0x2392041c00d08c6 0x65444240b984fa 0x17ec305860f0542 0x38e2fc85cf0c06) (w 0x9f415d899d1089 0x3410382030caa 0x8242d341298106 0x3dc568813900da)) (q (w 0x4a434685ef0b9a 0x34396877901c6 0x4a604182791236 0x28c15d82ad1335) (w 0x81c09482030106 0x26fc4d94083801a 0x28e103820315aa 0x2aac10189b50599))) (q (q (w 0x13142b785270942 0x81c051870f0e5a 0x2492041c00d0106 0x4a603389890f26) (w 0x180c4e488f104c5 0x131426f820311e6 0x65616f87f68327 0x2964307419b85da)) (q (w 0x26aa0efc68d0bde 0xe7c14a41e786f6 0x824557421b88c6 0x23b41ac42378436) (w 0x1de413e893f14a6 0x4a20c9c72d0326 0x52c0c982478412 0x2ac4529893f0b5e))))) (q (q (q (q (w 0x19520c9c2070406 0x77c479827d0406 0x4a4563872d0ef2 0x8240c980e3040e) (w 0x38e0068083046e 0x157c0be8a1f08a5 0x9ac38784df03d6 0x82415d84c50252)) (q (w 0x2ac4154839f1386 0x34101820708c6 0x99414d8a428327 0x9ac40c41df8576) (w 0x1de409e80d103be 0xf0c1ac81070e5a 0x91c10180b905fe 0x64c05c89330c82))) (q (q (w 0x8dc10380e30406 0x2aa071c00d0106 0xdc405182510412 0x3437286ad110a) (w 0x80c05c89b28147 0x9e4071860d0146 0x340418207046e 0x6fc4ff85d48107)) (q (w 0x183c30385ff0542 0x23b2051c5f90b9e 0x19fc2ec859300da 0x4d43d785888157) (w 0x29dc05589ef00da 0x1de42508acd14b6 0x28c563872d098a 0x81c55382790412)))) (q (q (q (w 0x20c006846108be 0x131407381408147 0xcc41af826881c7 0x19c4c4892502fa) (w 0x83410487350c22 0x137c0df800d109a 0xd6407184c50942 0xbfc4f380e30786)) (q (w 0x81c05182030172 0x20c22f846104f2 0x65450840a3801a 0x1d543bc82ed05e2) (w 0x23ac4ff837b09fa 0x181c2ff81bf0542 0x5062fc85cf0c1e 0x207c1b6819b0cf9))) (q (q (w 0x2ac07c84b70f1e 0x19fc56085d90d0a 0x141c27041938d1a 0xc2411f821d080a) (w 0x17423b8475036e 0xdec1468121023e 0x179c2e282a10832 0x48639a805d8df6)) (q (w 0x1b4c36587af0bbd 0x1ddc3b589f70242 0x12dc25d84b10eae 0x1cd2090c19313de) (w 0xb20cac4bb0ed6 0x13c1018783138a 0x51c13e822f021a 0x81c073899f0286)))))))) (q (q (q (q (q (q (q (w 0x162c0a88140805b 0x4820cdc5cf0b56 0x824094819b158e 0x117c213841304a2) (w 0x11bc292412184f2 0x1384281853f0732 0xa340568235043a 0x4a608381bf109a)) (q (w 0x146c0f687190651 0xbc409484fb0ed6 0x4f4068879b13d6 0x6fc1238107032a) (w 0x19044e289e706b2 0x80c05c82ff0786 0x81c13c802d0242 0x117c05183b308c2))) (q (q (w 0x341288083084e 0x28e13f818e8107 0x20a090c353113d 0x1174006c00d03fa) (w 0xdac21484528107 0xd644fb83d1109a 0x28144d98933127e 0x4a617f887513ce)) (q (w 0x54163809b0665 0x6563b4800f058a 0x2aa0cdc7370c0d 0x24940cd8ac713de) (w 0x4a40bb8201032a 0x1c2c56d8371070a 0x1de429384df0942 0xae439684c50afe)))) (q (q (q (w 0x246c10f826b04fe 0x20c13c800d156e 0x1022055c00d08b6 0x24fc529807f0296) (w 0x1612094c5af13d6 0x116405541958eda 0x5442c540ab801a 0x66e56388210b9e)) (q (w 0x279c499817d1271 0x9ac3d941df9306 0x15fc29c83d103be 0x7e450289b308b2) (w 0x116c0418ab703ee 0x21d20efc00d0156 0x11640518ab703ee 0x20c00680ab03be))) (q (q (w 0x21041af871c8157 0xbc410689eb0fee 0xfb41768359109a 0x6fc5028933072a) (w 0x24fc22c845b13ce 0x20a407184a10fba 0x80c4f382ff098a 0x9e422d8207156e)) (q (w 0x7f40558083001a 0x18d433f40838156 0x17e42ec85930cfa 0x27ca055c6870d0a) (w 0x167a0efc279124a 0x1aec30385e705f6 0x251c07189e683db 0x2abc0a1895b0402))))) (q (q (q (q (w 0x116c13c8ab701ce 0x38e04183b5001a 0x2b6c10083850155 0x2b6a055c2ff0566) (w 0x7b210ec385056a 0x4a4100819b03be 0x2a0c07180ab043a 0x9e455b839f076a)) (q (w 0x34041845b08ba 0x271a055c00d08b2 0x116422e839f0146 0x34041845b0156) (w 0x28e3b488848107 0x81c55b820302f6 0x20c0068479075a 0x2ae16a88488107))) (q (q (w 0x187a071c22713b5 0x1f4c4a04129866a 0x38438e40dd81ba 0x160c47f41df844a) (w 0x45c088852e83db 0x19f452086b2843f 0x8de213890c844b 0x8fe21d84590e75)) (q (w 0x97e08b81190a61 0xb4a130c35511f9 0xc3c3f842958c62 0xb363ca832b05a2) (w 0x276a17dc33d0529 0x25ec2fe42fd847e 0xe544de43098c0e 0x17fc1c686b2867b)))) (q (q (q (w 0x1d04307438d9402 0xe8e24086090c0e 0x177c36989f70931 0xe2c36686cb0cfe) (w 0xe2c30243a38746 0x10dc13443b58d92 0xf0e07487f30777 0x1016369838b0c1d)) (q (w 0x1fcc1e1802b0e49 0x2c3f9835501d2 0x1b1a1e1c0e9071a 0xf0c204c6030716) (w 0xac1dd88768787 0x1ae21ddc0e9028e 0xf0a20cc6c90712 0x2c55043bb8776))) (q (q (w 0x3a41dd81470853 0xe2435e40e98786 0xe242cc43bb8d9a 0x257c1c4891e8787) (w 0x7b604c81ec8867 0x10d6280838b0c4d 0x10e6366838b0c11 0x11be326838b0be9)) (q (w 0x11ee1af876d0655 0x541af873905a5 0x3a407084350812 0x10243b680e7071a) (w 0x39c1c68435002a 0x1d8a070c0e901c2 0xe441c183a304d6 0xadc07143a388de)))))) (q (q (q (q (q (w 0xe8a071c22706a6 0xcbc048871d0442 0x10d442d82f90f4e 0x116422f854701c6) (w 0xed4204876d08c2 0x886070878701d2 0x151c071880d0f05 0x3a4110845908be)) (q (w 0x26ec38e422181c2 0x23f41a98783086e 0x3a40708221071a 0x15d4385845081c3) (w 0x181a110c3d10902 0x21ba15bc6cb0716 0x182a110c43f0442 0xcaa17cc6cf0716))) (q (q (w 0xe32195c2c5058e 0x10d21d1c409116e 0x5a21ac0150032 0x3a404d81c704fe) (w 0x10d41d1409b8022 0x22c45d41c781d2 0x99c13482430136 0x1440b087a902fa)) (q (w 0x157c16a89750a6e 0x157418b832f08f6 0xe3c169879d08a2 0x10fc1e880e90902) (w 0x101411082b708c6 0xe740e383710ed2 0xbe42048439076a 0x3a421a80e1071a)))) (q (q (q (w 0x26406e408b8f4e 0x3a43c180e9028e 0x39c406808b01ce 0x128c130409b8116) (w 0x22c04d80e711fa 0x22aa045c0e901c2 0x15ca04dc56d075a 0xa5206ec7a5075a)) (q (w 0xc5c06e40e1867e 0x211c3f841c78fe2 0x22c130c2d3067e 0x9a607484350812) (w 0xa561d683af0849 0x119221bc33f01c2 0x23c0b181df01c6 0x151c3f7832f0e3a))) (q (q (w 0xb4c3f88407061e 0x10dc19f829501d2 0x22c13489b901ce 0x19fa0b1c38d01c7) (w 0x1b0a0efc67d0712 0x230a134c6d30712 0x1acc2ee867d06f6 0xe4447482d2861f)) (q (w 0x22c0b189b90ff2 0x1fe4169446f81c6 0x11bc1a281631372 0x1c82045c08b01c6) (w 0x29e43da40e3950e 0x1c820b1c39f02ca 0x1e744568163110a 0xcc4163805305a6))))) (q (q (q (q (w 0x3a4489876705be 0x1662029c08b0766 0x19320b1c3890672 0x165a237c64b0712) (w 0x294418743c38786 0x76e0ed87d4861f 0x65c409846507e6 0xd8c3c18941120e)) (q (w 0x13c3ce8769062e 0x50c0a382d3132a 0x26e407387f901d2 0xe440458053071a) (w 0x1e0c48380c48933 0x50c0a3804f0ed2 0x39c3fc80e90932 0x22c029838d1372))) (q (q (w 0xe242ef40c58722 0xa5444244998bba 0x2502251c0c51372 0xd8c3c1888f0782) (w 0xb4c4ca804f08ca 0x3a40a181470436 0xa5425180e70ed2 0x86e04589b9018a)) (q (w 0xb4c4cf8383045d 0x128c3b4821b08c2 0x31404582951372 0xb4a029c053071a) (w 0xecc0748913086a 0x14c1c6833b0116 0x65c4a087fc818b 0x50c0a38aad009e)))) (q (q (q (w 0x39c02980e9068e 0x1fe404580c51372 0xcec48982d281cf 0x22c1d989b901ce) (w 0x278a029c0c500a6 0x1c8a045c0d104d6 0x199a062c909116a 0x39e02985f70716)) (q (w 0x2362074c2c70319 0x1d9c3fb87f1058a 0x3a43b3418d81d2 0x19fc1c585f88437) (w 0x3161cf80c4845f 0xe8c1c5c00f0869 0x10d607587868747 0xb4a251c00f0032))) (q (q (w 0x21ba270c6e50d5a 0x1b9436d84cf0f6e 0x5dc36e86e90dc2 0x1a6a281c17902e6) (w 0x71c283c767061a 0xe341d1833f038f 0x8841da45178812 0xe7c28b84391506)) (q (w 0xbe43d38371056e 0xe2c1c68769080a 0x1fc2292c3a30812 0xb4c18683170ece) (w 0xe8c204838b067e 0x27fc2ff453d871a 0x128412b828f01aa 0x13542b4827509e2))))))) (q (q (q (q (q (q (w 0x85c07383a30e1a 0x118c4ba822f036a 0x39c18683170706 0xe2c3b48405087e) (w 0x10e41da83a30812 0x10241c5821b05a6 0xe34292853d0f4e 0x86e1d1838f05f2)) (q (w 0x10241d187690a2d 0x1d0c1da422f8716 0x1e7426a876704ea 0xadc3d380e7071a) (w 0x1da4202822f0872 0x39e1d184090716 0x39a117c4810f71 0x86a073c3a3071e))) (q (q (w 0x1332073c0e708be 0x643fe421b80e2 0x253a15bc00f002a 0x39443540018002) (w 0x2da1c5c0e705f3 0xe36073810f00c2 0xb8c0a3802b0795 0x200a1d1c0e701ca)) (q (w 0x1fb401a43b580a6 0x39c072842905c6 0x24141af8ac2880b 0x8240fe803d080a) (w 0xb4c18b80530fe2 0x11d414d82bb035e 0x9d422a85610eee 0x10cc134837109aa)))) (q (q (q (w 0x1eec3fc82b70ed2 0x39c1c88481076a 0x10261c486ca880b 0xeec528843987ee) (w 0x1ddc2388405099b 0x1154483856106aa 0x1204219839f08ca 0x13543dd827506e2)) (q (w 0x1fe415b876904d2 0x10160738391076a 0xe9c15086790071 0x15a4256822f08ea) (w 0x120422b85610eee 0x120451e868e845f 0x8bc1d48038874f 0x2b0c068825902ae))) (q (q (w 0x12b40738009007e 0x120422b856909e2 0x37c561422f84ea 0x1ff228bc0e70016) (w 0x8bc28b811b1416 0x7f410483cf0786 0xed426a8371084a 0xe0c24c83170602)) (q (w 0x39c3fc82b705a6 0xc3c1c486248a4b 0x13a425587770072 0xf2c0be825909de) (w 0x126424083a5079e 0x7d427887e489d3 0x120422b822f0ad2 0x13a420c453d84ea))))) (q (q (q (q (w 0xd7c29e853f87a2 0x154027814701a2 0xadc169830104ea 0xe9c07384990ff2) (w 0x14f601f83c30776 0x3441af853f045d 0xfc29e81430992 0xadc169830104ea)) (q (w 0xe9c07384990ff2 0x11c2117c3c30776 0x15843bb830f0872 0x10e61dd848108aa) (w 0x56c30c82a10f15 0x12d402d415b82b2 0x22fc0b382a308ee 0x9d4240818b02b6))) (q (q (w 0x15c20adc4470752 0x22fc0b384a70546 0x132c0ad80030002 0xf741ed87810a16) (w 0x11141d482750902 0x105c365415b888e 0x153c187838902c6 0x115c2b085670eee)) (q (w 0x56a0b1c3bb0902 0x145c0a181e301ea 0x10641d187fd01be 0x8bc0b183cf07a2) (w 0xadc16983010786 0xe9c07384990ff2 0x56e13a84390776 0x62e36588ef0cfd)))) (q (q (q (w 0xe2435d88ef0cf9 0x263407a846f0316 0xe2c3fe80df0286 0x14941dd815b014e) (w 0xdc42028461074e 0x1da413487bb09aa 0xb4c1c184990632 0xe441da87f9056e)) (q (w 0xa840ef418b81ce 0x11542b0877708ea 0x62c22f84630866 0x1eec13a83710902) (w 0x12643b4826909aa 0x1fe415b82d30706 0x18ba0c5c391076a 0x1aea117c8c70fce))) (q (q (w 0x11f415d43198812 0x46c060843b047e 0xd6c2a38143011e 0x1e843b3847b065e) (w 0x62c19588cd0f3a 0x1ba21adc0e708c2 0xa5443a82750e86 0x5dc33589130db6)) (q (w 0x13541ad817902e6 0x39a1c5c18b00a6 0x1b941ad43a7893a 0xd6e1c884590716) (w 0x1d7429682210a89 0x1194483852b0a22 0x1e74197883b011e 0xe440628371038e)))))) (q (q (q (q (q (w 0xd6c0c580e700a6 0x20ec0478530818b 0x20e43458907065e 0x1fbc2f683f70cb6) (w 0x71c3ce88cd0dfe 0x1b4438386f90722 0x62c1d380e7018a 0x9d414a8502818b)) (q (w 0x1a6c1c8837109aa 0x31416886e50cd6 0xd6c0c580530902 0x1e2408b816e818b) (w 0x2404170835f11fe 0x39c029809911ba 0xe9c2c2416f874e 0x115a0e3c0c50316))) (q (q (w 0x194413a81870e2a 0xf441c8816f09aa 0x10dc36b86dd072a 0x19ac36d86e10d36) (w 0x3140e382d10dca 0xe9c029848106b6 0x1ec43b140c58316 0xc5c1f987d502ea)) (q (w 0xe742318391119a 0xb4c22d87670fde 0xe9c073805301d2 0x22f20b7c45f0316) (w 0x39c044833106be 0x8861af8146838f 0x71c438809911ba 0x5e40b982950502)))) (q (q (q (w 0x314073805302de 0x5a44d240c58316 0xe24367415f82be 0xe3c062416f8d7e) (w 0xadc3fc88848317 0x83c2558240838f 0x1b1400084470192 0x1f640e181bb0916)) (q (w 0x1ff40a180a901ea 0x200c13a80e71206 0x1e0431282a100a6 0xd7c27440c98d26) (w 0xc04029880301a2 0x1fe41a383c305a6 0xfc42a80c5056e 0x1e0426383990192))) (q (q (w 0xf6c1ee86930746 0xdec1be83a5079e 0x133408e815b02c6 0xb4c18081df01ce) (w 0xcd418c85630832 0xeec029880304ea 0xadc3fc83470786 0x22e41d1403f818a)) (q (w 0xe3405b810d0ffa 0xc5420c803f0932 0x9d423082d30ac6 0x1fe4062833501ce) (w 0x1eec0298803056e 0xc640c581c70776 0xfe1348805084e 0x11542b3854f0fd1))))) (q (q (q (q (w 0x31419a848104ea 0x10cc40280531006 0xeec3dd8269007e 0xfe18c818b038e) (w 0x51c45c88b5078d 0x39c02980e306be 0x212445184308193 0x139c29b855513c6)) (q (w 0x10641e8839501de 0x11740ef82170192 0x9d422c839f02de 0x14c40180c5066a) (w 0x62c0e383bb0f76 0xfe402803f0632 0xfc0c583a7116d 0x1b7413a85628193))) (q (q (w 0x19ac48986db0dd2 0xcd402980c90dca 0x326062803f067e 0xcec06485c105a5) (w 0x32601f83a7018a 0xa6c38b80fd0515 0xf4407782170bc6 0x1b84340821d08fe)) (q (w 0x1b1c33589130dba 0x13840bc83b1075e 0x32422c845d05a6 0xcd402983a70316) (w 0x31401f833f0676 0x3260e488d2807f 0x56e36e86a505a5 0x1f320b1c45f007d)))) (q (w 0xe4c0a1854101ea 0x15544f1842d01a2 0x15a42af84f10942 0x5bc219821708aa) (w 0x12043dd827502c6 0x201401f80c501ce 0x14c40182b70ff2 0x39e01f846303be))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,381132867843024945417094249919360106897415),(3,1338782651207984607975840436797446),(6,138550747070558),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(19,59485062437019639940388342522091995207),(22,76171292838835977121620127),(28,381132867843024945416319464148066944294922),(29,936828446616682630),(31,1917023),(41,1499231),(43,128656552321179),(45,3166841946425577600608726120151796729356886022),(46,156338702766177389933906631692636132392709986135809654956369371162),(53,82209907568648541297508359),(65,12281970782),(67,96217939001489),(69,11437814574651831443511),(77,9298244509318107496651),(81,139104396017858),(83,936836143399403659),(85,13208765039629923311714),(91,990879339733270668),(92,12282405021),(94,127007485812883),(98,1704031),(99,129203219939358),(100,69520134529876093897367686),(102,815238954265763984),(103,65972912513053),(110,9298244509318107496652),(112,9335137995266369118402),(113,131956899332294),(115,16913121375),(116,129207918780619),(118,82209907469565501607387150),(119,1855549574514278480),(120,102266796662930),(121,2028404386284037923462673126735878),(125,13651113095330943262770),(133,122407096840672632358789126),(144,1094501716937072787),(146,4722848418062922276878),(147,66498447197157976588845200),(148,932356183070220359),(160,23021360656574428748778300169503079149195514609694),(170,80273610948643),(173,16107798640),(175,72544072590559982507868294),(176,873792345753075846),(177,1990751),(178,124804368777350),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(189,107214464712872),(192,2089335797133173826439968242941962),(198,1085496718115078351),(199,8929061902373466005673),(201,2810221966101174874400360047991642385159553055),(202,139103523430594),(205,86871888756769),(206,1040438728521531560),(207,648584319253864473),(208,8634008583232654786698),(226,10994520702001000833034),(230,837765199746654346),(231,1053937981860438154),(232,1053944578930204810),(233,1053944579064422538),(237,102266259726495),(243,114852565094406981922807837),(246,7637740263871517638790),(269,37783101309046414865981457),(270,139104462733469),(271,6899798441129537486876),(272,13355966606),(274,510087515958978617632782278678),(276,837769598330101906),(277,1089973376620331187),(278,1089971177462849682),(279,4237460112787898280802336537990101356322979892),(283,569508639874179046496250413171),(287,1094498968359346354),(291,1085494514392883215),(294,13758603409),(295,16913440957),(302,837771247530205330),(303,842260551895662712),(304,1085493969336000706),(313,123617129618052973334986786),(316,11677712430),(317,247605237042488134778759692312),(330,16175112400),(350,2914887322415409610766),(358,8892384612298606108870),(365,1468216364308684806),(366,1468229558448218118),(370,1035943376841785487),(373,13208332681419164295238),(375,2028466290842674116885172300431366),(377,232749654376493142173167067150),(378,262466865186225991416331452422),(380,10671497351),(381,76473450457222095818039490),(382,8966135548799631114387),(383,837768498281513018),(385,13577366654731688960103),(388,856725236946700783730016108570),(391,7707909931336253087401383312728142),(401,12322906976431257542726),(405,13960339651),(414,109412029908202684592807978),(419,125358352908433),(426,16242073746),(428,98967590600794),(435,7505387856700126030734667175772187),(436,4722848418613416312911),(459,194620672491619),(460,194621209362531),(461,932356186828316687),(462,16242229475),(463,16242262243),(467,13893132383),(492,13208413748962376736809),(495,15638249640),(496,16108036264),(498,517286689427102108695301729244003095109658),(508,153825742750172195952898288667683769876514),(518,1080994218401956012),(519,76171219020335037466517712),(520,1135039063399170220),(528,139104597278908),(532,16241516679),(535,1878064824006098994),(538,878301993499771014),(548,8634112112688173015079),(549,16443654324),(550,16913440948),(551,7708226811946787259666526789664825),(566,7627097173532180577970737516093496),(572,16980517096),(577,28455207006),(581,14351864145614343323654),(582,571996609764141094017264181270),(583,14499438098204019736582),(584,14315123789751604543522),(585,14942159955973048975366),(586,15089733908562725388294),(587,15089887040847405711394),(589,4722789852024635015190),(591,157783073013774),(592,3547451),(593,13087719582),(596,3449113),(597,3514649),(598,3547417),(600,3416349),(601,3514653),(606,4722789838828884639758),(607,3547423),(609,761937),(610,28992077918),(612,96217939001483),(615,511826555439896078721349335046181071298616),(617,163425616307353245215308726278),(621,1026927380286120084),(623,3547439),(624,1671288),(625,109412398870107956040917039),(626,14647165200672710262850),(629,4722789838828884672534),(632,3547447),(633,15302525131),(634,1914089222441615402),(635,138554573168849),(639,13208332681418425950255),(640,711649014735487006),(642,2028448957264014187361744988487686),(643,1053969321230467279),(644,3318087),(645,14942313105852063088706),(646,15052993570294320398402),(648,1035908187906162790),(650,1292563883072307222),(653,3481935),(654,3514703),(656,3383643),(657,264946977058585753522872246294),(659,3514715),(661,1089951383434608754),(662,1080944184179867760),(663,702641815480746012),(664,80273610948728),(668,3449191),(669,3481959),(674,1053922586415644778),(675,15705358563),(679,3481969),(683,3416435),(684,3449203),(685,4612194984015461736465),(686,13893214406),(690,114363102478407),(693,23287824478),(699,819723859510845494),(700,4612194984016132948048),(701,1035927975893524519),(703,28186771550),(704,11585118278274758623261),(705,113812541137055),(706,139103523438786),(711,1026919683100868776),(745,1540153),(746,4722789854223926640666),(761,2454431560583041301546289728946210),(776,576512432504389670),(777,827042477460491789297842208840),(779,56523997397979358288265270),(781,837749804301860922),(785,927821796849270862),(787,80273610948698),(790,563012083009699920),(794,34156102417216046910119953),(796,7464236255727811446930857741680674),(798,10670530575),(800,1135006073687965820),(802,2596457948433337590067419029135389),(804,8892375604000712163522),(807,1089956879381307423),(900,1360112928807968785),(901,3449209),(903,27717009502),(904,3088695),(905,576527280542302264),(909,38689869460746878073749542),(911,544999334170386526),(912,1080990919464599750),(913,127008895525006),(915,13651108582383788974135),(916,1360143716006092842),(918,28723642462),(921,10551947470165694996494),(922,1360145915297783822),(927,1657391190910009385),(929,4612231016111888195640),(930,28411490944055492919640078),(931,837771247731761298),(932,132506990739663),(933,1044962122311065775),(934,113811198828698),(935,1053937981860438159),(936,28412708595820634780811278),(937,3449143),(938,232760536037143348928926007322),(939,3416379),(941,3121499),(942,1134987379708313724),(943,6862904954082770862138),(944,1135011022429913244),(945,1135009373028253852),(946,4722789854223926706202),(947,127007553347786),(948,139103523545282),(949,3481903),(950,125358353014978),(951,126455515504774),(952,819735405792378934),(953,4722830405312002252814),(955,3416445),(956,3514655),(957,113812004135051),(959,138550545711150),(962,842260551895662682),(963,1597590),(964,932341340804694166),(966,3383631),(967,3416411),(968,1134993976173994014),(971,113813212225695),(972,113261375897646),(974,15302631627),(975,1026942225035681990),(976,125358285906118),(980,13208413754460270542886),(981,8633787858466026315806),(982,28411490926041094410125326),(984,12416630957),(985,576527279736995896),(990,2028404384168011861222355525255174),(991,2170465435547780508135207559380998),(992,13872528070710057934904),(993,1134993975368638494),(994,8633913992245169840270),(995,93698170950993854387904562),(997,1053944579064004651),(999,3121467),(1000,113810125013127),(1002,837765199746654367),(1003,3481963),(1005,109411771653779054783848495),(1006,3416427),(1007,38689574254271261716135983),(1008,9298086821201158496334),(1009,1914100217960792144),(1011,14020088508102268911676),(1012,1657393389933256784),(1013,127007486197902),(1014,14094229639),(1015,936862535503962271),(1016,1085497268005273808),(1018,86441553765684210439553055),(1019,132505044336838),(1021,131953543463056),(1023,12617957556),(1024,87421510361227),(1027,87421577486478),(1028,10671513742),(1029,1507501),(1031,6715263390866586460175),(1032,6715398548333900587023),(1034,132506453680322),(1035,14765629585),(1036,563016481593081912),(1037,13356005721448725102666),(1038,10551947470165694996502),(1039,104576695564619044209549341),(1041,127007687565462),(1042,96218677321870),(1043,16980050077),(1044,27918336094),(1045,12550865053),(1046,25569525854),(1047,4722929496601989464156),(1048,15200693646216236204092),(1049,38690238400127003955519517),(1051,4722789853673566847002),(1054,115462614106247),(1055,316950432973840415854866948125),(1057,1950088878576943126),(1060,13208413754460270772294),(1063,990879339733221515),(1064,1802321),(1065,12765561280205473407007),(1066,10671538315),(1067,38689094571355955815170065),(1069,15302492310),(1070,86441553675596823252877329),(1073,62266542682662579257655440),(1074,16980246733),(1075,38689094629935189449990173),(1076,63145348290971402350547985950191345693),(1078,2535581007851665260734022372622370),(1079,114852565094406983399596124),(1080,1080965077316993168),(1082,1080962878159519856),(1083,14094033031),(1084,1666456664415027250),(1085,114852675792886373922201692),(1086,8634008580482332352650),(1087,14094483479),(1088,1089975025887764626),(1089,96217939026059),(1090,132506453770434),(1091,4722911480553876996176),(1092,8560329705972183711912),(1094,125359158337730),(1095,132506923630797),(1096,4722888963654916227154),(1097,1612416766616059942),(1099,86441664338046867269173273),(1100,127558852821199),(1101,10671595667),(1102,499769),(1104,14020088512500852293692),(1106,1612398074985767010),(1107,819750800968704143),(1109,9298244509318241714379),(1110,1058460275534569670),(1111,1085492868549304514),(1112,111611101716619),(1113,113812742332555),(1115,125359091212482),(1116,1966313),(1119,2535600817311215543840439949131810),(1120,6715331001493094449206),(1121,114852675792881974466011165),(1122,125358218264711),(1123,2535600816102142132265419658395682),(1124,10671472775),(1125,1002758937318736161087940681743),(1126,125359158214813),(1127,100067638911030),(1128,13651153631026661310546),(1129,8486322025257252274310),(1130,1044962122311000233),(1131,129204831092790),(1133,102815008792718),(1135,6715331001493094588470),(1136,6899902026121131114550),(1137,14765645969),(1138,12349513885),(1139,851280396406726710),(1140,8892366596801457422541),(1142,10551947455322220896270),(1146,238047421874190),(1147,873796744135131270),(1148,114852675792886373519163437),(1149,87421711663243),(1150,1035943376841785478),(1153,87421308977242),(1154,8523413684433464967302),(1155,12550660243),(1156,127008761307302),(1157,8523413689381267292294),(1159,238047421874214),(1160,11437499272096421175334),(1161,15369625702),(1162,29922832695026112912244742),(1163,127558852665510),(1164,13060772240176380764199),(1166,1427417850506677007530128195947216313386287135),(1169,711647911263723535),(1170,927828394320977935),(1171,13577380161131920351249),(1172,4722789847075960176654),(1173,4722722293080878473238),(1175,8855274911783164182555),(1176,133052651946000),(1177,1089970077414260850),(1180,13208386729564038815782),(1181,810742502202146832),(1182,56826413423925238221193362),(1183,810742502202261534),(1185,125356406562984),(1189,2596457946922180315549132560752669),(1190,91819892392071),(1192,1134973634403524632),(1193,6774904225824438227951665614864398),(1194,112712559599764),(1195,102266325909520),(1196,824246152782233734),(1198,108864201736338),(1202,6936818046562083356826),(1203,8486321992267675230262),(1204,11745353863),(1206,8412557566959477219471),(1207,102265051635847),(1208,15385147569556775780426),(1209,1044962120163614886),(1211,1657391190910009447),(1212,711627570298839070),(1213,12765628834750780792858),(1215,896375582583995310105178890287),(1216,9298212923638247186507),(1218,851272699154243614),(1219,132503232036894),(1220,1085482419764977679),(1221,129203220398110),(1223,132503366434870),(1224,8486321995566612815926),(1225,7600878300365559554063),(1226,16242073755),(1227,132507057873090),(1228,37783396502000237560561704),(1231,12349530271),(1232,100615985537171),(1234,1080990919329906854),(1235,98416962224275),(1236,1135033558256984169),(1238,16980050101),(1239,623994928667391397285973442616),(1240,1053968764226060393),(1241,98967590600824),(1244,13087727775),(1246,13355924648408021327914),(1247,12617965749),(1248,1000293334364073782189368819741),(1249,9298248983227028275317),(1253,1026919682631073959),(1254,8412526040113757872262),(1255,8929151952371149840465),(1256,916151800327122249307646722098),(1258,1089956880120168541),(1259,113643749955257346237980728),(1263,4612231017210527318076),(1264,133601266843678),(1265,11437499272096421175318),(1266,4722776353871411855374),(1267,1053941280395296874),(1268,108203104088588605979025455),(1269,927840490828922958),(1270,1035927977906790439),(1271,86443951909967786085179406),(1274,1035891143395270746),(1275,85765866643483),(1276,8929151952371149299727),(1277,233104854622302),(1279,711654509138894875),(1281,6862891406993494630427),(1282,1035926881885814886),(1283,86441664356074460052430873),(1284,87421510344839),(1285,10671571079),(1286,1819518574713471015),(1289,222109000056931),(1290,247607957310063223079140941863),(1291,131956899332262),(1292,1914089222441812010),(1293,87421711687819),(1294,117570471175457090184601610),(1296,4612194984015730294826),(1299,95118293155988),(1300,6288294709540321106910483858055195),(1301,549957784193497929607120731413282958934050),(1302,122406174417886809864421391),(1303,16175038609),(1304,11585037196439035723823),(1305,16174006318),(1306,932341341543014539),(1307,932341341542989959),(1309,1080949679992332315),(1311,309517351944682983435171766286),(1312,38689094625413994817773590),(1314,927827290380263451),(1316,206716776947813),(1317,8633724794875492786192),(1318,15827716260403152658446),(1319,38689869402176441069002778),(1321,810742502202245148),(1322,9298240005716868702286),(1326,139100905865336),(1327,91282533384974781815054350),(1330,127558852591655),(1331,15200680128819680215100),(1334,6936786505969716838540),(1335,86443951909967786085179414),(1338,1080965076914143279),(1343,101167352160422),(1344,9298249016208349970488),(1345,131956899332303),(1346,9298212957725321977899),(1348,16980517101),(1349,5801279234161443524493926792945686),(1350,4722911480553876996152),(1354,111225898334045235177152615),(1356,38690238436166247341867100),(1358,127008760996006),(1359,107214464712849),(1364,594280737478681213076761198648),(1369,927820696128970767),(1370,128654538793098),(1371,16980041909),(1375,9297861642867312123931),(1377,7600842272124739649670),(1380,10551947454772330766350),(1384,9297870667660967288857),(1385,1080950782457413665),(1386,103916399558776),(1392,1134993977985957921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577925,get4 s2577925 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577925 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a0c26787e30acd 0x244c2e0827507a2 0xeac0b981770cd6 0xb4c270815b02f2) (w 0xcec19a8481074e 0x58c06280e7067e 0x3943e8405380a6 0x14c22d803e818b)) (q (w 0x6fc24285d4807f 0xfc38740538542 0x1224242870081cf 0x1b0c4bd86d282c7) (w 0x2afc369416f8df6 0x71e2b5897a8317 0x15aa0efc2750b89 0x1764343881f090e))) (q (q (w 0x19fc33e86850d1a 0x252a120c03f0bf2 0x173c30483f7090e 0xfc2ff85fd0c0e) (w 0x179c079858084d3 0x6f415e86d90d96 0x1cd40c2817f036e 0x27dc0f5874514be)) (q (w 0x12ec3b584b70eae 0x1b2a15bc03f13de 0x1f2c0df848500ba 0x1bfa02ec9f70f32) (w 0x20c15ec485090e 0x121c35e4319807e 0x19142de430f861e 0x52c56985c50b76)))) (q (q (q (w 0xc3a1adc03f04d2 0xc3e01f82bd105a 0x1b1c35b85230db5 0x12f403785988713) (w 0x17021c5c03f1482 0x8921c6c66b01aa 0xdaa112c03f0716 0x1cb21b5c03f020e)) (q (w 0x152420d438b807e 0x18f44bd43a387ee 0xbc43c68521064a 0x39429743a7807e) (w 0x3f40a184c901be 0xfc2b543b581ea 0x177452280528777 0xfc35d86c30d82))) (q (q (w 0x3f4150875480a7 0x9d43d943c3807e 0x17b42d485d7080b 0xbc41e14409807e) (w 0x16f420286668787 0xfc20483c30da2 0x1b441e185ec8813 0x14a21e1c409090a)) (q (w 0x169c4bd807111ea 0x6fc1e186d30316 0x19bc24284048787 0xf0c37d86f90b8a) (w 0xf7c13c802d00a6 0xf3c103820903fa 0xe3c14a840f119a 0x118422f845906e2))))) (q (q (q (q (w 0xc3c3614053807e 0xeee15e83ba861f 0x20ca1dac3b512f5 0xaf436685df07ee) (w 0x13d44fd43c3807e 0x9e42f481bf07ee 0xbc44bd83b501fa 0xed601f83bb0786)) (q (w 0x1c1c0c58163038d 0x71e01f83b50da6 0x83c222822f08ed 0x1d943d987130ade) (w 0x3f433782750e1e 0x179c15e83190542 0x1b2c37a86f90b8a 0xc3c0e3869f0df6))) (q (q (w 0xa6c53341c7807e 0xc6414082bb0e1e 0x5cc36d86e9090e 0xe0c466815b02f2) (w 0x71e01f8371038e 0xfac4bd82850fcd 0x1c3c3eb85270ade 0xfdc24389fb0e5a)) (q (w 0x14c0e3420f807e 0x14e230845f08b2 0x1ddc54282b700b9 0x12dc3a284b10eae) (w 0x91c0a089ef13ee 0x8240fe83df0f32 0xa5420788cd040e 0x117c22c8427071e)))) (q (q (q (w 0xfc209805308c2 0xeec4bd83c280bb 0x19da0a0c26913ee 0x148c0b180d50106) (w 0x1b4c38385cd0c1e 0x29020e3c03f0282 0xaf418c866f01aa 0x181c37d86cb0b8a)) (q (w 0x71e01f830f038e 0x1ba41c483190719 0xdc40e388cd0c06 0x118422f845900ba) (w 0x8240cd405d80a6 0x71e1c78295119a 0xaf40a0835b0bcd 0x83a0a0c30f15c2))) (q (q (w 0x1b6c374820f85e2 0x23340ad86c70d6e 0x71c1b881410706 0x117c22c805300ba) (w 0x101432f405388c2 0x1fc42da8485005a 0x103c1e7868d0d16 0x117c22c84610d02)) (q (w 0x1164207841f007e 0x1184340888d08be 0x121c1d383a2805b 0x20a41c9897080bb) (w 0x121c0fd82051112 0xce42c988b9007e 0x9d43a1868300ba 0x1a2c18c85b50cbe)))))) (q (q (q (q (q (w 0x1a3434382f106e2 0x1a1422c867f005a 0x1fc2016c45f08c2 0x103c20f88cd0326) (w 0x1e6401f8681111a 0x11640e3820903fa 0x19f401685f908be 0x90202ec05308c2)) (q (w 0xb402e8681119a 0x117c22c80530cfa 0x9d4246402d88c2 0x17601f808280a7) (w 0x9d402980dd1551 0x12142dc805d0ee2 0x1e1c27080d1071e 0x5400c82cf0d62))) (q (q (w 0xb4165800f058a 0xb601f845908be 0x14e01f81871251 0x972041c31111d1) (w 0x1d6c4bd40bf817e 0x58c38340dd8fce 0x56e038801a8283 0xaea0c9c3f70fb5)) (q (w 0xbc440d41c78486 0x5cc1d68888845f 0x122435e42418756 0x122437a42478d82) (w 0x1224366425d8df2 0x122430442698da2 0x122437642b78c1a 0xce42d2430f8de2)))) (q (q (q (w 0x27fc14543118912 0xd6e1c9822e8633 0xd20a0c2bd0281 0x18c0e7403585c6) (w 0x6641e6405f80be 0x7240b0406385c6 0x1bb40c386708393 0xb8e01f857e857b)) (q (w 0x181a1c4c7fb0ffd 0x1f3c2c0438d92f2 0xfc09b438f83ce 0x4ee01f813a826f) (w 0x4f209cc03f0271 0xfc1b6413d807e 0xdbe01f836e86db 0xc9a192c03f0649))) (q (q (w 0xfc1944327807e 0xe8e01f84bc8653 0x20621d3c03f0f59 0xfc24d43b5807e) (w 0xf0e01f87128777 0x20a21f5c03f0989 0xfc2414405807e 0x105e01f86128813)) (q (w 0x13aa20cc03f106d 0xfc4344433807e 0x10e601f883e886f 0x1f1a13cc03f04f1) (w 0xfc4334455807e 0x11c601f857888df 0x224223dc03f0e35 0xfc38f447d807e))))) (q (q (q (q (w 0x120e01f88968903 0x1d42246c03f12a5 0xfc4174499807e 0x127601f89de8937) (w 0x281a253c03f0ec9 0xfc2ad44b1807e 0x12ee01f8a20896b 0x1f7a1f2c03f07c9)) (q (w 0xfc31644bd807e 0x131e01f891c898b 0x1dca264c03f0c21 0xfc2ea44cb807e) (w 0x133e01f8856899b 0x293a179c03f05e5 0xfc3a244d5807e 0x13a601f89ae89cf))) (q (q (w 0x2a02275c03f1519 0xfc54c4503807e 0x148601f8a6e8a2f 0x1eca291c03f1465) (w 0xfc5454525807e 0x3601f800c8a6f 0x290229ec03f110d 0x29341c5403f807e)) (q (w 0x12ce259805a8a7f 0x150609b881d1405 0xc9a2a1c06f0275 0x37c295454b85aa) (w 0x153647d814701ca 0x12621e5c54b0795 0x141224cc2f1037e 0x14aa282c3570166)))) (q (q (q (w 0x24ca042c0850102 0x51a2a5c201040a 0x15460a1810d010a 0x4f42a9c4bf07d5) (w 0x156e12682d28aab 0xe422b0c6a90dc2 0x1aa43708563919a 0x15a6214852a8acf)) (q (w 0x2dc086c10d021e 0x182c2a682d3062a 0x159c44685c9029e 0x15842d186e10d52) (w 0x1aa437083468ac3 0x15842f581510b46 0xcdc20d45678b92 0x11dc15181670a16))) (q (q (w 0xf6c223844510da 0xf0c2a4856f07ba 0x19cc13a80e70a4a 0x1a9c36f870300ba) (w 0x159c1c883710c6e 0x1afc2b085c90bd6 0x1aa437085848547 0x168c35486e1068e)) (q (w 0x17242b085eb02a2 0x1c0a151c2a30e0a 0x1c8c37743378912 0x174339827509d6) (w 0x2242e486e10e06 0x193c30583370546 0x15842f581510b46 0x82437e42a38b92))))))) (q (q (q (q (q (q (w 0x17ac0a885a30546 0x1062151c5c90ac2 0x6841994561837e 0x159e1ca86f88343) (w 0xa322b5c52712f5 0x25ea0ecc1d903ae 0x116c350456d86e2 0x5400c801a8ae3)) (q (w 0x15d603681388ae7 0x148629085410cfd 0x10122a0c54f0811 0x3e4241442f885e) (w 0x13d627a84088a9f 0x15e60888a0911b5 0x20c22bec7d70811 0x15fe1fb848701ce))) (q (q (w 0x25cc1cf81ab1111 0x14741c541ab88c6 0x175607a836c8b5f 0x183227ac2f109e9) (w 0x6bc4a145f58f22 0x3f41b646118576 0x187e21f849a8c27 0x502312c79d065d)) (q (w 0xe4436e86a50ed2 0x18c6279832e8c5b 0x18b20d5c4610355 0x504006462d866a) (w 0xdec2f3400d88ba 0x15f41f6463d8df6 0x15f642183ea87db 0x1692322c2170831)))) (q (q (q (w 0x1c0a325c58704ea 0x35401f464d890a 0x6bc1258932807f 0x1b4273464f8576) (w 0x194e03f83288ca3 0xb8a1d3c06d074d 0x154c39946558e16 0x1d5c10683188caf)) (q (w 0x1a42131c4b704c6 0xce419343198656 0x264403874c896f 0xb1416383328cb7) (w 0xccc18583308cbb 0x1a4e0d488708d1f 0x1a6e43a84891365 0x5041028ab70402))) (q (q (w 0x652385c05d0d8b 0x6560b981410d5a 0x63e13f8459031d 0x139a0cac4890329) (w 0x1b415d82b5125e 0x6fc4cf82b7029e 0x116c0c7825d04f2 0x65434385a10b8e)) (q (w 0x17413f82470282 0x2e410e418f8e16 0x139e3b48420832b 0x112e55b84590896) (w 0x1b7435288750566 0x112a385c141156e 0x12243728a5d0d5a 0x63c02e81410e16))))) (q (q (q (q (w 0x112e13e8a7e831f 0x26cc385c4850c81 0x63c101844b0e1b 0xf04212470f80ba) (w 0x2e41c387a1062e 0x1894015876f139a 0x80c19f82950722 0x1c12015c18f0e1e)) (q (w 0x81c01543c18c9a 0x3dc328402b831e 0xcfc14a85848c9b 0xac19f83190b0b) (w 0x2adc4f5402b831e 0xac0c782070406 0x1c3e24286c08ca3 0xac32886c300ba))) (q (q (w 0x34015c18f03fa 0xa943858ad4831f 0x1c2e38689bf0ca3 0x2adc4f5817b0b09) (w 0x17410382030e16 0x87a015c18f0056 0xaac328417b8232 0x87e14a840e831f)) (q (w 0x14da207c2950fe1 0xcfc0c64537825a 0x145e2438516831b 0x141229ec4890a79) (w 0x122423645058582 0x6001800088db 0xcb2001c16309d1 0x58e1a080890442)))) (q (q (q (w 0x20a110c48909d5 0x121430f408385a2 0xbee16782fa89d3 0x23e2000c0050001) (w 0x80c3864005853e 0x13ae0a082bb04fa 0x1a2a188c3110c59 0x24bc24485ed01ee)) (q (w 0x12242d040f7825a 0x1214369461f8b4a 0xdd4285462d8da2 0x12142d2437586f2) (w 0x82436243798b4e 0xde455b893a8ca3 0x1944015852300e2 0x1a6a389c203040e))) (q (q (w 0x2adc13c81f903ee 0x1c4c30f814100e2 0x24fa328c02b0ca2 0x172389c93b00de) (w 0x121434646518ca2 0x12142f647158d16 0x1c5e31680fd0316 0x3440be849f0279)) (q (w 0x9f4328844b04ca 0x13ac38682450a46 0x81c38587150e2e 0x17d2132c05d0406) (w 0x1c3413e8265133e 0x996101820700ba 0x135c1c8878f0ad9 0x9f624c8735066a)))))) (q (q (q (q (q (w 0xbfc22d80fd13ce 0x2adc1ac8a5308ba 0x148c103865104ca 0xaa132c02b0406) (w 0xd64291865104fa 0x80c10382650172 0x127e386805c8897 0x80c13280b908b6)) (q (w 0x12c53644eb840e 0x1c3404e82b50adb 0x5140a1805d0052 0x3d4083893f1342) (w 0xbfc27589e70896 0x78c104802b063a 0x99405c83590a46 0x127a1acc203040e))) (q (q (w 0x99405c835908ba 0x3405cc2070406 0x17b424485e8801b 0x50422c819484cb) (w 0x1a2a0cac0b900ba 0x267a1acc6870912 0x98c476444b84fe 0x187c22582b7029a)) (q (w 0xa6c349819504ca 0x9fc36283590576 0x9a400681f90ca2 0x9720cac05d0172) (w 0x7dc13c849908b6 0x2adc1ac81950d36 0x1b1413481410622 0x194405c800d00ba)))) (q (q (q (w 0x65c1e6400d8056 0x65613a83c28173 0x19f20cbc1b111a9 0x6c62fe86b3020e) (w 0x1b4a131c5530271 0x3541d1427f9302 0x18144eb860c8623 0x112e4ff84cc8787)) (q (w 0x270224fc6550785 0x13cc0b144eb8472 0x275438241638682 0x154e446864889e7) (w 0xbf20ccc19903e9 0x89c1a981210a8e 0x15bc3c783e48243 0x27fc07384050896))) (q (q (w 0x17d423085f90542 0x1da430785ff06e2 0x180c2fd88cd0b9e 0x1f0c28b422793c2) (w 0x89c30583710c0e 0x17ec3b4860f0c12 0x85c1c742fd8c06 0x1e3c21b80c6871f)) (q (w 0x39c2b7860b080a 0x121c1f584a10bfe 0x89c3b4860f0c12 0x180c2fd88cd0b9e) (w 0x127430540c785fa 0x183c113860d06e2 0xbf630185fb0ed2 0x9ac15d82a5130d))))) (q (q (q (q (w 0x114c1e781aa8897 0xaec0fe80e70abe 0xa6c225860d0bf6 0x1f0c1c785f905fa) (w 0x182c063860d0bea 0x17fc00685f7044e 0x23342e787690c1e 0x103a063c6030bf6)) (q (w 0x132a17ec4e907ea 0x7f417e82791312 0x183c063860506e2 0x182c30687690bea) (w 0xbf630185fb0bee 0x9d417e849f0c11 0x17d430680c70b56 0x180c2fd87690f86))) (q (q (w 0x31e00685f70c16 0x18d43374227844e 0xbf633885d70b22 0x1be2225c0090341) (w 0xf4c31d86ab07f2 0x106c1d283d107aa 0xbc419243a5883a 0x3e44ff85d887a7)) (q (w 0x178c2ed876887ab 0x19ec3b443f9870a 0x80c30f449f8d02 0xf5433f45178402) (w 0x6fc26643d593ee 0x3415a87fe8c07 0x9e01383b68c6b 0x16a413a800d0bad)))) (q (q (q (w 0x69c0d283b8876f 0x18ee06b8914834b 0x112a324c9670cdd 0x2640fa88d30066) (w 0x19460df87288897 0x1a4e2538a150999 0x1072362c3cf1149 0x1f0c1e145418a82)) (q (w 0x168403686088787 0x2404880c88e17 0xf1c0d989a48193 0x8ce1198a2a8367) (w 0xede2f683b70769 0x1cd43948a2d1425 0x1822271c4e3037e 0xf4a38cc60f08e2))) (q (q (w 0x231238dc33900e2 0x1c76484890b114e 0x1c7e01682df0f3d 0x167a392c0df1045) (w 0x1c92395c6bb00e2 0x254047816506a6 0x23f2392c3ab0e46 0xdc035472d8186)) (q (w 0x39408c852a806f 0x15a2035c147028a 0x241c03581430232 0x241418b840e8ad3) (w 0xb5416983910dfa 0xf4c1948335139e 0xf04178838b0a3a 0x1bdc35f845d0d9e)))))))) (q (q (q (q (q (q (q (w 0x118c046808f073e 0x2142b480290a56 0x1b84483806b00ce 0x141a035c00d0d52) (w 0xfca042c39108c6 0x1e742a983bf132e 0xcfc1c884650f42 0x132c3778085077f)) (q (w 0xcfc1c8862500ce 0x19cc1e086a90dc2 0x286c44d852a8ad3 0x34339452b85f2) (w 0x34483822c8e5f 0x1cc415281c68e63 0x22040e3822c8e63 0x121c22e87048e67))) (q (q (w 0xbcc13a87028e6f 0xa8c2e4800d0ce6 0x83432c85a300da 0x88c2a587310c16) (w 0x1452179c00d0e66 0x120e06a848304ea 0x172400683110ce5 0x1456035860a8623)) (q (w 0xa8c37e87370622 0x17c12481228623 0xa6423186110576 0x17ac154843301ea) (w 0x1b841f584bf0a9e 0x3433980d505e6 0x182c151806d0b46 0x172432c831100d6)))) (q (q (q (w 0x17e37e83370d9e 0x18942b484630e9d 0x1b8419f83910b0a 0x80c00686590d52) (w 0x354495405f80be 0x17c35f82a30a2a 0x172400686730cb2 0x17c22e83c080bf)) (q (w 0xf04354858480bf 0xe14327842080d7 0x9f2091c2b50406 0x1ac35f820913f2) (w 0xf0409185eb01fa 0x1bda035c6cf0d12 0xf0432c806b08b6 0xcdc37e406b80be))) (q (q (w 0x14cc4bf406b80d6 0x854079849303b2 0x182c0a280f50832 0x5fc033806d00d2) (w 0x132432881e9030a 0x19cc36f86a70c6e 0x128426f81bf001a 0x1a620487d707d6)) (q (w 0x3d408381450c15 0x1dc0ec89148247 0x242435f84f5137a 0x8c40918419042a) (w 0x6140bf86ef00ce 0x19440f4893302fa 0x168c10282010992 0x1b3c006867300d2))))) (q (q (q (q (w 0x137c1cf8689037e 0x1f5c1f183eb0942 0xa8c32b40698812 0x168c367860b00da) (w 0x1a4c44e83ba84fb 0x137c0f481eb142a 0x4340a342f387d6 0x1a9c17980d10286)) (q (w 0x9f400686730dbe 0x434033854c821b 0x59a086c68904fa 0x5fc1dd810b04da) (w 0x7ac0db8287030a 0x17241f584df03d2 0x48c0a1806701a2 0x1a9c31b810d01ea))) (q (q (w 0x1b3c00686730dbe 0x17c344806b04fa 0x16142b4410b8cb2 0xbd2086c00d0d52) (w 0xc1412c81eb003e 0x133434982150092 0x160423788c304d6 0x1c1427987630542)) (q (w 0x19cc36f86a70c6e 0x17ac07e8069001a 0x13c426f86cf0d12 0x10143bb83eb0942) (w 0x1bdc08687fb08b6 0x17c085865900d2 0x9f40ed831d00d6 0x196402f868900d6)))) (q (q (q (w 0x1260688862803f 0x3f400f89f905e6 0x1a9c13e810b0bd6 0x1a2400686730dbe) (w 0x196402f806b0d9e 0x5fc11887bc803f 0x24cc0de81b7030a 0x81410081e903d6)) (q (w 0x19cc36f86a70c6e 0x19c0548069801a 0x50c0a3804f0236 0x1a241f584df01a2) (w 0x96413885c88217 0x129c34981b701e6 0x19cc1f584f1099a 0x43635386df001a))) (q (q (w 0xa8432784e70e09 0x1dc100810d0536 0x1a9c08582f300fa 0x19cc35486e10dbe) (w 0x1a242f580fd001a 0xa8c3fa40778d9e 0x1a2403b860b00fb 0x1de1c587790d9e)) (q (w 0x34403e85510c15 0x1fc295860a80fb 0x19cc36f86a705e6 0xe2c3bc807d001a) (w 0x48c033806880fb 0x137c03b807d0212 0x1a6367868907d6 0x19c04486570c15)))))) (q (q (q (q (q (w 0xd0447182a30c4a 0x1b8400f80690d7e 0x1b3c02f86890cb2 0x51c305401f80d6) (w 0x10cc057836e80bf 0x1a61c585270202 0x18c2035c06707a5 0x7f400f4077867e)) (q (w 0xccc02c81a080fb 0x1c8c0f9890880b3 0x42619d88ac8203 0xab415d824909b5) (w 0x7dc0fc89330217 0x43600f86a90dc2 0x12bc1ee800100b5 0xb8c07380ef0952))) (q (q (w 0x1b7c3538637139e 0x16e006867304ea 0x1c0c02d82df0ab9 0x24c416983010b92) (w 0x7c35486e103f6 0x3f4150807d0dfa 0x1b3c08685eb09e6 0x16e34483c10e0a)) (q (w 0x1bdc25a81010d7d 0x1b842318931073e 0x16c38286fd003e 0xfc02f405b80fa) (w 0xd7c2e487030912 0xf1c33981f30546 0x1b3c45c874b078a 0x116c22e839f0d12)))) (q (q (q (w 0x7c03e86fd00b6 0x7c11086ee803f 0x7c03e86fc803f 0x7c13a85c8803f) (w 0x102c207401f8e06 0x7e00f872e807f 0x51202dc1070279 0x2544240405f8ada)) (q (w 0x7a03ec5cb08b6 0x170c03e810188be 0xb4c17b876700fb 0x4362dd85c10b72) (w 0x17042dc82610b75 0x48c54a85c68247 0x173424280e70a92 0x172c2e185c508b2))) (q (q (w 0x14ec2b288488247 0x16ec3b684890812 0x4f62e585c10b72 0xfa411c81d50be5) (w 0x15bc3eb845108e6 0x39c20483570abe 0x12141da84e908fa 0x103c2e683f5087e)) (q (w 0x17042db85ad05f6 0x170c1ca85cb0602 0x75c17383a483ab 0x9c1f6884907ce) (w 0xbb42a4853b0fae 0x39c20484430882 0x12241e88481027a 0x7c1ca81d50b8e))))) (q (q (q (q (w 0x172c2df85c30246 0x16ec3b682d30602 0x48e2e285c10b72 0x1db409182df0f41) (w 0x48e2e085b90b76 0x48c0c6810d0b8d 0x17042dc85bb0eda 0x2054203840e821b)) (q (w 0x16e4169807d0b8e 0x1954228407d8b82 0x116c2e6843f090a 0xf3c2e5845f003e) (w 0x17042dc82d3111e 0x231c28582328247 0x11d423983730806 0x16fc2db85ad113a))) (q (q (w 0x1564073856f087e 0xf6c0d3848905c6 0x39c2af84510b7a 0xc0400f843f076a) (w 0xf8c2e085b905a6 0x172c244807d0766 0x1f622f81230b8e 0x1f603e845b0b99)) (q (w 0x19c32981470b55 0x161c03785aa8247 0x48c13c81fb028e 0xb541af89e500ce) (w 0x146c22883cf078a 0xbc407384090abe 0x17342de843f090a 0x118422e801f073e)))) (q (q (q (w 0x43403e85c50b96 0xb5428d83228247 0x122419c87210812 0x22142e3413d8826) (w 0x161c22c839f027a 0x17142e582d3102e 0x1da42de807d021a 0x22120c6c5c10b72)) (q (w 0x12720eac5c10b72 0x16a400f81f38542 0x7541b888cd0e3e 0x172c2dc85c1102a) (w 0x6342e681230b6a 0x8ce1cf813c83ab 0x102409e87d706b5 0x16a42ad8587090a))) (q (q (w 0x7542e383f70872 0xbc40c685cd090a 0x170409185b50b7a 0x1f42e285cb0b72) (w 0x10fc2bf4123821a 0x161c0168816827b 0x16e416984710672 0x4342e2831d0b82)) (q (w 0x170c2e583d100fa 0x11642e6418d8246 0x17320c6c5c7031a 0x171c240843f08ba) (w 0x170c0c6801f0b96 0x6ec1f441d58246 0xb5c286849707f6 0x69422087d71092))))))) (q (q (q (q (q (q (w 0x120420485390476 0x7542da82e30a4a 0xf440c6801f072a 0x16dc2d685c70912) (w 0x16e416983010b7e 0x43403e85c50b82 0x6362e581230b86 0x10b410b821304f5)) (q (w 0x14e42ac8005034a 0x10fc07382e30ade 0xfc2e68485076a 0x16fc2d6801f072a) (w 0x2212002c5cb0b86 0x1418e803f805a 0x48c0c688150b6a 0xb4c03e85c5021a))) (q (q (w 0x1622e85c10b72 0x7f42d880710995 0x8242c3800d0b66 0x63409185c3021a) (w 0x172c00285cd090a 0xfe01f801e800b 0x8ba03ec5af0645 0x118400f410d872a)) (q (w 0x121c15084a68247 0x13541b2842e831b 0x69621f8217093a 0x138a0ddc1bf098d) (w 0x137c3eb8217042a 0x6ee1f584090376 0x7562c8806f0cc9 0x28a109c00d0711)))) (q (q (q (w 0x8ee37a86db0d42 0x98637d84850df1 0x104c12e423b8476 0x28c1ac423b8476) (w 0x8ec0df86810cf6 0x1214356427b88ba 0x5cc386427d8d62 0x34c3df428782f2)) (q (w 0x7ac01c800102fe 0x14a403884df095a 0x19dc0b786c30bde 0x56400686e70d5e) (w 0xd2000c23b0382 0x97c07287ed10ee 0x1b040a88a3f018e 0x424285ed1566))) (q (q (w 0x103c07a8995010a 0xaec13582430532 0x63c1bc803d0462 0x18b410382090e1a) (w 0xc041c1831706e2 0xa1c1698815110a 0x504101846104fa 0x9ec11d81b5000a)) (q (w 0xd638786c28003 0x1c5201ec42708c9 0x8ec0df827b0002 0x19c424486748003) (w 0x12142e54085801a 0x116411540c78b9a 0xaec121845d02df 0x90c386422b801a))))) (q (q (q (q (w 0x19d211dc203040e 0xaea12fc677090a 0x12115c22b0476 0x269c3a3423b81aa) (w 0x50205fc00d017e 0x534326427b8456 0x1a6c513851704ca 0x90c0d780c10176)) (q (w 0xd6415b82bb01e2 0x11741158001001a 0x117405f40bb84f6 0x2ee13d80bb0576) (w 0x2fe00682ab02dd 0x53605d8141048a 0x1c320b7c00d04bd 0x2ec12281dd040e))) (q (q (w 0x2ec12280bf029a 0x1bcc24286f08177 0x53619f832e817f 0xb5455a80091209) (w 0xbc407a83290532 0x1e3c28e800d12f6 0x1c40f484d709ba 0xe441b8871d006a)) (q (w 0x9f400681ab0846 0xaec1308379050e 0x11841cf80010412 0x80c103818f0c5a) (w 0xb3205dc0bb03c6 0xef401a82d5067e 0x13643ee8539137a 0x61c394839509ae)))) (q (q (q (w 0x7c31680bb017e 0x9840b7800108c2 0xf7c10f83908177 0xe5401f418f867e) (w 0x63c01a862d137a 0x2fc39484d70fba 0x5bc13e8001040e 0xfe1308203050e)) (q (w 0x2334316871712f5 0x1e3c442827d06e2 0x403881e909ae 0xde4101828704fa) (w 0x2ec38a82610412 0xcfc28383908177 0xfe01f80bb006a 0xb1416387f70d21))) (q (q (w 0x28c1d684788177 0x63e22c801e8147 0x6ae0f182410e39 0x11e20d7ca89007d) (w 0x1da20eec03f0846 0xa54006840f033a 0x6bc01f81dd03c6 0xfe10381dd0722)) (q (w 0x1f742ab8367051d 0x5dc34d419d8eae 0x120d7c17902e6 0xa3c27e87790962) (w 0xd6410b800101ee 0xfc1328085031e 0x61c54e830e81ef 0x13e43a9825b02fa)))))) (q (q (q (q (q (w 0x51c07a80d1051e 0xe7c0008067028a 0x11741ac8217084e 0x77601f8085031e) (w 0x13ec101c76b03d1 0x9a20eec1dd0002 0xadc0ee828f01fa 0x85c000826501ee)) (q (w 0x2140c7845d06b2 0x109c0b8821d007e 0x135c39440f7831e 0xc3c10b8395033a) (w 0x1174444835904d2 0x21400081e3001a 0x63c213839f04ba 0x607b803f07c2))) (q (q (w 0x3de15982af0d35 0x601f80010281 0xfe404811b0289 0xe9a0b8c45b0001) (w 0x4020cec0d5029e 0xaec1528715042e 0x412d825904d6 0xb4a0eec75302de)) (q (w 0x50413e88850106 0x1f541df8ac2843b 0x87422f84630852 0x13640ee80d1028e) (w 0x5e40ba800103c6 0xde40ce85f504fa 0x5bc06381410412 0x1c403b8034833b)))) (q (q (q (w 0xde40ce81eb00ce 0x1de0a081790412 0x1da0cec4890b8d 0x205c169407782e2) (w 0xf8c2b8827c83bb 0x7a40de8038843b 0x13b4277876b0956 0xb4c180804913c6)) (q (w 0x1f541df803500e2 0x85c2f784830bea 0x1c5400f88cd0316 0x8740f1846308be) (w 0x121437386af0002 0xde4063816f04ea 0x221201cc17902ea 0x55c0bc8039043a))) (q (q (w 0x8240b78187017e 0xe60b880770002 0x341f7841f1111 0x61c05f800103c6) (w 0x1260b8807702de 0x160415084b309f9 0x158c1b885ed0e2e 0x85c211862d0722)) (q (w 0x5bc0bc8001043a 0x1b8c3558707018e 0x5fc0ab84630e2a 0x5bc22f801f030a) (w 0x31e000820906f2 0x59c24980b30515 0x10b40db81bd08d2 0x12842ab81e90862))))) (q (q (q (q (w 0xf2c28f851909be 0x7c38a82170726 0x8c4006888902de 0x6140bf815702fa) (w 0x117c37186ab0e0e 0x78c0b78187017e 0xcfc5598035066a 0x1dc0b880c7084a)) (q (w 0xe400080490412 0x50201ac00108c6 0xd601a800108b6 0xa040b8880b0e19) (w 0x50201ac00d006a 0x172a01ac035040e 0x116c01a4039833a 0x1fc02d40018002))) (q (q (w 0x1fbc2c1876c806b 0x9e417682f1048e 0x216a024c1af0002 0x14a427889e301a2) (w 0x99407e804906da 0x10841b88381070a 0x21415d826b0496 0x7dc0fc869b035e)) (q (w 0x116c12e845d06b2 0x7f41348459003e 0x278a024c00104f2 0x217425c87530ba6) (w 0x9a402482b701aa 0x11741ac8459003e 0x7ec042861f0072 0xe6000827903fa)))) (q (q (q (w 0x3da024c1f704f1 0x413c81fd03f2 0x7f40a040398072 0x601c800104f2) (w 0x58c47182d1070d 0x234c18e802a8073 0xe2c3bc813900ce 0x45c306800b01ea)) (q (w 0x17b2015c0010766 0x45c306802b019e 0x2f4378402b8226 0xcc0d0402b8056) (w 0x1de04b8a3700b7 0x14c4372802b12d9 0x2164128a35012e 0x2ce11181f71365))) (q (q (w 0x2140598ad50531 0x1dc298402b8056 0x402e80c880ef 0xcc421183e080bb) (w 0x24402e82df078a 0x1184231839f00ee 0x1b42015c0850056 0x17600086f9024a)) (q (w 0xf9c1b4846b08f9 0x417884090fae 0x1394175807c80ef 0x71426984d105b2) (w 0xb8c29c82f107da 0xcd420740858002 0xd3c042804100ba 0xff41ff807706a2))))))))) (q (q (q (q (q (q (q (q (w 0x4341f386ff07ea 0xbc420483ed0fae 0x11741ca87070da2 0x118400f84630df2) (w 0xa0c37186ab0de2 0x401586c103c6 0x403f826280bb 0x246000854080ef)) (q (w 0x1bd2059c24f0575 0x100424d40bd9362 0x188a05fc00106ee 0x7942be40c782b6) (w 0x33e0008645042e 0x5140a380f501a2 0x10ec00f40f780ce 0x56e213839e8283))) (q (q (w 0x115a0b1c4270459 0x4228416f8002 0x676000845282e3 0x106a0d7c353003d) (w 0x423b41c58002 0x87e0008472843b 0xe8a115c0010839 0x109c1ce422d8002)) (q (w 0x91600087c08487 0x39a123c0010775 0x41f540e78002 0x97600082e2849f) (w 0xe2a12fc0010809 0x420442618002 0x996000841884c7 0x10da134c0010865)))) (q (q (q (w 0x4092427b8002 0x9f6000847a824b 0x270a143c001124d 0x4253428f884e) (w 0xa8e00089e4852b 0x12f2157c00107c9 0x426442b38002 0xb360008a48856f)) (q (w 0x24aa16bc0010995 0x426642d98002 0xb9e00084ce85c7 0xa175c00109a9) (w 0x109c2814003884e 0xbd621389d085e7 0x230a17bc0010a49 0x8fc00f42fb8002))) (q (q (w 0xc062138428847f 0x14a016c02d003d 0x411240538002 0xc160008644844b) (w 0xfb2187c0010a7d 0x427a43118002 0xc8e0008554862f 0x158219bc42706a9)) (q (w 0x443d43538002 0x656000819486ab 0x7a1abc0010cad 0x430141218242) (w 0xd6e000869286b3 0xf0a00fc725003d 0x403443658002 0x8ce213823280d3))))) (q (q (q (q (w 0x113a03ec00100f9 0x40d243678002 0x600081ba834b 0xc120ddc0990e45) (w 0xf4c3134369836a 0x14b413083390a3a 0x241c00d85450c46 0x21c033808d0132)) (q (w 0x7f42318969028a 0xdde073856e810f 0xde61bd856b04c1 0x3d41bc845d0eb9) (w 0x118c2a2878502f6 0x25a408c81ed0c46 0x1dc2043c087022e 0xabc146438392b2))) (q (q (w 0xa3607e837b0542 0x2404681cb11a5 0x98c1ca8a18811b 0xabe35c86bb0397) (w 0x1f5c18b89f507d1 0xc5c33f438784c6 0x1ddc10e43178cfa 0x91c13a85bc843b)) (q (w 0x63c3688667042e 0x341c4c45d0cfe 0x884364438b81a2 0x1b44366815b0366) (w 0xe4e135845b031e 0x199a1cec3d11271 0xe4c0be8911001a 0x63c12784f104d6)))) (q (q (q (w 0x17fa1c9c45d0cfe 0xd4c51480f50286 0x26b44e5439f837e 0xe7c13c81f70322) (w 0x1b240068667042e 0x1b2c363817d073a 0x93c27884df0d9a 0x63c36882630a76)) (q (w 0xe2c22e867f08b6 0x285c36441918726 0x1b2c0ad839d073f 0x1b44131853b0d9a) (w 0xe8e0c7819108b6 0xe8c1298221073d 0x64413386670712 0x56c368838b0726))) (q (q (w 0x64622d86cd031e 0xd4a133c1fb04f1 0x227424e4389842e 0x19d41c5c677076a) (w 0x19ac33187688727 0x4fc1af8330873f 0x7cc1cf8676827f 0xdc433a85d70cbe)) (q (w 0x19d41cf838a8747 0x142c275438b86e2 0x4f41ed837f06fa 0x19c20d3c1a706aa) (w 0x19a433781a703fa 0x118c33b86610c2a 0x39c2af856f02e2 0x117433b8577076a)))))) (q (q (q (q (q (w 0x16420d3c6750bae 0x19ba1aac151102e 0xcd430b8463024a 0xe4448380670cce) (w 0x199a1bfc8e1028a 0x17dc1d2c811061e 0x51a1bfc81706fe 0x17dc1d3c0e50602)) (q (w 0xd5440b837f074a 0x198c33582d3000a 0x69e0d3838b0bae 0x9dc46343558746) (w 0xed410f817106fa 0x1854150857703e6 0x157c33a85d70cc2 0x7ce32f80e70ade))) (q (q (w 0x64407782331321 0x7cc33b845b0cde 0x19c419a876d0cca 0x19d400288850722) (w 0x205c2c881a701ce 0x198c33582d306aa 0x53c076813a834f 0x19c42c88811082a)) (q (w 0x87c4c788cf03f2 0xaec14d82ad11ce 0x15bc3bc81710b66 0x98413584a50abe) (w 0x69c21f83b501ce 0x19c2076c6750bee 0xcc433686490156 0x754391833b01c2)))) (q (q (q (w 0x9741ab853900ce 0x53c333845d0cbe 0xb4c2ad845b0b22 0x198c33585b30cea) (w 0x3b433b85f7034e 0xb4c18a80b68157 0x69c1d388c081c3 0x19ac1c880e10156)) (q (w 0x2ae0d380ab0cc6 0x2ac1b883850725 0x19ac0ee40ab834e 0x69e1cf80ed8cc6) (w 0xad4210824b0c69 0x16ca0eec827073e 0x7742eb81f382a2 0x16420d3c1a70b22))) (q (q (w 0x175c07681dd83e6 0xe4055802c81db 0x175c0ee80ed034e 0x175c0a585b281db) (w 0x156a076c0ed0bee 0x3b40eec6630cd6 0x14f448b866c83e7 0x87426b42338cea)) (q (w 0x2841c8873506e2 0x86c3328233066a 0x2860d3867707ee 0x190c05081010cdd) (w 0xaa40d481f90cbe 0x1ffc45c829b11ce 0x263c33880ed0156 0x42a050c1f30b22))))) (q (q (q (q (w 0x28407686630cd6 0x3b646688b68143 0x402085c6630cd6 0x233442841a98156) (w 0x6a4130851d091a 0x199c08586630cd6 0x51c46f81448353 0x6a4033806f0bee)) (q (w 0x42c33281dd0b22 0x6a603882d68217 0x1b420eec06d05ad 0xe220f9c5ed01fa) (w 0x86e17f89e7020e 0x1ffa067c0cf0645 0x3f410b82950536 0x5cc2f1845d05fe))) (q (q (w 0x340d3838502f2 0x9d4123421d8402 0x8ce3c380d109c2 0x8cc10b845d093d) (w 0x8743b485b90702 0xb4a0d3c00d034e 0xe040d386c70d2a 0x177c0a885bc834f)) (q (w 0x1654169421d8b32 0xfe41c081510b36 0xf220d3c005034e 0x5fc0f5423382b6) (w 0x4ce0998a1d0922 0x10b213bc28503d1 0xacc0db8397141a 0x124c29982770512)))) (q (q (q (w 0x4c407f8187030a 0x33c123825b0206 0x128427884df042e 0x33e12e8559049e) (w 0x8f448889190859 0x124c09985330472 0xbac18281b7037a 0x36c06c812f06a6)) (q (w 0x137c2788559019e 0x33e10b824f04ba 0x97207fc3790a89 0x24c0cc41038ab2) (w 0x4be1bb87e68127 0x1382098c3f70395 0xeb43a4413385a2 0x48c1144199875e))) (q (q (w 0xec41d581790282 0x8f64bb86e48473 0x287448981830921 0x91c14f829d0386) (w 0xe8414a826504aa 0x13c433586970c52 0x1b1c083800d049e 0xe4419a84c48307)) (q (w 0x5041a6836b06e2 0x1b1c1d883ab041a 0x66436e825f0f1e 0xa5444e81828387) (w 0xa0c083803d0386 0x60e1f186c708ce 0x13a41bd882b0bc5 0x4ca0e1c26b0dca))))))) (q (q (q (q (q (q (w 0x1a0409181c3076a 0x5cc49f86c70306 0x1b741fb817902ee 0x3412041838332) (w 0xa6c2e9819c8387 0x5e408082eb051e 0x119c335817702e6 0x157c37284630d02)) (q (w 0x4cc1e8800d01ce 0x41c0cc86dd1226 0x60c36d84630d02 0x5dc0b9893f0d8e) (w 0x20f4469418382f2 0xbb41a680671132 0x214c1b581a7061e 0x6d423f837107f2))) (q (q (w 0xbac18282790536 0x97c3c7818f0436 0x1a04363810708b6 0x24fc0c186e908ba) (w 0xec40b983ab02f2 0x19ac1d783ad02ee 0x22744f14183801a 0x3d4068819d85d6)) (q (w 0x19ac04c874d028e 0x13c422e8681031e 0x86e0068183049e 0x6fc07b80531409) (w 0x1b6c10d82790386 0x117422d818f0d02 0x19ac0bb817302f2 0xb5a10dc183001a)))) (q (q (q (w 0x70c502818301ee 0x5e40b9817703c6 0x4ca120c00d0cd6 0x1a0423186db073a) (w 0x281429c81870482 0x5e40f181c304ba 0x34335817702e6 0x9e2099c1990dba)) (q (w 0x60c0998241810e 0x93c278819c84cb 0x1d3407a866b033b 0x9e404c814701a2) (w 0x1a040c1800d0266 0x22cc43e413384ca 0x51c11c836104cb 0x40400680990cb6))) (q (q (w 0x8f20c1c1830266 0x152410d864107ee 0x4cc08086db01ce 0x70c50281990dba) (w 0x5e40b981770306 0x24418f82d68267 0x1b940c1c3d10f52 0x19ac12e8539030e)) (q (w 0x3409986b704f2 0xd240d4859a8333 0x19ac1d783ad084a 0x1b7409986b7001a) (w 0x1b5a0ccc2790332 0xeac1d681991112 0x24ea0ccc173001a 0xb5428d84b703f6))))) (q (q (q (q (w 0x7f41e282630dba 0x5dc0b983ab02f2 0x66409986b7075a 0xce407380ee8353) (w 0x4cc35b86e50b36 0x1b940cc83d103f6 0x5cc0bb81a9140a 0x7f40cc40ef82f2)) (q (w 0x6a407786dc8353 0xd74175823881df 0x51c404868101ea 0xa6c3898087028a) (w 0x5cc0bc87ff03f6 0x664006866b02ee 0x3bc03381330d6e 0x4042a3814081df))) (q (q (w 0x5ce077855a8267 0x1db20bbc0ef0ed1 0x3bc169417981de 0x5e07780168333) (w 0x2212009c0ef0025 0x3bc44641a981de 0x86e077858e8387 0x22ba11cc0ef068d)) (q (w 0x3bc3ce423d81de 0xa16077896c84ef 0x2332074c0ef01d1 0x3bc308428981de) (w 0xa5607789ca851f 0x158a14ec0ef0aa5 0x3bc0dd42b381de 0x38607780e08377)))) (q (q (q (w 0x6a2076c0ef01d9 0xb4616780ef8512 0x9ac15d829b06cd 0xb0416188d085a7) (w 0x15640df86790246 0xb0c15f825d0622 0xbfc0fe864685ff 0xbfe355845d0d5e)) (q (w 0xafc13c81bf0621 0xbfc0fe86790586 0xb04161872685ff 0xbfc080869e8583) (w 0x40e08182c0861f 0x118c33c42c1861e 0xb0617f869f0582 0x118c081c1030cf1))) (q (q (w 0x117435742ff8202 0x1a7c13187d71036 0x1a8c16182bf08c6 0x662081c1030582) (w 0x63c35741098212 0x1a7c13187d71036 0xb0c15f810305fe 0x1982081c2c10d46)) (q (w 0x1d9a081c103001a 0x41409c40e981d2 0x118c0ad407580ea 0x37c3ae41058246) (w 0x205c0cc42bf81ca 0x53c0b985a68583 0xb0e358860f15a2 0x40c09d88cb026d)))))) (q (q (q (q (q (w 0xc3e1eb817085ff 0x1bd218fc00d0ce1 0x2740a24347872a 0x242c1a688788693) (w 0x9d437f434d9046 0x9e41a682bd1222 0x13c410b85c70016 0x19c412f8557049e)) (q (w 0x3d41b488d2869b 0xd343c480990376 0x6ee006800b0ce2 0x18ea090c1010241) (w 0x96c1de81b7037a 0xaf4138826d00a6 0x52413c845500ce 0x2a410680c10f12))) (q (q (w 0xd8c16a86ed0b8e 0x14ec12784f10ce2 0x6bc411812104c6 0x65437f40c18376) (w 0x171c0608133087a 0x6bc41181210ce2 0xbca060c0df0376 0xcd41c8802d0702)) (q (w 0xb5437f832704ea 0x19c35e83630332 0x14740a1803f0186 0x4400c80df04c2) (w 0x226c06082830b8e 0x1a1a060c00d0ce2 0x1af2060c0c1120e 0xa241c8833b05ce)))) (q (q (q (w 0x8ec00c814f0332 0x171c2d0800d0ce2 0x640b980c10c12 0x48451d82688243) (w 0x48456980c10c12 0x304304823b0182 0x4ce43281988243 0x1efa0a4c121063d)) (q (w 0x40c24a41af8206 0x9b6081848a8377 0x22fa138c103091d 0x40c26942bd8206) (w 0x606081818085cf 0x3ca179c1031439 0x40c31c40f38206 0xcee0818374863f))) (q (q (w 0x1a1a6c10306b5 0x40c00040078206 0x21608180848003 0xf52067c103019d) (w 0x340784103825a 0xd4e00687fe81e3 0x17a112c2830449 0x1fa438340118022)) (q (w 0xd5610c825a80bf 0x26f41f381d705cd 0x9d42dd42e785e2 0x9b4248435b8d82) (w 0xd864a681ec86bb 0x24ea1b3c2c501c5 0x5021b4c2b1055a 0x7440ba8229089a))))) (q (q (q (q (w 0xb240b2818f0202 0x3443c3422982c2 0x85c12e875304b6 0xb141e6817d0c36) (w 0x198a1b5c16502c2 0x5841b58375801a 0x2e408081d286d7 0xb140b2836b0452)) (q (w 0x2ec35240b982c2 0x58400684348177 0x21c4824229825a 0xb140b282290bf6) (w 0x2e600680b902c2 0x118c2a2833d0c4d 0x9e410080c68453 0x14c1ba436b863a))) (q (q (w 0x14021bbc65d00ce 0x8dc4dc80d1006a 0x189c1b580530cc6 0x188c114861b039a) (w 0x98c3bc87d706ee 0x9e40b081b504c2 0x74a01ac0b90a22 0xd601a81010246)) (q (w 0xb1c162833303e2 0x10d20e6c1610d22 0x48a0e9c12d04a2 0xbc40da8311072a) (w 0x15140e680b90a22 0x51205cc62708c6 0x6d418280f503e2 0x7dc0e88101039b)))) (q (q (q (w 0x2e400687710c36 0x74c28040b9806a 0x58400687710172 0x58614d82ea8173) (w 0xc6c03282090819 0x213c095847f08b6 0x18d43d882490496 0x340d38827056a)) (q (w 0x4ae21f819480cb 0x33e00680cf0141 0x12420d3c1770581 0x6f4216826d0752) (w 0x74e0ac8217036e 0x4ae345812b0d19 0x6dc0de891503a5 0x7ac0c2817f0256))) (q (q (w 0xb426f855903d2 0xe44127825d0462 0x81410080a5002e 0x22400c80a9034e) (w 0x2a601f811b00ce 0x6f406b80d304d9 0x138208dc305033a 0x46c0a0843d032a)) (q (w 0x59407882c90982 0x9343af815302aa 0x2a408e889b02e6 0x1400680a101ea) (w 0x2a617c809f025a 0x22401680a50721 0x5cc1008a9e8113 0x3f4135852f11ca)))))))) (q (q (q (q (q (q (w 0x22410b819d048e 0xbe430d80d11206 0x2a40a1814501be 0x58a052c00d0142) (w 0x48c14880a9838e 0x14c208dc907001a 0x39c1bd856f1142 0x22414d82a90a5e)) (q (w 0x11743ae811b0532 0x78c01a8627028a 0x3fa01ac2f9120e 0x1d7401c862308c6) (w 0x3d4483862708ba 0xbe401a817b0222 0x8e40534035814a 0xd400a8801009a))) (q (q (w 0x164c0a885d8806b 0x61c0df890e8113 0x63c3b140a5849e 0x6a410982b90ff6) (w 0x29e068819d03c6 0x29c0168179027d 0x51c0688089033a 0x28407a810f009e)) (q (w 0x5401a8005001a 0x87407e80a6809f 0x5400680a1005a 0x13c0a2808f0286) (w 0x1401a811d0112 0x67407e8598814f 0x4740a88089014e 0xd4002800d0142)))) (q (q (q (w 0x29e027814301a2 0x177424c81010bcd 0xcd407080890bbe 0x54002802d0722) (w 0x51404780a700ce 0x17b2047c035009e 0x22410b824704ea 0x2da07fc00d0142)) (q (w 0x23c07f811b8512 0x5401a8005014e 0x514025814301a2 0x1d9c1ef404b809e) (w 0x6a414e8277040e 0x5442f4404f867e 0x8842ce408f8b42 0xc343b385a50c96))) (q (q (w 0x29e0bc81990722 0x179407fc2750441 0xe4418687670bda 0x29c0a881790332) (w 0x34050804f011e 0x1d82053c035000a 0x27208ec2130ff6 0x25bc505413f8602)) (q (w 0x78c053803f013a 0x176a01fc04b006a 0xfc053c59502a2 0x1ac201fc035000a) (w 0x2ca032c065076a 0x19411f8141031e 0xb2416784e104ea 0x1400680a10596))))) (q (q (q (q (w 0xc7a032c89b01e2 0x2ce3438447088a 0x7ac0ab834d0d1a 0x21c40b488c900ce) (w 0x137c073854903c6 0x6f407940f1849e 0x128414582e3036e 0x186405940f3849e)) (q (w 0x5a400e80f30d1a 0x65407882810346 0x84c14d800d059a 0x39c2af854903c6) (w 0x740d180f28167 0x14c434586e31366 0xad415682b10166 0x38410980f50536))) (q (q (w 0xa2415982d1066a 0x19444d81e30332 0x34050804b007e 0x17ba00ec035000a) (w 0xeda01fc5a702a2 0x48c025c49d06f6 0xaac01f829b043a 0x740f182130552)) (q (w 0xfa059c005006a 0xa6414d82a9093a 0xdc40288247041a 0x6a4016814501a2) (w 0x1dec08c8ac30146 0x9d40f18009002a 0xd22070c00d0142 0x78c09f40f19416)))) (q (q (q (w 0x6c0a8817a81e7 0x3c4079814701ca 0xc62072c90703c6 0x3ce18e804f067e) (w 0x29c0d480e50059 0x38407980f10222 0xd40f180050166 0x5442d240b3803a)) (q (w 0xd400280e18bda 0x259400840e58166 0x3b415d809d00a2 0x236c08882a90af2) (w 0x7401a81e301ca 0x7616784e08023 0x29a008c0b30022 0x21c00281fb00ca))) (q (q (w 0x279a01ac01104f2 0xfcc31a8641096a 0x188c0b681690036 0x25a429681650172) (w 0xacc16883130616 0x220c076889b0332 0xe3c1db401b83ee 0xfc0168065843a)) (q (w 0x21c04481330722 0x34050801b01c2 0xd40cc8797000a 0x11fa053c01104f2) (w 0x65421e818f02c2 0x63c06889e28167 0x93c07a84f10286 0x179a059c2750166)))))) (q (q (q (q (q (w 0x402072c59f02a2 0xfc26280e500ca 0x70c189808f0166 0x3840538335068a) (w 0x28400d80890332 0x9e40438005001a 0x9e40fd80350022 0x53c2ca40118022)) (q (w 0x7e41b440358bf6 0x1961448126807f 0x24ec12489550331 0x53c01f82bb03f2) (w 0x66c002803503ee 0x19201fc01103f6 0x7e449f824912aa 0x2612032c1f70576))) (q (q (w 0xd401f806503f2 0x4400281fb0336 0x342518172807f 0x174406740878022) (w 0x1762044c1010bc2 0x140a5808908c6 0x22601f8279010e 0x23e0cc8227102d)) (q (w 0x4404480a78bf6 0x409185d88113 0x2840bb82c3076e 0x9e42ed85e10ba2) (w 0x52c2f3800d007e 0x2240028011014e 0x52c2ed82c1010e 0x440028087014e)))) (q (q (q (w 0x41048ad28003 0xa22000c011010e 0x40cd8005006a 0x67c30640878022) (w 0x33e138850e8113 0xf6c0c282dd008e 0x2c419383250442 0x165c2d0825704b2)) (q (w 0x53c06a83230b1a 0x98428e827505ee 0x1812058c24f09e2 0x8840f582d514ca) (w 0x162c30485fd096e 0xf3c28e84df0162 0x249417b8261049e 0x6a419a808904ea))) (q (q (w 0xd407680870722 0xfc13c80010336 0x3405080050022 0x461db85ee8003) (w 0x46a01ac3650c11 0x14b201fc10f00c2 0x292c19440618242 0x3d40b04087896e)) (q (w 0x286104859e8113 0x86010802304f9 0x11602280470621 0x164a023c3211035) (w 0x1c4448840b18a86 0x1b8a070c3cf02de 0xcfc074410f859a 0x22640be80e081d3))))) (q (q (q (q (w 0xbcc24840e19212 0x42616f81088237 0xaba090c0db0275 0x8ac37a4127870e) (w 0x8f419840bd817a 0x26e04d814c827f 0x1ec0904141867e 0x18bc25d863e80f7)) (q (w 0x1772090c15902ba 0x16620a5c6bb051a 0x27c13c881d03f6 0x9843bc82250a6e) (w 0x150c4ab8278813f 0x77c37c414d85b2 0x5461658366829f 0x1ddc3c787570295))) (q (q (w 0x54e1a583908297 0xb5a0aac1bf056d 0xba416d4135826a 0x36406782da82bb) (w 0x8ec32f40cf81b6 0x3b429040db801a 0x9843bc867b01b6 0x19f406d814c82c3)) (q (w 0x536130877902c2 0x149c250827b11ad 0x39c130824f0ade 0x8ec08586670bae) (w 0x3b20b0c00d029a 0x9a408381030d2a 0x2aa0b0c14d02c2 0x8ec1344163801a)))) (q (q (w 0x5860b0810082df 0x340c2c23b0155 0x5340b0809f0202 0x3fc345409f8002) (w 0x53634186870b6a 0xa3433b80ab031d 0x5bc33786670bae 0x149c250856f01b6)) (w 0x98412780e704d2 0x3b4081800d013e 0xdb8002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,33),(1,9298240003512141242424),(2,24),(3,143617366974359995321851920390),(6,183),(8,138548935024668),(9,98967590600843),(11,98967590600851),(13,873794545648902288),(14,1597560),(15,1040456322385174642),(16,517972787932028935),(19,7261360160768999016160686343028808),(21,932347938948333688),(22,14832746610),(26,931007080724714758526164467742),(27,82209907568648541834452999),(28,1135020916222427281),(29,936828446616682630),(30,138554170097779),(31,923344586910441611),(34,58830448975883),(35,896306371543924375888534757391),(36,1417262),(37,5755947167478973161532),(39,16174932162),(41,463901001343385614),(43,128656552321179),(44,1053956125547126926),(45,8634008563437687357575),(46,1035930730377855096),(47,13577938611334609199184),(48,1080939785864740919),(49,127008761045127),(50,58639839015298036510359582),(52,409868250168680467),(53,12323069114814674108495),(58,10551947481160811274251),(59,355810211233259546),(61,10551893424771143294983),(62,481935193277063238),(65,132506587996365),(66,9774940824157369249809953751065154881345405730826),(67,827014673716252729458660261902),(68,851265549442179127),(69,11437814574651831443511),(70,8671005642625087955083),(71,106663232282654),(72,7584153680),(73,1040427732599824519),(77,76171219020333936612597902),(79,15772106783),(80,132506855489552),(81,16980517058),(82,481941788937347119),(83,10604388382),(84,846776797517463667),(85,12214755382),(88,708157922834867706985820971030),(89,626468994619043213517632495641),(91,990879339733270668),(92,94018043199622),(93,13087146062),(94,13577884630819095265360),(95,563013732679770189),(96,131952066846832),(98,13892837511),(99,62265066808017147323080719),(100,8486434621845811880075),(102,815238954265763984),(103,193140409412957761349448032266),(109,113812474118175),(110,309519165923766794971609792538),(112,571996610096150958848310968375),(113,131956899332294),(114,8633778867209890963481),(115,413),(116,132506923622607),(118,13893124253),(119,16174825629),(120,7600842272125008085130),(121,1974479),(123,5866582561836069412879),(125,13651113095330943262770),(127,544997684231462937),(128,1925234),(129,102265050619931),(130,1859771),(132,129208120107202),(133,12215099446),(134,896306371617738378730550288463),(135,3080293),(141,2028377149487147582856308617043978),(142,9298239979326442537104),(144,138554169499683),(145,1532018),(146,481935193277063182),(147,70730646877534465519607850),(148,932356183070220359),(149,9297996745906116288537),(151,563012083009683516),(152,4612203994514123972650),(153,16980246722),(154,3800277003004276858903),(155,1288047087694594070),(156,1288047087694594062),(157,1288047087694561294),(158,4612231017211802509372),(159,1085481322938908814),(160,9298244509318107488398),(164,16107331696),(165,1032512722525215793708379258939),(166,1080990366888837175),(167,128649974456375),(168,16108019907),(169,1080984870674071696),(170,58827831894054),(173,15705333875),(174,1468231208118312966),(175,72544072590559982507868294),(177,942134),(178,124804368777350),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(183,30238717501466),(184,206716307144808),(185,13020405905),(187,16980353218),(188,14027448514),(189,842260551895662620),(192,255045873156951779398740230154),(193,886401642303803694214686302246),(194,100063275900951),(197,1134992876326314011),(198,4612194957624229470234),(199,2072690),(200,16980508762),(201,896306371543924372040243961903),(202,66528238559257),(203,127008761045161),(204,1671362),(206,517946396431826966),(208,1053956125546889354),(210,37783396492986988374745143),(211,16980131985),(212,16175038658),(213,8523413689381267243055),(215,264949393471234821048244518918),(216,927843788423544859),(217,1080990919330046118),(221,1841990940500246534),(226,202317723697232),(227,12617949363),(228,7158178969948368552070),(229,517973337956999210),(230,6457130628753515831351),(231,1053937981860438154),(232,1053944578930204810),(234,7600878292668978028559),(236,1414190210337841178),(237,102266259726495),(238,463901001343295505),(243,114852565094406981922807837),(246,7637740263871517638790),(249,85769960513563),(257,233649375363086),(263,37783101309053563839307835),(265,131954013225104),(269,98968060395688),(271,1711436585663037500),(274,7600707109152417374230),(278,17594266599438),(279,109412398870107956041179215),(281,8634121188616502034547),(284,14027341969),(285,3691241495),(286,132505178595522),(288,12550660142),(289,15436898419),(290,1693419988063002680),(295,432),(302,420),(303,416),(304,428),(305,424),(306,1053956125547159711),(307,1187886),(308,17594266632214),(313,123617129618052973334986786),(316,1425454),(317,940939013525403965817992208413),(318,517972787932479526),(319,1135035757279961163),(322,842269347921682575),(323,1657386792259280913),(326,940939013525403961419945697309),(327,12617941163),(330,98967590600871),(337,409871001766641678),(343,70730646877534465519370282),(347,3154460710),(350,309521584144435491191459741730),(351,1134994527406342268),(352,14765539473),(361,114861530230044503286054969),(363,56628540203022),(364,355810211233259542),(370,1035943376841785487),(371,60149737269758787654810196241998233606),(375,2028466290842674116885172300431366),(377,14351814606019314769930),(378,916151800253308249208303517746),(379,8121024568),(381,14020088505352482938909),(382,4868357715826667284900997350473759),(383,1002817873374779577945752330262),(384,9597673587),(385,13577366654731688960103),(388,856725236946700783730016108570),(391,1693419988130259017),(392,58830449360938),(395,7600896287279835201578),(405,13960339651),(411,14161166451),(413,14942313110800872046621),(414,109412029908202684592807978),(419,8855491060922825105507),(422,30225359365397192252907546),(425,1540276),(426,11437499269896189689875),(427,409860003831472142),(428,481918149437284378),(429,113254932619319),(430,247603725516224686323537100806),(432,62568368277671416878448778),(438,1558296054712582170),(439,1558295504352788506),(442,1597494),(444,4612167953620597448730),(449,716152614362857526),(452,4243233054552609906714),(454,1053929179525505054),(459,194620672491619),(460,194621209362531),(461,932356186828316687),(462,108203325485551235583762470),(467,10671415411),(474,68727597850680),(489,12322906976431257542670),(492,13208413748962376736809),(508,16980353052),(519,132506990723280),(520,1135039063399170220),(523,100957333674368742474727496),(548,8634112112688173015079),(549,70730646882074903283318943),(566,931042135330241528719900909624),(568,563012083009781840),(584,14315123789751604543522),(590,563016481593065532),(592,3547451),(602,563012083009576977),(607,3547423),(609,761937),(610,68727060914256),(623,3547439),(628,563016481593196636),(632,3547447),(635,138554573168849),(639,13208332681418425950255),(642,2028471242300489109506482273075206),(644,3318087),(648,1035908187906162790),(654,3514703),(657,1974318),(659,3514715),(662,1080944184179867760),(663,702641815480746012),(668,3449191),(669,3481959),(673,10551893412126692392977),(674,1053922586415644778),(684,3449203),(691,1053908291220725859),(697,107212048482320),(698,10551749296938616569873),(699,819723859510845494),(701,1035927975893524519),(704,11585118278274758623261),(705,113812541137055),(706,139104395845826),(745,1540153),(746,1558330689396105290),(777,12765561280205473407005),(781,837749804301860922),(785,927821796849270862),(798,9298212941231439978587),(804,8634112154473641828406),(813,113811198828691),(839,113813212414094),(866,1612416773058781282),(900,1360112928807968785),(901,8855148803294063091727),(908,76171181784504590567866398),(909,100949475383917387656323089),(916,1360143716006092842),(917,8634004047191259602959),(918,8486430100651850752134),(922,1360145915297783822),(927,1657391190910009385),(934,113811198828698),(937,3449143),(942,1134987379708313724),(949,3481903),(956,3514655),(957,113812004135051),(959,138550545711150),(962,842260551895662682),(981,8633787858466026315806),(993,1134993975368638494),(994,8633913992245169840270),(1000,113810125013127),(1003,3481963),(1006,3416427),(1008,9298086821201158496334),(1011,14020088508102268911676),(1013,127007486197902),(1024,87421510361227),(1031,6715263390866586460175),(1037,13356005721448725102666),(1039,104576695564619044209549341),(1066,10671538315),(1079,114852565094406983399596124),(1087,14094483479),(1089,96217939026059),(1092,8560329705972183711912),(1097,1612416766616059942),(1100,127558852821199),(1101,10671595667),(1109,9298244509318241714379),(1112,111611101716619),(1129,8486322025257252274310),(1137,14765645969),(1147,873796744135131270),(1153,87421308977242),(1154,8523413684433464967302),(1156,127008761307302),(1157,8523413689381267292294),(1160,11437499272096421175334),(1169,711647911263723535),(1170,927828394320977935),(1182,56826413423925238221193362),(1196,824246152782233734),(1198,108864201736338),(1204,11745353863),(1213,12765628834750780792858),(1218,851272699154243614),(1220,1085482419764977679),(1221,129203220398110),(1225,7600878300365559554063),(1228,37783396502000237560561704),(1234,1080990919329906854),(1236,1135033558256984169),(1265,11437499272096421175318),(1268,108203104088588605979025455),(1270,1035927977906790439),(1303,16175038609),(1304,11585037196439035723823),(1307,932341341542989959),(1322,9298240005716868702286),(1338,1080965076914143279),(1345,131956899332303),(1377,7600842272124739649670),(1380,10551947454772330766350),(1386,103916399558776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577925 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x586006823b0215 0x4dc11280b10361 0x36c096817302c2 0x2c600082610ef2) (w 0x4b6058810302dd 0x149c4bd83710581 0x19bc333866504c2 0x36c04f800d025a)) (q (w 0x1992081c0b10206 0x40c096866705fa 0x2c406d809f001a 0x1acc0a586c2813f) (w 0x27e000809e8163 0x197c33381d506ad 0x3cc0068103025a 0x1a5204fc001013e))) (q (q (w 0x433d816f020e 0x27e006809f0cc6 0x26432d83610f89 0x22c15d40db8e9a) (w 0x28c407a829b0286 0xada045c2170712 0x2240a140f3830e 0x96c13580d10576)) (q (w 0x36a044c2171222 0x1563a6844b00aa 0x34062801f1215 0x196c04681ec803f) (w 0x2a0c1f887ea81b7 0x99400f40998132 0x61c044401f85be 0x50a081c5110c36)))) (q (q (q (w 0xe9c08180df0e5a 0x41e13c824f09e2 0x3433f857b0111 0xed2096c24f09e2) (w 0xa7c1cb853504e6 0xecc21f81a5085a 0x4de12e8559042e 0x1ae436087e101f5)) (q (w 0x2c6058867c81f7 0x169c2c4828d0b31 0x181407f85aa8297 0x27c304860d013e) (w 0x22c224808882c3 0x53412784a109e2 0x58402a82790337 0x1be20cfc18f001a))) (q (q (w 0x5f40fa86c100d6 0x64404481cd0166 0x14740a98313029a 0x67c12784f104c2) (w 0x4cc19a81a7000a 0xfe2035c17702c2 0x54c17883710c26 0x1a5434886a103f6)) (q (w 0x9e403582cf0cf6 0x98429381610336 0x7aa035c18f033e 0x93c26f81550e56) (w 0x1ae22d806a8167 0x16aa0a9c92505ad 0x157c306803504ea 0xd6080809f01ce))))) (q (q (q (q (w 0xf4414d85d308d9 0x1a1c346868b0096 0x1bca0aac1870112 0x1a0c378817783ce) (w 0x15242af856f02aa 0x4b412780e709e2 0x3b406d801104f2 0x40401a800d018a)) (q (w 0x9ec36840c580d6 0x1b2206dc68b0e0e 0x36c07f868302ee 0x7ec002801b0022) (w 0x34046896900c2 0x12841308527006a 0x236073856f049e 0xec0aac4f707e5))) (q (q (w 0x200404088b1009a 0x9d434540098012 0x1bca01dc08904b2 0x61c4f68683034a) (w 0x24109829b0076 0x4b442a80d1000a 0x23413c810703b6 0x93c2788035001a)) (q (w 0x1ac06281010486 0xfcc0f084108013 0x6416382cf0172 0x24165800f002a) (w 0xe408e400980d6 0x340b0805501da 0xce4053858a809b 0x181c2fe83d10e32)))) (q (q (q (w 0x15630486050c1a 0x2ca040c33908e1 0x2042c9408d830e 0x17a2040c68d0cfa) (w 0x1c04296828d1106 0x29e06086870d9a 0x4406d82750005 0x149c00281fb0036)) (q (w 0x15bc12784a104c2 0x1540cd827901ce 0x17a00dc09f009a 0x25a405e80a701fe) (w 0x93c25082610a4e 0x14073856f0a92 0x6c0168391066a 0x17e04f804d00aa))) (q (q (w 0xb0402f808d04f1 0x13400d802d029a 0x1bac26286f280bf 0xe4419a805f0dda) (w 0x6e00d804d005a 0xf441fb82d305ed 0x1ab434e86b10d42 0x15242b7801b0d4a)) (q (w 0x26035800901ce 0x1bec2f385810d95 0x7f40a982788037 0x13604f86050412) (w 0x240d480830331 0x1ae01681a880bf 0x40c05281010d41 0x7f4127827909e2)))))) (q (q (q (q (q (w 0x642fd867b0d3a 0x27c02f800f002a 0x4dc2ff40098012 0x17c4300845b0c1e) (w 0x262c1f1860d0bf2 0x5e4099405f813e 0xa3407685ce8107 0x38a041c0830c1e)) (q (w 0x1f416a818f02b6 0x17fc3038133066a 0x15bc2ff80830bfa 0x149c12784a101ce) (w 0x27c2fc860704c2 0x8e44c2806480fb 0x173c1b8839103f2 0x64c146820f04f2))) (q (q (w 0x20c2fe807d0c1e 0x181c30485f90bfe 0x93c25082610a4e 0x97c3ee80e70ade) (w 0x116c0954065813e 0x57a03ec0050202 0x66401f808382ca 0xf6c177408d9136)) (q (w 0x91417b82a3014b 0x1b9c36986c305aa 0x184061818d06c6 0x215403380f50106) (w 0x35c06981470286 0x36c13a89e301a2 0x2240ab808d0022 0xe9c002807d042e)))) (q (q (q (w 0x984293845b0212 0x157c12784a109e2 0x18608080e70ade 0x272046c09704f1) (w 0x78c0e7409783c6 0x2e60fa8278813b 0x9e205ec1f904f1 0x7bc13c40c183e2)) (q (w 0x3160f1820a8187 0x2412069c8d304f1 0x160c13c40d783c6 0x38e142827881b7) (w 0x222207fc1ff04f1 0x28dc13c410383c6 0x4760f18ac2820f 0x9e2031c06304f1))) (q (q (w 0x32413c412b832e 0x4b644182788193 0x9e2099c1e30425 0xac13c405d80ba) (w 0x5360e482788057 0x9e2049c09304f1 0x78c07841538f8a 0x57e4b4827881e3)) (q (w 0x9e20b0c1e303b5 0x29c13c40998132 0x20c0668016814f 0x1240e880bd0126) (w 0x422049c15104ce 0x336004809f0bf6 0xcaa084c1090011 0x42416582c702aa))))) (q (q (q (q (w 0x33422d809902c2 0x26600480e90012 0x56c306827501c1 0xa32066c18f0b56) (w 0x173c2b785270942 0x3b40738261049e 0x181c2ff80cd0c1e 0x26404f85f90bf6)) (q (w 0x161454140cd8012 0x2404c818f02b6 0x19ec04586a081c3 0x13c425080e101b6) (w 0x33404c818f049e 0x26400f8099007a 0x171204cc009019a 0x13401a40cd81ca))) (q (q (w 0xd604c845b00be 0x6744f1827503e5 0x141d3811d01a2 0x1f4291809901de) (w 0x404104824f09e2 0xd601a800900c2 0x116c35881370d29 0xf8c35680090202)) (q (w 0xd433d86990c3a 0x5f401d85b4806b 0x5140a3815301a2 0x164c19c83d300ce) (w 0x13c4130851d04ce 0xd4342867f049e 0x164a01dc0990cfa 0x147401d871b034e)))) (q (q (q (w 0x19f401a868504c2 0x1a1c0c7867f0132 0xee01a800900ca 0x24026c0bd1349) (w 0x8ca02fc03502b6 0x21c14382d5079e 0x1bd436581a70b3e 0x17c07b808b0d76)) (q (w 0x152404c808902fa 0x13c4130851d01ce 0x24032824f0942 0x28c0c7803b006a) (w 0x5f4291805e8077 0x1a840c780890116 0x13c401d867b0bf6 0xd404f824f0942))) (q (q (w 0xce41ed84168077 0x147413385930102 0x26433e83b304c2 0xec34580350d0a) (w 0x26640ca405f8012 0x16d402f873f0372 0x8bc1cc85330a12 0xed433f831705e2)) (q (w 0x1a1c33e83f705a6 0x26434686850d16 0x1f74073856f0a92 0x2401d83b304be) (w 0x4dc365405f806a 0x22c36c86f90df6 0x2240be8157009a 0x93c25084f102b6))))))) (q (q (q (q (q (q (w 0xd400480650076 0x4b4049404d80be 0xdb406580a480c3 0xa8408f8037050e) (w 0x179c066821501fa 0xce42e2801b0c7a 0x1bd436586fb0b3e 0x1aec36c862f0df2)) (q (w 0x152425784a50132 0x1284130852701ce 0x99c02f803b049e 0xd4004806500c2) (w 0x8c419d81668037 0xf6c1ee81d912f6 0x1b4c2f7818b0efe 0xa1c08781c50e0e))) (q (q (w 0x29c19a8121096a 0x2c4016815f0722 0x99c030801b0296 0x157c2a4825f0132) (w 0x98429380e70ade 0x19401d824f0942 0x24026805f006a 0xa6c07a834c8037)) (q (w 0xc540598133016e 0x6c02f819902e6 0x13401683910db2 0xd400480650132) (w 0x18f415e82fa806f 0xdc1ed83dd0bce 0x17140a782f7032a 0x1be437a86cb0df6)))) (q (q (q (w 0xec073856f0c5e 0x66201bc05f006a 0xd6407a80f1007e 0xfe0b981330536) (w 0x1c40a5802d0581 0xdc01f80b10e6a 0x19402f804d0036 0x39c2b7825f0132)) (q (w 0x128426f82610a4e 0xec0048035049e 0x26401e806a8037 0x6e01a803b0036) (w 0xb140a880d70a45 0x2400d82cb001e 0x58c0804009801a 0x58c0c7401b8012))) (q (q (w 0x130c3f3402d8012 0xb433b82a108e2 0x175c32f867107a2 0x19bc33a866d0216) (w 0x3400d80e70ade 0x198c05140358012 0x199a01bc009001a 0xd401b8677051a)) (q (w 0x93c2b785270942 0x6c33780e704c2 0x2408585d70cbe 0xdec06e4035801a) (w 0xde332866701fa 0xd201dc37b025d 0x17dc00d8163003e 0x7e004800d013e))))) (q (q (q (q (w 0xb433b82a1006e 0x42c2eb865f0ce2 0x34004801b0cde 0x58c00f806a8037) (w 0x3400486630036 0x6e1a386ec8013 0xcbc16a88931155 0xcba00fc23d027e)) (q (w 0x150c2cf402d9156 0xa0c00440358c0e 0xf60918008806f 0x183a01fc45d0011) (w 0x88c004404d8262 0x186152800880bf 0x22032c4630011 0x454004406b8232))) (q (q (w 0x1f6088800880e3 0x22040c2970011 0xaa40044087822e 0x22e08980088113) (w 0x22049c2990011 0xaac00440998526 0x2961538008813f 0x22053c2910011)) (q (w 0x257400440b18f0a 0x2de49e80088167 0x22065c0e30011 0x5ec00440cd95aa) (w 0x326064800881b7 0x22003c037000d 0xdc042405d80ba 0xae0158008810b)))) (q (q (q (w 0x2206ec14d0011 0x1dec00440e18482 0x26082800881c7 0x10c201bc03705cd) (w 0x36405680af0c92 0x19dc2bb842a815b 0x159c37840af8c92 0x19b4098867681cb)) (q (w 0x3be17081a081d3 0x1bb4366833d0d79 0xde034803681e3 0xda034ca55055d) (w 0x1bcc37d827f072a 0x12fc03a82630fae 0x1b141984037849e 0x1d61ca802d805a))) (q (q (w 0x36c05883790c45 0x2c6043806b01ea 0x16604682e100b1 0x136302804d0c0d) (w 0x1b2436981310d95 0x3e40c2826881b7 0x52406d80ed0022 0x3740a4804d036a)) (q (w 0x164032803f036a 0x3040a0404d80ca 0x13601f8065009a 0x150c01b810d0b39) (w 0x1de411d807b006a 0xde13187d704c2 0x1b3202cc10b05f9 0xdc078407b81b6)))))) (q (q (q (q (q (w 0x99c02c823b006a 0x98c3eb82610ef2 0x1540da807b00d2 0xcf42ff403580ca) (w 0xde30286070bfa 0xfc02685230069 0x14b4181875c806b 0x34c06585110a8a)) (q (w 0x32401f80e70a92 0x23402d8106809b 0xb92026c0c9009a 0x4ec06880cb066e) (w 0x9843bc80d300ce 0xbc01980b280b3 0x164180800b0172 0x17401f804d00aa))) (q (q (w 0x2e2918065006a 0x175c33b881f0cc9 0xbe333810b0cde 0x19c2005c00b0079) (w 0x2a019c66f01d2 0x4f433840358102 0x13633a866f0cee 0x16606480ef01a5)) (q (w 0x2fc1878373004d 0x17fc3d583d110de 0x181c30787c30c12 0xfc09c86010c0a) (w 0x157c2b787790a76 0xc74073826104c6 0x148c02c80670056 0xd400580f500ca)))) (q (q (q (w 0x3d40b7802e804f 0x19413085270016 0xfc02a803f004e 0x752015c02700ca) (w 0x4e407f802f8476 0x9843bc80f504d2 0x103c19a8124806b 0xfd40eb80850082)) (q (w 0xf9c183834f06a2 0xdc18487ab06de 0x181c2fe85ff071a 0xac01a86010c0a) (w 0x98413185270fae 0x2c07a802700ca 0x340708001007a 0x9e1bd849c8017))) (q (q (w 0x2a015c0c30365 0xd6032815b1506 0x2c04c802b0575 0xae01e806502b6) (w 0x269403080a50529 0xac04980090256 0x12400b402b8016 0xac05380a900be)) (q (w 0x5e291803d017a 0x20a015c267005d 0xbe005808b00e2 0x3d4134802b0271) (w 0xd41308779002e 0x18c01785ce8057 0x17fc2fe860f06f2 0xd401f802b0c0e))))) (q (q (q (q (w 0x3d4005806502b6 0xf40008523002e 0xa3a005c0e1001a 0x12c36540178132) (w 0x7742d2402b827a 0x27a2017c60d0de2 0xd637986fb1352 0xd201bc2050199)) (q (w 0x9c366402b8056 0x4401b802b0e02 0x14ec14d8089009a 0xd433b402784c6) (w 0x814100821a806b 0x9e01f80270126 0x1682015c02b005d 0x182438586cd1592))) (q (q (w 0x22402680110056 0x14ec13087790536 0xbc2bb401184c6 0x654002402b887e) (w 0xac216864901ca 0x24c10682f5006a 0x5c01f80270022 0x9742ac82630a76)) (q (w 0x4e2008c00b00ca 0x9843bc822d026a 0x8441378254802f 0x98c29d801e804f) (w 0xf640d782b6803f 0x3ec35a83950432 0x1e403f801f0d76 0x14ec013801700ce)))) (q (q (q (w 0x9742ac875304c6 0x169200bc00b030e 0x5c16b806d0412 0x94c1da40178016) (w 0x98c3b5822d03d6 0x16741a1809a8057 0x19c03f806d0d72 0x5c37886f30056)) (q (w 0x10c1ae40178016 0x72c188802107fe 0x8c16b402180a6 0x9c10c8021035e) (w 0x61c1ec84ff085a 0x1834303860f0f56 0x17c430086050f86 0x1d4c131853b002e))) (q (q (w 0x5e005825d0ab2 0x127410f83070a09 0x1e05a8007046a 0x1c0c4802504f9) (w 0x1de41168139008a 0x1564216856f04c2 0x39c2af830f04ba 0x19c0a08992800f)) (q (w 0x19d42bb866f000e 0x17dc05786770c92 0x5c30a86690cda 0x2c032825d0ab2) (w 0xee2003c03f0022 0x460c384ff02ba 0x98c29d898900e9 0x19c30286070016)))))))) (q (q (q (q (q (q (w 0x203c1a18074802f 0x1a010c0671326 0xe742e540078002 0x960e380928047) (w 0x98c3b58729036a 0x238c093402780c2 0x98c3b587090b3a 0x1bac437837107ee)) (q (w 0x39c2b786ed0de6 0xbcc17f86c88057 0x6e40e081670922 0x1bc41fb873f0056) (w 0x1b5437686eb0de6 0x1de411880270c56 0xfc073854904c2 0xae17480ce804f))) (q (q (w 0x181c0c3839d0c19 0x14ec01386050c12 0x2c03280ab04c6 0x80c1314027800e) (w 0xd606c8354805f 0x6e40e0817f0235 0x1dac01781eb045a 0x8242ce403784c6)) (q (w 0x8c4005803700da 0x9c00386d50c56 0xde03286eb0c0a 0x144c00883950141) (w 0x1e403f806d0376 0x1040ac8187006a 0xd610489248023 0x3cc16b8011002e)))) (q (q (q (w 0x9743a982630a76 0x9c032800b006e 0x2b40c04011807e 0x7ac11681c10372) (w 0x1564131876b005e 0x14ec010401784ba 0x5c33785f704c6 0x17dc33686690462)) (q (w 0x194008803f0cde 0x1e003800b004e 0x1a008c0610049 0x3542e140078002) (w 0x7a00bc0f504d2 0xee200fc00b030e 0x18cc00d84ff0056 0x6e0c382630a76))) (q (q (w 0x7c00d80230b89 0x35403b82630a76 0x4e4039806704d2 0x61c07a82610ef2) (w 0x2c0038065002e 0x27a4015827c8037 0x61c00d86bb0c42 0x1dc131853b002e)) (q (w 0x1de409c807304d2 0x1c07a806504c2 0x1a3c02b40178016 0xb5416b80670666) (w 0x6e0c3860704fa 0x2c00b82d70c09 0x19400d8006803f 0x6e00580170c0a))))) (q (q (q (q (w 0x2c16b82091245 0x1824023801e8043 0x1f5c00d85fd0042 0x9f430787ab04c6) (w 0x18140c380650c0e 0x5e01f800b002e 0x71417681290779 0xcc1fb881b03ca)) (q (w 0x14e407385490ce2 0x192412f87dd04ba 0x19dc033866f0cda 0x6c1a1802c8037) (w 0x16443328067007e 0x19b42ba80770272 0x14e400b86490bee 0x3d4127825d097e))) (q (q (w 0x1e005800700ca 0x249200bc23b0459 0x295427483710582 0x5c03f86c30d82) (w 0x6e0058065007e 0x2c00d8035002d 0x1c6c047858a802f 0x1474303800b0bfe)) (q (w 0x1942fe860904c2 0xf3c0b8401b802e 0x1f0c30682070206 0x157c0ad80070036) (w 0xfc032800b01ce 0x6b40d54017802e 0x56c00dc9091132 0x1c00b800b00ca)))) (q (q (q (w 0x14b2003c00d0156 0x400340178292 0x7e03281a0800f 0x340ba80a5016d) (w 0x151401d852e8043 0x5c06f8903057e 0x24c14d80890412 0x80447b803f013a)) (q (w 0x514014800b1002 0x5e03280070286 0x13c412c800313d9 0x8bc37f4003849e) (w 0xd6c38386d101ca 0x35c0018275029e 0x56c068804d06be 0x81c006825f0fba))) (q (q (w 0x441a980130536 0xa404b80510042 0x50c06f803f000a 0xa0453a4003828a) (w 0x38c027816902da 0x3400580df0006 0x1c0a181450052 0x1d72001c01700ca)) (q (w 0x21c03585450162 0x69c0518132800b 0x12006c00b013e 0xc0068065074e) (w 0x5a40624005800e 0x2c043806b02d6 0x7a005c0070006 0x2c04a87d10062)))))) (q (q (q (q (w 0x1f4002803900d6 0x1402780070006 0x3c001c03d001a 0x1e1648002800b) (w 0xa005c2c50005 0x64001400d802a 0x461638002801f 0x1400780eb06c5)) (q (w 0xdd4128800b000e 0x94406b40138006 0xe0c004800b000a 0x3400780050026) (w 0x7200ac01301c2 0x14e429686910306 0x5434e818704ba 0x3c00680050006))) (q (q (w 0x1400680130706 0x4e00980e1001e 0xb6200ac0ff0ae5 0x1c348800110fe) (w 0xc2fd80030016 0x17ec43f822c802f 0xc00580070002 0x1a440378014800f)) (q (w 0x1c00280030026 0x5600185fb002e 0x2c004800501ad 0x5c16b869c802f) (w 0xc00a838312b2 0x5e002800f001a 0x28bc0a283710ba9 0x149c00b8067018e)))) (q (q (q (w 0x5434a82f104c2 0x4c03286a10d22 0xc0078005001a 0xc74009c01501c2) (w 0xcb41a08572802b 0x17ec003806700da 0x2c00280130006 0xe6c04840078022)) (q (w 0x2ec00e83d105ae 0x25641c1801b0d3a 0x440058013000e 0x2400a80050006) (w 0x16070800d001e 0x4400583330025 0x142fd8002800f 0x1603380068007))) (q (w 0x411680d10165 0xc0058005001e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h80 h88 h95 h96 h107 h108 h109 h111 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577925 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 (R u88 Z1222 88) 96),Z2767,Z3973⟩,⟨Z328,(R (R Z1444 u76 76) u124 124),(R u63 Z3235 63),Z4058⟩,⟨Z631,Z1905,Z3613,Z4164⟩,⟨Z924,(R u112 Z2369 112),Z3884,Z924⟩⟩,⟨⟨(R u1 Z100 1),Z1265,(R u88 Z2901 88),Z3993⟩,⟨Z362,Z1510,Z3339,Z4094⟩,⟨Z695,Z1971,Z3733,Z695⟩,⟨Z967,Z2541,Z3914,Z967⟩⟩,⟨⟨(R u1 Z206 1),Z1311,Z2968,Z4016⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1668 1) 34),Z3469,(R Z4112 u124 124)⟩,⟨(R (R Z771 u80 80) u95 95),(R u112 Z2046 112),Z3806,(R (R Z771 u80 80) u95 95)⟩,⟨Z1039,Z2630,(R Z3933 u76 76),Z1039⟩⟩,⟨⟨Z282,Z1381,(R u127 (R u125 Z3163 125) 127),Z4036⟩,⟨(R u107 Z554 107),(R u107 Z1790 107),Z3559,Z4148⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2211 107),Z3859,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R Z2699 u100 100) u124 124),Z3953,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u96 (R u88 Z1228 88) 96),Z2789,Z3977⟩,⟨Z335,(R (R Z1469 u31 31) u61 61),(R u63 Z3269 63),Z4062⟩,⟨Z637,(R u34 Z1924 34),Z3635,Z637⟩,⟨Z936,(R u63 Z2396 63),Z3896,Z936⟩⟩,⟨⟨(R u65 Z125 65),Z1282,Z2922,Z4002⟩,⟨Z406,(R u96 Z1529 96),Z3434,Z4098⟩,⟨(R Z721 u80 80),(R Z1984 u55 55),Z3741,(R Z721 u80 80)⟩,⟨(R u88 (R u82 Z997 82) 88),(R u34 (R u18 Z2561 18) 34),(R Z3918 u76 76),(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1328 82),Z2989,Z4021⟩,⟨Z471,(R u98 (R u65 Z1694 65) 98),Z3496,(R Z4127 u109 109)⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 Z2057 112),Z3826,(R (R Z776 u95 95) u111 111)⟩,⟨Z1063,(R Z2644 u123 123),(R Z3937 u76 76),Z1063⟩⟩,⟨⟨Z303,(R (R Z1393 u95 95) u123 123),Z3190,Z4042⟩,⟨(R u107 Z558 107),(R u34 Z1802 34),Z3574,Z4152⟩,⟨(R u82 Z901 82),(R Z2297 u61 61),Z3864,(R u82 Z901 82)⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R Z2722 u55 55) u61 61),Z3957,(R (R (R Z1153 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1239,Z2805,Z3981⟩,⟨Z342,(R u125 Z1480 125),Z3323,Z4080⟩,⟨Z647,(R u98 Z1942 98),Z3649,Z647⟩,⟨Z950,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3901,Z950⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨(R u1 Z423 1),(R u96 Z1540 96),Z3452,Z4102⟩,⟨Z726,(R (R Z2009 u111 111) u119 119),Z3771,Z726⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u98 (R u82 Z2587 82) 98),(R Z3922 u76 76),(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R (R Z3092 u44 44) u59 59),Z4027⟩,⟨Z512,(R u98 Z1740 98),Z3521,(R (R Z4131 u109 109) u124 124)⟩,⟨Z788,Z2083,Z3830,Z788⟩,⟨Z1074,Z2652,Z3941,Z1074⟩⟩,⟨⟨Z310,Z1402,(R Z3198 u61 61),Z4046⟩,⟨(R Z588 u44 44),Z1866,Z3579,(R Z4156 u124 124)⟩,⟨(R u82 Z907 82),Z2329,Z3874,(R u82 Z907 82)⟩,⟨(R u88 Z1158 88),(R u125 Z2743 125),Z3961,(R u88 Z1158 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1251,(R (R Z2881 u24 24) u55 55),Z3985⟩,⟨Z346,(R Z1494 u95 95),Z3331,Z4089⟩,⟨Z658,(R u98 Z1949 98),Z3682,Z658⟩,⟨Z962,Z2512,(R Z3908 u109 109),Z962⟩⟩,⟨⟨Z159,(R u18 Z1299 18),Z2958,Z4012⟩,⟨(R u65 Z437 65),(R u96 (R u88 Z1643 88) 96),Z3463,Z4108⟩,⟨(R Z748 u31 31),Z2021,Z3787,(R Z748 u31 31)⟩,⟨Z1027,(R (R Z2616 u55 55) u59 59),(R Z3927 u76 76),Z1027⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),(R u127 (R u125 Z3151 125) 127),Z4031⟩,⟨Z524,Z1765,Z3539,Z4143⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2126 34),Z3837,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1094 18),Z2656,Z3945,(R u18 Z1094 18)⟩⟩,⟨⟨Z317,Z1414,(R u125 Z3211 125),Z4051⟩,⟨Z622,Z1882,Z3593,(R Z4160 u124 124)⟩,⟨(R u82 Z914 82),Z2338,Z3880,(R u82 Z914 82)⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2756,Z3965,(R u96 (R u88 Z1213 88) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u96 (R u88 Z1223 88) 96),Z2768,Z3974⟩,⟨Z330,Z1447,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4059⟩,⟨Z632,(R u34 Z1906 34),Z3620,(R Z4165 u124 124)⟩,⟨Z926,(R u112 Z2370 112),Z3885,Z926⟩⟩,⟨⟨(R u1 Z101 1),Z1267,(R u88 Z2904 88),Z3994⟩,⟨(R Z378 u24 24),Z1520,Z3341,Z4095⟩,⟨(R Z718 u80 80),(R Z1979 u55 55),Z3735,(R Z718 u80 80)⟩,⟨Z970,(R u34 (R u18 Z2551 18) 34),Z3915,Z970⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1316 82),Z2969,Z4017⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1669 1) 34),Z3488,Z4113⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2047,Z3809,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1043,Z2636,(R Z3934 u76 76),Z1043⟩⟩,⟨⟨Z287,(R (R Z1389 u95 95) u123 123),(R u127 (R u125 Z3165 125) 127),Z4037⟩,⟨Z555,(R u107 Z1792 107),Z3561,(R Z4149 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3860,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,Z2700,Z3954,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u88 Z1231 88),Z2793,Z3978⟩,⟨Z336,(R (R Z1470 u31 31) u61 61),Z3317,(R Z4063 u124 124)⟩,⟨Z638,(R u98 Z1932 98),Z3639,Z638⟩,⟨Z940,(R u63 Z2398 63),Z3897,Z940⟩⟩,⟨⟨(R u65 Z126 65),Z1283,(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨(R u1 Z414 1),(R u96 Z1530 96),Z3437,(R Z4099 u124 124)⟩,⟨(R Z723 u80 80),(R (R Z2005 u111 111) u119 119),Z3756,(R Z723 u80 80)⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2577 82) 98),(R Z3919 u76 76),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1329 82),(R (R Z3015 u106 106) u124 124),Z4022⟩,⟨Z472,(R u98 (R u65 Z1695 65) 98),Z3498,(R Z4128 u109 109)⟩,⟨Z778,(R Z2060 u100 100),Z3827,Z778⟩,⟨Z1065,(R (R Z2645 u119 119) u123 123),(R (R Z3938 u76 76) u124 124),Z1065⟩⟩,⟨⟨Z307,Z1394,Z3194,Z4043⟩,⟨(R Z559 u76 76),(R u34 Z1811 34),Z3575,Z4153⟩,⟨(R u82 Z902 82),(R Z2299 u61 61),Z3866,(R u82 Z902 82)⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R Z2724 u55 55) u61 61),Z3958,(R (R (R Z1154 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1242,Z2859,Z3982⟩,⟨Z343,(R u125 Z1482 125),Z3325,(R Z4083 u109 109)⟩,⟨Z650,(R u98 Z1943 98),Z3651,Z650⟩,⟨Z952,Z2488,Z3902,Z952⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),(R u125 Z2955 125),Z4009⟩,⟨(R u1 Z424 1),(R u96 Z1541 96),Z3456,(R Z4104 u109 109)⟩,⟨Z729,(R (R Z2010 u111 111) u119 119),Z3773,Z729⟩,⟨(R u82 Z1011 82),Z2594,(R Z3923 u76 76),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1349,(R Z3093 u59 59),Z4028⟩,⟨Z515,(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106),Z3524,(R Z4132 u109 109)⟩,⟨(R (R Z801 u32 32) u48 48),(R u107 Z2106 107),Z3832,(R (R Z801 u32 32) u48 48)⟩,⟨Z1075,Z2653,Z3942,Z1075⟩⟩,⟨⟨Z314,Z1403,(R Z3199 u61 61),Z4047⟩,⟨(R Z590 u44 44),Z1867,Z3582,Z4157⟩,⟨(R u82 Z909 82),Z2335,Z3875,(R u82 Z909 82)⟩,⟨(R u88 Z1161 88),(R Z2749 u119 119),Z3962,(R u88 Z1161 88)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1256,(R (R Z2883 u24 24) u55 55),Z3986⟩,⟨Z347,Z1500,Z3333,Z4090⟩,⟨(R Z669 u109 109),(R u98 Z1950 98),Z3684,(R Z669 u109 109)⟩,⟨Z963,Z2537,Z3911,Z963⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R u18 Z1303 18),(R Z2962 u123 123),(R Z4013 u124 124)⟩,⟨(R u65 Z440 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z3464,Z4109⟩,⟨(R Z749 u31 31),(R u112 Z2039 112),Z3789,(R Z749 u31 31)⟩,⟨Z1032,(R (R Z2619 u55 55) u59 59),(R Z3928 u76 76),Z1032⟩⟩,⟨⟨Z249,(R (R Z1367 u31 31) u59 59),(R u127 (R u125 Z3152 125) 127),(R Z4032 u124 124)⟩,⟨Z529,(R Z1768 u43 43),Z3540,Z4144⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 (R u107 Z2198 107) 108),Z3849,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2664,Z3948,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨Z318,(R Z1415 u32 32),(R u125 Z3212 125),Z4052⟩,⟨Z625,Z1888,Z3594,Z4161⟩,⟨(R u82 (R Z916 u66 66) 82),Z2339,Z3881,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2757,Z3968,(R u96 (R u88 Z1216 88) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 (R u88 Z1225 88) 96),Z2776,Z3975⟩,⟨Z331,Z1455,(R u63 Z3265 63),Z4060⟩,⟨Z633,(R u34 Z1911 34),Z3632,Z4166⟩,⟨Z934,(R u112 Z2371 112),Z3886,Z934⟩⟩,⟨⟨(R u1 Z103 1),Z1273,(R (R Z2906 u119 119) u128 128),(R Z3997 u109 109)⟩,⟨(R u88 Z389 88),(R u96 Z1527 96),Z3392,Z4096⟩,⟨(R Z719 u80 80),(R Z1982 u55 55),Z3738,(R Z719 u80 80)⟩,⟨(R u18 Z972 18),(R u34 (R u18 Z2557 18) 34),(R Z3916 u124 124),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2977,Z4018⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1689 65) 98),Z3489,(R Z4125 u109 109)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u112 Z2051 112),Z3814,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1044,(R (R Z2641 u119 119) u123 123),(R Z3935 u76 76),Z1044⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1390 u95 95) u123 123),(R u125 (R Z3175 u109 109) 125),Z4038⟩,⟨(R u107 Z556 107),(R Z1795 u100 100),Z3569,(R Z4150 u124 124)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2283,Z3861,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1141,Z2710,Z3955,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,Z2802,(R Z3979 u124 124)⟩,⟨Z340,(R (R Z1471 u31 31) u61 61),Z3318,Z4064⟩,⟨Z645,(R u98 Z1936 98),Z3641,Z645⟩,⟨Z941,(R u63 Z2402 63),Z3898,Z941⟩⟩,⟨⟨(R u65 Z127 65),Z1285,(R (R Z2934 u59 59) u61 61),Z4006⟩,⟨(R u1 Z420 1),(R u96 Z1538 96),Z3439,(R Z4100 u124 124)⟩,⟨Z724,(R Z2006 u111 111),Z3763,Z724⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2583 82) 98),(R Z3920 u76 76),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),(R (R Z3017 u106 106) u124 124),(R Z4024 u109 109)⟩,⟨Z491,(R u34 (R Z1729 u2 2) 34),Z3506,(R Z4129 u109 109)⟩,⟨Z779,Z2064,Z3828,Z779⟩,⟨Z1070,(R (R Z2646 u119 119) u123 123),(R Z3939 u76 76),Z1070⟩⟩,⟨⟨Z308,Z1397,Z3195,Z4044⟩,⟨Z571,Z1852,Z3577,Z4154⟩,⟨(R u82 Z903 82),(R Z2300 u61 61),Z3868,(R u82 Z903 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),(R Z3959 u124 124),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1247,Z2871,Z3983⟩,⟨Z344,(R u125 Z1492 125),Z3327,(R Z4084 u109 109)⟩,⟨Z652,(R u98 Z1944 98),Z3670,Z652⟩,⟨Z960,Z2499,Z3905,Z960⟩⟩,⟨⟨Z139,(R u18 Z1293 18),(R u125 Z2956 125),Z4010⟩,⟨(R u1 Z426 1),(R u96 Z1542 96),Z3458,Z4106⟩,⟨Z735,Z2011,Z3774,Z735⟩,⟨Z1023,Z2598,(R Z3924 u76 76),Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),(R (R Z3094 u44 44) u59 59),Z4029⟩,⟨Z518,Z1746,Z3536,Z4141⟩,⟨Z830,(R (R Z2115 u106 106) u109 109),Z3833,Z830⟩,⟨(R u18 Z1081 18),Z2654,Z3943,(R u18 Z1081 18)⟩⟩,⟨⟨Z315,Z1404,(R Z3200 u61 61),(R Z4048 u124 124)⟩,⟨Z618,Z1875,Z3589,Z4158⟩,⟨(R u82 Z910 82),Z2336,Z3876,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,Z3963,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1259,(R (R Z2884 u24 24) u55 55),Z3990⟩,⟨Z349,Z1507,Z3335,Z4092⟩,⟨Z671,Z1958,Z3686,Z671⟩,⟨Z964,Z2538,Z3912,Z964⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),(R u18 Z1306 18),Z2965,(R Z4014 u124 124)⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1663 1) 34),Z3465,Z4110⟩,⟨(R Z750 u31 31),Z2040,Z3801,(R Z750 u31 31)⟩,⟨Z1037,(R (R Z2620 u55 55) u59 59),(R (R Z3930 u76 76) u109 109),Z1037⟩⟩,⟨⟨Z261,Z1370,(R u127 (R u125 Z3154 125) 127),Z4033⟩,⟨Z550,(R Z1770 u43 43),Z3542,Z4146⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u107 Z2200 107) 108),Z3854,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2665,Z3949,(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨Z319,(R u96 Z1421 96),Z3222,Z4053⟩,⟨Z628,Z1894,Z3595,Z4162⟩,⟨Z917,Z2348,Z3882,Z917⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2761,Z3969,(R u96 (R u88 Z1217 88) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 (R u88 Z1226 88) 96),Z2782,Z3976⟩,⟨Z334,Z1464,(R u63 Z3266 63),Z4061⟩,⟨Z634,(R u34 Z1922 34),Z3633,(R Z4167 u124 124)⟩,⟨Z935,(R (R Z2380 u106 106) u109 109),(R Z3895 u76 76),Z935⟩⟩,⟨⟨(R u1 Z104 1),Z1277,Z2912,(R Z3998 u109 109)⟩,⟨(R Z401 u80 80),(R u96 Z1528 96),Z3433,Z4097⟩,⟨(R Z720 u80 80),(R Z1983 u55 55),Z3739,(R Z720 u80 80)⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2560 18) 34),Z3917,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1325 82),Z2978,Z4020⟩,⟨Z460,(R u98 (R u65 Z1692 65) 98),Z3495,(R Z4126 u109 109)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u112 Z2052 112),Z3823,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1053,(R (R Z2642 u119 119) u123 123),(R Z3936 u76 76),Z1053⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),Z3177,(R Z4040 u109 109)⟩,⟨(R u107 Z557 107),(R u34 Z1800 34),Z3572,Z4151⟩,⟨(R u18 (R Z900 u2 2) 18),Z2294,Z3862,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R Z2721 u55 55) u61 61),Z3956,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1236,Z2804,Z3980⟩,⟨Z341,(R (R Z1473 u31 31) u61 61),Z3319,Z4079⟩,⟨Z646,(R u98 Z1937 98),Z3644,Z646⟩,⟨Z948,(R u112 (R u108 Z2472 108) 112),Z3899,Z948⟩⟩,⟨⟨(R u65 Z128 65),Z1286,(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨(R u1 Z421 1),(R u96 Z1539 96),Z3451,Z4101⟩,⟨Z725,(R (R Z2008 u111 111) u119 119),Z3765,Z725⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 (R u82 Z2586 82) 98),(R Z3921 u76 76),(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),Z3086,Z4026⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R u98 Z1731 98),Z3517,(R Z4130 u109 109)⟩,⟨Z782,Z2070,Z3829,Z782⟩,⟨Z1072,Z2647,Z3940,Z1072⟩⟩,⟨⟨Z309,Z1398,Z3197,Z4045⟩,⟨Z573,Z1854,Z3578,Z4155⟩,⟨(R u82 Z906 82),(R Z2302 u61 61),Z3873,(R u82 Z906 82)⟩,⟨(R u88 Z1156 88),(R u125 Z2731 125),Z3960,(R u88 Z1156 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1248,(R Z2880 u55 55),Z3984⟩,⟨Z345,(R u125 Z1493 125),Z3328,Z4088⟩,⟨Z656,(R u98 Z1948 98),Z3680,Z656⟩,⟨Z961,Z2511,Z3906,Z961⟩⟩,⟨⟨Z146,(R u18 Z1297 18),(R u125 Z2957 125),Z4011⟩,⟨(R u65 Z434 65),Z1551,Z3462,Z4107⟩,⟨(R Z747 u31 31),Z2014,Z3784,(R Z747 u31 31)⟩,⟨Z1025,(R (R Z2615 u55 55) u59 59),(R Z3926 u76 76),Z1025⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),(R (R Z3096 u44 44) u59 59),Z4030⟩,⟨Z520,Z1752,Z3538,Z4142⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2122 34),Z3835,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1083 18),Z2655,Z3944,(R u18 Z1083 18)⟩⟩,⟨⟨Z316,Z1410,(R Z3201 u61 61),Z4049⟩,⟨Z621,Z1881,Z3591,Z4159⟩,⟨(R u82 Z912 82),Z2337,Z3879,(R u82 Z912 82)⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2755,Z3964,(R u96 (R u88 Z1210 88) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1262,(R u88 Z2898 88),Z3992⟩,⟨Z353,Z1509,Z3337,Z4093⟩,⟨Z694,Z1965,Z3688,Z694⟩,⟨Z966,Z2539,Z3913,Z966⟩⟩,⟨⟨Z194,(R u18 Z1308 18),Z2966,Z4015⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1666 1) 34),Z3467,Z4111⟩,⟨Z761,(R u112 Z2045 112),Z3803,Z761⟩,⟨Z1038,Z2623,(R Z3932 u76 76),Z1038⟩⟩,⟨⟨Z275,Z1375,(R u127 (R u125 Z3161 125) 127),Z4034⟩,⟨(R u107 Z551 107),(R u107 Z1789 107),Z3543,Z4147⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R u107 Z2205 107) 108),Z3858,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R Z2697 u100 100) u124 124),(R Z3951 u109 109),(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨Z320,(R u96 Z1425 96),(R Z3229 u128 128),(R Z4055 u109 109)⟩,⟨Z630,(R Z1903 u109 109),Z3596,(R Z4163 u124 124)⟩,⟨Z922,Z2349,Z3883,Z922⟩,⟨(R u88 Z1218 88),Z2762,(R Z3971 u109 109),(R u88 Z1218 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
