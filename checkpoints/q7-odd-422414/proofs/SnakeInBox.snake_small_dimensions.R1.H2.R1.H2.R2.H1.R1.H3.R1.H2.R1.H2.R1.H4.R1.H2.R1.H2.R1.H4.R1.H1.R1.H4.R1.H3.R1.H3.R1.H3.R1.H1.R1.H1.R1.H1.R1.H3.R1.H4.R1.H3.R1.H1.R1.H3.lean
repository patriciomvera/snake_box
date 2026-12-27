import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2393485 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737416605713) (lf 1761367) (lf 3162443)) (node (lf 13892706443) (lf 35737953558553) (lf 6376071249) (lf 3359103)) (node (lf 7895918115861830975622) (lf 811075) (lf 7584194637) (lf 12215148598)) (node (lf 1417379) (lf 15906480331) (lf 3293443) (lf 15435907174))) (node (node (lf 11208302727) (lf 132504104607917) (lf 1777753) (lf 3211609)) (node (lf 5570224147) (lf 106115288719513) (lf 1908965) (lf 9664503824)) (node (lf 10404098780955983101962) (lf 56630687883271) (lf 132506789224625) (lf 16644333688)) (node (lf 127005875314855) (lf 114363102478534) (lf 3440927) (lf 127005875314855))) (node (node (lf 5033385995) (lf 3825639475) (lf 136903762043033) (lf 3309929)) (node (lf 117108525670547) (lf 172627352502298) (lf 62129454243913) (lf 126454038577176)) (node (lf 1288081172555055118) (lf 5973286983) (lf 958549) (lf 126456722931776)) (node (lf 12416589993) (lf 114912858316945) (lf 3211569) (lf 12416589993))) (node (node (lf 17043571204107) (lf 1396146674501730326) (lf 761941) (lf 3391859)) (node (lf 47832446984199) (lf 105565801316508) (lf 8855486620552901755048) (lf 131951865233436)) (node (lf 86871888822416) (lf 58829174300683) (lf 136905573990584) (lf 131955220676686)) (node (lf 12684992683) (lf 117661972979858) (lf 3408193) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 62126769446953) (lf 12617996333166656897046) (lf 3440975)) (node (lf 13892837519) (lf 66524279136281) (lf 193520355475536) (lf 3473791)) (node (lf 7896026205551422750854) (lf 1745097) (lf 131957302001836) (lf 13825064995)) (node (lf 1876137) (lf 15906611405) (lf 3449251) (lf 16643981418))) (node (node (lf 11208417415) (lf 8855301943827363070096) (lf 5973401625) (lf 3440993)) (node (lf 12013707411) (lf 106115288703129) (lf 57731273482279) (lf 136349106503696)) (node (lf 10537361555) (lf 118211393167559) (lf 132506722107568) (lf 117659958689846)) (node (lf 127005875298439) (lf 1712209) (lf 3195173) (lf 127005875298439))) (node (node (lf 13624270987) (lf 12416622771) (lf 977398781112287384) (lf 3441003)) (node (lf 1237015) (lf 4362575925) (lf 66528037642313) (lf 86871887822876)) (node (lf 10671546511) (lf 7047159881) (lf 136905641074869) (lf 13825065027)) (node (lf 1400875) (lf 132505178579089) (lf 3473719) (lf 1400875))) (node (node (lf 43432789794827) (lf 100617327796375) (lf 761885) (lf 3375481)) (node (lf 100615985504407) (lf 35738222010417) (lf 59930564976683) (lf 100066161770526)) (node (lf 105563586494608) (lf 13758980235) (lf 7852499005) (lf 126458199326806)) (node (lf 15906250925) (lf 6241853525) (lf 3522881) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 11879686289) (lf 119311441748119) (lf 3162451)) (node (lf 14026940559) (lf 66524816023577) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 14563877015) (lf 125358554317000) (lf 62129722695729) (lf 1876003)) (node (lf 1026919682631073954) (lf 12322848423588720623686) (lf 3383707) (lf 1026919682631073954))) (node (node (lf 900812294115631238) (lf 3691405331) (lf 8120901705) (lf 3309923)) (node (lf 12013756563) (lf 7084382990303170461848) (lf 1612345298024710182) (lf 10939990040)) (node (lf 10478164998020038606868) (lf 118211393151111) (lf 7852417075) (lf 12214681654)) (node (lf 7046766631) (lf 5436465169) (lf 3326245) (lf 7046766631))) (node (node (lf 7453250302387237781643) (lf 12685090997) (lf 1810643) (lf 3375473)) (node (lf 47830836387863) (lf 499765) (lf 108807751488355205353373736) (lf 105563585773596)) (node (lf 12953313437) (lf 15638012103) (lf 66527500640313) (lf 868419)) (node (lf 11611234443) (lf 1728595) (lf 3309881) (lf 11611234443))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 14832738461) (lf 3187075)) (node (lf 100615985488019) (lf 175926222979120) (lf 1630362445917274154) (lf 117658348077086)) (node (lf 417827) (lf 5436448843) (lf 208914994659388) (lf 15435874405)) (node (lf 11879637135) (lf 16443416787) (lf 3227973) (lf 11879637135)))) (node (node (node (lf 2617434119) (lf 16174686377) (lf 972895731106496662) (lf 3359063)) (node (lf 7674638247921714299016) (lf 106115288719541) (lf 860261) (lf 105562780467216)) (node (lf 2080612379) (lf 56630687899719) (lf 1657386792527921200) (lf 1335402)) (node (lf 10846928731713944436742) (lf 114912858300615) (lf 3490077) (lf 10846928731713944436742))) (node (node (lf 1812062219) (lf 100067639189666) (lf 136903762043093) (lf 3457383)) (node (lf 46732801187861) (lf 4094058523) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 1302559) (lf 1035941177416278150) (lf 203416228479026) (lf 113262583201856)) (node (lf 11879653543) (lf 7583965257) (lf 3326247) (lf 11879653543))) (node (node (lf 112710479126669) (lf 9002857885867424759956) (lf 1728667) (lf 3482023)) (node (lf 47830836371475) (lf 4362575917) (lf 136904835915977) (lf 10469810204)) (node (lf 10537345169) (lf 15638143177) (lf 1693419987324829752) (lf 13825253454)) (node (lf 4094009387) (lf 14430150867) (lf 3506491) (lf 4094009387))) (node (node (lf 113810124972175) (lf 35737953558581) (lf 6376054863) (lf 3416479)) (node (lf 118208171532423) (lf 106115490054320) (lf 62129722712141) (lf 10604068894)) (node (lf 1466531) (lf 7315529805) (lf 3187075) (lf 16107044965)) (node (lf 11812552846) (lf 16443482325) (lf 3162439) (lf 11812552846))))) (node (node (node (node (lf 1138823) (lf 62126769446957) (lf 48934106488855) (lf 3244363)) (node (lf 10671480967) (lf 66524816023607) (lf 6241853521) (lf 3383707)) (node (lf 7896026205551489900690) (lf 630857) (lf 7584194605) (lf 12885426211)) (node (lf 1482915) (lf 13758980237) (lf 3326211) (lf 131956831289446))) (node (node (lf 10134610055) (lf 132503030833297) (lf 5973401685) (lf 3318163)) (node (lf 5570256915) (lf 136902151184567) (lf 1941733) (lf 126453501706256)) (node (lf 87421711769747) (lf 98530627489893313900199942) (lf 132506990739664) (lf 105565330604086)) (node (lf 12282290311) (lf 114363102478478) (lf 3490079) (lf 12282290311))) (node (node (lf 11476770955) (lf 4094074931) (lf 136903762026649) (lf 3342697)) (node (lf 117110136316053) (lf 172627352436762) (lf 62129454243881) (lf 10201415704)) (node (lf 1288081172555022350) (lf 7047028807) (lf 958517) (lf 12885770304)) (node (lf 15637815465) (lf 132505178595529) (lf 3359031) (lf 15637815465))) (node (node (lf 17043571204103) (lf 1396146124410372118) (lf 6241820701) (lf 3424627)) (node (lf 87421443301523) (lf 105565801250972) (lf 9150634525732254580904) (lf 136349911810076)) (node (lf 105563720745112) (lf 12175202411205714526218) (lf 1121530463204868280) (lf 136353267253326)) (node (lf 15906218155) (lf 1744981) (lf 3440961) (lf 15906218155)))) (node (node (node (lf 1335435) (lf 62126769446929) (lf 12617996333166656798742) (lf 3457359)) (node (lf 7600770206283894702214) (lf 35737953542169) (lf 193520355442768) (lf 3506559)) (node (lf 1253401) (lf 1876169) (lf 130307430383788) (lf 13825761358)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3482023) (lf 136355548954736))) (node (node (lf 13355901063) (lf 1466419) (lf 66526426882073) (lf 3490145)) (node (lf 10403111059) (lf 106115288604825) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 10537361547) (lf 127007486189767) (lf 1085497268139327664) (lf 12214640694)) (node (lf 8486322021408760414342) (lf 5436465229) (lf 3227941) (lf 8486322021408760414342))) (node (node (lf 11476885643) (lf 12685058227) (lf 1117012018962530456) (lf 3457387)) (node (lf 17044108140563) (lf 4362575917) (lf 66528037642281) (lf 10469269532)) (node (lf 87421510402190) (lf 99135754527527676485877768) (lf 134705476960436) (lf 14362001475)) (node (lf 7181017131) (lf 132505178546321) (lf 3506487) (lf 7181017131))) (node (node (lf 43432789794823) (lf 828762948696850582) (lf 6241820701) (lf 3424633)) (node (lf 118208171548823) (lf 1441187618913452080) (lf 58830516477995) (lf 105563719991326)) (node (lf 1335331) (lf 13893197963) (lf 7315628093) (lf 14362165334)) (node (lf 15906349229) (lf 7852499029) (lf 3547567) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 16174686381) (lf 119311441649815) (lf 3277139)) (node (lf 114910844559501) (lf 94298575369917379513745432) (lf 15302680738) (lf 86871082516496)) (node (lf 14564139161) (lf 1630279) (lf 62129722499121) (lf 15435874339)) (node (lf 1368103) (lf 12322848423588720623630) (lf 3178761) (lf 1368103))) (node (node (lf 900812294652502150) (lf 450611) (lf 5973286937) (lf 3359079)) (node (lf 14161240211) (lf 9150418326558640242840) (lf 128108608413863) (lf 100065759117336)) (node (lf 10478164998020038606860) (lf 127007486173319) (lf 203417436569682) (lf 131953610063926)) (node (lf 3825606697) (lf 62127843434513) (lf 3162407) (lf 3825606697))) (node (node (lf 1155085) (lf 16443187381) (lf 1810635) (lf 3408241)) (node (lf 30238247673863) (lf 499757) (lf 136905372803303) (lf 10469531676)) (node (lf 10671562897) (lf 14564335817) (lf 1693419988130267224) (lf 16107044931)) (node (lf 94569476931722) (lf 5839167571) (lf 3359035) (lf 94569476931722))) (node (node (lf 9731956871) (lf 101167352037526) (lf 778327) (lf 3219847)) (node (lf 118208171532435) (lf 12953559225) (lf 1630361895557480490) (lf 10604027934)) (node (lf 811043) (lf 6241755211) (lf 208914457788476) (lf 15436914790)) (node (lf 96768433111182) (lf 14295916693) (lf 3260741) (lf 96768433111182)))) (node (node (node (lf 4764917767) (lf 12953460881) (lf 118761685926038) (lf 3424599)) (node (lf 1204243) (lf 101717107974297) (lf 893029) (lf 9664225296)) (node (lf 1946378251) (lf 56630687948871) (lf 1657386792527724592) (lf 16107044899)) (node (lf 10847144904496058220550) (lf 114912858300559) (lf 3522845) (lf 10847144904496058220550))) (node (node (lf 2885804043) (lf 98968060313746) (lf 119311441764505) (lf 3539303)) (node (lf 86321931657363) (lf 4093992987) (lf 127008761233574) (lf 117657945423896)) (node (lf 17044242358287) (lf 1035945575462789254) (lf 2007157) (lf 117660629778496)) (node (lf 12416524455) (lf 5436416017) (lf 3244331) (lf 12416524455))) (node (node (lf 774704907479523466) (lf 1499191) (lf 1663131) (lf 3506545)) (node (lf 30238650327047) (lf 4362575901) (lf 136904835915945) (lf 15369207836)) (node (lf 12953297049) (lf 14564270217) (lf 136904835801273) (lf 15369617486)) (node (lf 4094042157) (lf 118211795902611) (lf 3522875) (lf 4094042157))) (node (node (lf 13892722831) (lf 31339772813337) (lf 6376054815) (lf 3441021)) (node (lf 118209782210711) (lf 581699) (lf 62129722712109) (lf 131951999451166)) (node (lf 1859747) (lf 5436448781) (lf 3195139) (lf 16108003440)) (node (lf 11812520078) (lf 14832803989) (lf 3211591) (lf 11812520078))))) (node (node (node (node (lf 1204359) (lf 62125695672337) (lf 12617996333166656897094) (lf 3342667)) (node (lf 113810124955783) (lf 31339772715033) (lf 1585318752055656528) (lf 3408255)) (node (lf 7896026202252887867526) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 12886237248)) (node (lf 1417385) (lf 14832771277) (lf 3350935) (lf 136354877866086))) (node (node (lf 11208351879) (lf 132504104607913) (lf 5973401673) (lf 3375457)) (node (lf 5570453523) (lf 136901614297257) (lf 2007269) (lf 9664544784)) (node (lf 87421711769739) (lf 98531217785703672605851654) (lf 132506990739632) (lf 12214362166)) (node (lf 15503646887) (lf 114363102445710) (lf 3522847) (lf 15503646887))) (node (node (lf 10403045515) (lf 4094107701) (lf 136903761928345) (lf 3359083)) (node (lf 117110136348821) (lf 172626681348122) (lf 66527500755017) (lf 131951596797976)) (node (lf 10551960965571011592206) (lf 5973352521) (lf 8121131093) (lf 131954281152576)) (node (lf 15637881001) (lf 114912858284177) (lf 3408183) (lf 15637881001))) (node (node (lf 43431850270727) (lf 101717107957927) (lf 761933) (lf 3539315)) (node (lf 100615582834835) (lf 103915929829532) (lf 9150666052578913616040) (lf 10603487262)) (node (lf 105563720745104) (lf 12175328511995280900106) (lf 136904768684216) (lf 14362124374)) (node (lf 12685025453) (lf 6241820755) (lf 3473729) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 11216124826914660876304) (lf 12617996332616565440534) (lf 3490127)) (node (lf 1187857) (lf 66524816023605) (lf 193520221225040) (lf 3539327)) (node (lf 48932092846103) (lf 1745101) (lf 1974385) (lf 14362001443)) (node (lf 1876141) (lf 1695823) (lf 3514795) (lf 1876141))) (node (node (lf 13356032135) (lf 3691421747) (lf 8120901717) (lf 3514795)) (node (lf 12013723795) (lf 136902151184553) (lf 1612345848116297766) (lf 86871619387416)) (node (lf 10671579283) (lf 127008023060679) (lf 7852548179) (lf 15369420854)) (node (lf 3288670247) (lf 5436465225) (lf 3260709) (lf 3288670247))) (node (node (lf 13624369291) (lf 12148170901) (lf 1117012018962432152) (lf 3244397)) (node (lf 17044108140551) (lf 4362575901) (lf 108807456308923179341512744) (lf 10940022812)) (node (lf 10671595673) (lf 14027399367) (lf 2039929) (lf 1876035)) (node (lf 7181000715) (lf 941365585509941392) (lf 3522871) (lf 7181000715))) (node (node (lf 9961593089371192508422) (lf 101167352135846) (lf 6241755165) (lf 3449251)) (node (lf 100615582834823) (lf 175926223011896) (lf 1630362445917470794) (lf 10603749406)) (node (lf 319523) (lf 113263389532298) (lf 208914994790492) (lf 131955757547606)) (node (lf 11879669927) (lf 7852433429) (lf 3178821) (lf 11879669927)))) (node (node (node (lf 2617368583) (lf 12953460905) (lf 118211661586583) (lf 3293523)) (node (lf 14026940553) (lf 94300641405253634983526424) (lf 1876069) (lf 9663963152)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 62129454063665) (lf 15436374118)) (node (lf 56628540153895) (lf 12322848423588720590862) (lf 3244303) (lf 56628540153895))) (node (node (lf 1138699) (lf 417811) (lf 8120901657) (lf 3408231)) (node (lf 14161436819) (lf 9150449853405299277976) (lf 127558852821190) (lf 105563317338136)) (node (lf 12684861589) (lf 127008023044231) (lf 203417436569650) (lf 136351656640566)) (node (lf 7046832169) (lf 7583965261) (lf 3211559) (lf 7046832169))) (node (node (lf 86321394720907) (lf 16443220149) (lf 1728715) (lf 3441009)) (node (lf 47832447000599) (lf 499741) (lf 132506789404873) (lf 113260167282716)) (node (lf 12953313433) (lf 15638077641) (lf 1693419988130267192) (lf 16643981379)) (node (lf 1417261) (lf 5839151123) (lf 3391803) (lf 1417261))) (node (node (lf 113809185431687) (lf 100617260679318) (lf 778319) (lf 3375485)) (node (lf 118209782145171) (lf 12953559217) (lf 1941613) (lf 15369224222)) (node (lf 1368227) (lf 7315497035) (lf 3129438) (lf 868453)) (node (lf 11812552870) (lf 14832836821) (lf 3293509) (lf 11812552870)))) (node (node (node (lf 4765048839) (lf 16174817457) (lf 118761685827734) (lf 3490135)) (node (lf 1543675923) (lf 136901614297269) (lf 958565) (lf 113259361976336)) (node (lf 2080595987) (lf 47834057990151) (lf 1657386792259289136) (lf 16107462768)) (node (lf 12282306727) (lf 114912858267791) (lf 3359007) (lf 12282306727))) (node (node (lf 5033287691) (lf 100067571941522) (lf 136903762043081) (lf 3178857)) (node (lf 117108257235091) (lf 3422904347) (lf 1908841) (lf 10201374744)) (node (lf 52228882915351) (lf 1646665) (lf 991349) (lf 12885729344)) (node (lf 11342766217) (lf 7583965201) (lf 3326251) (lf 11342766217))) (node (node (lf 918828892453732493) (lf 1396146674501828646) (lf 120960373571738) (lf 3539313)) (node (lf 47830836371463) (lf 106115557138589) (lf 136905372803273) (lf 126454307012636)) (node (lf 12953297041) (lf 15638012041) (lf 136905574121688) (lf 126457662455886)) (node (lf 7315267629) (lf 14295916691) (lf 3350935) (lf 7315267629))) (node (node (lf 10671480971) (lf 66524279136309) (lf 6375989279) (lf 3506557)) (node (lf 118209782145159) (lf 614467) (lf 7315742797) (lf 136350046027806)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 3227907) (lf 16643981413)) (node (lf 11409866894) (lf 16443416725) (lf 3342663) (lf 11409866894))))) (node (node (node (node (lf 1335431) (lf 35737416572945) (lf 103366625961301253300994070) (lf 3359055)) (node (lf 13892706439) (lf 66524279136297) (lf 193520355475544) (lf 3441023)) (node (lf 7896026205551489900678) (lf 1679561) (lf 132507057627309) (lf 1335363)) (node (lf 1482921) (lf 15906513101) (lf 3416479) (lf 16107044970))) (node (node (lf 13355835527) (lf 132504104607889) (lf 8120901719) (lf 3408225)) (node (lf 10134659219) (lf 136901614297241) (lf 1892455) (lf 131951059927056)) (node (lf 10671595675) (lf 98531217821732469624815622) (lf 132506990543024) (lf 113261912113206)) (node (lf 15503515783) (lf 113813011087502) (lf 3178789) (lf 15503515783))) (node (node (lf 11476787339) (lf 7852204085) (lf 1117012018962530504) (lf 3391851)) (node (lf 954862087519248530) (lf 1548349) (lf 66527500754985) (lf 136349643374616)) (node (lf 10671579279) (lf 7047094345) (lf 8121131061) (lf 136352327729216)) (node (lf 15637749897) (lf 132505178595473) (lf 3424567) (lf 15637749897))) (node (node (lf 43432789811215) (lf 101717107859607) (lf 6241755165) (lf 3252619)) (node (lf 118207768879251) (lf 1581121) (lf 59930565173323) (lf 10940039198)) (node (lf 105563720712336) (lf 13893214411) (lf 7852630077) (lf 15369683030)) (node (lf 11879686285) (lf 7852433491) (lf 3506497) (lf 11879686285)))) (node (node (node (lf 89070240874630) (lf 12953460909) (lf 119311441748167) (lf 3539279)) (node (lf 114908697059465) (lf 66524816023593) (lf 7181492323) (lf 83572547584016)) (node (lf 12416393367) (lf 1876181) (lf 62129722695761) (lf 14362632278)) (node (lf 1876149) (lf 44535523106831) (lf 3547567) (lf 1876149))) (node (node (lf 9740061028098951421958) (lf 434227) (lf 5973385241) (lf 3539297)) (node (lf 14161207443) (lf 136902151184537) (lf 1612345848116068390) (lf 10200834072)) (node (lf 10671579275) (lf 127008023109831) (lf 7852548147) (lf 126456051843126)) (node (lf 3825541159) (lf 7583965263) (lf 3309861) (lf 3825541159))) (node (node (lf 13624500363) (lf 16443154611) (lf 1117012018828214424) (lf 3285391)) (node (lf 30238650343447) (lf 532541) (lf 108807751456828358694338600) (lf 100066027552796)) (node (lf 10671595665) (lf 14564270279) (lf 66528305946681) (lf 15435874371)) (node (lf 10994736873683535806474) (lf 1080978823225868432) (lf 3211577) (lf 10994736873683535806474))) (node (node (lf 9731956875) (lf 101167352135830) (lf 14832803997) (lf 3539321)) (node (lf 118209782161559) (lf 175926223011888) (lf 1630362445917470762) (lf 113260301500446)) (node (lf 352291) (lf 1679437) (lf 208914994790460) (lf 136353804124246)) (node (lf 11879669903) (lf 14564368595) (lf 3195205) (lf 11879669903)))) (node (node (node (lf 4764852231) (lf 11879653521) (lf 118761685926086) (lf 3342675)) (node (lf 14027202705) (lf 94300641436780481642561560) (lf 827491) (lf 100065222246416)) (node (lf 1269787) (lf 56630151028807) (lf 1657386792527921232) (lf 868387)) (node (lf 56628540137479) (lf 12322848423038629232654) (lf 3293467) (lf 56628540137479))) (node (node (lf 1006739467) (lf 100617462112403) (lf 103972048106303450790821912) (lf 3424615)) (node (lf 7748434236364146507923) (lf 4094058539) (lf 127558852821158) (lf 10201096216)) (node (lf 8117414155484147122316) (lf 963883583378350214) (lf 203417436438578) (lf 12885450816)) (node (lf 7046897705) (lf 62127843418129) (lf 3309863) (lf 7046897705))) (node (node (lf 112711552835723) (lf 16443154581) (lf 14161633435) (lf 3457393)) (node (lf 30238650327059) (lf 4362575925) (lf 132506789404841) (lf 117658213859356)) (node (lf 12953313425) (lf 14027399305) (lf 1693419988130136120) (lf 117661569302606)) (node (lf 3288703019) (lf 12470386349580669698066) (lf 3473723) (lf 3288703019))) (node (node (lf 10671497359) (lf 1515577) (lf 778271) (lf 3391869)) (node (lf 100615985488007) (lf 12953526449) (lf 7584194667) (lf 126454441230366)) (node (lf 1400995) (lf 6241787981) (lf 3162371) (lf 1876074)) (node (lf 96768433111182) (lf 16443449557) (lf 3342661) (lf 96768433111182)))) (node (node (node (lf 9597689991) (lf 16174686353) (lf 118211594469526) (lf 3539287)) (node (lf 1812127763) (lf 106115288719529) (lf 1876195) (lf 117657408552976)) (node (lf 2080595979) (lf 56630151012359) (lf 132507057856689) (lf 16643981347)) (node (lf 15503532199) (lf 113813078204559) (lf 3408159) (lf 15503532199))) (node (node (lf 2885902347) (lf 1482805) (lf 119311441666201) (lf 3211625)) (node (lf 99516339626131) (lf 172627352502314) (lf 66528037642343) (lf 15369175064)) (node (lf 1288081172555055126) (lf 5436416071) (lf 8121131061) (lf 15369502784)) (node (lf 15637749927) (lf 132505178595533) (lf 3178801) (lf 15637749927))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 1810525) (lf 3359091)) (node (lf 47832447049751) (lf 106115557073053) (lf 136905372803241) (lf 10469851164)) (node (lf 12953264273) (lf 1663051) (lf 136905574121656) (lf 13825294414)) (node (lf 11879686315) (lf 14430134419) (lf 3375425) (lf 11879686315))) (node (node (lf 113810124955787) (lf 35737953558569) (lf 6376104025) (lf 3539325)) (node (lf 6715326495144419672198) (lf 680003) (lf 7315742765) (lf 12214255651)) (node (lf 1384611) (lf 14027432139) (lf 3260675) (lf 16644874360)) (node (lf 1450033) (lf 9003002018649834406036) (lf 3424585) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xebc3c6c4750721 0xbec18084aa8f1f 0x5b40b984ac8f23 0x1e561a983108f27) (w 0x1e5e1d3834d0745 0x16723ccc6830c65 0x1e6e2ef859d8d06 0x177a3cec4350d81)) (q (w 0x1e6c177479f8d06 0x1e2c21a86c48f37 0x1ec1e083a28f43 0x17a62c785e88f47) (w 0x179a3cec79d0f09 0x1e962d182f10b1a 0x178c3d3c66d0cd5 0x19ac33686548bc7))) (q (q (w 0x1ea621f83108cab 0x18a6335866d0c51 0x1892335c4bf0aa5 0x1a042ba47ab8b3a) (w 0x1a0c33447ad8b22 0x1ec634186808f5f 0x122c3d9c5750c4a 0x12ac3cc86688f6b)) (q (w 0x174a3dbc4bf0cd6 0xef435145d38d06 0xef434947b98f06 0x162c31c47bb8df6) (w 0x19a23dfc4b10f7b 0x1f062ba87b18f62 0x9ba3d7c7af0b85 0x6fc27247c384ee)))) (q (q (q (w 0x1f1e1bf87948f8b 0x1a0c32847c9874a 0xc423e6c6810f97 0x16923e7c3c1078a) (w 0x1a2c2ba47d18b1e 0x15d42c7868c8fa7 0xb3437045a58b4a 0x1f5e18983a48fab)) (q (w 0x1f66258819304e9 0xe9a3edc3bd0915 0x154428e47c98f92 0x189432882f10916) (w 0x3ec0a547dd8bbe 0xbae16782ea8fbf 0x151e2a382d10add 0x1f8629483870a49))) (q (q (w 0x1072010c0210065 0x18ca3f1c34d06a6 0xefc18846338f96 0x50a3f2c34d0672) (w 0x174c2ef47e7819e 0x1fae26985248fd3 0x12da3e3c3ef0f8d 0x1d0426987ed834a)) (q (w 0x1fbe3a387450e46 0x1fc633b86790c4d 0x1c9a3f9c70f001d 0x1f400747f58112) (w 0x164433a47f78e02 0x1fee316862a8ff3 0x1832305c6590c15 0x16242e3460d8c5a))))) (q (q (q (q (w 0x1ff63d584888b8f 0x1ffe33b86790bc1 0x167c2eac6790ba9 0x2006382800e8b3f) (w 0x16c418285850bed 0x201619783a09007 0x1ce2343c6870ae9 0x10ec3d4480786d6)) (q (w 0x2026239873a8f53 0x202e23980890ead 0x2036096812f001d 0x155a407c6830b85) (w 0x203c2ef48118bc6 0x172a40ac2611027 0x19b430d48178b1a 0x206620585a10c37))) (q (q (w 0x3a30cc6830c31 0xa0c3b747018e02 0x9d240dc73b0e52 0x8cc131481d834a) (w 0x1ca42138734903f 0x186630c86249043 0x168a411c6790ced 0x11042b0458d8b1a)) (q (w 0x173c33985a88b47 0x2240a545cf82fa 0x209e04481f8904b 0x1c3e3b3870f0321) (w 0x16c23b3c5ed0609 0xe9a2c2c17d0b0a 0xf7c20d45b1882a 0x20ae03f88009053)))) (q (q (q (w 0x20b60ba817904e9 0x1ce2417c07d0295 0x87417c482b9056 0x20ce3f8848c9063) (w 0x181a41ac2330581 0x20e631288378d06 0x16262c48637095d 0x20ee3b684d30ed1)) (q (w 0x7f240cc8190285 0xcec027883d834a 0x20fe04083a50746 0x15d4177879f0d01) (w 0x12ba3cfc2db0d03 0x1e940a14841897e 0x1df42e782948f4b 0x20b6416800e852b))) (q (q (w 0x1bc2385c70b001d 0x1bda421c47308ee 0x123c37c484588ee 0x31a424c477108f) (w 0x11dc37a484b849a 0x213e23b86e6909b 0x106a3f2c7e50a51 0x10ee21d83db87b6)) (q (w 0x149c292835509c5 0x67410a81fa90a3 0x1bdc08c86dc90a7 0x1a2e316868a90ab) (w 0x157a2d2c5a50285 0x14a242bc4a1094a 0xf3a42cc35306b2 0xe941d3835306fe)))))) (q (q (q (q (q (w 0x216e2c5865686a7 0x2176184830d079d 0x191242fc53d0aad 0x218633486458d06) (w 0x218e28b86550ab1 0xaca432c3330749 0x1062159c1850316 0x198a20cc31307a2)) (q (w 0x1a0c32f46638cda 0x219e27a85248d07 0x14a429283870a15 0x15c2434c189038a) (w 0x161c33b886b8a7a 0xbb22c3c2ed0bc2 0x11a416d85710ffe 0x13b432286748fff))) (q (q (w 0x1a0e34186508c8b 0x21b633086790b89 0x14d42b887f90cbd 0x156232fc23305aa) (w 0x3cc00747f98cd2 0xea41d2486f81f2 0x21ce251850a90e3 0x218e27b84bf10c5)) (q (w 0xb0243ac80f0ce9 0x15da3f4c2ed0fd2 0x42d388778ce2 0x10d42ab487982fa) (w 0x21f629e86fc90f7 0x97a330c6790cc1 0x12c2436c53510da 0x55435c487f8326)))) (q (q (q (w 0x8ac13548818e72 0x15e42bb80009107 0x15e61a6833a8aef 0x194a442c4350919) (w 0x14f429b48879046 0xe9c2bc83a29113 0x222e0ef81d28af3 0x170c446c23304bd)) (q (w 0xb3c17685df0b22 0x1b1a2e1c2810b23 0xbe2447c2810506 0x61c448c22505ca) (w 0xa0c3ff4893830a 0x14f423a87390daa 0x225e23a8726912b 0x21b244cc4750ec5))) (q (q (w 0xd9c1d3486d8466 0x22761e183109137 0x15c22c7c58f0bb5 0x21ea2edc46905aa) (w 0x162c2e4487b8512 0x22862398756913f 0x181a451c28305e1 0x162c2f246078f96)) (q (w 0x11d423b86ee8bcb 0x17962f286568f97 0x1baa32bc4770d59 0x11dc37448a58506) (w 0x22a61198538914f 0x3a450c4751141 0x11dc37c484f909e 0x192e32c864a9157))))) (q (q (q (q (w 0x7940fc45d78bae 0x6e40fc465983c2 0x227e44f8638915b 0x1c2a323c6790c8d) (w 0x55435d48af88ea 0x12c240dc81b0512 0x96c40d48b1891e 0xb0c2eb84ee9037)) (q (w 0x22ce1f883e08baf 0xafa45ac29f05f1 0x11d444048b78b1e 0x220644c82830512) (w 0x1802308c6710c21 0x13dc2b946018ce2 0x22ee14487469173 0x22f604280290295))) (q (q (w 0x22fe07a836b1001 0x106c460c34f0671 0xe7c20f48c3883e 0x2034007814b07be) (w 0x1ce4375836b117e 0x2024382847508ee 0x231622b814a917f 0x22f2463c47d0dd6)) (q (w 0x1ce423b86eb08ae 0xa4016841f118e 0xe9c40488bf004a 0x52a45fc02d004a) (w 0x1ce423e86eb08b2 0xa4016841f117e 0x146a45fc809004a 0x19b431b48c789ee)))) (q (q (q (w 0x1c1440688248c6f 0x3ec23a8739117e 0xcbc1d348bf9012 0x232e23b86ea9193) (w 0xb5436848bf917e 0xa4016841e919b 0x106c1fa8310919f 0x1d02468c3850fc6)) (q (w 0xc4c19786391162 0x20ac2e483a70b16 0x234406480f304c6 0x203422e87430466) (w 0x1cfc23b86eb119e 0x1c8c40481930e0a 0xe8a2c5c38d117e 0x11dc37585c98112))) (q (q (w 0x11d439c458b8b16 0xe822c5c58b0c73 0x21441548b18652 0xb41d3482b8e72) (w 0x11d41ef882b0e72 0x20242c584770dd6 0xe9c20a814a91a7 0xf7c41588d3101a)) (q (w 0x11d423b87390dd6 0x162e40487050b16 0x21bc469c12d0295 0x1c140fc804f001e) (w 0x6e4465858b1012 0x2024382832f0356 0x6e631c802d117e 0x162c0dc839f0c71))))))) (q (q (q (q (q (q (w 0x107c07988ca8373 0x3c0dc880907be 0x11d440348bf8e0a 0x232e0c58228900f) (w 0x22fe2c58807117d 0x233c3e3c7c70839 0x6e42c588090e7e 0x6e41d288bf0052)) (q (w 0x233a0dcc8bf004a 0x942c58809118a 0x11f437588bf0052 0x138a0dcc1b90e72) (w 0x162e29185270386 0x1baa45fc331083d 0x231622d84770296 0x20aa46ac22b04e9))) (q (q (w 0x235e23b86eb07be 0xe341cf8809083e 0xe9a31cc639118a 0xf7c39c86eb1056) (w 0x202420f847508ee 0x94c2a5482b8c72 0x1d0a462c55d0aca 0x14f432f48d9891e)) (q (w 0x110413987470e46 0x11c436881690226 0x6e422f83f50622 0x123c20d80790652) (w 0x1cfc0a588d70e86 0x11dc3758331101a 0x1ce419787410e0a 0x1174404882b08ea)))) (q (q (q (w 0xcc4406814b11ae 0x11d423b87390dd6 0x1c1431c882b1012 0x1fc2d8845c80f3) (w 0x16c6382886f025e 0x11bc0b4809703f5 0xe9c1a683850622 0x1fc40385b10746)) (q (w 0x1ce4375886f01d6 0x1c1439f847508ee 0x1d0203cc0790372 0x12f42b241b991b2) (w 0x15840e284e08b63 0x19142b946398aba 0x1e603c88088c8b 0x3a382c089074d))) (q (q (w 0x21dc2f646b18d62 0x21e22f6c3050002 0x3a116c22d0462 0x1294462417f82fe) (w 0x12f42af42318aba 0x201e13084ad04ee 0x1d7a401c80302f9 0xd3c19b480988ea)) (q (w 0x196e316865a901b 0x204e12f881305e1 0x20ae23d80d1027d 0x155a437c23704dd) (w 0x14f43d8c5750f62 0x235e3d9848690ef 0xbb216dc2db05d9 0xe2428548119022))))) (q (q (q (q (w 0x105420983fe8a17 0x236e27b84ec91b3 0x122a46ec4d30a51 0x14a246fc40b0c32) (w 0x238e0ff88e1897a 0x14a429181e90a15 0x3c0e8819091cb 0xc42473c1a7033e)) (q (w 0x216642c85250a0e 0xec40a087ab0915 0x46409f48e980ce 0x23b6197841e91d7) (w 0xe8a456c8ad03f9 0x18aa026c04d008a 0xee428b462b8cb6 0x20e41c8465b8982))) (q (q (w 0x205c30e48398916 0x23be1d78516902f 0x23c60d084d7096d 0x1872479c3ad0915) (w 0x1a2e20585750d16 0x235a47ac6850ae9 0x19e434248f788d2 0x19e62ba86778cee)) (q (w 0x17dc18246858ada 0x23e633a856e8bef 0x18ce28b86330955 0x15ca30ec62d0c39) (w 0x1a2a33bc5750cee 0x163c346468b81be 0x23f62ba82c511f7 0x12fc33586550a2d)))) (q (q (q (w 0x17362f585cc8cab 0x23fe2ba825f0d1a 0x240620b802b0835 0x240e1d180270741) (w 0x22fc1988023074d 0x241e2e68262920b 0x24264808339082d 0x242e1d089030675)) (q (w 0x4fa486c7c10cd5 0x1f342ba490f81be 0x2446057826e8f9b 0x136c489c1a1096d) (w 0x17c62f88304922b 0x12d425b802d066d 0xcce19984ba922f 0x1f1625a87c50975))) (q (q (w 0x138248cc4d30ab9 0x14ec2b8491b837e 0x17d62fa8304923b 0x149a314c6290aa5) (w 0x6c4268491f8792 0x1582490c4ab0962 0x23ec2ba49238886 0x249606f825e91f7)) (q (w 0x1e3a47dc8fb0581 0x12f42a949278636 0x24ae19784169253 0x502496c4d30a45) (w 0xc4c1ca492f80ce 0x24ce15185609263 0x212a010c1bd0041 0x5e411d40a98152)))))) (q (q (q (q (q (w 0x152e252854a8477 0x74a249c17b0925 0x5d40d541d382ee 0x8f60bc823c8357) (w 0x138211cc1790471 0x128427244e18942 0x1426251850889cb 0x222a271c4a109c5)) (q (w 0x5bc0e7484b82ee 0x133624c84cc839f 0xd92193c2fb064d 0xbf41b1436585fa) (w 0x133e24c84ce86c7 0x662268c49909a1 0x126c282419982da 0xf5e17f83d68a0b))) (q (q (w 0xc920cdc16d0335 0xbec191432585f6 0x12460b984908647 0x210a3f3c4770fcd) (w 0x39c21d480b9016 0x206e40d876e8877 0xa52440c8810f95 0x5dc47342958e3e)) (q (w 0x237e23988de9117 0x23a241cc4751071 0x160400048e788fa 0x160e2c180008b03) (w 0x22bdc57b0001 0x15fc000457d8afa 0x15fe2d3817c8003 0x5f22d3c5a902f9)))) (q (q (q (w 0x16b40be45a98b56 0x5f62d7817c8b57 0xc122d6c5ef0609 0x17fc1a543058be6) (w 0x16be34685748697 0xd2a2bac6890ae9 0x18b42cc434b8cda 0x166e2f5859a8b33)) (q (w 0x16ca2f5c6710bf1 0x19cc2bd45b38ce2 0x169e33985a68af7 0x15f22d6c6730b59) (w 0x199c2d4457d8cce 0x17be33385f08b53 0x16aa000c64f0001 0x193c18245ab8c9e))) (q (q (w 0x165e3118596860b 0x16022f8c6230c29 0x188c2fa45818c46 0x16e62ee85b88be7) (w 0x160a2dec5dd0b79 0x5d400745838bba 0x60e0c1800e82eb 0x3a0bdc17b001d)) (q (w 0x5dc007416b82d6 0x5e60bc800e82ef 0x3a0c0c181001d 0x1b9c00745dd8e0e) (w 0x17e638a800e8beb 0x3a2ffc71d001d 0x1c8400746158d9a 0x3e38c800e8c47))))) (q (q (q (q (w 0x642003c0070321 0x340c8400b8016 0x125c1808490801b 0x124624f84928323) (w 0x243a249c4751015 0xc41f462d88f6 0x199e23d868a8c9f 0x7a40c284e30a51)) (q (w 0xba42aa466d90e6 0x208c33485190ade 0x15d447a87ad10b6 0x2c003817885d3) (w 0x19ce1c485268ce3 0x200a344c3451005 0x177a263c4c5098e 0x1f3428d468b8f5a))) (q (q (w 0x1b362f2851a8d1b 0x21ca373c3671215 0x7a6291852903d2 0x50c06e80d90b05) (w 0xb6616c85848e0f 0xc7618e83150bd9 0x1c5616785e505dd 0xbba38cc68b05e1)) (q (w 0x72c40146cd8d9a 0x1c8626988e48e3b 0x1a323e1c22b0f85 0xd9c1d1468d89ee) (w 0x1f4c2c6813e9017 0x19418f8394907f 0xc7e34582ec80cb 0x5d2345c0c90839)))) (q (q (q (w 0x14ec29948e9804a 0x19ac43088da9217 0x1f5a430c53d091e 0x200a3ebc40b00be) (w 0x8ea487c5030a02 0x1f3428b4935801a 0x24e627b8516926f 0x158249dc0d10b49)) (q (w 0x15c449ec2770a76 0x25061678680927f 0x107a4a1c2a30ac9 0x5c19349458626) (w 0x13360db84cc864f 0x15524a3c48f09d9 0x2526265851d0366 0x14124a5c4f70ad9))) (q (q (w 0x135425a45058c9a 0xcb425a464d865a 0x149c1aa8524929b 0xe4c1938390929f) (w 0x25461138528864f 0xe424a9c0ef0839 0x160a4aac37706e6 0xe541c8803d0026)) (q (w 0x25661c0836c92af 0x13362a984cd0aad 0xf5a4adc3af0f69 0x29629a8533014a) (w 0xe541c8803d06c9 0x2576189841c807b 0xdf61be837309d9 0x252a4afc5850c85)))))))) (q (q (q (q (q (q (q (w 0x2a408a494b8a7a 0x12ec1a884b68153 0x258e19a841c92c3 0x9ba4b2c7fd027d) (w 0x13d429549678162 0x25a62a785708a57 0x7a2295c4bd0a55 0x14da4b5c30709aa)) (q (w 0x11a4244496d87a2 0x11c4237831092df 0x16a42dd81ce88df 0x25ce07c896292e3) (w 0x12224bac0f90839 0x18043b347b38f66 0xa8c17c4977807a 0x25ee207845c92f3))) (q (q (w 0xb5424487f10ae5 0x92411d47f188d2 0x6a44bec27504e6 0x10f420e497f81ee) (w 0x10842b04981865a 0xbb446b82771307 0x107402f8930930b 0x36420649318296)) (q (w 0x1374188498787aa 0x10f421c83109313 0x263626c84b49317 0xc424a6c4d91299) (w 0x2312221c4450886 0xe143ca444587f2 0x1374462479587ea 0xabc2b2498f8612)))) (q (q (q (w 0x264e16782ec9323 0x220a4cac2cf05dd 0xd54462488384ee 0x160c30249978612) (w 0xe5401e806900d6 0x14ca4ccc31b130e 0x152a4cdc6870cc6 0x1c5428e499d84aa)) (q (w 0x13840c3854a8e2b 0x26861d48526933f 0x15824d1c0cf027d 0xebc49c49a5854e) (w 0x269e19784b49273 0x170610685a70b81 0x158e29d82770ac5 0xc924d4c62b0a35))) (q (q (w 0x26ae20484050036 0x17ea4d6c0470745 0x8242c245fb8b5a 0x37c0a149af8406) (w 0x26ce1a883a09363 0x22724dac3810a45 0x13740f4489d877e 0x22c24dbc3110786)) (q (w 0xc3422348b18786 0xe043364447860e 0x26d64da81e88cdb 0x122a2c5c66d0b15) (w 0x134c4d3466d884e 0x26ee25e81e89373 0xe8c18983670956 0xe7c22e49bd874a))))) (q (q (q (q (w 0x21c24e0c41f137f 0x73427948718626 0x27160d483329387 0xcbc20e80af1255) (w 0x2cc05588ec938f 0x12d41ac87c49393 0x273633485529397 0x2632314c6290915)) (q (w 0xe1c188498d8656 0x6662618198939f 0x122c2ac851505e1 0x1eb43fd87a70bbe) (w 0x20424e8c7d30d0e 0x274e16788118a7a 0xb0a4eac3e108b9 0x173413049d78b1e))) (q (q (w 0x97c44f84aa93b3 0x276e1568564913f 0x152a4cec3f91339 0x277e2af89dd87ee) (w 0x26a61de89a90fb5 0x5d24f0c2550abd 0x10724f1c029015e 0x48c38049e58662)) (q (w 0x279e14887348247 0x208421a80eb0d65 0xb542b949e98e6a 0x27b60e481f893d7) (w 0xcc420e83ef0f91 0x132c48749ef917e 0x49409149f18992 0x17962f288c68247)))) (q (q (q (w 0x160a4f9c53d0e69 0xbb24fac11d023e 0x15c24fbc28d05ae 0x27e616b82ed048e) (w 0x27ee164828b05d9 0x1cb4006800b0e01 0x27fe1d8869693fb 0x24a24fec00713f9)) (q (w 0x87c0fc49298a7a 0x280e10981f89403 0x281609680e30295 0x7f2503c081074d) (w 0x7f2504c8ad0356 0x212c0fe4a0b805a 0x34440c4a0d83f6 0x283e10f81fa9033))) (q (q (w 0xe92508c19f096d 0xc242264a138112 0x1cb44fe444b8896 0x27f616f82dd089b) (w 0x7d250ac1bf0355 0x1dc4ff4a17833e 0xcac18847f58fea 0x212e42581fa93ff)) (q (w 0x241250cc4910975 0xe9c022884f08b2 0x1f2c42189c9065e 0x1f1443088449393) (w 0x105c210898b0dfa 0x1bec3e5835f0732 0x210c426831107b2 0x21123e2c4911156)))))) (q (q (q (q (q (w 0x1bf443e89c90caa 0x10843ca898b08ba 0x19561d48843109a 0x1ffc45382a300f1) (w 0x4ac36484690cbe 0x9dc22e80ab109e 0x18e42b2853b07f2 0x18cc25e84bf0dfa)) (q (w 0x24ac18988451092 0x241432a84170836 0xf6445584f70f8a 0xf141e383110df6) (w 0x210c42683a90782 0x2ac42743c18f96 0x120431943c588ba 0x12fc247887d0f6e))) (q (q (w 0x1ec1d144818dfa 0xe9232ac3c10f96 0x7f23dbc33100ea 0x3d42798a150392) (w 0x10e431a841b0c8e 0x21242c581e9137a 0xcbc19488450622 0xd9c1af884d074a)) (q (w 0x1edc42783df1156 0x1f2c32a836b0782 0x1f163e5807b1086 0x210c07a80fd109d) (w 0x64c4258a088fff 0x106c31b87ff0962 0x120446d84390c92 0x213c18883df1092)))) (q (q (q (w 0xcc4194839f108a 0x210c4268313065e 0x1f2c1b5836706be 0x22ac3e286fb09ee) (w 0x218437e484b8caa 0xf7c20b84211316 0x21843db884e90c3 0xd7c1e08843109a)) (q (w 0x22ac3e5836b06ce 0x212c3e286fb0caa 0x262c24889ca90c3 0x21343db884f138e) (w 0x21123dbc7cb1086 0x1f1442587b710c2 0xf0432a836706d6 0x24141e243c18f96))) (q (q (w 0x21b21e2c7cb1086 0x229c144884910fa 0x1bf420f80c90ffe 0x105c3d486571316) (w 0x117232ac84d1086 0xe841d38795008a 0x213432a87b786d6 0x195642184170f96)) (q (w 0xe843db87950789 0x105c20f865506ce 0x19563e58843109a 0x1ede31388231171) (w 0xea41df848d0df6 0xef441988b88f8b 0x14c27a838a9067 0x166c41181330ae6))))) (q (q (q (q (w 0x16a029c62f0c4e 0x16e293838b03ce 0x17bc05c81b10b51 0x180c09884b10956) (w 0x19d41b1859b0f32 0x15cc0e681cb0cfe 0x16c27a86450bae 0x1f14029848d0776)) (q (w 0x1bb4372838d06de 0x11a441986fb0de6 0x14e34986c905aa 0x19d413a879910fd) (w 0x21f432f85db114e 0x1b2423480531316 0x45c05881291092 0x22ac1e0884d08ba))) (q (q (w 0x1f2c198884f0626 0x210c32a84130842 0x18ec2f4899480a7 0x7fc10e84ab00f2) (w 0x1bec2918527097a 0xe2442482d51066 0xfd423783110d92 0x104c029845f11a2)) (q (w 0xf04349884d0842 0x195419483131156 0x227a029c7cb1086 0x15742b084bd04ee) (w 0x8cc32f853b10fa 0x117c23786c91092 0x3243ff83c5114e 0xc4c42680530836)))) (q (q (q (w 0x210c3e586550652 0xa8c15780fe80a7 0x158413b82ed00f2 0x208c2ed853b10fa) (w 0xb5431d86350bd2 0x2e6222855c80b7 0x1fec1d488850cad 0x229c33e88e501de)) (q (w 0x12fc32f85db0df6 0x12f405c86fd10fa 0xc4c209805b0956 0x11bc364845f0662) (w 0x213442187cb0652 0x2041d143c59092 0x14c00483c511a2 0x213442187cb0caa))) (q (q (w 0x111629d88d8878b 0x16c258819303f9 0x210c19883130826 0x21f42ed405b8f96) (w 0x1f14313898b1046 0x16c20d8421091a 0x1b241d482d508d2 0x13402580451092)) (q (w 0x241e2845d0256 0x1f2c421884d00a6 0x176a029c6551156 0x106c41180a7088a) (w 0x162c4de898b0c6a 0xb5432284f70df6 0xe641af84a708d2 0xca41b38311073e))))))) (q (q (q (q (q (q (w 0x229c119853480b7 0xffc33087ff0a76 0x26f44c586350836 0xdac25388430b16) (w 0x21343e583670622 0x11160c981fa878b 0x18dc2b284b105ee 0x120432484bd1316)) (q (w 0xef427b88db0c66 0x3040b383c50df6 0x114c424805b0d92 0xe7c188884f0876) (w 0xd7c1b3836b0732 0xc4c198832900a6 0x1f2c421884d0caa 0x14e45583c10d26))) (q (q (w 0x16e462899f0c71 0x12fc29986830a2d 0x213a060c6fd10fa 0x103c3e48081010e) (w 0x129c3e5884d00b6 0x13dc06083d907be 0xf0434983bd1156 0xf4442188490df6)) (q (w 0x265c1d043c580a6 0x3041e28329087a 0x213437d83bd09ee 0x22ac1e086930f96) (w 0x1154421884907a2 0x20442740c180a6 0xc441df83a31206 0x213422a80c11162)))) (q (q (q (w 0x14c1ec83df0f96 0x11a441940539086 0x16a430140c185aa 0xc4432689ca8653) (w 0x21341b384911316 0x1f2c02986f7065e 0x10721e0c84307b2 0x27621e2c41713c6)) (q (w 0x154c453866f0512 0x21f432b80c90ffe 0x262c3d488ed0dfa 0x64c1e284210782) (w 0x124425a84bb097a 0x14c37b832f109a 0x1f2c1b583671086 0x213c1ef845c8783))) (q (q (w 0x21341e280250f2a 0x210c19783a7100a 0x1bdc1e089c90f96 0x1f2c1978a1900a6) (w 0x10ee42180530dee 0x10ea229c32f1431 0xcbc1e083a70102 0x1f2c02986f71086)) (q (w 0xf1c0b0405388ee 0x61410988508783 0x120629081f88877 0x162e29487e10799) (w 0x107c1a78077043a 0x22bc1ef80f30836 0x14c044808300fa 0xdfc1e644938926))))) (q (q (q (q (w 0x175e07988d28b37 0x52c5068457119d 0x175c1b488af01f2 0x204a22bc0531142) (w 0x205417845ef8502 0x18ce05681788c4f 0x18d600180291419 0x2834016845b0e09)) (q (w 0x7f40258a0c88b7 0x19163e383a48c77 0x192619888bf0e0a 0xbb232ac4ff0add) (w 0xb341408657902a 0x19be1ef88c28cbf 0xc5068459119d 0x11cc3ab80f90296))) (q (q (w 0x19f623a80530106 0x231c23488871171 0x1a743b083bd05aa 0x5440ab821d0daa) (w 0x3ac35c85ef00f2 0x12c0a588090192 0x7ec0fe870b03fe 0x11d43ab80530bae)) (q (w 0x2022341c67d08e6 0x11a410e87611066 0x11d402981510daa 0x225422088988f33) (w 0x11cc23a875702d2 0xef410587148f8b 0x12dc49684bd0ec2 0xe0440884911132)))) (q (q (q (w 0x1174140836d06fe 0x1f140a6846f0d72 0x1a740298739059e 0xdfe23a875b0842) (w 0x1d8444c84d30925 0x12342ed83bd0a7a 0x17642e987fb0cea 0x1e640fa81c9057e)) (q (w 0x54436a82d508d2 0x10841a7833906fe 0x1a741ef841f0836 0x1dc0a38149115e) (w 0x14c119868300fa 0x19f423984750eae 0x4bc09688ae86ff 0x17944ca438180a6))) (q (q (w 0x30436a448d8416 0xef4246807902a2 0x162c3b040c188ea 0xce425988090182) (w 0x7c4210834f0d3a 0x175c20f841b00ee 0x14c0ba80f307be 0xdfc23984750eae)) (q (w 0x220442f44938cfa 0x2854291458b9132 0x11741c483850e42 0x19a42c5898b08ae) (w 0x1d6c1198263101e 0x3241bf819304b6 0x11d43ab84110842 0x124c03e814b08e6)))))) (q (q (q (q (q (w 0xe2633e838100a6 0x115e44c84350b15 0x7a420b84b31211 0x162e18883cd07b2) (w 0xc3446284d31429 0x19a422b898f0b16 0xe241198263101e 0xdfc0c9825b0eb6)) (q (w 0x52c07586b90192 0x19f41c0849300fa 0x11d402984730eae 0x98c43a88b88713) (w 0x54436a823305aa 0x304246847f00f2 0x1a741c48761077a 0x52c064837f0326))) (q (q (w 0xe04029849300fa 0x30640484750cfa 0x53c39c865f0da9 0x3ac35c80c102ae) (w 0x52c06484730eae 0xdfc0c9849300fa 0x11d4029867d0702 0xdfe1b6845c8183)) (q (w 0x156c227830d07ea 0xce40d28273096e 0xf7c20f841b069e 0x52c03e8083105a) (w 0x14c060889701f6 0x124423984750eae 0x115e0d18a0c8713 0x14c09781470702)))) (q (q (q (w 0x9ca1c0c0c1112e 0x44c19c847f834a 0xf7c20f841b069e 0xe2403e8083105a) (w 0x225c07d83810296 0x11cc02987570182 0xe1422e40c188ea 0x148442e83cf07c2)) (q (w 0x7ec2488097096e 0x17241a6833b034a 0x3dc3f9836b0e0a 0x52c23980fb01e2) (w 0xe0602980c10112 0x123425b85210ed9 0x1a7c0aa80790922 0x11cc082833b0ed6))) (q (q (w 0xea400483810296 0x7ec04b8705069a 0x304044836b0b92 0x8cc2f7438980a6) (w 0x5a423786bf0e5a 0xe141e7821d00f2 0xe24075841508ba 0x3240fd81ff012e)) (q (w 0xd341c080890296 0x3041b587050b92 0x223c32b438980a6 0x1ccc1488862891b) (w 0x27a439886b30e5e 0xb3c24644938e6a 0xb9417c80790926 0x142c23780b90a4a))))) (q (q (q (q (w 0x7b40c381890376 0x28540d5845d03a2 0xcbc20a84131412 0x2240a580c901d6) (w 0x1c142e4834d0752 0x161a246c19306d6 0x11a43b7881b059e 0x12cc36b80790aca)) (q (w 0x5340aa8111021e 0x123439481050676 0x1c142e4834d0712 0x52c239800906d6) (w 0xe0402980c10112 0x3242e180788713 0x38c35d83810e52 0x2240a583890fe6))) (q (q (w 0x1e623980530182 0x7243b6821d03f1 0x175441182bf1172 0xb540c982630b8a) (w 0x11a4506876b0466 0x32403c81510dae 0x52c1c483810e52 0x11cc02980c10112)) (q (w 0x5dc0ba81fc80f3 0xe2403c85d70703 0x18d402980c10112 0x30402980890296) (w 0x4b422d838080f3 0x3040448079025e 0x3e4324405380a6 0x8740b440798112)))) (q (q (q (w 0xe2614086268183 0x12ea246c23304b9 0xcbc25d4493866a 0x162e42b877e8b0f) (w 0x171617d85fb0645 0x1dca2edc385079d 0x179624f84a1134e 0xcbc464864511d9)) (q (w 0xc0424b88788bdf 0x189e1af84f28bf7 0x18d61ac83510839 0x23022b3c567057d) (w 0x191620f841b004e 0x12ea324c42112b9 0x155232bc025004e 0x124432b465f8a7a))) (q (q (w 0x1a0e16a82be8cfb 0x1c5607b80f10fe5 0x18ca390c52f0add 0x1e66139826d01ee) (w 0xf0c0f483510749 0x1f1626984b68787 0x23523e3c3a911c1 0xd4419d47cb8326)) (q (w 0x2026125823a8fff 0x14d2408c34f0675 0xc6c1ca4813891e 0x206e1d9851c902b) (w 0x20ce37781190da9 0x210e37d81190dc1 0xe4a422c469090d 0x16243044849875e))))))))) (q (q (q (q (q (q (q (q (w 0xb3c45b85ae8b13 0x85410780068c13 0x85410786709097 0x5dc0ba81f48ce3) (w 0x23a2426c00b000e 0x213e0fc81f5008a 0x17d2426c00d1099 0x3437a80070016)) (q (w 0x3440046f58dea 0x217e39f80070016 0x21ca430c0831001 0x218e2928529070e) (w 0xcda430c07d10c1 0xc6c39d486d92c2 0x4b440048758e82 0x21b64368a1890ff))) (q (q (w 0x1d82440c0830295 0x25f2442c3b1077a 0x4b441648878346 0x694322489581f6) (w 0x1b8c21a86aa8c8b 0x22560978894912f 0x8ea44cc63509c5 0xf7c476489f816a)) (q (w 0x229e1ce841e9143 0x2202455c00512fd 0x3ec416488181f2 0x22de0d18274915f) (w 0x34e2bf80d30aed 0x22fe3b183b10d51 0x1be2460c48f0e5d 0x240407f48c589ee)))) (q (q (q (w 0x69c0fd48cf8836 0xa40fd48d18cae 0xd6448d48d38046 0x159246ac55f0ac2) (w 0x152c1fb83091236 0xddc34448d991aa 0x145c0ed81b3048a 0x15b628c856f0ada)) (q (w 0x1222344c30d0799 0x11c0e948e1875e 0x12fc28c48e583f6 0x23b6331853891d3) (w 0x18ca480c3cb0621 0x9b41398081010e 0x13dc49b490383f6 0x109c2b286fc920b))) (q (q (w 0x62c17149378842 0xa8c13642e185c2 0x123c3df857485c7 0xc01683c48f7f) (w 0x265e1aa84e492ff 0x267e21384290d8d 0x1ab24e4c4350d75 0x93c44f49d9886a)) (q (w 0xd5424084e09437 0x4b409781748903 0x267c4e4876e943b 0x1ae421487569393) (w 0x2886127826c943f 0x5d2511c0f50be9 0x106c139807d07be 0x1b0a512c7df1102))))) (q (q (q (q (w 0x3ec5124a278852 0x28a602381f4944b 0x9cc13680ad0475 0x1b241de896e9457) (w 0x25be0af815b0d26 0x1bd616f82dd0de9 0x7ea514ca2903f5 0xe92516c1c3037e)) (q (w 0xf0a3ffc7ff0902 0x137c43143c3860e 0x105c1a88564945f 0x28ce18d88de9463) (w 0x28d639983af0e4d 0x28de183830d0891 0x246a285c4a30a15 0x3ec38a491b8942))) (q (q (w 0x22de07e88b68e2b 0x263a497c47d125d 0x11ec4c3430b8616 0x263e23d89b0930f) (w 0x28c22fdc1730bf5 0x215c46a49b1887a 0x28be0c28a2e91ab 0x1b9a42cc18d10b1)) (q (w 0x126c48746e7860e 0x27c624c89f0921f 0x2062263c499098d 0x11ec383481988f6) (w 0x11f623e899888f7 0x40e0818005020d 0x2382083c4751091 0x63421d470788ea)))) (q (q (q (w 0x21260aa896e8877 0x1b23ffc8ad0ffd 0x2832036c57d0b2a 0x123c2564595834e) (w 0xace15982f891c3 0x25be01684b31429 0x266634883b10da9 0x13c518c1e303a5)) (q (w 0x28e604485c903f2 0x28ee0fa8a291461 0x21ca51ec29905f1 0x3c44374a3f860e) (w 0x128425185249483 0x29160a482729487 0x138a472c8e503e9 0x69446a4a3f947e))) (q (q (w 0x291652281fa948f 0x2022524c04f0af1 0x2026139826d015a 0x213a525ca4704e5) (w 0x25842724a4d8096 0x293e24884e5896e 0xe92337c0f50cdd 0x6845154a5180f6)) (q (w 0x294e0c988e08343 0x157a267c95f099d 0x68c0ba495f89a6 0x3dc1c047998f32) (w 0x2042fa4a5581e2 0x8dc1364a57810e 0x157c127826e94b3 0x29760118a0c94b7)))))) (q (q (q (q (q (w 0x1e22527c1a5149d 0xe0252fc781097e 0x854425800b001a 0x342fc4a61841e) (w 0x854107884b0016 0x2c00686229097 0x259a3bfc77f000e 0x1e6452a882501e2)) (q (w 0x245411447998112 0x259e097814a922b 0x21742244a6380fa 0x28a4011808a94cb) (w 0xb1c4184a6783f6 0x29ae51d852694d3 0x9ba112c2251169 0x340bd48b581de))) (q (q (w 0x29b624f80070016 0x152a537c00d02e9 0xfc412c4a7187e2 0x85417c43f387e6) (w 0xd544d94a73855a 0x12fc2aa435589c2 0x1ede3db87069367 0x161253ac0cd0b05)) (q (w 0x250a53bc5f70a86 0xac1394a798842 0x18ae31588c694f7 0x40253ec9af0bed) (w 0x22dc5114a7f8826 0x940118272916f 0x28fe51f88629447 0x9b2540c0f504dd)))) (q (q (q (w 0x19e44354a83834a 0x211c25f84ac8cf3 0x2a1e18d86ee950b 0x27762af89dd0ac9) (w 0x11fa544c2ad09b6 0x343584a8b81f6 0x1afc00386bf0016 0x2c003800e951b)) (q (w 0x5da547c777001a 0x1c2a548c00d000e 0x1d6c006800b000e 0x6040d58a288eb7) (w 0x64c0e481f49527 0x37c06786ba952b 0x1acc0688728952f 0x1c2fc4a97952e))) (q (q (w 0x2a663b9800b001a 0x268a54dc0df04c1 0xfc0e749a38232 0x5f254ec2bf0582) (w 0x2a7e24e81af048e 0x5f2550c4db13b5 0x14ec4c14aa38a86 0xd5c04780309307)) (q (w 0x1294250855c811f 0x2a961418718894b 0x1a32553c0771401 0x1f042aa4aa98766) (w 0x2aae23085f28f83 0xb62556c53d0add 0x14f448642d785ae 0x2abe51187f285b3))))) (q (q (q (q (w 0x2ac623284610bed 0x23ca559c2d70add 0x119455548f38862 0x2ab627b8aac9557) (w 0x154a199c1a70665 0x64c2464ab5868e 0x2ae600c819a956f 0x28b625b8a2d09c9)) (q (w 0x9f6143827d0b09 0x219255dc05f0749 0x724313407580ea 0x146c2b584888c4f) (w 0x2af652c8a2a8ad7 0x7e255fc64b09dd 0x10c44874ac18102 0x68c0fd4ac3885a))) (q (q (w 0xdac4f14ac5810e 0x2b261b583a2958f 0x47c2bb407180e2 0x2b360ff89409597) (w 0x218a282c5a90a09 0x15d2567c7eb03c6 0x16ba568c4f7157e 0x11dc18f49d793ae)) (q (w 0x2b5626384ac95a7 0xb02433c4bd10cd 0x174c3d6888d027a 0x4f611982cf101e) (w 0xb3c09e85df05d9 0x150430983d6827b 0x47429a85390b56 0x182447d86610396)))) (q (q (q (w 0x1cea2d5c2cf11ea 0x4f639486f1027a 0x36c13180150b49 0x7340e5811d0bf6) (w 0x182447d85ab0b9a 0x1c343b280530b5e 0x9e43b58233059e 0x1ca4378813d04fe)) (q (w 0x82c40d413d8e76 0x11a41d887b28bf7 0x1a7c029814d0dae 0x7e256bc75700ee) (w 0x250456cc1c903fe 0x64c1314adb8c12 0x1c66029871895bb 0x7240fa8adf83fe))) (q (q (w 0x174c24682bf0326 0xb3c17685df101e 0x22456b480f8466 0xa0435d805315b6) (w 0x1ca4119873b101e 0xb7c387413d827a 0xb0c02f89ec8e1f 0x64c0fa480f8282)) (q (w 0x2b5e555817c93db 0x203e3e8858f101d 0x140c2fb85bd039d 0xafc1f484650692) (w 0x1ecc463851d0a36 0x47c42d858f0f6a 0x23ec2ba85af077a 0x2b6e3b2874b00a6))))))) (q (q (q (q (q (q (w 0x98c02f819303e5 0x72435d8a970fce 0x163c36b82bf02b6 0x16bc08c87d10b9a) (w 0x1ca4119805311f6 0x216c3fd856a8d77 0x14c2ba87d3077a 0x1f9e02988fe8ad7)) (q (w 0xb743874ae184ee 0x1db456d869e8e1f 0x8cc0ff821d0436 0x1a7a35dc6bb0e52) (w 0x87410d876d0ad6 0x2b8417c456b83fe 0x1b5c0ad8a970ad6 0x8cc35d82c705aa))) (q (q (w 0x15ae378813d0e52 0x14c1de84690f65 0x1aec0a886d68d77 0x87410d876d0d3e) (w 0x149a394c56b027a 0xec43b687571472 0x11a43d986bb0752 0x544029869f0dae)) (q (w 0x1ca42b5813d02ae 0x15ae06d8576827b 0x27400983450bd9 0x15c41bd803707da) (w 0x50409f84870912 0x1fec33a81330262 0x17642e985990b1a 0xb5408c84690582)))) (q (q (q (w 0x924418403788ee 0xd5c294409d8496 0xed453e413186ba 0xd5e40785ae8267) (w 0x15fa1bdc0251429 0x14ec4b643b58b66 0x16660ff868087db 0x177c2d9c0530f59)) (q (w 0x1ca611988fa8ba7 0x176e3cb85db0745 0x218c2b283f710b1 0x1db441d875792be) (w 0x17a44c2480f8ed2 0xd0c268483b8b5e 0x2b2a268c4ad0962 0x25b62bf8859823a))) (q (q (w 0xf5a2b5c0d70ad5 0x14fc29a49858142 0x14fe318817d0322 0xc7a51cca970de1) (w 0x2b2e1678a7d80a6 0x2ac42188ab50f69 0x19d42b781dd0b0a 0x19e43d689410cd2)) (q (w 0x1c343b2874b059e 0xa3429e876f00a6 0x2b6e3b78acb051e 0x10de2d68621086d) (w 0x149c29485071311 0x18861e489008b5b 0x14c2cc49018b5a 0x20ea4c4c2cf0b33))))) (q (q (q (q (w 0xeb41c8483b923a 0x18142fb8365062e 0xd0c55586408723 0x123c3df84ad09a2) (w 0x28a452c8aae923b 0x24740c981fb1456 0x1a1c33a86371076 0x9dc0d9880f0f5a)) (q (w 0x26242e982ed132a 0x14c3b2874b0ed6 0x4f456d854d059e 0x9dc18f480f8a1a) (w 0x2476167883b80a6 0x16f44d7822f1539 0xb3c13b8ad28b7b 0x2a76029894094b3))) (q (q (w 0x9b451488d30c65 0x16aa557c1a508fe 0x19d415e856f0a86 0x123c3d68ad106ae) (w 0x1d9452c8aaf0ed2 0x4f416780530e1a 0x8240ff876b09ee 0xd5e407876d153a)) (q (w 0x7243b4848f15a1 0x1dc0fd81f9034a 0x82c34f83570de2 0x1db43b58a9d03fe) (w 0x1cec029813d101e 0x235412788d886af 0x1c3607287f28b57 0x14a23b2c1c51225)))) (q (q (q (w 0x28aa1e5c4d50796 0x94413647f3833a 0xa0c367480f8496 0x109c1d887629227) (w 0x1e2256dc4870912 0x1cca570c31b0f7e 0x1112571c44d09be 0xbc2222c1ff00be)) (q (w 0x9e42bf4ae5840e 0x7ac0f287ea95cf 0x10941d688de83cb 0x19c2d24315862a) (w 0x16842e38adc91bf 0x121c21386a895d3 0x26643364adb95b6 0x19b656d84690dc6))) (q (q (w 0x2b6e39784d30e65 0x1a9a1aec35d0061 0x2216442869d075e 0x121c1de84270f15) (w 0x279c3594aeb8912 0x22ec35a49e7911e 0x35435648bb911e 0x7ea576c401152e)) (q (w 0x2a42577c217033a 0x119c4014a918016 0x1a5a578c4250846 0xc7a579c6a90506) (w 0x13c4ac431f8506 0x2bd60ba826c92b3 0x17da570cae10f09 0x1bf2231c46708c6)))))) (q (q (q (q (q (w 0x154a18fc6e9063e 0x1592233c49d0932 0xb5c5584af789a6 0x2bee0df8a2a95f3) (w 0x2ac257ac17915e9 0x91c2b74afd93ea 0x2c0607285f495ff 0x1602581c31b0961)) (q (w 0x13dc3b04b058076 0x244c3714b078ebe 0x1c9c14187629227 0x1134141877e9613) (w 0x10941d687b4889b 0x1c00685fe9617 0x1d4c4014b0d8016 0x218a587c71b0ef2))) (q (q (w 0xa5a588c52503d6 0xf4c2f642978b9e 0x2c4e0f585248b9f 0x1d8a58ac1df1521) (w 0x26cc3c44ae195c2 0x22d258bc7810f0e 0x1a7a054c0ef0152 0x1aee3b686d70d76)) (q (w 0x1e0a586c77b1619 0x10d43b14b198636 0x10d43474b1b8d72 0x122458d83b10d52) (w 0x11a43714b1d890e 0x2c8623486d4963f 0x149a591c4690dc1 0xebc3d04b258782)))) (q (q (q (w 0x2c6e24384891636 0x24d2593c4290d81 0x186c3eb4b298b16 0x1f5e06886870b4a) (w 0x230a595c7b50752 0x2cb6139841f005a 0x2c4e1108b1305f1 0x113a597c9cb0839)) (q (w 0x4ac22e4b31861a 0x12442c3837e9667 0x14a41cc845c966b 0x88459a88c31132) (w 0xfd4187830d126a 0x107c20d834f089e 0x1400480b1016a 0x1b8a058c97d04ea))) (q (q (w 0x1d5438f877d006e 0xcbc2f28b2e8443 0x24ac5638804861f 0x17944d389cb132e) (w 0xd3e27284a7065e 0x682187c4a7061d 0x256c3ad41a1830e 0x21dc3c54399961a)) (q (w 0x1a9c29e866a889f 0x1072335c6a90f72 0x1c5374997865e 0x1eb43fc40078016) (w 0x20324e5c4bf0ff3 0x21ba406c02b0826 0x2364515486f81ca 0x13dc4744a6f90ae))))) (q (q (q (q (w 0x2cbe35286a7158f 0x204e3c3853d1025 0x2ab63c18aad0f01 0x235a59ac15b0d59) (w 0x13dc3424b379646 0x1f0629e87c09673 0x1ed433583bd1645 0x2cee3d6866911ae)) (q (w 0x153459d84270d75 0x22460c288908d77 0x266259ec36b15e9 0x235c3da899988d2) (w 0x1b14214876c967f 0x1a441de86e09683 0xea41d288849687 0x289e513876a968b))) (q (q (w 0x2d1e35584290dad 0x23a5a4c4691685 0x22452b401f803e 0x295e0b68a9e811f) (w 0x212a54fc25b15d9 0x11e440a47738ee6 0x205614e8a5a88f3 0x23ca425c1871511)) (q (w 0x3ec45b48f388ea 0x21465218850916f 0x1412267c499099d 0x290c3f245058936) (w 0x11de23b89648fcb 0x16b2116c1710459 0x63448045ad831a 0x25962398aea9203)))) (q (q (q (w 0x2a4a46cc85711b1 0x215c2d54a5b830a 0x11ce239866c8b57 0xe42111c2231201) (w 0xec423c439188ea 0x19b6184868888eb 0x1a263c588130f05 0x1a92335c3bd0cd5)) (q (w 0x147428c83bd09ee 0x24060f18a909027 0x22640c3829f15f5 0x9bc44f8b2c9133) (w 0x2a1e54386f6913f 0x1172544c60b08f1 0xb7c3bf4a9387de 0xecc23c4aeb85ba))) (q (q (w 0x2bee0c387f295db 0xef43154b2d853e 0x1e2c3c486a912ca 0x1f5c362462b8ede) (w 0x2214335876d0df6 0x1eb43da86690752 0x86c4e486bb02a2 0x1f5c0ad86ba8faf)) (q (w 0x267a3ebc2f90436 0x13dc58f89a902b6 0x1e2c3c486a90c56 0x7fc10d87d70ede) (w 0x9dc43b462b85f2 0x19aa3ebc2a11392 0x1ed43348b1f02ba 0x1f5c3c587ad11ae)))))))) (q (q (q (q (q (q (q (w 0x18ae31582a11392 0x18ac335c1a509c9 0x197a315cb2d0922 0xb5455647d7897e) (w 0x55c4e48b3a9353 0x2cda59dc15102aa 0x19d455689c905b2 0x57c35d4b378f5a)) (q (w 0x2cac1cc46bb966e 0xb7416f89c9151a 0x1aec0ad870f0dea 0x19da1cccb3b058e) (w 0x1e2427b8aeb163e 0xe6616383990f16 0xe6433bc1a51011 0xe6631582f3165a))) (q (q (w 0x1dba315c2a11061 0x2724044887715c2 0x24ec37e46bb8326 0x1aec43b876f0d8e) (w 0x78c0fa81f900be 0xa644288a43109a 0x894418821d04ee 0x18ae1cc862b1392)) (q (w 0x149c25d839d10d9 0x21340f184910cae 0xa640fa81fb1486 0x18ac41881a5043a) (w 0x2142112c399044a 0x21440f5862b947e 0xbcc44982f50d77 0x213237ac399044a)))) (q (q (q (w 0x1bd416e82df0fe6 0xbcc33b82f51486 0xc2112c399044a 0x224c35d41318262) (w 0x1ee40ae86dc85e7 0x20c217ac7b511ee 0x2392179c21d05e6 0xe66431862b037e)) (q (w 0x1dcc5478ac71619 0x1bda33bc21503fe 0x19da35dc6fb150a 0xc4c3454677841e) (w 0x19de3e686768d17 0x204a17ac79d05e9 0x194417a86f5897e 0x26a436e42f58f5a))) (q (q (w 0x1dce17a86888e1f 0x1dca3dcc8f50cc2 0x198410d81ff0456 0x17f4191477391ea) (w 0x18c4fa84ad0686 0x1a9c24787bf11be 0x18dc3a987870f06 0xbd441f85a50d0e)) (q (w 0x1ee40c986bb02e2 0x9bc13680c901f6 0x18dc10d84010ee6 0xbd611281ff0d0e) (w 0x2c1c1d48ac9001d 0x23a440d851d09ee 0x180c1b14323897e 0x72c0e684c30b52))))) (q (q (q (q (w 0x192c28c84ed076e 0x2aa411f8ad10ca2 0x1eb42ba84f70d1a 0x1e243bf86a9091e) (w 0x1c7c3be878b0f0a 0x85410d820f05ea 0x251425742f583fe 0x8ec0c98269016a)) (q (w 0x1b7a11dc24b1456 0xede54788eb05be 0xe3c19f85450b89 0x22e4482856f06ee) (w 0x1b7a2a2c01709ee 0x15141db88eb05ba 0x12b425785a5092e 0x3ec0c9819d0d76))) (q (q (w 0x8ec137826d0192 0x16bc3e88401097e 0x1a1c31b87ad0cea 0x64c56a423b858e) (w 0x8bc4cd826d07ca 0x13f427f848f0456 0x1e1c34486790ade 0x8ec38d87530a7a)) (q (w 0x19d43308637155a 0xb1c3d688f50d0e 0x130c26088028477 0x72c4048193095a) (w 0x13bc2a1854106fa 0x1ef4325856f0ae6 0x15d427b848f0cea 0x1e2c3c287890f5a)))) (q (q (q (w 0x8ec38f87550efa 0x8ee11282f9058e 0x1c3c3448323165d 0x23d432886750cc2) (w 0x19dc437815b0f5a 0x22d4115821b03fe 0x3bc13981f10346 0xc8e112823b05ea)) (q (w 0xc8c37e815b0441 0xbd445a822b02aa 0xbdc110c2250476 0x9dc25f87c08477) (w 0x21dc3ce87a10442 0xbd611082a104ee 0x15bc1be83eb14ed 0x29217bc2d513d6))) (q (q (w 0x1d9c0be86110a86 0x10bc3d9837d1556 0x57435487db077a 0x130c26082f70dc6) (w 0x13dc3be87550e3e 0x19d431281d5091e 0x19842ba864b0f5a 0x27b425641d591ea)) (q (w 0x192c27781c903aa 0x15d427b848f0f7a 0x1e1436387890efe 0xa7c11d82f50f16) (w 0x100411082990542 0x83c17c41d5844a 0x243c2b6422185be 0xc3c0df834e8477)))))) (q (q (q (q (q (w 0xb020dfc9a70b0e 0x2aba16fc2d50232 0x293c17ac29f042a 0xf4448441d583aa) (w 0x61c14f889085ef 0x7e40258a30853f 0x1f8c1e688250112 0x55c44c85290fc2)) (q (w 0x14a2187c21d01f6 0x7e40b088990122 0x28ec0f182a104ce 0x2144187839905e6) (w 0x754112821d053e 0xf341ec88a6853f 0x226429487e30622 0x141c51d81f904ce))) (q (q (w 0xe6421d822103c6 0xa7c0ae821d1486 0x2c2133c1d5044a 0x161c32b808b01f6) (w 0x240429380910922 0xbd455782990542 0x6940fa81fb1452 0x75410e8a4304ce)) (q (w 0x15c1c540b1844a 0x14e43e584b080af 0x106c20e83d10626 0xc4c0c987be83ab) (w 0x99e0c98a0c844b 0x1f5a14cc19d1451 0x1eb43ce87a10cd2 0x3d4414429f90ee)))) (q (q (q (w 0xbce1d784788543 0xbd604c805502c5 0xc3e3a082d90e89 0xa4436282d90d81) (w 0x15b216cc29f061e 0x1e4c35e86c309ee 0x10b43ce87a10f22 0x18dc2a8854f086a)) (q (w 0xa7c16c86510cea 0xa7e05887ad0d0e 0xb6638b8751121d 0xba2191c0ef1059) (w 0x1da43b584bf09ee 0x26bc558894a85d3 0x22d413b82f1162e 0x5cc18084970456))) (q (q (w 0x106c1e885330a6e 0x27dc29e82e901de 0x177c21884270842 0x19843d686750cd2) (w 0x64c44142e991ea 0x210429e85370aaa 0x15ba1a7c741097e 0xb3c4a0853d0a26)) (q (w 0xc3c3d687b50cea 0x774340438b8162 0x11842a9856f098e 0x19a433a828d08ca) (w 0x1c6c3d688770cf2 0xb3c29e87830ea6 0xc3e1c580b1061e 0xe2e13a80b512f9))))) (q (q (q (q (w 0x198431b82e9069d 0x1eb447a86870cd2 0x106c20e831307a2 0x109c1ab80ef0842) (w 0xba6187829f0162 0xba43c187bf0f0d 0x1074189838b0326 0x109c1ab80ef0836)) (q (w 0xa7c058830f0842 0x5a603b8168853f 0x2c02174c0ef0e19 0x106c1ab430f81d2) (w 0x20b21a7c421084e 0x1ac21ccc12d0e2a 0x1ac2174c0ab05d2 0x42c15a43238646))) (q (q (w 0xc8c57a817f0306 0x5f40098b0482ff 0xede20a845c8647 0x123c210845f03aa) (w 0xea43c487b50f66 0xdac2bc83a3074e 0x18dc47a86610102 0x75614f87850d0e)) (q (w 0x13dc4d78aff05d9 0x17dc4bb8941059e 0x177c585831b12aa 0xebc3e9860d0cea) (w 0x1eb4312870707d2 0x10cc57e454592b6 0x169441f86c700d6 0x1d5438f80c901de)))) (q (q (q (w 0x93409b456d8efa 0x15b4137889f0496 0x1d1c16782ed04ee 0x1d8c3d685df0162) (w 0x53c02a86fd08be 0xd5c4a0820b0d52 0x256c3838b1f0a8a 0x1eb431281d50ec6)) (q (w 0x1d1c3be87550e3e 0xa7c3c587850162 0x75603e87de80ab 0x2832126c0f11049) (w 0x1ec1d28789044a 0x25941d482258d52 0x1e143d686250f66 0xea41de82248adb))) (q (q (w 0x23ec12089ae844b 0x1e7c08c846315a6 0x5643544463859a 0x118c37189410416) (w 0x8943da89c9084a 0x1c7c12686fd0ada 0x2c43a3877d0eaa 0x1e143b780550c46)) (q (w 0x1d8a112c29f0f16 0x1c7c3b782250a8a 0x2c43a3877d0eaa 0x89614f878b0f0a) (w 0x1e241af8513128d 0x1ed422f845d1282 0xf7c20d842111ae 0x191c05880f50e8e))))))) (q (q (q (q (q (q (w 0x188c112878b11ea 0x15614f878500aa 0x2b4c47d80c90f85 0x1b8c16686fd107e) (w 0x4ac112c0b10e8e 0x15408b829f025e 0x4b4094822488c7 0x45c14f84630c46)) (q (w 0x5cc29c405580aa 0xefc02e422582e2 0xa7e02789ac80bb 0x1d0a231c06f1401) (w 0x2b922a2c7410f7e 0x86414c456d851e 0x15bc0ee84c68533 0xb3c4a089f70aa6))) (q (q (w 0x19a42ef84610a7a 0x235c1bb87ad0cea 0x123c4cd45a98f6a 0x295233bc7410e86) (w 0x14ac2b746bb8292 0x15c2295c53d0aa6 0x26d2386c53d059e 0x26d422e470f9252)) (q (w 0x266c2a983d1097a 0x123c334845f0752 0x1d0c3d688d70f6a 0x19da3b9c53d0e82) (w 0x1ad4077834f07a2 0x1dcc213843506ae 0x13d455946778a7a 0xd1c18085231562)))) (q (q (q (w 0x266c1478171097a 0x14f443b88890aa6 0xea434386630cea 0xf443d6866908ce) (w 0x1ed446b845f08ba 0x1ed433483a90e1e 0x2d448841718f5a 0x1540b886768e1f)) (q (w 0x2b340fc41718162 0x1f923b9c049009e 0x22c450384e3159a 0x3bc4ae477f87b2) (w 0x1b0c3af803d0f23 0xb3c273856e807b 0xf4247875d064e 0x125c3b385eb0c02))) (q (q (w 0x1eb433a899b0602 0xf443bf87d30c1a 0x117c241846508ba 0x10d429e87730e1a) (w 0x19d414c8431085a 0x1084150817f0f5a 0x19dc0b8842706ae 0x1ce201ec0b100aa)) (q (w 0x11a4368417190ea 0x2cfc1d4804c82ff 0x12c09584630f6a 0x17e40b585a8864f) (w 0x14aa273c8010bba 0xea4167868103fe 0x1ed4334867502fe 0x139c09487ad11ae))))) (q (q (q (q (w 0x118c0b24327864e 0x4bc09580b10096 0x17d452c827082cb 0xba40bc81751002) (w 0xd5c15081650732 0xc9c2108427086a 0xf601e80550162 0x1c20b2c3d50b9d)) (q (w 0x29744be4071878e 0x9c60d180050006 0x221a174c4590835 0xe6607e8327800a) (w 0x28a21eac0890701 0x64c514445983fe 0x2a615380a889cf 0x14ae25084a30a45))) (q (q (w 0x271c1e2817b0b0d 0xb7c36a43c5865e 0x202417c45a98dde 0x6863b281a08b9f) (w 0xdfe00480ab06fd 0xb6233bca9f1471 0xcc44ba42d989ee 0x1a5c2fd87328e1b)) (q (w 0x14ac4db45fb8e4e 0x3e4042814a8a57 0x1d9645d8722810b 0x10723b9c1e70451) (w 0x2c2013c0270046 0x208c4b440b180a6 0x14c47a88d715a6 0xec43fe892e8eff)))) (q (q (q (w 0xe14339479380a6 0x1eb615388b48ce7 0x1bea31cc4a50c71 0xa0417647b9918a) (w 0x1d9447f87228f83 0x87c1e547c380a6 0x1bbc1d786fa8797 0x1f36146857e8f97)) (q (w 0x12ea3eac7d50e89 0x18e20d3c335034e 0x5a40a5433587f2 0x9dc11587e882d3) (w 0x9d60d2847f04ea 0x50a09fc053027d 0x14c202414380a6 0x122e029848a880b))) (q (q (w 0x502243c053090d 0x14c0a2414180a6 0x1f5e02987da828b 0x1212244c0530911) (w 0x14c205448580a6 0x1036029840c8817 0x101a204c0530811 0x14c3ee440780a6)) (q (w 0xe4e02983928fb7 0xe5a1cac0530729 0x14c2d2439780a6 0x1e9602987a48b4b) (w 0x235a3cfc0530f3d 0x14c43b47dd80a6 0x1f8e02988ea8fc3 0x16ba3d8c0530f61)))))) (q (q (q (q (q (w 0x14c34345af80a6 0x1f9602988f48d0f 0x15d23e9c0530fa5 0x14c4ab457580a6) (w 0x1fce02988fc8fd3 0x1923fec053107d 0x14c4aa406580a6 0x204e02989309007)) (q (w 0x25da3f8c0530fe1 0x14c4d5482980a6 0x1ed602987b4907f 0x2412304c0530c11) (w 0x14c3df484180a6 0x2146029899a8f7f 0x1eca314c0530c51 0x14c48647b380a6))) (q (q (w 0x2126029884890eb 0x19e2342c0530d09 0x14c47d467980a6 0x220e02989a290ef) (w 0x2aa2443c0531549 0x14c568489180a6 0x1a36029868c9133 0xc7a340c0530d01)) (q (w 0x14c4eb431f80a6 0x229e02988de913f 0x2c6a45dc0531639 0x14c39448c580a6) (w 0x235e02989ca8e53 0x2ce2227c053089d 0x14c42248df80a6 0x1fe602987f8908b)))) (q (q (q (w 0xf2474c05311ed 0x14c2a2403d80a6 0x15602980548a8b 0x2742475c05312b5) (w 0x17c0fc405380a6 0x277c26f89da91eb 0xab60c384df055a 0x1ba247bc61d0815)) (q (w 0x29ea33bca970cee 0xb5436e48fb805a 0x23fe01281aa91fb 0xdee0fa837b03f1) (w 0x50a482c19309a1 0xd9c402490d80ce 0x1a2e3458394900b 0x29c23d5c7ab0911))) (q (q (w 0x243e48c8af704a6 0x244621784330bed 0x2aba158c2530561 0x2452494c27703fe) (w 0x15820efc1df0922 0x20f248ac29d1442 0x77e0d28a2903be 0xf6a11bc2371501)) (q (w 0x3f44f243db81ea 0x15e28380569263 0x1382049c0930451 0x4640a045078c6a) (w 0x25060e08afa9277 0x251600180090201 0xf961f280a30bd9 0x16ba2f6c1b7099d))))) (q (q (q (q (w 0x2c20a2c1450fa2 0x1f450149439286 0x252e41187e4928f 0xca4aac0091499) (w 0x76c2c2435b86b6 0x256e040817892af 0x1761d1805d00a1 0x12ea4b2c30d07c1)) (q (w 0x25c1e74969834a 0x3e40798800879f 0xc0408a4881f3 0x204028497583a6) (w 0x25de1b5804d053e 0x1fb23b2c9e70ec9 0x1e0c399847f0ab6 0x268e02f85a49337))) (q (q (w 0x2b224d4c05f1419 0x198c34349ab80fe 0xe224e3c535135b 0x16cc3284389819e) (w 0xd3425a49cb8a3a 0x2c2439c434d922e 0x275e30e840c93a3 0x214c0ce8a290115)) (q (w 0x277e305857493b7 0xd5a4f2c4910699 0x9444f049ed82b6 0x1574158856484a3) (w 0x157632585748563 0x13dc47cc5b311f1 0x7e447f81f493c3 0xe941b389fe91ff)))) (q (q (q (w 0x12224ffc7cf0746 0xebc2454a03877a 0x14a41ce84b89443 0xa243d844b983f6) (w 0x28c61d487b48f63 0x15ca2fdc5fb0e45 0x72c43c4a399296 0x504161803b0026)) (q (w 0x17543e9858d0ffa 0x10942fb42c38fca 0x11a43d948798846 0x29261058680947f) (w 0xc6c47bc8f70fa5 0x293e16a8678949b 0x28e252cc20b1539 0x14f43424a39859e))) (q (q (w 0x80410387cc8d0b 0x8c23e6c2ef05da 0x195c41e4a5d8612 0x12b43e485b094ef) (w 0x229c18986370ec2 0x123c3bd87bf0d0e 0xbe40f8821b0d4e 0x16ac13782550192)) (q (w 0xa8c5378a470a92 0x1e1c0c987830162 0x15762ae84f28b63 0x1fca483c9070b5d) (w 0x167c16f4a7b8466 0x134025848085bf 0x25d43ff404d8112 0x1e64001804d0fbe)))))))))) (q (q (q (q (w 0x62c0c38089053a 0x12061ac84e0809b 0x167e537855f030e 0x9fc165896d0281) (w 0x1a043e880db04f2 0x2a162d785a50e32 0x15ac16082c90afd 0x21645734a8d8276)) (q (w 0x8b454687fd0fce 0x1ac116c5af0b1e 0x2a14165827f00d2 0x16cc2ef82ef05e2) (w 0x97415b82ec85e3 0x24d215bc1ad0366 0x123c4e349358426 0x2a361d7868c950b))) (q (q (w 0x1be437789390df5 0x2a5e214868e951f 0x271e37b8847138d 0x169254fc4130675) (w 0x8745214aa58192 0x2ab606881429553 0x324137822b10ed 0xece1d983949567)) (q (w 0x102a563ca310749 0xe02564c42901aa 0x77c2724acd86d6 0x1f220efc1a50342) (w 0x250c2af881107ee 0xc42b8089009a 0x1e6605882a30f32 0x29fe0888a7f06a5)))) (q (q (q (w 0x9cc137824f11b1 0xa8c525847f15a3 0x2abc5374ad58162 0x2c4151818b041e) (w 0x1d7c442868c95c3 0x28f40ff821b0ec2 0x674523875b04aa 0x1d6e57080b10546)) (q (w 0x157c1ac8a1909c1 0x19c448a824f101a 0x2b41518857042a 0x1d6c2e780b105c6) (w 0x138656a80b10546 0x173e426819d11c9 0x29ba3adc8b70de1 0x202445bca4704aa))) (q (q (w 0x2c41518aaf05f2 0x1e6607d8798947b 0x1ffc4a188110f91 0x1f2605882a310ae) (w 0x29fc4a18b3d06a9 0x15243cc87c91502 0x291c0f681f114de 0xa8c0148269034a)) (w 0xa610a821b0162 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073959),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948714),(15,114910240563337),(16,109962371203209),(19,118761685377159),(20,72543186998219611512823959),(27,3689646079807389425693),(30,1117019163707097209),(38,75264229489690740807606431),(41,544997683224911928),(42,1117024664419754118),(43,72845898136035275971076235),(45,75264487744119319828267208),(46,40047192331988312521137636160897663115),(50,12322888955985366491143),(54,193138594659002634868287946758),(56,132505043869835),(58,1040445877024596103),(60,1026938926433296519),(66,968387730009702535),(71,113809252540446),(73,72543260780689007853240461),(78,132504104640691),(82,13652112894997371207764),(84,616559429491433382307091914888),(88,16644579511),(92,1121523865866707160),(96,1085464827445575824),(105,136123914015001898205888760669593382567946),(124,7932964730244871307328),(129,963870386419859607),(131,1504264403250921486),(145,6715331001493094449206),(152,8892123369431062618246),(153,18777373889420711876228171802628988962),(158,14362787926),(159,157232243359766),(160,157232243359758),(161,157232243326990),(162,17044175241230),(178,2028456387020017684960776139390982),(180,7084265882417462706326),(181,80273610948643),(184,8486466157489234174016),(186,91819019944070),(187,94018043199622),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,105563586011200),(192,95117554827398),(193,99515601338502),(200,194620672491619),(204,88860217178770492046499846),(205,1324114368224616454),(208,127008761110697),(211,127008761372807),(213,1035927981128999046),(220,126456722907200),(223,9150666051479267893455),(231,1342130966025822218),(233,11544125578),(234,968374535870169227),(239,594281042661858389846570156171),(242,1121528813870096557),(244,132506722107596),(272,106115221528733),(273,1121528812594897041),(274,24830951459),(278,136123914217833421882641177194013288120326),(280,136904768684244),(283,968375087236817043),(284,12215287987),(285,284383374390356128959444418741978210379772631227629602),(286,12215279762),(294,932345738851205267),(296,136904768463029),(307,9530589223),(312,1499271),(314,8523220003253356298266),(318,123617129618052973334986786),(330,614054529363309102598229131288),(331,2434136759790973803798492227059736),(332,132503433453707),(335,114363102224523),(336,118761685704851),(342,136905372475561),(344,75264192533143952200892568),(345,74960522106096258035064984),(347,96725502843260249536028713),(353,17780452848009835958736776225349648402),(363,15089887047995372142626),(364,4169455099202062680104),(365,175926222979101),(367,157783274283037),(368,12886450332),(369,1121502422369714342),(372,118761685475478),(373,175926222979120),(376,247611886577276425851256455199),(377,12322934004626561294350),(378,4219216619733198953004432920502408),(379,8486475169637231820883),(386,14794739153262386675778),(389,136905372664009),(391,6752197464743073595422),(394,47834058006550),(398,16617114724944771795730637837180223498),(399,9150404802557900193822),(401,16616688715104353277841031299877453839),(402,12027736546106405347334),(403,12282151047),(404,12212194965348715659298),(409,127008761307271),(410,75264487744115471537578184),(421,127243279833567804797796360),(422,8560329705974331482318),(423,945861484931391577),(425,8855414550312466382990),(427,14362869846),(429,977373488317800582),(430,1049431081818857606),(433,1486230763086635018),(434,1486246156249423882),(445,1049465169229775018),(446,1630361895557636173),(447,8117513261617339621523),(448,80273879416966),(452,2398324453952576544793),(453,116010759012502),(456,67797402372312751034098613982509678602),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(460,14429905031),(473,12322933991431280402446),(474,10884029392041627942946),(475,8117535777416117698711),(480,8892272009660182266008),(481,132505044328590),(482,8523368657784717525126),(485,132506654941329),(487,1080978823225868465),(490,932332543839125638),(491,1522263958689046546),(493,972895731307700371),(498,16617236416925606785221221818539524102),(502,203426094538802),(505,7859263338288086687922),(514,1540279456911474758),(515,12617969311018801217558),(516,1540279456911474710),(517,1540279456911376406),(518,1540278906820018198),(524,972895727079022663),(539,2434136767347830231678982132613144),(541,1117025214578606253),(545,1121521666105114777),(546,3288653839),(547,136354006221005),(549,136354006220952),(550,74960116241692341310070841),(551,1117024656500129848),(553,127008023109798),(555,100614844530823),(556,11141210161),(557,7637668204078188019847),(561,132502560841867),(563,206716307021912),(567,125359158263965),(569,12987624833859280044119),(570,12322888959833657188366),(571,414375148263784470),(572,12322888959833724805134),(573,1012721393541574235948121702410),(574,465561775366858298187848461682597985271839),(575,127005942538390),(576,1080992019110371496),(578,193520221225040),(579,23623073880),(580,23623073872),(581,23623041104),(582,170428060852262),(584,227),(585,1040455773166289031),(594,16711983320),(604,72846340961487381637496998),(611,2454431560583041301546289728946210),(614,931039717331005828323848421448),(615,297137347494716228791800496162),(616,891425031574052344718489354278),(624,1080977173220089934),(625,1117020816129196200),(626,9150666051479267508390),(627,11812298791),(642,277331515939561726010775109666),(643,8855486620552029077654),(644,16108069036),(645,15906611372),(661,9187564032779745878220),(671,67133518578305132504567109716080394274),(674,1035933472109625382),(675,208915330334773),(677,16443408564),(686,58830449360938),(689,1121523865060548665),(691,1414194611739836458),(693,117570471175457090184601610),(694,1441218405574451217),(698,424),(699,14351864145614343323654),(700,8486466158039661658246),(701,14499438098204019736582),(702,14647012050793696149510),(703,14315123789751604543522),(704,14942159955973048975366),(705,15089733908562725388294),(706,15089887040847405711394),(707,1040455773166624934),(708,1508763056686546982),(709,15369437304),(710,3514655),(711,3547451),(712,35737886449686),(714,127003123597447),(715,3318043),(716,11878801468),(717,941365585442832528),(718,3383583),(719,75264635363109005356892343),(721,1121530462063755417),(722,2080555022),(723,14499591230488700059682),(724,11585483106684724953138),(725,9187559539074112315559),(726,9187564032779745624237),(727,432),(728,72544035548447001480658975),(729,413),(732,3350823),(734,67963150240925859729077566900395147298),(736,277328793864097631546246447120),(737,35737819095062),(738,247614002861602096447494873094),(739,3449143),(740,114363102478495),(742,3547447),(743,1026921332435452076),(745,321),(746,3416379),(747,118208171499662),(749,8855432564711244300430),(750,80273610948675),(753,3088705),(754,125908511481958),(756,3547457),(757,3187015),(758,297137347494716231541116469282),(759,8523422700980246069390),(760,3318099),(761,14942313105852063088706),(762,711649014735487006),(763,15052993570294320398402),(764,1035908187906162790),(765,911196412064140109638250856502),(767,1080944184179867760),(768,3187019),(771,3023183),(772,4362485802),(773,3481935),(774,3514703),(776,3187027),(778,702641815480746012),(780,2892119),(781,3449175),(782,3514711),(784,1085492868750647441),(785,1116972981198831736),(787,1630414677014831202),(788,544999333566283856),(789,9150670554525783654568),(790,1288077325875011610),(793,98416425255046),(794,128107534688406),(795,3449191),(796,9187577558973267247304),(797,11141341326),(802,64987511364639415912808591),(803,3416427),(804,118207567044679),(805,3481963),(806,1085494518957662409),(807,7896143326083057901707),(810,1711431637256339501),(811,127008760782983),(812,12684992654),(813,1657386792527913033),(815,206716307046456),(816,3416435),(817,3449203),(819,396364600662482975),(821,9150666051479267631272),(822,117112015798416),(823,8486470661088258187398),(824,8412584591307698479250),(825,132505983885488),(827,963870386419859479),(828,8120926268),(830,15503319175),(832,4362567728),(833,172626681348125),(834,8121057372),(835,420),(836,13651707639209487368242),(837,100953275899579284265820174),(838,62129588273200),(856,684627416971264024),(861,100615985488010),(870,4169450593402942357552),(883,1035945575999725773),(890,13577452223124608966704),(896,819735405792378934),(898,113813011087519),(899,193521630543951),(901,927821796849270862),(902,972895730904850567),(903,116010826260627),(906,824246153117778006),(908,4362534960),(910,17780452892580513814275791073520713762),(912,1711427238672957491),(916,4026982426),(939,9187564043776405471408),(941,55314923999911288857346078),(946,1116998272919207993),(947,14315123807345938333762),(953,8855301943827094438029),(959,544986136809275423),(966,1504246261309063238),(967,1504264403250921542),(968,972895729294188615),(969,414374598507970577),(970,125359158403281),(971,113813011112078),(973,157784281153584),(974,1117019161626460249),(975,4362469405),(976,1117024659184681049),(977,113813212446865),(978,2398328957551734079502),(979,3449209),(980,1026940026482163865),(981,19260997712),(982,1121514516997619865),(983,3088695),(984,544999332492271641),(985,753744),(986,720976),(987,508965587939614780),(988,131951999426590),(989,1080950781651853342),(990,3481959),(991,58830784872486),(992,1441187618913443865),(993,74960485185570012660121622),(994,1121528813870399654),(995,132502963167313),(997,1080977170870444062),(998,960738189015586725194300145681),(999,1026937277300465809),(1000,3547423),(1001,428),(1002,1080969474155085885),(1003,193521630511121),(1004,108205613165563492789141574),(1005,15200662114419358572592),(1006,753752),(1007,968374535870169230),(1008,8120893496),(1009,157232243384342),(1010,416),(1011,30790016974870),(1012,8296332496021207130562548075782162),(1013,1121528814205984944),(1014,127558852821175),(1015,68311392898444387619962934),(1016,7248412701),(1017,3355787290),(1018,819742552953069622),(1019,6715330995444975190070),(1020,66527433523256),(1021,3514721),(1022,2080587798),(1024,864771402066083904),(1025,1504253408134668358),(1026,1040449725382910157),(1027,7261870236196289693586831184281622),(1028,103916198355110),(1029,114363102503054),(1030,119310837670039),(1031,103916131229862),(1032,1035947225669755014),(1033,827009236169709322316370542671),(1034,1121523862846480534),(1035,2810167),(1036,3247018808625449869326),(1037,13577312602188029493265),(1038,127005875388566),(1039,170427993604118),(1040,1117010367546597430),(1041,3416445),(1042,113810125045910),(1043,113811266027679),(1044,55497419007051623021921723318199173186),(1045,1288077324264357913),(1046,824241204979908742),(1047,87421510402187),(1048,132504104698040),(1049,927828395126538267),(1050,172627352543258),(1051,3383631),(1052,396360752975921222),(1053,12415672380),(1054,127005875323022),(1055,846849518089030855946956030024),(1056,62129588469840),(1057,1080950782457413659),(1058,23623041053),(1059,86868331618334),(1060,1585373181975076894),(1061,136904701386921),(1062,1026919682899542184),(1063,96768433021074),(1064,7785431122),(1065,106115154387086),(1066,1035914786183626779),(1067,16711983288),(1068,14351864145615215878150),(1069,3481969),(1070,131955691233424),(1071,864790096045736000),(1072,864778549428609088),(1073,132506721845420),(1074,1040445877024571527),(1075,132502963200105),(1076,1085469226834428073),(1077,208915330203708),(1078,8523413693231168536710),(1079,828762948898070675),(1080,113808983597127),(1081,15906472108),(1082,544999334170386520),(1083,4026941466),(1084,15052993573043837698114),(1085,1693419988129865753),(1086,136350046003230),(1087,7084265881866633003072),(1088,118208171556999),(1089,1288059732078338073),(1090,131955220938833),(1091,66524816007216),(1092,203417771982898),(1093,8523422681736376803474),(1094,170428060852246),(1095,1116976274834137143),(1096,508965587066945553),(1097,1085473625417785500),(1098,968374535870177414),(1099,1116978479696125980),(1100,62129588420650),(1101,113813212414094),(1102,1085492868750647503),(1103,4026875930),(1104,1040449725315334291),(1105,1441218405574565936),(1106,7084261359569871495198),(1107,43432789852177),(1108,203416228479031),(1109,127005875232903),(1110,11409891470),(1111,7932924197847889428614),(1112,1085485721589465289),(1113,134704537428114),(1114,968375087236792473),(1115,75264487744097877203804327),(1116,1711429987989159996),(1117,12987624833859011608668),(1118,932336942758183047),(1119,1117005966950203473),(1120,1035927977034801206),(1121,8486470663288824971398),(1122,12987624852554333225052),(1123,1657386792460615728),(1124,1040449725315760270),(1125,8855301946026721869968),(1126,105563585773629),(1127,65289927304997658451706002),(1128,127008761053319),(1129,11812397191),(1130,9187577558973266985127),(1131,544997684231733304),(1132,9187559539074112323751),(1133,1630365194696540234),(1134,1121528813870252208),(1135,63779258589276),(1136,1612347497450889254),(1137,132505110650929),(1138,11812569254),(1139,396360199998488593),(1140,720925),(1141,7584022607),(1142,231453774987314),(1143,1657386792527921231),(1144,1085494518957400233),(1145,193522167308361),(1146,11812552719),(1147,48384350666774),(1148,7785513020),(1149,109413756493959),(1150,126454307012669),(1151,1035927981665894568),(1152,1067478468093370536),(1153,932346290217812134),(1154,891425033308082321392344514600),(1155,30239925518358),(1156,8486475169637500305608),(1157,203426093613138),(1158,1288072926217814033),(1159,1121528813870317779),(1160,15052993573043099418649),(1161,9150404801458388541468),(1162,1121515066753458342),(1163,8560329705974331457736),(1164,1121530463808970968),(1165,1080992019110232231),(1166,1515585),(1167,1085497266327126161),(1168,7302553858654636807934968194465862),(1169,1121530461929537689),(1170,11437373169657520209951),(1171,12322934004626561294410),(1172,127005874397233),(1173,1040450275608510671),(1174,1121528814205984976),(1175,1288072926217846801),(1176,972895730905047175),(1177,1121530462130938039),(1178,8892357563211104788648),(1179,8560117999400060117022),(1180,1657386792460812367),(1181,157232243384334),(1182,136903694131257),(1183,14020647011079904788537),(1184,12282372265),(1186,963857191877664907),(1187,1085462629361901707),(1188,113652604392412726822567977),(1189,381),(1190,1121523315976626377),(1191,132506990485680),(1192,1085495067505336465),(1193,972895730301067417),(1194,11812429963),(1195,123616354679158742884614178),(1196,130305953980587),(1197,932343538955444358),(1198,118761685434439),(1199,1121530463808970936),(1200,127008761258150),(1201,1040450275608019079),(1202,117661905821842),(1203,87421241901195),(1204,127008761233591),(1205,132506654998729),(1206,2028404384168011861222356397809670),(1207,128106460790951),(1208,262473513392650549699564290058),(1209,1040450275608092807),(1210,1035945575932330155),(1211,114363101970571),(1212,1121502422705299632),(1213,8117544791762399715482),(1214,100616455241874),(1215,118761685573767),(1216,1121523315238314134),(1217,136901546647641),(1218,1522263958689046551),(1219,1540278906014392339),(1220,1450049),(1221,1121521666105204940),(1222,1121523315976560841),(1223,1288077325875011598),(1224,1121523865061171353),(1225,21475369016),(1226,21475369008),(1227,1040450275608486038),(1228,927827294809727057),(1229,616566683452201939556992073782),(1230,16443482301),(1231,136349643120727),(1232,132506990280785),(1233,9596821526),(1234,1121530462130856089),(1235,1044962122311327951),(1236,11141201935),(1237,114363102126219),(1238,371),(1239,123616834470152191827386402),(1240,1121514518809747640),(1241,13872496542763753201720),(1242,132506722107595),(1243,9187564041576107335884),(1244,9187564043226314367183),(1245,132505111461993),(1246,108207753123015370616922210),(1247,8117513262166759915663),(1248,66498853124626031253307535),(1249,1630361895557480459),(1250,1040455772629557383),(1251,1035914783498846238),(1252,136353804386393),(1253,62129386946608),(1254,1855549574715605080),(1255,1067478470241165512),(1256,9150512907648506642489),(1257,66526359593016),(1258,8117531279314249793682),(1259,1932092074401251350),(1260,711652312129151006),(1261,510089633608674136547568779398),(1262,136904768422068),(1263,335),(1264,63779258589244),(1265,116009685147786),(1266,1044962121505972430),(1267,1116992773347090489),(1268,9150404803113427607606),(1269,208914457788445),(1270,117658281517142),(1271,8412683685340961161351),(1272,299615645683329272013247643682),(1273,136351656615990),(1274,15089733908563597942790),(1275,175929981149237),(1276,1711543786435780661),(1277,175926222954521),(1278,7121294492848293650486),(1279,8523422699330978586766),(1280,132502560841870),(1281,193521630543889),(1282,87421443268750),(1283,113813011087499),(1284,1035927981263011974),(1285,109412816633991),(1286,11141234826),(1287,132502292406414),(1288,127558852821161),(1289,114363102445727),(1290,1049465169229701254),(1291,127005405561001),(1292,15503769766),(1293,16443400371),(1294,91819892498566),(1295,963883580156223566),(1296,193521630511183),(1297,101167351849095),(1298,7969961814929762934938),(1299,117657945587801),(1300,11812520075),(1301,101167352152230),(1302,9150666051479267491982),(1303,136905372336297),(1304,1712216),(1305,3800425643785501401110),(1306,1080977172481056822),(1307,119311374590104),(1308,7248511041),(1309,15906242726),(1310,131954348843184),(1311,655389),(1312,828762948898119827),(1313,16175112368),(1314,828762948562632863),(1316,62126769537041),(1317,9187577558970179969174),(1318,463919145969901590),(1319,8120926237),(1320,114363102445713),(1321,1612380483001057383),(1322,824246153117810826),(1323,1819518574713471015),(1324,7583834129),(1325,8486322025807209447558),(1326,136904768684233),(1327,1117019159009247337),(1328,1026926829993599118),(1329,10671538315),(1330,72543556027690973073178768),(1331,7600851283172822016144),(1332,132504104665149),(1333,132505111232678),(1334,124806650757288),(1335,9187559539074112348340),(1336,16443400372),(1337,136902151209129),(1338,1012654900665982928595003260938),(1339,1040455771018838151),(1340,1121523863517585497),(1341,3691331610),(1342,4362567736),(1344,968375087236792467),(1345,127005942538418),(1346,63778855903282),(1347,8486430102296889712670),(1348,15680196381248863199246),(1349,1040449723772100767),(1350,62129588265008),(1351,13577884615421100621854),(1352,1026919682631098536),(1353,990911229328965786),(1354,11811512359),(1355,684626314170916880),(1356,1035926881885814886),(1357,11437373169657520111647),(1358,532528),(1359,8486479664990051819654),(1360,1121523315305357481),(1361,14905496187692254560290),(1362,10133692430),(1363,132502560956561),(1364,16175112385),(1365,1824012830908153922),(1366,1288077324264349710),(1367,127005942538416),(1368,1837523629790265410),(1369,828762940776857623),(1370,13872496542762075299913),(1371,170435509944375),(1372,1324114368224616471),(1373,114363102445583),(1374,101167352037523),(1375,1914089222441812010),(1376,113811266027659),(1377,299615645683257204522665443362),(1378,113811735838855),(1379,113812742193240),(1380,1540278906014588953),(1381,532536),(1382,932356733094969478),(1383,9187564043776405405867),(1384,75264672256597150561394838),(1385,35738154893343),(1386,131954348843158),(1387,247616118039010507887974088738),(1388,9529860139),(1389,9187527987483609186358),(1390,1396207697397170198),(1391,11878801464),(1393,75264229273503114548084790),(1396,1292624905967648790),(1398,100949475365900790123339790),(1399,100616656527502),(1400,16617236431784211581225751566692401181),(1401,9150404794861318774800),(1402,828762946549137542),(1403,1121528813870317752),(1404,247616118039010515035940519970),(1405,12349530281),(1409,13208332681419566997542),(1414,1080962878159519856),(1415,594245071879327059109264850984),(1416,132506721951920),(1417,1085495066498629805),(1418,1026919682966642856),(1420,8855473044873370263623),(1423,136349911810141),(1424,113260167405646),(1425,131951865233501),(1426,72846488427326089177825432),(1427,1035911484024758359),(1428,6789212565475876470904),(1430,12953510057),(1432,1117012018358452376),(1433,990907380299702411),(1434,869281600037437464),(1440,1080981568514555993),(1441,1080949682140225564),(1442,1080972771884908625),(1443,963856092365529116),(1444,1080949682140323921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2393485,get4 s2393485 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2393485 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbc0bb8a65053d 0x4440fe83530056 0x9a4011895a84d3 0x93c2af859f06b2) (w 0xb8c51580ad122a 0x86c05882a30052 0xa656a84e1147a 0x1ff2056c2df0fc5)) (q (w 0x88443142699566 0x9a42568833097a 0x1a1c24781930c6e 0x25e416381391012) (w 0x2c41518aaf0eba 0xb7e014875f043a 0x28742108a25143d 0x291436a81a311d2))) (q (q (w 0xb7c377815502a2 0xa4058821d0546 0xd4e15180b085bf 0x2a7c1e08a5102c1) (w 0x137402689330222 0x95416e81a304de 0x20c4407809d04a2 0x2c410e8353155e)) (q (w 0x213c0558114809b 0x152c4ce845d07fa 0xe6c221893314e2 0x149c5928131077e) (w 0x7ac413807b010e 0x213411081e10cb2 0x20c452180b1009a 0x173a026c21d06a6)))) (q (q (q (w 0x290c0268187030a 0xa601482df043a 0x1012026c4b31235 0x3d420f40ab87a2) (w 0x1bec46386f88263 0x1d0c542874085bf 0x21c198889a86a7 0xd66213848686ab)) (q (w 0x24021cdc4df0a51 0x3b418743c18946 0xa6e14d886e861f 0x251a1fec0050cdd) (w 0x1c543ad44a383a2 0x2e625280b889bf 0xdfa054c4410151 0x5bc4b8437f815e))) (q (q (w 0xf9617f83e489c3 0x16a0b2c2ff02c9 0x1e6c0a1405b894a 0xf62a6803c894b) (w 0x218a10ac21513b5 0x289c519454989a6 0x1ba22cfc75f0f02 0x273c1d145cf914a)) (q (w 0xb4c32a466f8f2e 0x2ca4003826c8cab 0x2c4151854d0b16 0x1361a8804c84db) (w 0x28321a8c70f08b9 0x2a0c23f86331446 0x1c5605882a3034a 0x93c48a84810abd))))) (q (q (q (q (w 0x1c541518a6f165a 0x1fc2240c0b105c6 0x1d6e1d7855f89ee 0x1bea2cfc59f0ed5) (w 0x68c0ba8a410b62 0xa8c240871511b2 0x1a342cf45b18162 0xa6c2d8838d110a)) (q (w 0x7fc10d81751502 0x95413782f90192 0x235401488d90b56 0x68c05887150546) (w 0x286c46a44818902 0x3ec13782731186 0x2c41518029071a 0x2d1a2cfc4810006))) (q (q (w 0x5542d5c7b5147e 0x167c014838d110a 0x277c576459f82a2 0x32428388148b63) (w 0xa8c53781870b4a 0xa403385078162 0x169406886c08e2b 0x157c36e876902b6)) (q (w 0x40456889328ed3 0x1b5c3da89ed0842 0x1c543b485b10abe 0x2400180b10546) (w 0xe34442859f0902 0x1daa38ac02900ce 0x1c543c085b10a0e 0x15d22d8c02900ce)))) (q (q (q (w 0x141c3c1876d1512 0xe3444280670b62 0x12f453c45078052 0x16c605888410f6a) (w 0xa41c688850d4a 0x1be2283c5070d4e 0x167c28386fb0b62 0x141e014838d110a)) (q (w 0xa8c10d88b712f1 0xb922cfc5070162 0x167c40781f303a2 0x86c037897902ba) (w 0x141e28384810162 0x19c448a880d1431 0xe341718273155e 0xa8c2a6858b0052))) (q (q (w 0x141c24080090162 0x1522171c507034a 0xd440ba41e583ca 0x1206234879286a3) (w 0x1bc434f86d70232 0xc6c2c484788a0f 0x1a8c24086dc8a93 0x141a240c8550dee)) (q (w 0x58405484810a92 0xea4048801f0cda 0x7d429384bd0326 0x7840f58b1300be) (w 0xe340c282210cb2 0x87455788310052 0x7e17180b10546 0x1b5a054c8450c29)))))) (q (q (q (q (q (w 0x18940548a81108a 0x17c26f81430b3a 0xa8c13780c91446 0xc3443940a98162) (w 0x149c05484010892 0x4440b0806f0122 0x9bc26e89330842 0xb9404e825104aa)) (q (w 0x2c4151821d1062 0x9b2048c01f05c6 0x2440ae82dd042a 0x20c4014838d1446) (w 0x7c05882a305c6 0x262c1e480988123 0x5840e989450086 0x9bc499811106b6))) (q (q (w 0x2a4404e82dd04aa 0x7ec0fc88530346 0x15342c5801f0122 0xa8c171821d1062) (w 0x21cc293401f8162 0x3ec224830d0cda 0x95413784dd1266 0x1964548809d04a2)) (q (w 0x162c014838d03f2 0x5540ab88310a9a 0x87400f81511126 0x24617180b10546) (w 0x166c1e6867306a1 0x9b40f58527129e 0x1f41378273013a 0x2445118149028e)))) (q (q (q (w 0x7c0ab81511126 0xa41c6821d1062 0x7e05882e30546 0xa63da89990fb9) (w 0xc2048c45f08b9 0x285a04ec11502be 0x22a054ca110386 0x1bf2058c0050012)) (q (w 0xa0c3c541478b9e 0x264a0a4c7330e8a 0x3340a141618506 0x1bec10586928387) (w 0x2da10ac6eb03d7 0x86449a425181ce 0x9b618d840484ab 0x281a151c12f10fd))) (q (q (w 0x175c400836b076e 0x1ad4214873b010a 0x1ecc368845f029a 0x209404487b5147e) (w 0x22f450640858752 0x22422d42dd8112 0x22450642dd85ba 0xd46119890685c7)) (q (w 0xa8c412835b8192 0x93417181930e46 0xb7616e82a31002 0x2144d542e3825e) (w 0x1032042c2e305ba 0x1d8216ec263102e 0x7c09e42e39632 0xebc39c435786ae))))) (q (q (q (q (w 0xfd419a43b78e8a 0xf26220841a866b 0x20a21cdc2190735 0xf363c6837305fa) (w 0x121c24583ad1561 0x27e40ee857e87eb 0xbbc17681b30ae6 0xfc0eb84e088b7)) (q (w 0x1bf2240c2c1057e 0x3ec148c6ad0522 0x137613b826f116a 0x1a0226fc53d13c1) (w 0x228c3c441eb83d6 0xc12270c7430e62 0x7ac375430586de 0x64c18d87be83d7))) (q (q (w 0x9dc26e826b0ede 0x1bf4078801f0e8e 0x1376185890884d7 0xde61b8837909d9) (w 0x141e0db81af0959 0xe1e3f5838711b9 0x1ed22a4c8c10e61 0x18341cb4589884e)) (q (w 0x71e0e3835c8b37 0x236a1aec3b10f69 0x25f22cfc741091e 0xc22b45b1954a) (w 0x21644154457810e 0x196613b89928b9f 0x19c634c87d70e89 0x218c0018a151451)))) (q (q (q (w 0x28bc47f81e103a6 0x28e20f0c831043a 0x19ce54e87b30a26 0x139234fc1871195) (w 0x8ea0e2c4b7038a 0x8ee146828f0aa2 0x1a12193c0ed064d 0x16cc31284850a1e)) (q (w 0x91416985848aa3 0x1b2c36c850f0ade 0x9144ab450f836e 0x14fa36bc56f0a36) (w 0x13dc28189f10482 0x2ac4555850f0dae 0x21d42a981b70992 0x14f436986cb0db2))) (q (q (w 0x19d4334865108c2 0x132634386630b66 0x143e00f827d0d9d 0x252436b86d10a06) (w 0x10c42418ab10476 0x194433486750992 0x1b4c36586d90b66 0x1b42264c4610a7a)) (q (w 0x1b6416782d30a1e 0x1f84371450f8d96 0x22244c2825e8daf 0x161400f82430d9e) (w 0x1a3416b81db0da2 0x198c052819113c2 0x132c2d786870b9a 0x16cc33485551366))))))) (q (q (q (q (q (q (w 0x2aac3b386310c22 0x109c21884831562 0x118423284c90dae 0x14f436986cb0db2) (w 0x90c29f40a58dc6 0x15544d984cb13e2 0x17cc28785030a7a 0x1a1433185010bee)) (q (w 0x1b2c36c86870cf2 0x19a429e88df0da6 0x1b8c21684310b66 0x15444e64191814a) (w 0x14f405281910b66 0x210437d40a58dc6 0x1a9410587428323 0x1c53687c483b7))) (q (q (w 0x179444d8310800f 0x22ac4364243865e 0x20341584483834a 0x181c40d44c9896a) (w 0x13bc29786088997 0x27842ba864b09ee 0x9e44c94501859e 0x143e2d785e90a07)) (q (w 0xddc4d783b90bed 0x1c72287c50f1472 0x9fc1bb8501068e 0x216c175868d0a32) (w 0xfac2d785e90aea 0x13dc51c82cf13c2 0x1d8c0df83568a33 0x13ac296878d080a)))) (q (q (q (w 0x102a275c61d0c1a 0xf5c2c083950026 0x14e446d80a306c6 0xd24260878509d6) (w 0x1d5438f85f70686 0x1f4c30e860d0efa 0x1f9433085750c96 0xb3c4f083eb0a1a)) (q (w 0x18140e684f71472 0x123c26744eb8c2e 0x1454275830306fa 0x26bc51c85750c96) (w 0x1c7c101817d09ee 0x2102181c77d0412 0x20d424883030a1e 0x1c7c28c85010466))) (q (q (w 0x16bc2c7877d0eaa 0x28e416789e107d6 0x17a4281878909ee 0x1dc0fc43038b5e) (w 0x1efc18d835689d7 0x29f413580b50c8a 0x1f43c2862301e2 0x7e40c981a50346)) (q (w 0x1e2400f874703ea 0x7fc41387630576 0xe52135c6fd0392 0x160400d85018762) (w 0x1d5438f827902fa 0xd72281c7350efa 0x1d1c0aa86c7021a 0x98c0d9809f0a06))))) (q (q (q (q (w 0x7d447a819304ba 0x1cd40ff88270ec6 0x15d430585af0b9a 0x4362e685ae813f) (w 0x1b1c13d828501a5 0x43412e826302aa 0x7343be87550e3e 0x1cd415e87890396)) (q (w 0x1f4311809b0326 0x7240fa81f9004a 0xef42af4025803e 0x1b8c012821d0f16) (w 0x1aa2012c78902a2 0x9637e802502ae 0x166437e81c909d5 0x943a382bb0d52))) (q (q (w 0x1a04135809e81a7 0x1bf4012874701a6 0x1e240e581cd0392 0x2162012c2bb057a) (w 0x27e0a1813f00c6 0x34e0b7817309dd 0x14442898ac30c51 0xa164fd896c84d7)) (q (w 0x3060fd8a0f0181 0x135c0cf82190971 0x135e0f688628973 0x9ba275c3af147d) (w 0x100c1ca4503854e 0x2072287c8eb075e 0x3a423f45118492 0x7ce0e481f28a27)))) (q (q (q (w 0xb5c4f0824714f9 0x134c56742d7935e 0x68c0d2803c8a2b 0x7ec4b783a48a33) (w 0xe7425a45298a52 0x122a25ac8dd09a6 0x186c312840b10e2 0x149a297c5a10b3a)) (q (w 0x6940e28969073a 0x26841ca453f955e 0x14fc39c85750c16 0x25a418981a5038a) (w 0x7c557849100be 0x694150886c8a7f 0x1bac556873a8aa3 0x1f442a880890b0e))) (q (q (w 0xa9c2ad86b50b5e 0x17c3f681a50a7e 0x7c55784910cae 0x195c51d81d30302) (w 0x12440d281ef008e 0x69440689148303 0x108448a41ef92d2 0x7bc2c3873b11ee)) (q (w 0x69424889690626 0x1baa0f7c0c9003e 0x16bc3ef87d1121a 0x1a644bb873910da) (w 0x7bc272821f0a42 0x12c021897d0192 0x283458a80030012 0x1cfc0d0818103f6)))))) (q (q (q (q (q (w 0x7c24887ed034a 0x1ce445386ea8087 0x32441e808100fa 0x2a4272821f0d32) (w 0x69402181f50922 0x10ac40c4181803e 0x3c439d86b50dd6 0x6040c180f501ca)) (q (w 0x1d1c272821310be 0x6940fa89690626 0x17c2488a770152 0x60600f8043107a) (w 0x7c07885a50dd5 0xeca0c1c0c900be 0x1ce434c81ef8996 0x60c400808100de))) (q (q (w 0x96c0c0854d0fde 0xc4c3f684bd094e 0x17c2488a7712d2 0x10c0fa81ff107a) (w 0x16920c0c01f034a 0x161c375873b01a2 0x1ad40f787390112 0x1d140e28699054e)) (q (w 0x92442f82550422 0x7fc0c0847f103a 0x20f40fa80a900be 0x25a425e83130086) (w 0x69439f84910fda 0xacc4314043803e 0x2a600f821d1622 0x606167893f1325)))) (q (q (q (w 0x60e033868b1219 0x7162468a95057d 0x7be21082b1133d 0x1c9a12ac2330c11) (w 0x1d8a158c69700ce 0x1cca159c6a900ce 0x13421d9c6c501aa 0xd7c1d3442b8c7a)) (q (w 0x93e12782388997 0x2822272ca1b0835 0x86c354453f80be 0x168603b814a8aa3) (w 0x17963a287d50d01 0x1412303c2eb0dd5 0x9e4240461183ba 0x2432240c1b30466))) (q (q (w 0x2cca314c3b10f56 0x1bf2318c36b08de 0x1104272463d93b2 0xa9c2d187ad01de) (w 0x19161668a7c89cb 0x24002898b0789 0x195e04485ee878b 0x79610e81e51061)) (q (w 0x29f2345c18510d1 0x22bc380468d8502 0x1f0c26984c88d53 0x3ac06482330922) (w 0x2a343a244c9810a 0x61c04287390992 0x2a363c1ff0e86 0x1322108c2170422))))) (q (q (q (q (w 0x1ce444887450432 0x1a640ff8743010a 0x84639f86c70422 0x8440fd819306a1) (w 0x846531807d0192 0x85e40088610b29 0x107c34c83130a01 0x175c1ef85a100be)) (q (w 0x1f4c3068217025a 0x84407c86570e72 0x49441740f98e7e 0x22044178174824b) (w 0x32408682608423 0x1c640ff8955105e 0x2b7c51442178326 0x53c3674217842e))) (q (q (w 0x75417385fb0f3e 0x1b141d789ca84c3 0x1c6432882610502 0x1ae441780eb0b66) (w 0x3ac25e82170502 0xd6c4b34217905e 0x98603e84b70326 0x161c0ff804b042d)) (q (w 0x98c0c98a2903fa 0x98411984d3021a 0xa043b286b100fa 0x3ac07980c9034e) (w 0x1f9a075c0fb05ce 0x32407582178466 0x15d42478abe81d7 0xd463ae875f04c3)))) (q (q (q (w 0x8745148a1510c5 0x1c821adc003003e 0xd6c3a08609059e 0x19d432584ef091e) (w 0x74c28485b30aea 0x13260f181c909ea 0x142c439896508b9 0x1406025800903c6)) (q (w 0x15ba2cac1e303a6 0xd6c29e8743059e 0x78c0e984f50a12 0x175e26485b30cea) (w 0x1b0c37c806b0385 0xe443d681d50b06 0x8cc11a84610e62 0x1d0c3048a390456))) (q (q (w 0x21cc284836f06b6 0xd438b87510eea 0x16340f181d30096 0x1e042ca87d30c1a) (w 0x256427a81c906a2 0x70e26485d70f12 0xf0428f89150cd5 0x6840fd897d0826)) (q (w 0x12440d287ed12d2 0x29a2023c0470012 0x7b428a435184ee 0x95439a43918f8a) (w 0xf0616788f884ab 0xf02264c4d7096d 0x1d1a12ac2550a7a 0x222415f827714d2)))))))) (q (q (q (q (q (q (q (w 0x15ba1e0c233091a 0x1cd4391855506a2 0x198c33a83c113e6 0x16cc2e6858f0f4e) (w 0x64c12a85af0d0e 0x132425e851f1452 0x117402383d10722 0x13d428585090a02)) (q (w 0x70c24889590392 0x12da023c1e30096 0x74a0e1ca3b0a3e 0x74a023c1e3008e) (w 0x78c43983bf053e 0x1efc36e4255808e 0x95428443518dbe 0x1eec28d41e383c6))) (q (q (w 0x12fc47042558df6 0x262c18286128783 0x4ca182c35707ae 0x8cc1a941338772) (w 0x170c39944d78e46 0x1a5a280c7450d8a 0x1084474450986ba 0x147e1838b308a17)) (q (w 0x1b3a2cac8eb0e65 0x8741c3450b8a16 0x175e2348a4e8b87 0x1f822fdc61b0d0d) (w 0x195e21087350eca 0x1ac606489970ced 0x16762ce88370305 0x17862f088230add)))) (q (q (q (w 0x1b52012c025057d 0x1f92363c7390c8a 0x74456046d78baa 0x15542f182ec8db3) (w 0x179c3fd84888e2b 0x9722f3c74705d6 0x2a38ec25f1572 0x154a154c2a90556)) (q (w 0x262c39a89f31376 0x1a1c3d384210e5a 0x1c8632084cc8557 0x278239dc4211461) (w 0x1ba4296882b0576 0xd7c0a788db09e2 0x20fc380812908ba 0x1cec27b84a700ea))) (q (q (w 0x1cc43e9861d0b1a 0xef434b87e50c8e 0x11841dc87670bd6 0x1c9439587b506ee) (w 0x110c359898b027a 0x1cb418883ef0c62 0x10843ee845f0a16 0x7341b14075871a)) (q (w 0x1cbc2a4826109da 0x1cc427b807509db 0x1d9c30087e50c8e 0x1f741bb84610772) (w 0x1cac1c684210f6a 0x13b439840758e4a 0x1d9c399860109ee 0xc2419e898d0a56))))) (q (q (q (q (w 0x1cc439387250e56 0x173c3b3433d8922 0x22418c83210dd2 0x2b6c2a489bd0956) (w 0x1ccc0f484bd09a6 0x1cac393833d00ea 0xddc39d87250dfe 0x191c34386370f6a)) (q (w 0x4f43e9858d0fca 0x1cb422186b31316 0x1d621087dd08c2 0x1cbc18d85491241) (w 0x1a1c31b872b03d3 0x1ed41d683af027a 0x1c64391433d8842 0x257c0ff822704ee))) (q (q (w 0xc441fb833d11ba 0x1cb44c5854d0e76 0xec434b83af0e66 0x1d41d685f30c82) (w 0xddc23087250e56 0xcf621087b50fba 0x190419e83cb03d1 0xeb439986970be6)) (q (w 0x118403a83af0762 0x1f741bb87250e56 0x1a1c31b84210f6a 0x1cb44c5813d0a9a) (w 0xf4c1f5885080eb 0x90432a84c683d3 0x27cc3f085350aa6 0x1bfc397854903d2)))) (q (q (q (w 0x1ed43ee83770e4a 0x1a1c33187a70842 0x1cc439a87e51046 0x2be4122829283d3) (w 0x174432084cd09be 0x154c1a381b70be6 0x1cac23089f30fc2 0xddc21087250dfe)) (q (w 0x27cc39041b78e6a 0x1cd4392872b1556 0x6dc085844a8483 0x12f43988491134e) (w 0x1c9c25389f30aa6 0x1e9c21087b50fba 0x42e03a87350d0e 0x1a5c1de82ab0e65))) (q (q (w 0x1cb43d4865702ba 0x1ed403a873b0a16 0x42c0f441b78842 0x112c0ac86970762) (w 0x1ed428581b7027a 0xe1a03ac0750842 0xd9c3d1410b843e 0x1ccc0858696836f)) (q (w 0x42e39383af0762 0x7a6094812b0e01 0x1ed41d881590d2d 0x3744fa42938842) (w 0xeec20581410bee 0x1a5c189805f08c2 0xd9c3d183a10746 0x1bfc39582930e4e)))))) (q (q (q (q (q (w 0x1ba41b7850b0e4a 0x1d418683070892 0x1634343861b0fba 0x4f43da83a90fa6) (w 0x201408542ab8842 0x160c1fa410b8752 0xd54065872700d2 0x7a40a0813f0022)) (q (w 0x1c9437f872b022e 0x1acc37480750a16 0x189421082ab0882 0x4fe3e9858d0b66) (w 0x74c0fb80210131 0x164039821f0446 0xd7447586970e66 0xc1c00183550e4e))) (q (q (w 0x863da83a9061a 0xe6c10f81ab14d5 0x23ac0db872680b3 0xe8202cc0590e66) (w 0xec4393836712f6 0x4fc01080590d2e 0x11c43da83a90216 0x142c21082ab0882)) (q (w 0x103c4e0402180ea 0xd541d083a303d2 0xa4c393811106ce 0x1d428f84470a16) (w 0x1ed41d487dd08be 0x1422010c4210042 0x108403c8727029e 0x16628580210e5a)))) (q (q (q (w 0x1c9c0a584131425 0x1ed41ae83a90fea 0x48c210814f0d2e 0x166285802100b2) (w 0x142c02c814d0891 0x8403a830d060e 0x16612582388043 0x71203ac5950e4d)) (q (w 0x94c00340798466 0x8641098af71232 0x26614182ec800f 0x2332085c9d70fa5) (w 0x87446e4111859e 0x6de4a588b8827f 0x290a0e2c4f704c1 0x215c22641f783fe))) (q (q (w 0x6340c4818f04ee 0x62442f825b1596 0x1dda125c18d031e 0x1dec0c9858b0782) (w 0x9dc31b81f71456 0x2a6453e86870d02 0x1cb4250849f0fda 0x63442f82cf0496)) (q (w 0xf20fbc189031e 0xe6402a424b88ae 0xa4e55481f684a7 0x175c35f815b0db5) (w 0x1cb413b858b0512 0x2a8a155c1f7003e 0x196c0e585351556 0x1ddc27b81c5091e))))) (q (q (q (q (w 0x8cc3a68711092a 0x1a1c33185b30ca2 0x64c25b8a99032a 0x6240c6849f0942) (w 0x7dc00f872d031e 0x5f40508580867b 0x150c16981cd0a72 0x237c0db81c5091e)) (q (w 0x8cc3a68711092a 0x198c0fb801f0e5a 0x65419e87770d0e 0x12840c984b71532) (w 0x22342468019093e 0x16bc2e6872d0556 0x63c0c68189003e 0xa4c3bd401983ee))) (q (q (w 0x2bc04740198032 0x2bc22b81008313 0x6260c483a68203 0x1a1c30d840d0626) (w 0x1bc41e880c906d6 0x17d20c6c101061e 0x2bc208893106d6 0x63420a8189031a)) (q (w 0x63602f8aa50313 0x7d413b81ff0f49 0x278c0bb880115ea 0x6360c683a682ef) (w 0x2bc20889311599 0x1240bb418f831a 0x2bc064818f00be 0x10444988189003e)))) (q (q (q (w 0xdac0c64177831a 0x4060bb8100831b 0x40407689a30701 0x6340c480af0192) (w 0x324085835681db 0x3b420a831307a2 0xac22a83a681db 0x3b405781090046)) (q (w 0x4062c487468057 0x1a4c37d83bd0321 0x123c45441778df2 0x8c00787010bf2) (w 0x198c1d380af07a2 0x3b44f185870d0e 0x281c01584150922 0xae22a802b082a))) (q (q (w 0x123c343823311d9 0x3b6380800f0bf2 0x62601580fb06ad 0x7ec36c81a512e9) (w 0x63e4a08228831b 0x636044818d104d 0xc2418683cf0c9d 0x2241c0818d07c2)) (q (w 0xac07d80f7015e 0x1d0c2af8744831b 0x186420341b78da2 0x2bc1ea41f78916) (w 0xe9a149c02b01ee 0x24644e442ab86d6 0xaac189833b03ee 0xfbc1f8864f0752))))))) (q (q (q (q (q (q (w 0xf4406483e10612 0x6340c480f701d2 0xac07d829300fe 0x12e422640f7815e) (w 0x17a417683f30946 0xb84042885d0ac2 0x54c087861f0222 0xe04206814d02aa)) (q (w 0xccc2e48313020a 0x22cc1f78089074e 0xf44064813d07c2 0x8f424884550056) (w 0x1c12082c0af01ee 0x11540158105082a 0x1054206813c820b 0x43e1e880c90626))) (q (q (w 0xe9c011807f01d9 0x4143e9861d021e 0x3dc01580af07a2 0x56c07f402388aa) (w 0xc42015c01f0006 0x643d4407f8032 0x3de00c888a81db 0x2a006c0190019)) (q (w 0x644db400b8032 0x43e00c898a820b 0x11ba0c4c0190f29 0x64221418d8032) (w 0xa4e00c89ee83ef 0x2272155c0190bdd 0x6453043098032 0xc4600c8a90861f)))) (q (q (q (w 0x2c5219ec0190c41 0x643e743878032 0xe8600c866e8737 0x18c21e5c01913fd) (w 0x641e243cf8032 0xc1600c8304878b 0x1a154c0190551 0x14540d540078032)) (q (w 0xbba00cc01f145e 0x204210ac6eb042a 0x8c4cb43d3881e 0x12044ca43e19256) (w 0x22a21f5c2cf1326 0xfc64d682ff0602 0x8ac1f9c9ad0a71 0x103e10c81fa880f))) (q (q (w 0x1772208c45f0909 0x106c01383df03aa 0x1a6c1d888390842 0xbf417d87df029e) (w 0x49c1f8872501f6 0x754044874883ab 0xfc439281270fbe 0xbec2fd840483ab)) (q (w 0x7543a5841385fe 0x3a420385028887 0x109c21487550d6e 0x1c9417f83010886) (w 0x7560ea874b07e2 0xfce17f830107e5 0x3a428184078456 0x109c21487550d6e))))) (q (q (q (q (w 0x104e1f887250826 0x1c9400f86450e6d 0x101c137827707e2 0x1b4c209874b01f6) (w 0x7561f8872503aa 0xfcc39b82b90d01 0x104e1f88725003e 0x64c20981ff03f5)) (q (w 0x1ff431b805f0962 0xc0417d86870b4a 0x3243a781d50dda 0x8ac31b87d883ab) (w 0x1d3c0ea83f30d0e 0xfc4392830105f6 0xbfc17d810a83ab 0x1d4c507869a8217))) (q (q (w 0xe5c3c783b100be 0x277c17e82fb0f1a 0x7541f88725034a 0x754203881c85f7) (w 0x1d2a17ec3f10e4a 0xbf4064810b08a6 0x1c940d282fb0e92 0x29d2085c1d507e2)) (q (w 0x103a0eac10b0196 0xcf429342fb833e 0x12ac20c853885fb 0xc0602f838085ff) (w 0xc4c19786670279 0xfc607a88a0865f 0x1d1439981610f15 0x36c0cb880687e7)))) (q (q (q (w 0x12ac1a08552880f 0xe2c22e4341898a 0xa961528afa881f 0x104e24c84970955) (w 0x5b40b98b030e25 0xa41d88a968833 0x19b411844438b56 0x10a4245444791ba)) (q (w 0x1fca225c3b10893 0x42c18e444d8392 0xc840988356863b 0x1f3426841318626) (w 0x4c42bd85770c7e 0x1c3c55e81930962 0x6fa098c10b0136 0xb0a190c3e10882))) (q (q (w 0x179416d81b313f6 0x1ccc00f87450faa 0x1ff42d780cf0bd2 0x1b8437d87790e36) (w 0x1f5453e44538216 0xc8c49d446f8e8a 0x163411781d70366 0x21dc44f846f0bca)) (q (w 0x1de438d87d30ffa 0x42c3ea86e10df6 0x45c04d801f0647 0x21da237c129025a) (w 0x1b8408b823305aa 0x11be23787330252 0xe3e47b838f0f69 0x1b1406885a51682)))))) (q (q (q (q (q (w 0x210c43b44718eda 0x11e2240c01f0faa 0x1e0c3e9860d110a 0x69450644858ec2) (w 0x2c40338009090a 0x8ac24081590d4e 0x120637d876d0ec2 0x1b84242c885147d)) (q (w 0x12040a68153092b 0x8041038ad68903 0xb3c25283150c52 0x1bec3a280df00ce) (w 0x1a9c24a814d02b6 0x1ccc3b087790e36 0x2b437043158216 0x1bec1158159092b))) (q (q (w 0x54c37d80df093f 0x8e411f8733062a 0x1a9a18ac76d0902 0xbe410d8b4106ba) (w 0xecc12485010ec2 0xc543b680590472 0x9944d483968903 0x13f42748a4b063a)) (q (w 0x21ac2b985410f16 0x1de438d809b0ae2 0xb3c00280090c66 0x1e1c0e6801f0e8a) (w 0xc7641d8a4a84cb 0x25a451b86390d11 0x11741b68307066e 0x1244304826508be)))) (q (q (q (w 0x1f9433a860d0cc2 0x8ac23785b30fa6 0x1d8405a80050012 0x7c3a283150eda) (w 0x266c33542658902 0xa8425384910342 0x18cc183c25b07fa 0x113a240c0050012)) (q (w 0x1f04362444f8292 0x1084167844f0882 0xb9e17387330836 0x86c21088850915) (w 0xb9c3a282f90836 0x9242d985df0c4a 0x99424080590472 0x2d400280090c66))) (q (q (w 0xd1c208845c84cb 0xc4c08784ab06ce 0x107c3448421060a 0x10043bc809b0836) (w 0x15d43de85b30c4a 0x123c29a853907ce 0x8ac3c388a10f06 0x11bc13287e50cc2)) (q (w 0x140048633016a 0x65c2c042e78216 0x37c492826314ae 0x125437d43058216) (w 0xc8e42183228823 0x6344df441f8136 0x25a433584d9141a 0x240d087ed034a))))) (q (q (q (q (w 0xc74344444f8922 0x107c22787e50cc2 0x8ac3a282cf104a 0x99400280090c66) (w 0x239218ec0b508de 0x1ec34f898f15d2 0x62c37d80df00be 0xe2424f86c4892b)) (q (w 0x7e40c981ff0452 0x62c0e98495141a 0x1ccc11c80df030e 0x1d1441286fb063a) (w 0x1400486330456 0xb9c3b6846f04ca 0x112419f8324863b 0x18743fd85fd1592))) (q (q (w 0x98c03185cb13ea 0x129c0c9882b131e 0xe3450481fd0a5e 0x268c08580df003e) (w 0x10440ad86c51682 0x86c37d86a701be 0x11bc38d8005104a 0xbe400f87330eda)) (q (w 0x8e40c5824903a6 0xb9c18e801f00b2 0x24319822b04ca 0xe7c5064059800a) (w 0xb72031c969034a 0xe9c1898a0d0326 0x2074399823301be 0x1402f84550af2)))) (q (q (q (w 0x1db405a83d10012 0x11bc41286fb07be 0x14f43c54239815e 0x169406886c50a06) (w 0x1e0c37d848f10a2 0x2d41e8881d0f0e 0x11bc41283df0eda 0x169205ac239015e)) (q (w 0x2d439980df0472 0x2bc23788250df6 0x241a057c3df0eda 0x2240648a0d0326) (w 0x8cc2378009104a 0x98c00a85a4816b 0x15fc42c86870b8e 0x1de438d827f04f2))) (q (q (w 0x85c08587450df6 0xafc3c381cb0466 0x8cc06486d70582 0x8e63a282cf016a) (w 0x162124c0cf0b21 0xa041244059849e 0x2dc05d86c50493 0x2d437d87450472)) (q (w 0x11bc057825b00b2 0x1b1406782168473 0x96c02c80b70176 0x2d437d846f015e) (w 0x2c3409a8a72849f 0x9dc144878b0442 0x2fc05d86c5049e 0x164057846f016e))))))))) (q (q (q (q (q (q (q (q (w 0x282205bc23904b6 0x43c1e28417073e 0x6340e9845d06ce 0xa243c589b10442) (w 0x2400286c50206 0x2d412d846f015e 0x56c13b80b70472 0x2dc06482170472)) (q (w 0x210c2298786816f 0x72429f893a817f 0x40e3e987f30b1a 0xc843b680df0159) (w 0x8cc12d84910206 0x210c05f86c50dc2 0x1405a86fb016e 0x93420f40ad8136))) (q (q (w 0x2b4399801f08de 0x7e431383a6816b 0x1efc353831300f6 0x240c08f81930262) (w 0x7fc0d9827704d2 0x1de438d868114fa 0x1d14167824d0df6 0x16cc2ef848f003e)) (q (w 0x192c3de87870f06 0x1ccc05a844f0aea 0x2b623780af015a 0x164240831508e1) (w 0x16637d80ad0ec2 0x2be37d84710ec1 0xeac18d88030f65 0x160c2db88790336)))) (q (q (q (w 0x47c035838f0b02 0x1f4c30687fd0b4a 0x171c13181af0216 0x1c6c04d86870fce) (w 0x8cc05687610ef2 0x2d637d876d01be 0x2de40e850300a9 0x2bc05a873301ca)) (q (w 0x2be02c80ad000a 0x7c3a286591501 0x16cc2ef80af00b2 0x1b840ae86a6816b) (w 0x33c441890d0a02 0x1f4c2c686fb0d8a 0x57c35340bf8e66 0x2ec4218323125e))) (q (q (w 0x163405a80bf04a2 0x1d84237809b0fa6 0xf7c02c86fb015a 0x2b2c3a24059815e) (w 0x1222057c05902aa 0x1e7c10087b515e2 0x1a9c3bc871b110a 0x5340a986e10216)) (q (w 0x5543a2827904fe 0x1db41ef83c8816b 0x96c0578149016a 0x5542d98625015a) (w 0xc52057c05901c6 0x2bc39980b70902 0x164056800501c6 0x3c40568306800b))))) (q (q (q (q (w 0x221422440af80b2 0x3c4057876d0b42 0x189402c80ad08de 0x2be00286c50b66) (w 0xd743b684211025 0x1a9c44280c90766 0x1d840a8814f0a02 0x11bc05ac7d30c1a)) (q (w 0x1640578005015a 0x1b840568484816f 0x55c02c40b7816e 0x2d437040b7816e) (w 0x2dc3a2828105b6 0x1436280af0e66 0x2b423785b30bbe 0x39c20d400580b2))) (q (q (w 0x2be085857c80b3 0x1602000c10b0001 0x42c2c140b58216 0x2ee085847a816f) (w 0x17da05fc10b0ecd 0x42c2bb40e38216 0x3c6085857a81cf 0x11f2081c10b0fd1)) (q (w 0x42c4fa41318216 0x85e08584c6826b 0x2ac2110c10b1555 0x42c01b42398216) (w 0x936085856a806f 0x2442127c10b10b1 0x42c16142518216 0x8b6085822c84cb)))) (q (q (q (w 0x10da161c10b05e1 0x42c43c42db8216 0x1b6085806c85bb 0xfd2099c10b0265) (w 0x42c11d42e78216 0xa1608582848477 0x27a135c10b04d5 0x7c4fe409f8216)) (q (w 0xae004802a8217 0x3e2178c01f069d 0x7c0f040f984b6 0x28a429083a283c3) (w 0x12440d280810fda 0x2042bc430786d6 0xc561b580030802 0x117434081ff12a9))) (q (q (w 0x7c3d9845f02fe 0xf3c00f811107b2 0xe8c1d4830907b2 0xc1c18a83571162) (w 0x1512183c08106d6 0xc4c0ff81930d02 0x281c41e895503fa 0x114025801f06d6)) (q (w 0x77a022c01f0222 0x7c0c741df803e 0x7ac08c889e831f 0x63c514819306a2) (w 0xc4c00f81c903a2 0x22b43b98ac083d7 0x15e43ef81eb00a2 0xdac0018a0703be)))))) (q (q (q (q (q (w 0x4441838491003e 0x77e0228081003e 0x7ae1b580030af1 0xf6422e833500a9) (w 0x1fc1b5800303d6 0x6942cc8a28862b 0x1e8c3cb83150086 0x444022808103be)) (q (w 0x116183801f06d6 0xf4c1ec805b00a9 0x8c1c581a503d6 0x2045038797079e) (w 0x114183836b0006 0x6160c281aa808b 0x1a040efc7290e45 0x1140258a0883d7))) (q (q (w 0x204001836b1192 0x9dc33c85e6860f 0xfe41fd80b904b2 0x444170845f0312) (w 0xf6418883cf08ba 0xc2410c852106b6 0x8f41d183a90f2e 0xc1c50481d10012)) (q (w 0xc1b588c9008a 0x176a05cc1ff0102 0x2041b583a3012e 0x297c2af86dc8433) (w 0x2c8c58f851d0dea 0x8f62d986510f66 0x147426084c305b1 0xfa43d0879d0a36)))) (q (q (q (w 0x56c11f87b30916 0x1f4c3fd81ff061e 0x138212cc5b30ca2 0x8f412c83f3118e) (w 0xf641e9839b00b6 0x17a4328821908ba 0xc05c85af0b66 0xe8c1d48797140e)) (q (w 0xdac18380451192 0x1eca02dc1ff0102 0xea41ec845d08be 0x2041b583070746) (w 0x15143b282ec8173 0x31c17c81150222 0x31e2d785e905ca 0x1a04176820b15e5))) (q (q (w 0x151416785af0bd2 0x8662d785e907e6 0x1e7411987bf0e61 0x56c163848b057e) (w 0xf4c063821905f2 0xe6c1c2845d0046 0x1fec2c780b900fe 0x218c46c87d30b5e)) (q (w 0x25bc0de81bb030e 0x16c51481930356 0xc1c50481c903a2 0xc4c3cb80090006) (w 0x23241d183a9140e 0x16e022808106d6 0x2e6398855f0d9d 0x4ac08b811103d5))))) (q (q (q (q (w 0x31e4aa81ff008a 0x16cc3fe865105bd 0x24dc31680b8830f 0x1ecc3da858d1646) (w 0x61c33b82a90fa6 0x31c10e820f027a 0x25540fe81ff12de 0x45c025812b025e)) (q (w 0xe8c1d48a07008a 0x12e02d836b0102 0x2442e85db13a9 0x16c1b580810746) (w 0x57c2d540c78096 0xe8c1d480c702ba 0x4ae02d808106d6 0x1b640c3c96f10c5))) (q (q (w 0x114095821d1452 0x28a2095c36b140e 0x2a6c3914187830e 0x17a42e682eb0c0e) (w 0x8cc44486fc8377 0x1014206882101be 0x6f609e861f0cca 0x6ec13b81150ec9)) (q (w 0xfbc412890f037a 0xf3c06283d10046 0x132425b805d0326 0x2c0c381ff0a42) (w 0x11409e8a070626 0xc41d183090922 0x1e5c02d857905f6 0x12c038812b0006)))) (q (q (q (w 0x1b62018c08106d6 0x142018c0310426 0x24a02ec1d103ce 0x20402e8051115a) (w 0x1c60c48a9280a3 0x28b426d80970451 0x17402881ed096e 0x16c00185790746)) (q (w 0x204025836b0922 0x23da028c0310256 0x5640a7867703de 0x25408a405d827a) (w 0x24e08481630186 0x1594049815313cd 0x4440db8a7d04ee 0xc4c1cd807100ba))) (q (q (w 0xc409583a30752 0x67c503804512de 0x15e40048a2901ee 0x1440fc800300b6) (w 0x31c040836b0096 0x5843c440318062 0x224a022c7310e86 0x28fc364404b8d16)) (q (w 0x2af425e8a5280a3 0x19241ca405b8aca 0x1c612b8a7080bb 0x15d2043c0870525) (w 0xf92049c8e10f7a 0x97a04ac33f06ee 0x30e14185570a62 0x111a062c38f0b49))))))) (q (q (q (q (q (q (w 0x283a063c4d3000e 0xd844e1407380e6 0xafc01f82c081ef 0x4ae073857e8213) (w 0x58e03b80890d39 0x6160e981851419 0x62618d859b0fa5 0x1fe425e8ab7096d)) (q (w 0x4361448491021a 0x17b20cfc2330e65 0x288412281b78692 0x177c31282ef05d6) (w 0x6f625485348377 0x11fa0f3c4d30ead 0x64c12e41eb8a22 0xbe40fa81ed84ee))) (q (q (w 0x20d416282c70392 0x7be11985cb0bb2 0xeac1c983730f65 0x124a107c7d30c1a) (w 0x14f43d841a98352 0x29605286e08433 0x5f2114c32d00fd 0x7041c3423d8442)) (q (w 0x11720e0c1fb03fa 0x1ca2094c3df0252 0x10841f041fd8222 0x95e00285fe848b) (w 0x25f212cc58501c5 0x254c1538565009a 0x174475404d81de 0x2bc301836480bb)))) (q (q (q (w 0xdc0ad86de84bb 0x55437c87750e2e 0x97e00f87310466 0xb74205833f0915) (w 0x106a149c4650472 0x2832154c3df01e6 0x9e001897f004e 0x38c160c06b0269)) (q (w 0x1d7c1b785a50ffa 0x3c31a803100fe 0x233c1ec823101fe 0x1be406787750e2e) (w 0x98a162c6c30e62 0x16942e6805f04ce 0xb1400482678b5e 0x10cc21786f9019e))) (q (q (w 0x9c00f87310466 0x289c36184350f12 0x302162c42104be 0x87402580c70356) (w 0x1b7c0ab84eb0f0e 0xc40a8807d0ebe 0x9c16282a9001e 0x108451384350f12)) (q (w 0x31e12f86c3003e 0x31c0ab835d0d49 0x61a0d5c0310ebe 0x1e1c10e890f14b6) (w 0x31c467841d11d6 0x6ac07f80310ebe 0x97c004801f0006 0x134c4f2813e830f))))) (q (q (q (q (w 0x23ac52687870f02 0x4fe3b5875f018e 0x97c3618731019e 0x6ac37c8187003e) (w 0x43450a41878062 0x7c10e8a290152 0x23ac3c341ab8006 0x97c36187310356)) (q (w 0x1e24018875f018e 0x61e0c381ab803e 0x8742e18a5b06b5 0x7c08788eb0f0e) (w 0x1d7c0048003018e 0x260d581870062 0x3540d58031027d 0x97c36180090ed6))) (q (q (w 0x1be2004c01f0e62 0x99c18983a91426 0x61e11988f70f6a 0x8741c884b503f1) (w 0x31c0c3813e8357 0x1b0c3b580d50012 0x35600f873104be 0x1e1c35283bd0f69)) (q (w 0x1a9209fc21d0436 0xef40c3c6df02ba 0x31c3c387b511d2 0x6141ce8416858b) (w 0x156c184802707b2 0x23fc0f185250a4e 0x124400f89b903c2 0x61a0f0c2ad043a)))) (q (q (q (w 0x7843af835d11d2 0x35400480c7058a 0x1ed43e387f88013 0x4fc46b878701ab) (w 0x1b0c3c482890f02 0x2400f873104be 0x1e24063810d018e 0x1cc412f86c30012)) (q (w 0xa2406a4009803e 0x5400b87be818f 0xfc020855c821b 0x3642018102807f) (w 0x4fe167868c8207 0x10220c3c2cb05dd 0x1e9c2e3861b0186 0xfe01f81408187))) (q (q (w 0x1ed43ac87090129 0xe400b80c50fba 0x187420487fd0b4a 0x187420580178fa6) (w 0x117c3ee40958fa6 0x25454388f683c3 0x5040208188812b 0xeb4136816500d2)) (q (w 0x1f4430d860b1006 0x15d43ee87b501ba 0xc6c52685af0d0e 0x66c05a85b684bf) (w 0x1a408f814484db 0xa1c0cd85b501e2 0x1734119888d04c6 0xb2c3e640f18b5e)))))) (q (q (q (q (q (w 0x37405a80e702fa 0x17a43e8856d0286 0x122c08e811f0c5e 0xac434b83b111ce) (w 0x51639386ff0e56 0x12320cdc1a10cd5 0x68625e85590f5e 0x4c2144c0df103d)) (q (w 0x1c1c1d7831b1006 0x51c02986fa8263 0x1c9a156c6eb0dfa 0x1cac06f86ff04be) (w 0x23ac3c142c581be 0xb1404a42c78eba 0x39c24c80be812b 0x11e4247806b0956))) (q (q (w 0x4c4401898706c2 0x1c1c18d8927075e 0x219c04941318832 0xb160e4819304c2) (w 0x17542d985df07d5 0x208403a42d98fca 0x7060e0847e85bf 0x1cca170c2a70a25)) (q (w 0x1c9c36787310eb6 0x20840a2873485cb 0x199a0a2c3570e46 0x263c1598427002e) (w 0x1f4c2c6814501be 0xb3c18f401786ae 0x1cd4159898e828b 0x1f4c2c6801713ee)))) (q (q (q (w 0x5141ab85af0bd2 0x1a641d88100802f 0x5e1ab80170e72 0x51638383590ec5) (w 0xb72177c3b50e39 0x119c3be42f98206 0x6940f581c085f7 0x17c50782b28383)) (q (w 0x32402f81c0860f 0x1f4c2c687fd0282 0x129422c8622861f 0xc1c06480fd01ea) (w 0x20d207ac1a504ea 0x3f63a38735059e 0xd5a058c0b112f9 0x5843934245848a))) (q (q (w 0x161a13ac7390ec6 0x178c2a9431182ea 0x148c0ff84bd132a 0x154a18ac53d0a4e) (w 0x17a43d3899511c6 0x13d42b7867f0cf6 0xc5629e82cf062a 0x269c21081930341)) (q (w 0x1f6a0d0c3e10b0e 0x147218ec20b077a 0x14a0ddc3af0376 0x2c40e040539042) (w 0x119424440b1834a 0x94417341c18756 0xc7e0e0828b0b0a 0x2aba191c22f052a))))) (q (q (q (q (w 0x27a192c21f0cb2 0x10840c1424d849a 0x1f4c3da87d10c1a 0x4e400b81838b5e) (w 0x2dc11c40178762 0x6ee32881ba866b 0x153c39586ff0475 0x824177423b8506)) (q (w 0xb7219fc2cb0592 0x1ac31281350382 0x169406285b30ffa 0x177c0c381ba869f) (w 0x30e06f80c2830f 0x6ee340892914f9 0x19e407e43518222 0x29f42c789130232))) (q (q (w 0xd4422f81110b5e 0x124426a87ec8223 0x1cd406f834e86a3 0x9d41ac877d0e3e) (w 0xd5c2d985df0c4a 0xd46248864d06a2 0xcb4462843f12a5 0xd640a2878a865b)) (q (w 0x16cc312832d06ae 0x9d438383f2828b 0x5142d985df0c4a 0x117c088818d06a2) (w 0x51620a838a8223 0xc940a180c90161 0xe5c30785e90fa2 0xc1c0a2845d06be)))) (q (q (q (w 0x25a40d281170626 0x1d8c167813901ea 0x13c50640f58922 0x87c48f4307907a) (w 0xc1c024808b06da 0x45c0a2845d0386 0x4e418789690a32 0x44407a84910352)) (q (w 0x22e16e82e68093 0x70408f813b0176 0x1c7c3b1830f069e 0x16342d986250efa) (w 0x23ec19b40f58fa6 0x3d432f827712d2 0x1241ab8917097a 0x12624885b30cd2))) (q (q (w 0x193426a834d12d5 0x5a024c4910092 0x9e40e585c1011a 0xb0c4c986090366) (w 0x1df438f87350466 0x177c02282750a1a 0x60a00bc0490b66 0xa3c2e040f58762)) (q (w 0x27dc32a872b0dfe 0x44629e81611326 0x16cc33a85df01ea 0x9d40228017153a) (w 0x1242d985df0a1a 0x16241d8811082c3 0x2a742d986750bbe 0xd5c13a8045002e)))))))) (q (q (q (q (q (q (w 0x1242d985df02c2 0x12440cd40178a1a 0x1e2a024c017008b 0xbba088c7350606) (w 0x123416582c9035a 0x5240cf88870132 0x177c38d87790e66 0x58634385c70b66)) (q (w 0x60e24c849b11dd 0x23ac1f4823b1325 0x18942ef88f30e0e 0x5842d986750ca2) (w 0x8cc19f419f894e 0x27443938ad305d6 0x177c0cf87590e12 0x58434385c70b66))) (q (q (w 0xcfc04c4161894e 0x1240b08110833f 0x1c5c19a4017802e 0x10b417340498eea) (w 0x5860e088f301c6 0x155424681b10e39 0x19540b085b904fa 0x1c8c0b0c2330a7a)) (q (w 0x19d434385c70086 0x1ce42d986250cd2 0x1c0c39e87470e86 0x264a00bc017094e) (w 0x16cc2ef8a9d1252 0x32445086228353 0x161c0c982630666 0xafa0d8c7350062)))) (q (q (q (w 0x9fc11682cb0396 0x263c492811f002a 0x6c41ab82890c5a 0x8cc2c685c70b1e) (w 0x1cd43e986870b5e 0x1df438f87890352 0xfc40ba41b18922 0x70e4e280310b0e)) (q (w 0xc4c08b80ab08b9 0xc44b4830f00c6 0xd6422f87d30c3a 0x6c42d98625084e) (w 0x124400b81c306ae 0x8414181a080c7 0x2ad412040ab87c2 0xd6421380c30a7a))) (q (q (w 0x1a1c28684a70b12 0xd5c2d986690c4a 0x6c403184910156 0x4cc4ca40ab802e) (w 0xbec2ef83cb07c6 0x16242d98669084e 0xc74146869700f6 0x30c37f873300a6)) (q (w 0x4442d98687084e 0x2ac0df835700c6 0x2bd2031c0170922 0x2012055c1a5157a) (w 0x1d943da80ed0752 0x30e1f081a10842 0x263c1d4832f1575 0x30c1ab8101084e))))) (q (q (q (q (w 0x5c24885af0fa2 0x10c03187230e8e 0x36c0a1401780c6 0x169416087fc80c7) (w 0x36c06b80b68187 0xa0c18140ed8186 0x111425841118292 0x6862c483568293)) (q (w 0x67a0d8c0690281 0x1cbc11988870506 0x177c3c187710e26 0x67e34385c70b66) (w 0xf8c218837d0b89 0xe6c3da85890f66 0x15ba0e1c38d0752 0x93c2bf423b8c22))) (q (q (w 0x1954191853484eb 0x13ba160c71f0efa 0xa52183c1cb09fe 0x1df4160831f0a86) (w 0x34414942c18e3e 0x2a0414a858506ae 0x14d42b8822b045e 0x96c13b871f0efa)) (q (w 0x93c066809e861f 0xa542bf85c104ca 0x188c04d830f0a86 0x198c38f877d158a) (w 0x96c0d981ff0d0e 0x96c16087630062 0x29f40d986870cc6 0x1702132ca9d059e)))) (q (q (q (w 0x9e408f857f049a 0xc1c132873501fa 0x19d42c786470366 0x29f42c6861d0ff6) (w 0x123c2d787e5153a 0x1e143c487d30b66 0xb3c286877d0e3e 0xa3c11d40fd802e)) (q (w 0x29f433a8465051a 0xb3c2d98a9d0efe 0x10ec472423b8e2e 0x7fc2b784f50a32) (w 0xb3c2d98a9d0cea 0x1bfc1a08258849b 0x19542a4872f0e56 0x1184141828d051e))) (q (q (w 0x19a433a863708ca 0x1a1c3bf8a7d0476 0x93429e82cf0b66 0x5c28680fd0a7a) (w 0x8ee32d823881fb 0x22e4126c2d709ee 0x1c7c3c287890f16 0x16cc33a86510efa)) (q (w 0x1e1c38b826a84cb 0xa56247834084d7 0x9ac26f8783161e 0x15bc232846103ba) (w 0x99429e89f70efe 0xb3c54e89930366 0x177c33486750c6e 0x5c07e85b30d0e)))))) (q (q (q (w 0x72c0ee84ee81fb 0x2d4030814083bb 0x27c06680cb050a 0x27e0be857f0b82) (w 0x32e27a85e105d9 0x27e0d9828b013d 0x12ba066c1ff03e5 0x9f40d787230f22)) (q (w 0x88411c86b502fa 0x109c218843506ae 0x85c2aa85530842 0x151c232846105a6) (w 0x1cf438186850ade 0x16cc33a86690a7a 0x19e20f9c6870c6e 0x88608f82b907ca))) (q (q (w 0x121c2a98461042d 0x8843fe80c905e2 0x7cc01e84fd0022 0x18943a0873d0e06) (w 0x19d429e86550cd2 0x135c1e8822f0b66 0x18dc33483410e86 0x6e442887410d0e)) (w 0x1d1c2d9853d06a6 0x8c01701fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(2,16107331696),(3,1121528813870317745),(4,1581162),(5,98967590600843),(6,98967590600851),(7,80273610948714),(8,16644571167),(11,136354945564703),(12,75264524470945690712072326),(15,1581239),(16,14564114486),(17,14161666199),(18,94909826965273894141018139),(19,14497276039),(20,113260167823448),(21,869281600038428811),(24,1695883),(27,450387452809699357),(30,126456119214201),(31,10552019549200142417931),(33,15503646784),(34,136355549864119),(35,15906488491),(36,3911128617975397040134),(37,1085473624880914588),(38,75264487681061776004423826),(40,86871888232478),(41,614082943732057839522770518070),(42,1117024664419754118),(43,72845898136035275971076235),(44,972895731106128019),(45,886440331730425490283040694375),(46,100953238713375303077060622),(49,1288059732078215175),(50,12322888955985366491143),(54,23575307942155871548686342),(56,16443400341),(57,132502292406407),(58,1080977172481114166),(60,11585951490935133503543),(63,14228750536),(66,113812339679296),(67,118211392749703),(69,15054128486197249040460),(71,113809252540446),(72,115462278168669),(73,58830852251686),(74,569514684466311548058250960927),(76,1441218405574606903),(78,4381495708741934918596408827347078),(79,435608951831528027239567690414840558641177),(82,136355549249564),(84,1117025214309867672),(85,1040432681274392710),(86,131955288072304),(87,1787947744971800582),(88,8523323604192969539728),(90,1823976541990764550),(91,1841990940500246534),(92,819740901672353846),(93,123623216985037856336625674),(95,1747451636638908488),(96,1085458780131623054),(97,1842015680585785366),(98,396364601266266134),(99,8892123343588780597273),(101,1067416887723786296),(102,91268994965547),(105,199018853261347),(106,1085464275340427320),(113,1837523629186318408),(115,1751918947952836614),(117,69823804979427492749647927),(118,15089792466903827210250),(120,2454424125688180571250162315444230),(122,118202801840145),(123,1630361895557521419),(124,8523364141537484603447),(128,1116998266543276096),(129,8296332498741585417643786171047959),(130,1121528812595175628),(131,1504264403250921486),(132,172627352502283),(133,869298643206905910),(134,58830784421895),(135,136903762043084),(136,74962256118053577792364599),(145,6715331001493094449206),(146,87421711728779),(148,990910129078771859),(149,247603725516224686323537100806),(152,3992312564940877937790797252910849112448499743),(153,279804675123404139547209375778),(154,1841990941372801030),(158,14362787926),(159,4362526745),(160,157232243359758),(161,157232243326990),(162,968389931717550246),(163,9150449851754554531870),(164,13208332681418425901071),(176,517291678575804095394054913224440021442594),(177,87420771614736),(178,247614305056154502556540813318),(180,7084265882417462706326),(181,80273610948643),(184,8486466157489234174016),(186,91819019944070),(187,1080950781652041758),(188,98416089710726),(189,124804368777350),(190,14905419600110310195234),(191,105563586011200),(192,14020966784803711713345),(193,202317723639887),(194,8486322023056349937798),(195,1020098864315165356647541768226),(196,463918595677175822),(198,14832697501),(199,1080964527762538640),(200,8855148782952561377310),(204,88860217178770492046499846),(205,1117024664487215287),(207,8855473083358559125569),(208,14362288208),(211,127008761372807),(212,15503646785),(213,9187564043226314301633),(216,1288072926217846795),(219,297137347494792792734781767714),(220,126456722907200),(221,127005874462780),(222,13651113089833116254247),(223,9150666051479267893455),(224,23622967373),(225,60151806345425610737718344549023670278),(226,62129588461610),(227,128102769434758),(231,1342130966025822218),(233,11544125578),(234,15089589791725851959306),(237,864770300876505137),(238,1630361895557275693),(239,864791188308721690),(240,1810520),(241,1941675),(242,1121528813870129336),(243,1121528813870055600),(244,819741454247182390),(245,127005875413142),(246,1396217600518053938),(247,1927646755198263322),(251,136903761952921),(254,105563585699866),(263,5302231054),(264,7932852140254388469906),(266,96722920871103714099167262),(268,66526359511065),(273,1121528812594897041),(274,24830951459),(276,1040449725651321031),(278,16616668440122389751175401312195002374),(280,136904768684244),(283,968375087236817043),(284,224307083714632),(285,123324010913296564483817565),(286,30226576909051202770370594),(288,7626800084242770950576950026502198),(289,69823399137573463825432678),(290,127007485272150),(292,35737819144217),(293,126457730228345),(294,61146779983341644729027171586624782370),(295,1751918948825391110),(296,1837523629521862681),(297,1117024664420016311),(298,111230030553349177867632670),(299,131950657454192),(300,247613398103517349159771635746),(302,32039338462675541940060166),(303,31133529600256044425297951),(304,59380809392170),(307,621526988502589462),(308,828762940776898586),(310,30829084315358019092299782),(312,1499271),(314,247603725516224686324409655302),(324,1396163716931960863),(328,9150296712868308394014),(329,123323421648806121728303126),(330,113652235457531252229070921),(331,2434136759790973803798492227059736),(332,132503433453707),(333,100617461899411),(335,114363102224523),(336,118761685704851),(337,864778550032515136),(338,16711606441),(340,118761685508243),(341,1040449725315334286),(342,74962256118053584033742878),(344,7600878292668978028559),(345,9150512881256066441231),(347,96725502843260249536028713),(353,30226060368693591047159839),(354,8892123371081873317991),(355,1080990368231374936),(363,1012669108237898805615666724898),(364,58280827691063),(365,297135835857889432578000748568),(366,1837523629521952844),(367,9150666042132076609590),(368,1121523313090486425),(369,8855473096552094556231),(370,1080977172481671222),(371,1837662168725258319),(372,118761685475478),(373,175926222979120),(375,51509653890049997393332488773183012898),(377,12322934004626561294350),(378,4219216619733198953004432920502408),(379,8486475169637231820883),(380,55497297285360226941985524556241297431),(381,206724829847640),(382,1085497266796888209),(383,7505377983709173423876106913333298),(384,80273610948623),(385,1116958685869383735),(386,421969577030705656456758333513648002187274),(387,199018786078765),(388,132505379938511),(389,136905372664009),(392,69823804979453880693768326),(394,1085481867526471745),(398,1855549574513958929),(399,7139655792371928336132291420241945),(400,8855477611153751400601),(403,12282175623),(404,12212194965348715659298),(409,127008761307271),(414,132505379938449),(421,127243279833567804797796360),(423,3689740671342482808854),(425,1035933475196633138),(426,118211393200263),(427,1753174),(428,193522167414871),(430,5906227217),(433,1486230763086635018),(444,1630361895557537869),(445,1049465169229775018),(446,1630361895557636173),(447,990905181410615443),(448,80273879416966),(453,116010759012502),(458,1504246261309030414),(459,1504245711217672206),(460,14429905031),(464,1067469673812541582),(475,1080977173152145472),(480,13208413754460539248678),(481,132505044328590),(484,1121514518809354390),(485,1040448076047851662),(486,6774587281134563385326454354542662),(490,932332543839125638),(491,1522263958689046546),(493,972895731307700371),(496,127008090284239),(498,2028471242300489109506482273075206),(502,203426094538802),(510,1035946125621125267),(514,1540279456911474758),(515,7261870236196289693586831184224263),(516,1540279456911474710),(519,8117477220173386825878),(521,196819494412358),(524,1612415116274950179),(533,960749673774033640112840310822),(545,64685132110586143599943759),(546,3288653839),(548,193519885615129),(549,1585314902892027921),(550,11476025370),(555,13893034119),(557,960756330244685100812065013794),(561,132502560841867),(569,12987624833859280044119),(570,12322888959833657188366),(571,414375148263784470),(572,12322888959833724805134),(577,8523413693231168675999),(580,23623073872),(582,170428060852262),(584,227),(593,132502762283147),(613,113812742193227),(615,297137347494716228791800496162),(616,891425031574052344718489354278),(619,1035933479626244160),(622,75264524637600870110478542),(625,1117020816129196200),(626,136903627563161),(627,11812298791),(629,7583948829),(641,1121496924475826326),(642,277331515939561726010775109666),(643,1612345298024603689),(647,12322933995829930942478),(652,12282290297),(660,8892267506062165672078),(674,1035933472109625382),(676,126456051818550),(677,16443408564),(680,1116998822339215376),(686,58830449360938),(689,1121523865060548665),(691,1414194611739836458),(698,424),(700,8486466158039661658246),(703,14315123789751604543522),(706,15089887040847405711394),(707,1040455773166624934),(708,8120885328),(710,3514655),(711,3547451),(715,3318043),(718,124829560836968210466332689),(719,109416273042151104748011584),(720,87421510402193),(721,1121530462063755417),(722,2080555022),(723,14499591230488700059682),(724,11585483106684724953138),(725,117658214400080),(726,9187564032779745624237),(727,432),(728,824250001072054286),(729,413),(732,3350823),(734,67963150240925859729077566900395147298),(736,277328793864097631546246447120),(738,247614002861602096447494873094),(739,3449143),(742,3547447),(745,321),(747,991261),(756,3547457),(760,3318099),(764,1035908187906162790),(767,1080944184179867760),(772,4362485802),(773,3481935),(774,3514703),(778,702641815480746012),(782,3514711),(789,9150670554525783654568),(790,1288077325875011610),(795,3449191),(796,9187577558973267247304),(797,11141341326),(798,1116979579207753758),(802,4362534941),(803,3416427),(805,3481963),(807,7896143326083057901707),(813,1657386792527913033),(817,3449203),(824,12987588797364873920576),(825,7584055361),(830,15503319175),(832,4362567728),(833,172626681348125),(835,420),(836,13651707639209487368242),(852,7932816104309470052406),(856,69823436008529866393845783),(861,100615985488010),(867,927847086824210488),(870,4169450593402942357552),(883,1035945575999725773),(896,819735405792378934),(899,193521630543951),(901,927821796849270862),(902,972895730904850567),(906,4464634540573453680696),(908,4362534960),(916,4026982426),(946,1116998272919207993),(974,1117019161626460249),(979,3449209),(985,753744),(986,720976),(987,508965587939614780),(988,131951999426590),(990,3481959),(991,58830784872486),(994,1121528813870399654),(997,1080977170870444062),(1000,3547423),(1001,428),(1003,193521630511121),(1006,753752),(1009,157232243384342),(1010,416),(1011,30790016974870),(1013,1121528814205984944),(1014,127558852821175),(1019,6715330995444975190070),(1021,3514721),(1022,2080587798),(1024,864771402066083904),(1025,1504253408134668358),(1029,114363102503054),(1033,827009236169709322316370542671),(1034,1121523862846480534),(1040,1117010367546597430),(1041,3416445),(1042,113810125045910),(1043,113811266027679),(1046,824241204979908742),(1047,87421510402187),(1053,12415672380),(1054,127005875323022),(1056,62129588469840),(1059,86868331618334),(1060,1585373181975076894),(1061,136904701386921),(1066,1035914786183626779),(1074,1040445877024571527),(1085,1693419988129865753),(1086,136350046003230),(1088,118208171556999),(1090,131955220938833),(1094,170428060852246),(1095,1116976274834137143),(1098,968374535870177414),(1099,1116978479696125980),(1100,62129588420650),(1103,4026875930),(1104,1040449725315334291),(1107,43432789852177),(1116,1711429987989159996),(1117,12987624833859011608668),(1119,1117005966950203473),(1121,8486470663288824971398),(1128,127008761053319),(1129,11812397191),(1133,1630365194696540234),(1136,1612347497450889254),(1140,720925),(1141,7584022607),(1143,1657386792527921231),(1144,1085494518957400233),(1145,193522167308361),(1147,48384350666774),(1150,126454307012669),(1151,1035927981665894568),(1154,891425033308082321392344514600),(1156,8486475169637500305608),(1157,203426093613138),(1162,1121515066753458342),(1164,1121530463808970968),(1166,1515585),(1169,1121530461929537689),(1170,11437373169657520209951),(1174,1121528814205984976),(1175,1288072926217846801),(1180,1657386792460812367),(1181,157232243384334),(1182,136903694131257),(1190,1121523315976626377),(1192,1085495067505336465),(1198,118761685434439),(1199,1121530463808970936),(1200,127008761258150),(1201,1040450275608019079),(1209,1040450275608092807),(1214,100616455241874),(1216,1121523315238314134),(1217,136901546647641),(1219,1540278906014392339),(1220,1450049),(1223,1288077325875011598),(1224,1121523865061171353),(1225,21475369016),(1226,21475369008),(1234,1121530462130856089),(1239,123616834470152191827386402),(1242,132506722107595),(1248,66498853124626031253307535),(1251,1035914783498846238),(1252,136353804386393),(1257,66526359593016),(1262,136904768422068),(1264,63779258589244),(1267,1116992773347090489),(1268,9150404803113427607606),(1269,208914457788445),(1275,175929981149237),(1277,175926222954521),(1280,132502560841870),(1281,193521630543889),(1282,87421443268750),(1284,1035927981263011974),(1285,109412816633991),(1286,11141234826),(1287,132502292406414),(1289,114363102445727),(1294,91819892498566),(1295,963883580156223566),(1296,193521630511183),(1300,11812520075),(1301,101167352152230),(1303,136905372336297),(1304,1712216),(1306,1080977172481056822),(1308,7248511041),(1309,15906242726),(1311,655389),(1316,62126769537041),(1318,463919145969901590),(1319,8120926237),(1322,824246153117810826),(1323,1819518574713471015),(1324,7583834129),(1326,136904768684233),(1331,7600851283172822016144),(1335,9187559539074112348340),(1341,3691331610),(1342,4362567736),(1347,8486430102296889712670),(1349,1040449723772100767),(1350,62129588265008),(1351,13577884615421100621854),(1358,532528),(1360,1121523315305357481),(1363,132502560956561),(1379,113812742193240),(1381,532536),(1388,9529860139),(1389,9187527987483609186358),(1390,1396207697397170198),(1393,75264229273503114548084790),(1399,100616656527502),(1403,1121528813870317752),(1415,594245071879327059109264850984),(1424,113260167405646),(1425,131951865233501),(1427,1035911484024758359),(1433,990907380299702411),(1434,869281600037437464),(1440,1080981568514555993),(1441,1080949682140225564),(1442,1080972771884908625),(1443,963856092365529116),(1444,1080949682140323921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2393485 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f653e827704d1 0xe5c1b8804104b9 0x126c2b741f388f2 0xddc28b4217893a) (w 0xbaa110c0e309f2 0x1ac0a1425d8412 0x50e08f813503aa 0x18a12ec27f04b9)) (q (w 0xa7411b406380d6 0x264c25e8562846f 0x996167884113c2 0x264c0ff827703cd) (w 0x9a62d985df132a 0x51425d426b8022 0x9f624887ec828b 0xa1623085430265))) (q (q (w 0xbf2145c4bd0125 0x17e4231821f03c6 0x108426e41e38d46 0xa7622f84510fba) (w 0xb061ec84391211 0xb040f1808d02cd 0x78e21e830a811b 0x23600881390119)) (q (w 0x12bc049801b0091 0x15c0058815097a 0x1ed43ee83a9075a 0x64c0ce83690842) (w 0x4744be882d083a 0x16940a080c9023e 0x18dc3e9858d0732 0x87c17a400b8d0e)))) (q (q (q (w 0x6cc18f401b867a 0x123c54e8993060e 0x1a8434a868f0093 0xa64019801b0d4a) (w 0x191c005805f0602 0x177c31287e501ea 0xa7419c808d0b66 0xff409c839909ca)) (q (w 0x6a40f182c100fe 0x10840c0400b8022 0x16cc33a85df0fba 0x22e3b8808a80af) (w 0x1efc1af8193081d 0x22c18d818903e6 0x45c09a805708be 0x50406480d901ba))) (q (q (w 0x16cc312820f0b4a 0x10643e9860d0b1a 0x3f2045c6870c6e 0x1dc4167834f0276) (w 0x23634386370832 0x104c06cc2dd04bd 0xc6c4018987016e 0x1ac0348057011a)) (q (w 0x1f4c30e860d0116 0xd5c34386370832 0x2e0d480110016 0x1e044d784cf0441) (w 0x13436089fb0866 0x10841f482090406 0x1e0c16381870e0e 0xff42a687710e26))))) (q (q (q (q (w 0x16cc32886250bbe 0x10844ae87be80af 0x189438387dd0f0e 0x91c587408b8b66) (w 0xc1c2998317036a 0x24c54e899308c2 0x177c3c3848f0f7e 0x24e34386630b66)) (q (w 0x22c04983af00b9 0x230c4be83d10326 0xff410785a50192 0x1761cc87d30c1a) (w 0xb3c22d824f01f9 0x177c383871b0ef2 0x22e2d986750c4a 0x6cc106824f0b7d))) (q (q (w 0x2a744c9830701fa 0x1c6c3c3848f059e 0x8e2049c5b30bbe 0x27ec2198a9d135e) (w 0x13413287170d86 0xebc47581830842 0x19442ef80f50126 0x174035808b0b66)) (q (w 0x15c3f2864707fa 0x13600881a90016 0x1f4c306850f0b49 0x1763c1808d00af) (w 0x37409a877901b1 0x83c2d2814100ae 0x36202bc7d30b1a 0x2dc16781c1042e)))) (q (q (q (w 0x261c02b806b00d2 0x16cc33a86250636 0x106402e87d30c3a 0x1341ab86870c6e) (w 0x27a005c1a90016 0x2a744c9848f060e 0x1d64272875f0d72 0x16342d985df0e12)) (q (w 0x191c3ae850d0fa6 0x9ca026c0110fca 0x2ec0648643120a 0x18dc3e9858d0b4a) (w 0x93c21540578d0e 0x47c02b810d088a 0x123c07e82770a0e 0x1d7c1678a9d1326))) (q (q (w 0x18dc2d985df0e12 0x1341ab850d0d0e 0x1363ae80110a9a 0x8ac15c883b04dd) (w 0x32446183d10a72 0x1f4c2c685a50282 0x1b202bc6870cc6 0xb3c52c80fd023a)) (q (w 0x1d7c2478057021a 0x1d741cc870b006a 0x1341fe87610e12 0x13041dc834a80af) (w 0x8e401782dd0632 0x2964339820908ca 0x93c09a8593153a 0x16940a080dd01a2)))))) (q (q (q (q (q (w 0x1a1c38487590eba 0xbe3b087d30b1a 0x1b4149810d0b79 0x80c08f811d0276) (w 0x2a7452c867301fa 0x1c243ac802f059e 0x18743ae85b30c4a 0x1d842d7858f0fa6)) (q (w 0x2c02b8357009a 0x32c3f5400b8352 0x1c16782770a76 0x1e0108af71232) (w 0x88c571823f0b81 0x8c454e83070a0e 0x1cc456586970a92 0x1cbc39586ff0042))) (q (q (w 0xbe34386370a1a 0x6cc026c2790b81 0x2a744c9848f060e 0x1a8c35086950d4a) (w 0xb6202bc5b30bbe 0x75c026405d8eea 0x264c30482170366 0x17406982cf153a)) (q (w 0x15c10f82fd09ea 0x177c286802f0466 0xb0407a85b30cea 0x14ec2d1402f83c6) (w 0x264c29a86b904ee 0x1c9c24782330492 0x177c017875f0eba 0xbe34386630b66)))) (q (q (q (w 0x37c1678217069d 0x2da026c5b30cea 0x261c06e81350362 0xc6c0e0834f05ba) (w 0x134397872b012a 0x16cc31281390832 0x18dc3e9861d0b1a 0x64c06640578d0e)) (q (w 0xa2454e860900be 0x15c3938233131e 0x171c323802f06ae 0x1f4c34387e50b1a) (w 0xbe005801104d6 0x15e105859d030d 0x16cc16181870ef1 0x18e41e8890a8117))) (q (q (w 0x754061408d9212 0x56407f409385b6 0x1fc1ec841b06fe 0x24f42b74095831a) (w 0x194c2f488231326 0x8c425e89390cba 0x25418684f7059e 0x25340d387310172)) (q (w 0x28d402b86970922 0x1c9c37f80210e66 0x2c253802f0a9a 0x4aa02bc1390022) (w 0x9fc13c81d7023a 0x264c30487290212 0x1c6c3bc808b059e 0x16bc2c785b30bbe))))) (q (q (q (q (w 0x8cc3e9858d00c6 0x177c132805c8117 0x1c5a04ac3af0b66 0x27e0b781731132) (w 0x25647584210129 0x15c253854d0116 0x992045c011005e 0x1ae413c84410266)) (q (w 0x19cc54e899308c2 0x1c243b0824905b2 0x16cc2ef808b0eb2 0x15e008802f00ae) (w 0x28d41a781c105f1 0x1c9c39586ff00ea 0x1f4c30685b30c4a 0xa240b6804c8117))) (q (q (w 0x1b2026c6870b8e 0x4741678a49002a 0x13438487610512 0x22c4c7862d0072) (w 0x1f4c343858d0b8e 0xbc005805706ae 0x28d41328730809b 0x16cc2ef80210e66)) (q (w 0x9e40eb827480af 0x264c304872904fe 0x1c6c3bc82c3059e 0x163403185b30bbe) (w 0xb62036c2330fa6 0x22e2d985df04ca 0x1b602b809500d9 0x93204ac2d70475)))) (q (q (q (w 0x30e3398a9d04ba 0x1d64384876105b2 0x177c02b806d0eba 0xbc02685b30ca2) (w 0x9b2017c00b0022 0x1aca026c1af02da 0x254434b405782be 0xea451a83b109a6)) (q (w 0x582036c01f0e4e 0x86c0e782b30d42 0x17c05781f90b76 0x5bc0e481d90076) (w 0x35c53d87290282 0x19d4334862501b6 0x171c3e9858d0b66 0x150405f403b8d0e))) (q (q (w 0xe54127849d075a 0xf4418982250a6e 0x1f4c306841b083a 0x1aba057c6870cc6) (w 0x8e205fc6cb02b6 0xbec1d680bf026a 0x2bc21087b50fba 0xec09d8119041e)) (q (w 0x33c06d80c9094e 0x16cc33480f50466 0x8a201dc0df06ae 0x2be20d841d07b2) (w 0x5b40fd80f10aa1 0x1ac08e82630326 0x1ff42e3805f00ce 0x129c11986870b4a))))))) (q (q (q (q (q (q (w 0x56c2d4403b8076 0x1ae42d7858f0466 0x19e01d8139019e 0x474143801504d9) (w 0x1ff43f382630072 0x1a1c2e380670b4a 0xec3b187090466 0xfb420d403b894e)) (q (w 0x19e15784410b46 0x1ae0ae815b0d1d 0x1af435780370d55 0x106c038809c806f) (w 0xdc15784410b46 0x212c24881a700d6 0xd5c07a82331302 0xec06480df019e))) (q (q (w 0x4740268262806f 0x1a4026c233111a 0x18c01b85a50ffa 0x171c3e9858d094e) (w 0x19c35c40378d0e 0x32406f80cf06ae 0x5402640638466 0x1ff413180398072)) (q (w 0xdc11980630b4a 0x129c34385c70cc6 0x57436740378076 0x3d434b801f0bae) (w 0xee00f87350e4e 0x20841ac850d0481 0x129c01d835705be 0x16cc31288f30cd2)))) (q (q (q (w 0xdc00f87350e4e 0x86c2ce86968077 0x12cc49c8a290ca2 0x1cc411884bd15b6) (w 0xf7c38084a7003e 0x2bc20e841b061a 0x1b400f872712c6 0x40c40180e280c7)) (q (w 0x183421184250806 0xd5c3e987b30f6a 0x1cac39380c900c6 0xec03680210dfe) (w 0x11da033c037003e 0x4da035c11908d2 0x29c094837f0706 0x42c0c6802b0e02))) (q (q (w 0x253403586cf03d2 0x1b409c8491004e 0x18c00f80211542 0xdc00f803b0042) (w 0x15c34b402780ce 0xd5c06288a70852 0xdc3938067004e 0x5ec1884027803e)) (q (w 0xaac01888a10cfa 0x9c06480df06ae 0x169402f8ac68057 0xc41198266806f) (w 0x90a015c02b004e 0xee25383e10872 0x5940af80610d2d 0xffc29d8553068e))))) (q (q (q (q (w 0x1fc20283dd017a 0x1c041b383130656 0x17c43283a3074a 0x7c01086ff0e56) (w 0x1b3a02bc3a90062 0xddc02b893b02b6 0x20842c4835908be 0x189409c80dd0d62)) (q (w 0x18742c685b30cd2 0x841f083570fa6 0xac00f8735004e 0x23dc189803680af) (w 0xd5c02b8821006f 0xac013802107c2 0x12cc5a24057803e 0x2b6c0af8a0d0172))) (q (q (w 0x17c00f8031094e 0x2bdc0ad86cf1276 0x4e435882af1322 0x15c01387d30b1a) (w 0x15e00f802b0042 0x56c3598429006d 0x163402b87e30d9e 0x841f083570fa6)) (q (w 0x9e013801f0056 0xf92015c4910355 0xf44048403786e6 0xd7c29c88b900af) (w 0x71446d82bd0576 0x2408b872f0a92 0x198c2d986750e66 0x9c3f286470d0e)))) (q (q (q (w 0x282c5044063803e 0x5741724067874e 0x7241af80670562 0x242a481c511b6) (w 0x191c00f87330e5e 0x50402f80270fca 0x18e3e9858d00c6 0x2154033c15b0d81)) (q (w 0x1b6013813900d7 0x14e429a83e707ad 0x185c036848f00e3 0x37c06d80cf026a) (w 0x8cc08e86870cc6 0x72c130406d813e 0x123c29a8a5709f6 0x98c00a80b5009a))) (q (q (w 0x27c03685a5111a 0x47c34386630b8e 0x2036c233023a 0xf9c1eb8613080e) (w 0x14e429a83050a76 0x1c6c344848f060e 0x171c119806d0f06 0x191c34386630c6e)) (q (w 0x47408f80270fca 0x23f2036c0630012 0x184c038848f00ce 0x29ec0b781cd0002) (w 0x1a1c33187290466 0x1ff406b80db019e 0x1634004806d0c5a 0x601380630fa6)))))) (q (q (q (q (q (w 0x1aa031c37506c5 0x4d430b8071091e 0x37c06d80cf017e 0x46411980270272) (w 0x139c1314067823a 0x171c331806704ce 0x19e119821d0d0e 0x7e2035c0010012)) (q (w 0x16340a0805f089a 0x874119806b03de 0x50c128406b8002 0x1c9c158820f06ba) (w 0x163434b86ff0e56 0x18c2ae406d8fa6 0x185c03882bd04c2 0x198c06881d50c0a))) (q (q (w 0x18e08e811f0d0e 0x72401684cb0ab9 0x17c0fc81fb030a 0xe3401880630b4a) (w 0x1b3c0ad86b300da 0x1bfc397821d0232 0x18e013801f0a92 0xdd41a184030b89)) (q (w 0x1efc47087b507c6 0xea418482610aba 0x7ec29481c90326 0x17c00982b103f2) (w 0x18c3fe8141125e 0x1f4c343858d0c6e 0x1cbc39585490d2e 0x24013801f00d6)))) (q (q (q (w 0x2802009c001043a 0x16340a0805f089a 0x874119806703de 0x283c1628a0080c7) (w 0x574367893b00be 0x18c39787d30b1a 0x9e10e8027003e 0x18e1e3807b0a51)) (q (w 0x2400080270025 0x50402081068003 0x10840f0401380d2 0x21ec59a86c8804f) (w 0x10637e887d0bae 0x1fec3ee83590489 0x60c1e640678fa6 0x108c1d787070636))) (q (q (w 0x13ac30a4069884a 0x162035c5ff0e16 0xf843ce405987be 0x11a44f5406d8842) (w 0xb4413d807880e3 0x6d410282390b0a 0x280c3eb834903fe 0x574349817704aa)) (q (w 0x212435680710d92 0x163c32886750f72 0x16bc2d987fb0b9a 0x1bcc37286fb0fa6) (w 0x13dc03840798002 0xaa4386861500e3 0x2d243ee40918062 0x19d404884210f6a))))) (q (q (q (q (w 0x108438640918b66 0x1437085ff11d2 0x23a2048c0310122 0x16ac5a180711682) (w 0x242d986750122 0x1e40a8815702aa 0x27627580a48123 0x123c25e8a5d0119)) (q (w 0x198c51f86dd1082 0x2742d584210d0e 0x1ecc59087b51646 0x159425e8840811b) (w 0x204c064888d04ee 0x2344b9806b025e 0x2c84591809d0552 0x1ecc3da84210b56))) (q (q (w 0x55c442815102aa 0x1f4c306800900f2 0x1ae04885af0b9a 0xb5447489830ae1) (w 0x1e62d9867508d2 0x1ab437e863d0431 0x24604480c0811b 0x23fc0e4856704c1)) (q (w 0x14d410e8041145e 0x1bdc00f88470466 0x16cc33485af0b1e 0x1ac00486870cc6) (w 0x87441340418002 0x8740448528813b 0xf0c27140a5803e 0x87404480a90096)))) (q (q (q (w 0x16ac21c841c814f 0xea418488d3005a 0x24404e80a50032 0x29c0a88155043a) (w 0x1040a8815500d6 0x1a4c1d880508033 0x1b52016c15f02b6 0x146348889706ba)) (q (w 0x14602884691175 0x123c0f182f70a71 0x24621086dd168e 0x8cc2d7858f0d05) (w 0x7c02588fe813b 0x242025c1c9043a 0x198c0148233013a 0x1fec028804b0d0e))) (q (q (w 0x5540ab81510fa6 0x2403580190082 0x1ab431e80c68013 0x272200cc22702be) (w 0x56c046404180da 0x1bf403384690d92 0x2401580010012 0xd74349404b80d6)) (q (w 0x6637e80190c7a 0x8cc3e281ed03c9 0x173400c80678922 0x12c37785af005a) (w 0x6603580090002 0x1043da83a90149 0x5540358009094e 0x24035802b0032)))))))) (q (q (q (q (q (q (q (w 0x1f4c3fd80508057 0x16bc2e68066805b 0x24035802b005a 0x640a8815702aa) (w 0x12340de85548013 0xbfa00cc2330a7a 0x211c119888d0192 0x198c31b85af0b9a)) (q (w 0x1c34354402b8d0e 0x1084214813d0552 0x544367803111d2 0x437481550d66) (w 0x1b3a016c01f0012 0x1c9c1d88151147e 0x1ba40ab8697005a 0x600f80090002))) (q (q (w 0x1f7410083bb0479 0x14d2004ca9d0f6a 0x9d200fc49d092e 0xa24316801502da) (w 0x87c0314015931e 0xc2c160807e805b 0x2143754041821e 0x1bf421382ac8097)) (q (w 0x6b40b682ee80a3 0x1c6424682cb0592 0x7c2d785cd14fa 0x18e11986870cc6) (w 0x3b2033c12d1049 0x18342d787d10026 0x12fc015406b8fa6 0xab437d813d0842)))) (q (q (q (w 0x1bf437b814700a2 0xae12d80010022 0xd54011810f082d 0x3a011c0870662) (w 0x17e42ff816b0186 0x16cc32885df1002 0x1462208058801f 0x2a7451c80950d81)) (q (w 0x17412e84f7027e 0x7c2d986510bbe 0x27c34386630466 0x12c067826680b3) (w 0x2b402880590d6a 0x8c119801f001e 0xac34386630002 0x196c11e400f8062))) (q (q (w 0x19cc2a183070047 0x1bdc42389c70f72 0x150c0d7857e80a3 0x18b41448925049e) (w 0x1d0c0dc84d7060e 0x1f4412d87030096 0x1f9432385af0b9a 0x1a1c3318233003e)) (q (w 0x8b4247830680b3 0x263c316811f009a 0x16bc2e687d101be 0x8cc00f87e50c8e) (w 0x144026c6870cc6 0x19442ef809f04ba 0x7c3f286470b66 0x17434386630466))))) (q (q (q (q (w 0x182415b804c80a3 0x14438d86fb153a 0x16cc2ef805900ba 0x13611985af0b9a) (w 0x98c0cb82670ded 0x4f4119804d01c2 0x96c0008031001e 0x1c1a007c5af0b9a)) (q (w 0x1d0c27b806b0476 0x1d043a287390dd6 0x16cc32886250e06 0x146000802e809b) (w 0x1f2c47584210115 0x13402886fb0dde 0x40078233003e 0x3e01586870cc6))) (q (q (w 0x7f2015c19f0f09 0x1360008117024e 0x209450680c915b9 0x15a02cc0890062) (w 0x236c383853906be 0x1d1439c87430372 0x1a1c33185b30c4a 0xc0a02bc7e50c8e)) (q (w 0x1a24088802b0032 0x16cc334825b0002 0x1a1c33185af0b9a 0x150c01140198466) (w 0x14d418384f70ce6 0x1f943238651091e 0x1a1c3318233003e 0x8e2d985df04ba)))) (q (q (q (w 0x24e4015c203036d 0xb1c3ae818704f2 0x194404f802300c6 0x8e2a6805d0b66) (w 0x39c173834500c9 0xf9c0518b0f0b82 0x9e413f857f0b0a 0x14e429a80f70e52)) (q (w 0xb3c4c981dd0382 0x1e0c54e8761091e 0x177c00c80230e36 0x1f4c30685b30c4a) (w 0x198c00f87e50c8e 0x16402b805d0d0e 0x3c02685af0b9a 0x21f2007c0010466))) (q (q (w 0x85200cc0010022 0x29643514023859e 0x2640128728809b 0x16bc2c785b30bbe) (w 0x1ec33840258466 0x15e1f0803b0842 0x37c4c780390c59 0x53437140398512)) (q (w 0x944478147059a 0xa0c12d8001002e 0x1a3a00bc4a700c6 0x1084362807b0fae) (w 0x25341f083210076 0x1661a482388077 0x2884383801301da 0x189402b873911de)))))) (q (q (q (q (q (w 0x16bc3e885b30ca2 0x1d1438187d30c1a 0x4401c813d129a 0x1d143a186eb09ee) (w 0x129c248825b0002 0x16bc2e687d1001e 0x1a1c3318233003e 0x2a3c0158a2080af)) (q (w 0x1b9437d86ef153a 0x189400784a700a2 0x9e414185b30ca2 0xf2c29d89228057) (w 0xb3c27b807b0ade 0xe401186ad0df6 0x4015803b027a 0x18942ef849104b6))) (q (q (w 0x17343e885b30cea 0xa0413b805d0b5e 0x15c00b84a700c6 0x112435a4023801e) (w 0x12c36883b7029a 0x3e43a1813d00e2 0xae09c825b0e8a 0x58c04d84eb0241)) (q (w 0x5f40fc82110b2e 0x82c0e4811703ea 0x1ca408481ff0406 0x27c1678a9d0c12) (w 0x7c09c85af0b1e 0x9e434386630466 0x2b6201cc06304fe 0x17fc54e860900fa)))) (q (q (q (w 0x69c0758039000a 0xe624884a70466 0x17c0b1850f04c5 0x7240fa81f90326) (w 0x2a7430481ff0416 0x1f4c30685af0b9a 0x1f42ff403b8466 0x7fc0e488d103f2)) (q (w 0xec0028a9d0c12 0x40158039027a 0x1894007849104b6 0x8cc01185b30cea) (w 0x22431d8824801f 0x281419983d48047 0x8a015c0890062 0x123444681930192))) (q (q (w 0x1d1c29e83528047 0xe416780248073 0x9600080110466 0x16bc3e88061007d) (w 0x4f41e486b48073 0x223449280c9019e 0xf5a01dc23304b6 0x33c2f887fd023a)) (q (w 0x141c14b801502fa 0xc1c29c83d10076 0x6e437585410a86 0x1c0c3a183530e82) (w 0x18dc2d785cd0fa2 0x7c2a687e50c8e 0x5634386630466 0x7fc0e48a2f11fd))))) (q (q (q (q (w 0x5401dca9d0c12 0x4aa00ac23304b6 0x65c0ca80a101ee 0x8c246888d0e72) (w 0x43a183070e06 0x42405180b48047 0x1c0c119825b03be 0xde4128403f8002)) (q (w 0xfc2b487dd0912 0x161431f84d1032e 0x141c14b817d0b4e 0x150c18385390046) (w 0x1d0c1a987410372 0x16cc312850d0e06 0x18dc2d7858f0b9a 0x7c2a687e50c8e))) (q (q (w 0x5434386630466 0xec000800f004a 0x94007825b0466 0x7e10985ac802b) (w 0x8e18486e70209 0x1ce41d8814f0d31 0x4041ac808502fe 0x963a385b30c4a)) (q (w 0x5437580f9027a 0x5c12d80010022 0xe8439c4017802a 0xea41d8892d136a) (w 0x87c0f887b50d32 0x257c0f3842107ee 0x64c246827715ee 0x173426984910f8a)))) (q (q (q (w 0x3c00a80170b5e 0x5400782690002 0x92c37e400f802e 0x4008800f0dd2) (w 0xc4c0e18a12802b 0x12fc2558697003a 0x1cc42a4831d0782 0x1cac39987350e5e)) (q (w 0x16cc00780010e46 0x1f9432386870c6e 0x115c02a4017802a 0xac4f34017802e) (w 0x1ccc39a86e900a6 0x12440cd81bf0e46 0x5c0008011001e 0x19cc2838094802f))) (q (q (w 0xee56584f7153a 0x16cc34386510c6e 0x1ccc39787310a92 0x439186ff0e56) (w 0x28c41d1403f801e 0xa84210810f06ce 0x5c22b80310702 0x9c4e0404b807e)) (q (w 0x45c41683df0542 0x2042d281410192 0x1f4422b804b00be 0x1d0a013c03f0b5e) (w 0x62c537404b8b3e 0x7fc13b81f903a6 0x16cc2ef8a9d1326 0x401882570096))))))) (q (q (q (q (q (q (w 0xd7c3f2864708ae 0x5c01f84570af2 0x11945014053804e 0x12e025869906c6) (w 0x8ea02bc1db1539 0x13dc1678673042e 0x1814025804d00ae 0x1944312809f0176)) (q (w 0x1f9432385b30cea 0x16bc3e88141023e 0x17c03d808104ae 0x4013835700a6) (w 0x9e01f8457071a 0x1bcc37c88470075 0x1bec37b86eb0dca 0x1a1c3288637004e))) (q (q (w 0xe02013c0010b66 0x2240188a5500ce 0xfc22b80270077 0x99414289e0804f) (w 0x177c1678a9d0ce6 0x1cac37f87310b66 0x439180210e66 0x63a00bc017001e)) (q (w 0x7ec0e8829f012e 0xfe0d2883d141a 0xfc040891d0155 0x9c00b84570086) (w 0xd8c1178328802f 0x98427982bf09fa 0x72447f4027860e 0x6cc0ff8a2f004e)))) (q (q (q (w 0x163c3238995059e 0x1f9401c85df1596 0x1c8c2a485b30b5e 0x1cbc398872b0dfe) (w 0x1a5c0008011001e 0x3c00b838d005a 0x1d940a686ce804f 0x43918acb0bae)) (q (w 0x3c39a80270dd2 0x15940c9828a805b 0x2b2c0188277141a 0x43918021005a) (w 0x1ba4044872f0e62 0x274a013c00f004e 0xf84410802b0eca 0x4437487350042))) (q (q (w 0x400b8723000e 0x9e2488027001e 0x78c08783db00fd 0x71c05e81148057) (w 0xa6c07289dd0a96 0x59c15381f7134a 0xcec1d283c7005b 0xe041e180010056)) (q (w 0x115c00b80150062 0xefc405402b804e 0x16c2015c0170056 0xc422b808f02ea) (w 0xb201cc05f004e 0x8dc006402d8002 0xc341df8023003e 0xac03d8039005a))))) (q (q (q (q (w 0x5c00a82a508ae 0x115c01d400d804e 0x1c52006c00d004e 0x6405582cf04ee) (w 0x12f422b80430062 0x3401384910fda 0x5600080110dfa 0x7e51485210c9d)) (q (w 0x7c50680890029 0x12443f6858712c2 0x9c00681a5002e 0x5424887c4802b) (w 0x9c00681a5002e 0x560a986b2801b 0x4391802f0dd1 0x8e200bc00d001e))) (q (q (w 0x13dc32d81310126 0x18dc1be83e90026 0x1634306861d0c8e 0x19443f286870f66) (w 0x16cc3e987b50c4a 0x1c0c02187410372 0x1d0c39c87450e7a 0x442a6800d076e)) (q (w 0x4e00b80010dd6 0x23ac0c882d700b1 0x8241d786f30dca 0xb3c3db86cd0df6) (w 0x1bbc1d786f90f72 0x34009800b0df6 0x204a005c0170002 0x1ce41cc80fb0546)))) (q (q (q (w 0x1c8c3e9860d001a 0x662009c001001e 0x151425585b9021a 0xd5c0b882dd05e6) (w 0x1d0c0dc837d0026 0x183431b86470842 0x1a1c3f288eb0f66 0xedc02187410fa6)) (q (w 0x1cf43a287390e46 0x2c006800f0002 0x10d400a86968027 0x1cd42d98075063a) (w 0x2c006800f0e66 0x11412940158026 0x68c0418a0c802f 0x120c02a80038006))) (q (q (w 0x5400b800d0922 0x177c13240158016 0x1cc401080150b66 0x4c399800d146a) (w 0x5345904017801e 0x534593401f943e 0x7c51f80690dba 0x194431287b50f66)) (q (w 0x8e3e9860d0b66 0x2214339814f1641 0x9e005800d075e 0x3ec1fe88950421) (w 0x34461838b0057 0x2c016c0fb0732 0x156c20d402f802e 0x69454587ed028a)))))) (q (q (q (q (q (w 0x5c00580fb005e 0x1eca00ac491002a 0x9c00687b5003e 0x7e00a800b0026) (w 0x2a3411c820905ad 0x1c1c0c184250046 0x7c1d7841911d6 0x1a1c31286510c6e)) (q (w 0x541ab84830b66 0x4c005800d0922 0x6940154013802e 0x341cc80fb12fa) (w 0x3a45a08a4c802b 0x1efc0c9897d0192 0x1d843c182e30f0e 0x1400a8357001a))) (q (q (w 0x7e00580170026 0x5400f84910905 0x3400b8013000a 0x146403940058016) (w 0x1bac1488aca8017 0x4e000801102b2 0x3c37483270079 0x5e00080110dfa)) (q (w 0x177c00b82911325 0x400886eb0b66 0x3407780b0802f 0xec40d0800f0dd2) (w 0x1a4c00686ef0dfa 0x5c00080110026 0x7fc53380b0803f 0x4375800d05d6)))) (q (q (q (w 0x174c00786e9034a 0x4c375801f0522 0x4e0008011002e 0x38a005c00b0079) (w 0x11b42358505052a 0x143400c8a4f0ade 0x1ef43f288230dee 0x161434387a70aea)) (q (w 0x1ba400586930402 0xa343408005001e 0x29f414786f30dca 0x4437e86eb059a) (w 0xb340dd400b8002 0x4c364800b0dd6 0x3c00080110dd2 0x64c48a8a2a8017))) (q (q (w 0x10842b284bd095e 0x5c42ba87bd04be 0x1d0415384e506ae 0x1c0c39e87390e46) (w 0x46006800f0002 0x44009c00d00a1 0x1bc00d40118016 0x1a64400830d0066)) (q (w 0x3d41fe804103c6 0x1ce400882a504e2 0x43918005001a 0x97a00bc00b001e) (w 0x1c0c00b83570852 0x4435a87390e7a 0x4c0008741001a 0xc1c283831e8023))))) (q (q (q (q (w 0x1b9437c88471326 0x16cc31285df0de6 0x1f9432385750f7a 0x3437780010dd6) (w 0x1ba427286ad0dee 0x5e008800b001e 0x64c25e8a3b0a49 0x1be442387bf0956)) (q (w 0x43758a9d03fe 0x2a1c00285750f7a 0x5c1ab86f7001a 0x10c39140118022) (w 0x4400bc00f0002 0x3c00340138026 0x134c13e8017000a 0x9a40024007800a))) (q (q (w 0x4375800b0022 0x10d406a400b8026 0x439a87650d66 0x18aa008c005001e) (w 0x28742d086bb0946 0x87c0fd81a315de 0x44005800500ee 0x140058153043e)) (q (w 0x27a417488128023 0x182c2c487b506ae 0x8434b85750762 0x3400787270e6a) (w 0xea418a88be8027 0x5344e487b5004a 0x1894002800108e6 0xb41ab800d0b66)))) (q (q (q (w 0x4600580110026 0x69436787650c89 0x1dc0a98a0f029e 0x3c00b800b0002) (w 0x10c412c4013800a 0x80423289f708c2 0x1ed43d985e9040e 0x1a5c1d885af153a)) (q (w 0x1bfc39587270e6a 0xad200cc00d001e 0x2a2c0f582a90226 0x23c424180fb002a) (w 0x400980190922 0x4400b800b001a 0x8d43044011800a 0x7241be80e3016e))) (q (q (w 0xd450485490e62 0x204c07987010fee 0x1acc224843306ae 0x1ecc03283e9029a) (w 0x53c34b83b10f6a 0x1bfc00087230246 0x8400687270e56 0x3c2d986250e5e)) (q (w 0x4e2ba864b0c16 0x11241ab81271101 0x1acc0a786970762 0x16cc3128013029a) (w 0x1c006800f0e4e 0x1ad422586988027 0x5e00680010e72 0x1ae434784750d81))))))))) (q (q (q (q (w 0x264c0d980088033 0x1d640b189fb153a 0x16cc2ef800d0e12 0x1a8c02486a48013) (w 0x2420c835d0d42 0x52c02f80190852 0x177c003800d0d76 0x15d432587bd0c16)) (q (w 0x2c2d98625002e 0x123c0a440098022 0x1b0c00c8a9d0636 0xd5c00686b90d82) (w 0x13c4c481f88033 0x102422f83d11666 0x1f4c30e84290fba 0x6409280c900fa))) (q (q (w 0x182c3de80170012 0xd5c2d985750c4a 0x5340038127005a 0x2c0a780110026) (w 0x7418b80368013 0x14cc25584f30302 0x46c2a48731095a 0x12f41bd81c9113e)) (q (w 0x198c2b085650a76 0x177c33a87bd0c96 0x15d434381ff04ee 0x1cbc3408a7d0b66) (w 0x843678007059a 0x1c8c37f872b0e4e 0x3e006800f0002 0x5e436e805b0dbd)))) (q (q (q (w 0xa441780790842 0x54c001800d143a 0xa9c074850304e6 0x3c17085750f7a) (w 0x4e008800b0012 0x5446180b302d1 0xc006800101f6 0x1b1c13b80788007)) (q (w 0x600686d50002 0x2a9c10f80470a4d 0x342d584430752 0xc0008357000a) (w 0x440058009001e 0x880070026 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h48 h55 h57 h59 h61 h62 h80 h87 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have good : Claims4 f s2393485 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1196,Z2170,Z3661⟩,⟨(R u87 Z342 87),Z1400,(R u48 Z2440 48),Z3880⟩,⟨Z560,(R u34 (R u1 Z1669 1) 34),(R u62 Z2767 62),Z3984⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3325,(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),Z1223,Z2223,Z3726⟩,⟨(R u1 Z421 1),Z1426,(R u98 (R u82 Z2583 82) 98),Z3910⟩,⟨(R Z640 u45 45),Z1766,Z2904,Z4014⟩,⟨Z952,(R (R Z2005 u111 111) u119 119),Z3463,Z952⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1290 18),Z2259,Z3799⟩,⟨Z492,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2653,Z3934⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1801 34),(R u62 (R u57 Z2971 57) 62),Z4073⟩,⟨(R u82 Z1007 82),Z2041,Z3546,(R u82 Z1007 82)⟩⟩,⟨⟨Z302,(R (R Z1366 u31 31) u59 59),(R u62 (R u48 Z2341 48) 62),Z3835⟩,⟨Z532,(R (R Z1549 u93 93) u126 126),Z2696,Z3957⟩,⟨(R (R u80 Z825 80) u112 112),Z1868,(R (R Z3120 u123 123) u128 128),Z4110⟩,⟨(R u82 Z1107 82),(R (R Z2114 u97 97) u121 121),Z3615,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1200,(R Z2193 u59 59),Z3683⟩,⟨(R u87 Z346 87),Z1404,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3884⟩,⟨Z564,(R u98 Z1736 98),(R (R Z2801 u117 117) u126 126),Z3993⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3333,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1234,(R u48 Z2230 48),Z3760⟩,⟨(R u65 Z440 65),Z1432,Z2598,Z3916⟩,⟨(R u109 Z651 109),Z1777,(R (R Z2910 u119 119) u128 128),Z4039⟩,⟨Z963,Z2011,Z3489,Z963⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),(R Z2271 u112 112),Z3805⟩,⟨Z512,(R u29 Z1501 29),Z2664,Z3940⟩,⟨(R u80 Z755 80),(R u34 Z1813 34),Z3007,Z4079⟩,⟨Z1023,Z2053,Z3577,Z1023⟩⟩,⟨⟨Z315,Z1381,(R u62 (R u48 Z2345 48) 62),Z3858⟩,⟨Z544,Z1617,Z2710,Z3964⟩,⟨(R (R u80 Z829 80) u112 112),(R u109 Z1887 109),(R u62 Z3196 62),Z4118⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),Z3619,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,(R u87 Z1211 87),Z2200,Z3697⟩,⟨(R u80 Z388 80),Z1413,Z2511,Z3896⟩,⟨(R u80 Z598 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2872,Z4002⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1979 u55 55),Z3341,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u29 Z1247 29),(R u48 Z2240 48),Z3773⟩,⟨(R u65 Z449 65),Z1441,(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨(R Z694 u16 16),Z1790,(R u57 Z2922 57),(R Z4045 u117 117)⟩,⟨(R u18 Z974 18),(R u48 Z2020 48),Z3496,(R u18 Z974 18)⟩⟩,⟨⟨Z244,(R u82 Z1325 82),(R u125 (R u109 Z2308 109) 125),Z3826⟩,⟨Z519,(R u62 (R u29 Z1507 29) 62),Z2673,Z3946⟩,⟨(R u80 Z806 80),(R u98 Z1828 98),Z3091,(R Z4093 u117 117)⟩,⟨(R u87 Z1052 87),Z2064,Z3586,(R u87 Z1052 87)⟩⟩,⟨⟨Z330,(R Z1391 u123 123),(R u109 Z2364 109),Z3866⟩,⟨Z550,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3970⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4141⟩,⟨(R u87 Z1161 87),(R u98 Z2151 98),Z3635,(R u87 Z1161 87)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u87 Z1215 87),(R Z2218 u111 111),Z3716⟩,⟨Z402,Z1421,(R u34 (R u18 Z2557 18) 34),Z3903⟩,⟨(R u29 Z621 29),Z1754,(R (R Z2881 u55 55) u64 64),(R Z4008 u117 117)⟩,⟨(R Z938 u23 23),Z1985,Z3456,(R Z938 u23 23)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1283 u93 93) u121 121),Z2252,Z3789⟩,⟨Z478,(R u29 Z1453 29),(R Z2643 u119 119),Z3928⟩,⟨Z724,(R Z1795 u97 97),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4067⟩,⟨(R u82 Z997 82),(R u48 Z2028 48),Z3506,(R u82 Z997 82)⟩⟩,⟨⟨Z288,Z1337,(R u125 (R u109 Z2321 109) 125),Z3830⟩,⟨Z525,(R u62 Z1515 62),Z2681,Z3953⟩,⟨(R u80 Z814 80),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4106⟩,⟨(R u18 Z1081 18),(R u109 Z2091 109),Z3595,(R u18 Z1081 18)⟩⟩,⟨⟨Z335,Z1395,(R u63 Z2399 63),Z3875⟩,⟨Z556,(R (R Z1654 u95 95) u128 128),Z2756,(R Z3976 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z3318,Z4145⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u98 Z2160 98),Z3642,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1197,Z2179,Z3665⟩,⟨(R u87 Z343 87),Z1401,(R u48 Z2446 48),Z3881⟩,⟨Z561,(R u34 Z1719 34),(R u62 Z2768 62),Z3987⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3327,Z4154⟩⟩,⟨⟨(R u65 Z125 65),Z1224,(R u48 Z2224 48),Z3756⟩,⟨(R u1 Z424 1),Z1427,(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨Z645,Z1768,(R (R Z2906 u119 119) u128 128),Z4035⟩,⟨(R u87 Z960 87),(R (R Z2008 u111 111) u119 119),Z3465,(R u87 Z960 87)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),Z2265,Z3800⟩,⟨Z501,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2654,(R Z3935 u117 117)⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1802 34),(R u62 (R u57 Z2972 57) 62),(R Z4074 u117 117)⟩,⟨(R u82 Z1009 82),Z2043,Z3572,(R u82 Z1009 82)⟩⟩,⟨⟨Z305,(R (R Z1367 u31 31) u59 59),(R u48 Z2342 48),Z3837⟩,⟨Z539,(R (R Z1550 u93 93) u126 126),Z2697,Z3959⟩,⟨(R (R u80 Z826 80) u112 112),(R Z1874 u45 45),(R Z3121 u123 123),Z4112⟩,⟨(R u82 Z1109 82),Z2117,Z3616,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1202,(R Z2195 u59 59),Z3684⟩,⟨Z348,Z1406,(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3885⟩,⟨Z565,(R u98 Z1737 98),(R (R Z2804 u117 117) u126 126),Z3994⟩,⟨(R u82 Z910 82),Z1955,Z3335,Z4163⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2233,Z3762⟩,⟨(R u65 Z443 65),Z1437,(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨(R u109 Z653 109),Z1778,(R Z2911 u128 128),Z4042⟩,⟨Z967,(R u48 Z2013 48),Z3491,Z967⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R Z2272 u112 112),Z3806⟩,⟨Z513,(R u29 Z1502 29),Z2665,Z3941⟩,⟨(R (R Z776 u95 95) u111 111),Z1824,(R (R Z3016 u121 121) u126 126),Z4081⟩,⟨(R u29 Z1032 29),Z2056,Z3578,(R u29 Z1032 29)⟩⟩,⟨⟨Z318,(R Z1388 u95 95),(R u62 Z2348 62),Z3860⟩,⟨Z545,(R (R Z1628 u31 31) u64 64),Z2719,Z3966⟩,⟨Z830,(R u109 Z1893 109),(R u62 Z3197 62),(R Z4119 u117 117)⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3620,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u87 Z1212 87),Z2205,Z3703⟩,⟨Z395,Z1415,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3897⟩,⟨(R u80 Z610 80),Z1746,Z2875,Z4005⟩,⟨Z917,(R Z1982 u55 55),Z3351,Z917⟩⟩,⟨⟨(R Z191 u66 66),(R u57 (R u29 Z1248 29) 57),(R u48 Z2241 48),Z3784⟩,⟨(R u65 Z450 65),Z1444,Z2630,Z3923⟩,⟨(R Z695 u16 16),Z1791,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4046⟩,⟨(R u18 Z981 18),Z2021,Z3498,(R u18 Z981 18)⟩⟩,⟨⟨Z247,(R u82 Z1329 82),(R u125 (R u109 Z2310 109) 125),Z3827⟩,⟨Z520,(R u62 (R u29 Z1509 29) 62),Z2678,Z3947⟩,⟨(R u80 Z808 80),(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z4095⟩,⟨(R (R Z1074 u93 93) u117 117),(R u57 Z2067 57),Z3589,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1392 u95 95) u123 123),(R u63 (R u48 Z2388 48) 63),Z3868⟩,⟨Z551,(R u80 Z1644 80),(R (R Z2726 u55 55) u61 61),Z3973⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4142⟩,⟨(R (R u87 Z1176 87) u95 95),(R u98 Z2152 98),Z3637,(R (R u87 Z1176 87) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u87 Z1216 87),(R (R Z2219 u111 111) u123 123),Z3719⟩,⟨Z406,Z1423,(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨(R u29 Z626 29),Z1763,(R (R Z2883 u55 55) u64 64),Z4009⟩,⟨(R Z940 u23 23),Z1988,Z3458,(R Z940 u23 23)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1286 u93 93) u121 121),Z2253,Z3792⟩,⟨Z486,(R u29 Z1455 29),(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨Z735,(R Z1796 u97 97),Z2965,Z4068⟩,⟨(R u82 Z998 82),(R u48 Z2029 48),Z3521,(R u82 Z998 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1341,(R u125 (R u109 Z2322 109) 125),Z3831⟩,⟨Z529,(R u62 Z1516 62),Z2682,Z3954⟩,⟨(R u80 Z815 80),(R u98 Z1840 98),Z3117,Z4107⟩,⟨(R u18 Z1087 18),Z2094,Z3596,(R u18 Z1087 18)⟩⟩,⟨⟨(R u87 Z336 87),Z1397,(R u63 Z2401 63),Z3876⟩,⟨Z557,(R u34 (R u1 Z1663 1) 34),Z2757,Z3977⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z3319,Z4146⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u98 Z2161 98),Z3644,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1198,(R Z2191 u59 59),Z3670⟩,⟨Z344,Z1402,(R (R u48 Z2456 48) u64 64),Z3882⟩,⟨Z562,(R u34 (R Z1729 u2 2) 34),Z2776,Z3988⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3328,Z4156⟩⟩,⟨⟨(R u65 Z126 65),Z1226,(R u48 Z2228 48),Z3758⟩,⟨(R u1 Z426 1),Z1429,(R u98 (R u82 Z2587 82) 98),(R Z3913 u117 117)⟩,⟨Z646,Z1769,(R (R Z2907 u119 119) u128 128),Z4036⟩,⟨(R u87 Z961 87),(R (R Z2009 u111 111) u119 119),Z3467,(R u87 Z961 87)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),Z2269,Z3801⟩,⟨Z504,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2655,Z3936⟩,⟨(R Z750 u31 31),(R u34 Z1810 34),(R u62 Z2977 62),Z4075⟩,⟨(R u82 Z1011 82),Z2044,Z3574,(R u82 Z1011 82)⟩⟩,⟨⟨Z307,Z1369,(R u62 (R u48 Z2343 48) 62),Z3841⟩,⟨Z541,(R (R Z1551 u93 93) u126 126),Z2699,Z3961⟩,⟨(R (R u80 Z827 80) u112 112),(R Z1877 u45 45),(R (R Z3122 u123 123) u128 128),Z4116⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3617,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1205 u23 23),(R Z2196 u59 59),Z3686⟩,⟨Z353,Z1407,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3886⟩,⟨Z575,(R u98 Z1739 98),Z2859,Z3995⟩,⟨(R u82 Z912 82),Z1958,Z3337,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1236 29),(R u48 Z2235 48),Z3763⟩,⟨(R u65 Z446 65),Z1438,(R (R Z2616 u55 55) u59 59),Z3919⟩,⟨(R u109 Z657 109),Z1780,(R u57 Z2920 57),Z4043⟩,⟨(R u18 Z971 18),(R u48 Z2016 48),Z3493,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1322 82),(R Z2274 u112 112),Z3813⟩,⟨Z517,(R u29 Z1503 29),Z2670,Z3942⟩,⟨(R u80 Z804 80),(R u98 Z1826 98),Z3071,Z4088⟩,⟨(R u29 Z1043 29),(R Z2059 u112 112),Z3579,(R u29 Z1043 29)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1389 u95 95) u123 123),(R u62 Z2349 62),Z3861⟩,⟨Z546,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3967⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1901 u97 97) u117 117),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4120⟩,⟨(R u87 Z1156 87),(R u34 Z2137 34),Z3632,(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u87 Z1213 87),Z2211,Z3704⟩,⟨(R u80 Z397 80),Z1418,Z2541,Z3898⟩,⟨Z615,Z1751,Z2878,Z4006⟩,⟨Z926,(R Z1983 u55 55),Z3385,Z926⟩⟩,⟨⟨Z194,(R u57 (R u29 Z1254 29) 57),(R u48 Z2242 48),Z3786⟩,⟨(R u65 Z452 65),Z1446,(R (R Z2641 u119 119) u123 123),Z3925⟩,⟨(R u80 Z709 80),Z1792,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4048⟩,⟨(R u18 Z983 18),(R u48 Z2025 48),Z3500,(R u18 Z983 18)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R u125 (R u109 Z2319 109) 125),Z3828⟩,⟨Z522,(R u62 (R u29 Z1510 29) 62),Z2679,Z3949⟩,⟨(R u80 Z809 80),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z4099⟩,⟨Z1076,(R u57 Z2080 57),Z3591,Z1076⟩⟩,⟨⟨Z333,(R (R Z1393 u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3873⟩,⟨Z554,(R u80 Z1646 80),Z2753,Z3974⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4143 u117 117)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u98 Z2154 98),Z3639,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u87 Z1217 87),(R (R Z2221 u111 111) u123 123),Z3722⟩,⟨(R u1 Z408 1),Z1424,(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨(R u29 Z630 29),Z1764,(R (R Z2884 u55 55) u64 64),Z4010⟩,⟨(R u87 Z948 87),Z1991,Z3460,(R u87 Z948 87)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1287 u93 93) u121 121),Z2257,Z3793⟩,⟨Z489,(R u29 Z1464 29),Z2647,Z3932⟩,⟨Z737,Z1799,(R u62 (R u57 Z2966 57) 62),Z4071⟩,⟨(R u82 Z999 82),(R u48 Z2031 48),Z3525,(R u82 Z999 82)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1363 u31 31) u59 59),(R (R u109 Z2324 109) u111 111),Z3832⟩,⟨Z530,Z1538,Z2690,Z3955⟩,⟨(R u80 Z817 80),(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),Z4108⟩,⟨(R u18 Z1089 18),(R u109 Z2097 109),Z3613,(R u18 Z1089 18)⟩⟩,⟨⟨(R u87 Z340 87),Z1398,(R u63 Z2402 63),Z3878⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),(R u62 Z2761 62),Z3979⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z3321,Z4149⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R u98 Z2163 98),Z3651,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1199,Z2192,Z3680⟩,⟨(R u87 Z345 87),Z1403,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3883⟩,⟨Z563,(R u98 Z1735 98),Z2795,Z3991⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3331,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1228,(R u48 Z2229 48),Z3759⟩,⟨(R u65 Z434 65),Z1430,Z2594,Z3914⟩,⟨(R u109 Z648 109),Z1770,(R (R Z2909 u119 119) u128 128),Z4038⟩,⟨(R u87 Z962 87),(R (R Z2010 u111 111) u119 119),Z3488,(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),(R Z2270 u112 112),Z3803⟩,⟨(R Z510 u66 66),Z1500,Z2656,Z3938⟩,⟨(R u80 Z752 80),(R u34 Z1811 34),(R u62 Z2978 62),Z4077⟩,⟨(R u82 Z1012 82),Z2047,Z3575,(R u82 Z1012 82)⟩⟩,⟨⟨Z309,Z1375,(R u48 Z2344 48),Z3854⟩,⟨Z542,Z1606,Z2706,Z3962⟩,⟨(R (R u80 Z828 80) u112 112),(R u109 Z1880 109),(R u62 Z3195 62),Z4117⟩,⟨(R u82 Z1114 82),(R u34 Z2125 34),Z3618,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u87 Z1210 87),Z2198,Z3688⟩,⟨Z386,Z1412,(R u57 Z2499 57),Z3895⟩,⟨(R u80 Z597 80),(R u98 Z1742 98),Z2871,Z3996⟩,⟨(R u82 Z914 82),Z1965,Z3339,(R u82 Z914 82)⟩⟩,⟨⟨(R Z162 u2 2),(R u57 (R u29 Z1242 29) 57),(R u48 Z2236 48),Z3764⟩,⟨(R u65 Z447 65),Z1439,(R (R Z2619 u55 55) u59 59),Z3920⟩,⟨(R u109 Z659 109),Z1789,(R u57 Z2921 57),Z4044⟩,⟨(R u18 Z972 18),(R u48 Z2019 48),Z3495,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),(R Z2275 u112 112),Z3823⟩,⟨Z518,(R u62 (R u29 Z1504 29) 62),Z2671,Z3944⟩,⟨(R u80 Z805 80),(R u98 Z1827 98),Z3087,Z4091⟩,⟨(R Z1046 u23 23),(R Z2063 u112 112),Z3582,(R Z1046 u23 23)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1390 u95 95) u123 123),(R u109 Z2362 109),Z3864⟩,⟨Z548,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3969⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4122⟩,⟨(R u87 Z1158 87),(R u98 Z2145 98),Z3633,(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u87 Z1214 87),(R (R Z2217 u111 111) u123 123),Z3706⟩,⟨(R u80 Z399 80),Z1420,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z618,Z1752,(R (R Z2880 u55 55) u64 64),(R Z4007 u117 117)⟩,⟨Z937,(R Z1984 u55 55),Z3447,Z937⟩⟩,⟨⟨(R u1 Z195 1),Z1264,Z2247,Z3787⟩,⟨Z455,(R u29 Z1452 29),(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨Z722,(R Z1794 u97 97),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4065⟩,⟨(R u18 Z985 18),Z2027,Z3505,(R u18 Z985 18)⟩⟩,⟨⟨Z283,(R u82 Z1334 82),(R u109 Z2320 109),Z3829⟩,⟨Z524,(R u62 Z1513 62),Z2680,Z3950⟩,⟨(R u80 Z811 80),(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z4103⟩,⟨(R u18 Z1077 18),(R Z2086 u45 45),Z3594,(R u18 Z1077 18)⟩⟩,⟨⟨(R u87 Z334 87),Z1394,(R u63 (R u48 Z2392 48) 63),Z3874⟩,⟨Z555,(R u80 Z1649 80),(R u62 Z2755 62),Z3975⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z3317,(R Z4144 u117 117)⟩,⟨(R (R u87 Z1178 87) u119 119),(R u98 Z2157 98),Z3641,(R (R u87 Z1178 87) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u87 Z1218 87),(R (R Z2222 u111 111) u123 123),Z3724⟩,⟨(R u1 Z417 1),Z1425,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R u29 Z632 29),Z1765,Z2898,Z4013⟩,⟨(R u87 Z950 87),Z1997,Z3462,(R u87 Z950 87)⟩⟩,⟨⟨(R u1 Z211 1),Z1288,Z2258,Z3794⟩,⟨Z491,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2652,Z3933⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1800 34),(R u57 Z2969 57),Z4072⟩,⟨(R u82 Z1000 82),Z2040,Z3545,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),Z2329,Z3833⟩,⟨Z531,Z1540,Z2691,(R Z3956 u117 117)⟩,⟨(R u80 Z820 80),Z1852,(R (R Z3119 u123 123) u128 128),(R Z4109 u117 117)⟩,⟨(R u82 Z1103 82),(R u109 Z2103 109),Z3614,(R u82 Z1103 82)⟩⟩,⟨⟨Z341,Z1399,(R u48 Z2436 48),Z3879⟩,⟨Z559,(R u34 (R u1 Z1668 1) 34),(R u62 Z2762 62),Z3983⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),Z3323,Z4150⟩,⟨Z1182,Z2166,Z3654,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
