import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s1862150 : Store4 := (node (node (node (node (node (lf 90119) (lf 11437233557518980268054) (lf 121510733389981) (lf 3342701)) (node (lf 1204243) (lf 1581121) (lf 1941613) (lf 136353804124246)) (node (lf 102814874558611) (lf 119860593524939) (lf 66527500640313) (lf 102814874558611)) (node (lf 7315234859) (lf 102762974726248130400632852) (lf 3162419) (lf 7315234859))) (node (node (lf 13355835527) (lf 66524816023577) (lf 1585337443887546448) (lf 3408249)) (node (lf 1220629) (lf 56630151028807) (lf 62129722695761) (lf 1220629)) (node (lf 1286297) (lf 8707854109071898132620) (lf 1990843) (lf 1286297)) (node (lf 106114751766673) (lf 12617996332616565440534) (lf 3342661) (lf 106114751766673))) (node (node (lf 10403029131) (lf 32439015923739) (lf 127558852821158) (lf 3506559)) (node (lf 14429659287) (lf 1035941177416278150) (lf 64329148424243) (lf 14429659287)) (node (lf 12081004712) (lf 5436465225) (lf 210015311609918) (lf 12081004712)) (node (lf 100617462112403) (lf 5973286937) (lf 3359063) (lf 100617462112403))) (node (node (lf 918828891648401546) (lf 68723570810909) (lf 132506789404873) (lf 1572928)) (node (lf 14563877015) (lf 15638077641) (lf 68727597867061) (lf 14563877015)) (node (lf 7046766601) (lf 50033618214931) (lf 3449251) (lf 7046766601)) (node (lf 12148170901) (lf 14698569883) (lf 3514795) (lf 12148170901)))) (node (node (node (lf 1204363) (lf 100617327796375) (lf 1135028616763637916) (lf 3441009)) (node (lf 3422773267) (lf 12953559225) (lf 8389501005) (lf 3422773267)) (node (lf 14698111115) (lf 6241755211) (lf 136905641238745) (lf 14698111115)) (node (lf 11879686315) (lf 14295916693) (lf 3473719) (lf 11879686315))) (node (node (lf 1122313) (lf 106115288719529) (lf 1884387) (lf 3187075)) (node (lf 117108525670547) (lf 56630687883271) (lf 13577380161132188794928) (lf 117108525670547)) (node (lf 1581209) (lf 12322848423588720623630) (lf 68727329235005) (lf 1581209)) (node (lf 132504104607913) (lf 118761685926038) (lf 3424585) (lf 132504104607913))) (node (node (lf 13624270987) (lf 102816351084699) (lf 1908841) (lf 102264245534736)) (node (lf 14429642899) (lf 7047028807) (lf 1666395090623021106) (lf 14429642899)) (node (lf 100616656707719) (lf 7583965257) (lf 8658067521) (lf 100616656707719)) (node (lf 837769598330101906) (lf 977398781112287384) (lf 3539287) (lf 837769598330101906))) (node (node (lf 9731956871) (lf 103916399599773) (lf 136905372803273) (lf 1884262)) (node (lf 32437539397651) (lf 50033081294923) (lf 139104933028083) (lf 32437539397651)) (node (lf 12416589993) (lf 12470512453668838203410) (lf 3326221) (lf 12416589993)) (node (lf 16443187381) (lf 6241869901) (lf 3359079) (lf 16443187381)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 6376087639) (lf 3359091)) (node (lf 14161191059) (lf 696393) (lf 13429788193594314162220) (lf 14161191059)) (node (lf 10478020865789331144716) (lf 100344827939109294114947084) (lf 136905574121656) (lf 10478020865789331144716)) (node (lf 15906250925) (lf 16443482325) (lf 3350935) (lf 15906250925))) (node (node (lf 900812294652502150) (lf 136901614297241) (lf 1612345848116297798) (lf 3416479)) (node (lf 1237015) (lf 118211393167559) (lf 132506789224625) (lf 1237015)) (node (lf 12953297041) (lf 114912858267791) (lf 14020102025498287898684) (lf 12953297041)) (node (lf 1080969475564863632) (lf 5973401685) (lf 3359055) (lf 1080969475564863632))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 66527500755017) (lf 117657945423896)) (node (lf 14429905047) (lf 7047159881) (lf 1099011914909499570) (lf 14429905047)) (node (lf 126455112851590) (lf 132505178595529) (lf 1056833) (lf 126455112851590)) (node (lf 7852171315) (lf 51133398278219) (lf 3490139) (lf 7852171315))) (node (node (lf 927820697673220230) (lf 139100905971869) (lf 1117024664621220008) (lf 2064508)) (node (lf 50031738724379) (lf 6107553867) (lf 139104933028021) (lf 50031738724379)) (node (lf 8560118009301034123400) (lf 133605361377491) (lf 3244315) (lf 8560118009301034123400)) (node (lf 34638441930803) (lf 68725718605901) (lf 3506535) (lf 34638441930803)))) (node (node (node (lf 4764917767) (lf 31339772715033) (lf 12987084340327049003088) (lf 3277173)) (node (lf 12013756563) (lf 1745101) (lf 139104127393965) (lf 12013756563)) (node (lf 1269911) (lf 13758980237) (lf 2072819) (lf 1269911)) (node (lf 35737416605713) (lf 48934106587207) (lf 3178821) (lf 35737416605713))) (node (node (lf 2885902347) (lf 9150449853405299277976) (lf 128108608643239) (lf 3383707)) (node (lf 47832447000599) (lf 118211393151111) (lf 132506722107568) (lf 47832447000599)) (node (lf 160532187676712) (lf 114363102445710) (lf 1139544861982818492) (lf 160532187676712)) (node (lf 63225878470707) (lf 48934106505241) (lf 3162451) (lf 63225878470707))) (node (node (lf 9887797121271134789642) (lf 33539064438813) (lf 13282160193960348811304) (lf 119857237147676)) (node (lf 10330573028832560988180) (lf 14564270279) (lf 66528306159669) (lf 10330573028832560988180)) (node (lf 7046766631) (lf 1728595) (lf 3227907) (lf 7046766631)) (node (lf 7852236853) (lf 12765570287405265141786) (lf 3408225) (lf 7852236853))) (node (node (lf 10035389090457605734408) (lf 4362592315) (lf 199018853187658) (lf 126456320278586)) (node (lf 10537361555) (lf 12175256455500821782538) (lf 1135041812513849524) (lf 10537361555)) (node (lf 102815948431499) (lf 5973385299) (lf 3326245) (lf 102815948431499)) (node (lf 34638307680295) (lf 8389369933) (lf 3359083) (lf 34638307680295))))) (node (node (node (node (lf 141838208024582) (lf 101717107957927) (lf 139103053717661) (lf 3285391)) (node (lf 1812127763) (lf 11806492703664705601592) (lf 8389533805) (lf 138553095848026)) (node (lf 12550627475) (lf 119860459298954) (lf 13872528070710125199448) (lf 12550627475)) (node (lf 4094042157) (lf 14564368595) (lf 3506485) (lf 4094042157))) (node (node (lf 11208417415) (lf 66524279021593) (lf 1585337443753328720) (lf 3424633)) (node (lf 15944596496403) (lf 56630687899719) (lf 62129722695729) (lf 15944596496403)) (node (lf 1286289) (lf 1695823) (lf 1794235) (lf 1286289)) (node (lf 132504104607917) (lf 119311441649815) (lf 3162439) (lf 132504104607917))) (node (node (lf 13624254603) (lf 11584825526706189451290) (lf 1044962122311188646) (lf 3539327)) (node (lf 118207768879239) (lf 1035945575462789254) (lf 1666395641519816786) (lf 118207768879239)) (node (lf 1368103) (lf 7583965263) (lf 8658067577) (lf 1368103)) (node (lf 133602945179827) (lf 8120901657) (lf 3408215) (lf 133602945179827))) (node (node (lf 1171471) (lf 68723570745373) (lf 132506789404841) (lf 1687630)) (node (lf 14564139161) (lf 15638143177) (lf 13724918087124272185396) (lf 14564139161)) (node (lf 11879653543) (lf 63228026183699) (lf 3482023) (lf 11879653543)) (node (lf 16443154611) (lf 990912328639266970) (lf 3539297) (lf 16443154611)))) (node (node (node (lf 9799024774) (lf 101167352135846) (lf 778331) (lf 3457393)) (node (lf 5570256915) (lf 12953559217) (lf 8389500973) (lf 5570256915)) (node (lf 14698373275) (lf 7315497035) (lf 136905641238713) (lf 14698373275)) (node (lf 11611234445) (lf 14832836821) (lf 3522871) (lf 11611234445))) (node (node (lf 13745036271623) (lf 136902151184567) (lf 1982691) (lf 3219847)) (node (lf 117108525703317) (lf 12027664488512367419398) (lf 13577380161131920359472) (lf 117108525703317)) (node (lf 1581201) (lf 12322848423588720590862) (lf 14020102025498824900700) (lf 1581201)) (node (lf 132503030800529) (lf 118761685827734) (lf 3162443) (lf 132503030800529))) (node (node (lf 11476885643) (lf 12550824107) (lf 66528037642343) (lf 105562780467216)) (node (lf 118209782145171) (lf 4899528713) (lf 16443662563) (lf 118209782145171)) (node (lf 127005875314855) (lf 5436416017) (lf 1056889) (lf 127005875314855)) (node (lf 1089971177462849682) (lf 1117012018962432152) (lf 3359067) (lf 1089971177462849682))) (node (node (lf 13892722831) (lf 139100906021021) (lf 136905372803241) (lf 1966192)) (node (lf 50029725442067) (lf 5302231115) (lf 136905641320661) (lf 50029725442067)) (node (lf 15637815465) (lf 120410953392339) (lf 3375377) (lf 15637815465)) (node (lf 16443154581) (lf 8389369947) (lf 3408231) (lf 16443154581)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 6376087631) (lf 3391859)) (node (lf 10403111059) (lf 178126521466952) (lf 139104396091597) (lf 10403111059)) (node (lf 10478164980977407000588) (lf 14027432139) (lf 136905573990584) (lf 10478164980977407000588)) (node (lf 15906349229) (lf 16443416725) (lf 3375425) (lf 15906349229))) (node (node (lf 1138699) (lf 136902151184565) (lf 1612345848116297766) (lf 3441021)) (node (lf 47830433718291) (lf 127007486189767) (lf 132506990739664) (lf 47830433718291)) (node (lf 12953264273) (lf 113813078204559) (lf 16980549869) (lf 12953264273)) (node (lf 1080969475564830864) (lf 5973401673) (lf 3408207) (lf 1080969475564830864))) (node (node (lf 15944059559947) (lf 68723839311931) (lf 66527500754985) (lf 136349643374616)) (node (lf 118209782145159) (lf 7047028745) (lf 2007157) (lf 118209782145159)) (node (lf 126456052375686) (lf 132505178595473) (lf 3162371) (lf 126456052375686)) (node (lf 4094107701) (lf 12765570287955625001034) (lf 3539291) (lf 4094107701))) (node (node (lf 26939175837705) (lf 139100905906333) (lf 7315677259) (lf 102266795671606)) (node (lf 50031738707987) (lf 50033081278475) (lf 136905641074869) (lf 50031738707987)) (node (lf 3959791659) (lf 120410953375891) (lf 3522845) (lf 3959791659)) (node (lf 31339772796951) (lf 68725718605853) (lf 3211625) (lf 31339772796951)))) (node (node (node (lf 4765048839) (lf 66524279136281) (lf 1585318752055656528) (lf 3309941)) (node (lf 14161240211) (lf 14228750536) (lf 138554573168844) (lf 14161240211)) (node (lf 1269903) (lf 14832771277) (lf 2072795) (lf 1269903)) (node (lf 62126769446953) (lf 12617996333166656897094) (lf 3195205) (lf 62126769446953))) (node (node (lf 5033385995) (lf 1531963) (lf 128108608413863) (lf 3408255)) (node (lf 47832446984199) (lf 127007486173319) (lf 1085497268139327664) (lf 47832446984199)) (node (lf 1417385) (lf 113813011087502) (lf 1056863) (lf 1417385)) (node (lf 63225610002451) (lf 66526426882073) (lf 3277139) (lf 63225610002451))) (node (node (lf 95117487743115) (lf 68723570860061) (lf 13282196222757367775272) (lf 138548935098396)) (node (lf 10330573028832560988168) (lf 15638012103) (lf 68727329415253) (lf 10330573028832560988168)) (node (lf 3825606697) (lf 50033618231379) (lf 3293443) (lf 3825606697)) (node (lf 93091568025198314593337364) (lf 14832853195) (lf 3440993) (lf 93091568025198314593337364))) (node (node (lf 9731956877) (lf 4362592311) (lf 199018853187626) (lf 131953878499386)) (node (lf 10537361547) (lf 120410416455883) (lf 2039929) (lf 10537361547)) (node (lf 11544125578) (lf 6241820755) (lf 3260711) (lf 11544125578)) (node (lf 34638307680279) (lf 6241755165) (lf 3391851) (lf 34638307680279))))) (node (node (node (node (lf 1138823) (lf 101717107957911) (lf 139103053652125) (lf 3375473)) (node (lf 3422740499) (lf 11806492703664705601584) (lf 7584194637) (lf 3422740499)) (node (lf 14698111123) (lf 119860593516682) (lf 13872528070710125068344) (lf 14698111123)) (node (lf 7315267629) (lf 14832804051) (lf 3359031) (lf 7315267629))) (node (node (lf 13355901063) (lf 106115288719541) (lf 7718363235) (lf 3449251)) (node (lf 29139004497941) (lf 56630687948871) (lf 13577380161132188991568) (lf 29139004497941)) (node (lf 1581213) (lf 44535523139655) (lf 2072701) (lf 1581213)) (node (lf 132503030833297) (lf 118211661586583) (lf 3211591) (lf 132503030833297))) (node (node (lf 10403045515) (lf 12685107379) (lf 127558852591782) (lf 1179664)) (node (lf 118209782161559) (lf 1646665) (lf 1666395641519816754) (lf 118209782161559)) (node (lf 56628540137479) (lf 5436465169) (lf 8658067569) (lf 56628540137479)) (node (lf 102816619585683) (lf 136903762043093) (lf 3424599) (lf 102816619585683))) (node (node (lf 43431850270727) (lf 106115557187765) (lf 136904835915977) (lf 1753174)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 13724936101522781667380) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 12470404365078758055954) (lf 3547567) (lf 12416524455)) (node (lf 12685090997) (lf 1810525) (lf 3162467) (lf 12685090997)))) (node (node (node (lf 1006706695) (lf 101167352135830) (lf 778327) (lf 3482023)) (node (lf 5570453523) (lf 12953526449) (lf 68727060930637) (lf 5570453523)) (node (lf 8043618171440365453450) (lf 6241787981) (lf 136904835801273) (lf 8043618171440365453450)) (node (lf 15906218155) (lf 16443449557) (lf 3522875) (lf 15906218155))) (node (node (lf 22541666230281) (lf 101717107875993) (lf 1892455) (lf 3375485)) (node (lf 954862087519248530) (lf 12027736546106405347334) (lf 132507057856721) (lf 954862087519248530)) (node (lf 10537345169) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 10537345169)) (node (lf 132504104607889) (lf 118211594469526) (lf 3391821) (lf 132504104607889))) (node (node (lf 13624369291) (lf 12550824091) (lf 62129454243913) (lf 1245208)) (node (lf 12282159239) (lf 5973352521) (lf 134706483716307) (lf 12282159239)) (node (lf 127005875298439) (lf 7583965201) (lf 8658034753) (lf 127005875298439)) (node (lf 1089973376486105234) (lf 1117012018828214424) (lf 3391835) (lf 1089973376486105234))) (node (node (lf 13892706443) (lf 139101174472885) (lf 1080992019110232232) (lf 1982578)) (node (lf 32437539397643) (lf 6107537483) (lf 136905641320629) (lf 32437539397643)) (node (lf 15637881001) (lf 133605092925651) (lf 3522833) (lf 15637881001)) (node (lf 9002857885867424759956) (lf 6241869853) (lf 3424615) (lf 9002857885867424759956)))) (node (node (node (lf 4764852231) (lf 35737953558553) (lf 6376054863) (lf 3424627)) (node (lf 12013723795) (lf 1679561) (lf 139104396091565) (lf 12013723795)) (node (lf 10478164998020038606868) (lf 14832738507) (lf 136904768684216) (lf 10478164998020038606868)) (node (lf 8707709976289488486540) (lf 9003002018649834406036) (lf 3522881) (lf 8707709976289488486540))) (node (node (lf 1812062219) (lf 136902151184553) (lf 1612345848116068390) (lf 3506557)) (node (lf 30238247673863) (lf 127008023060679) (lf 132506990739632) (lf 30238247673863)) (node (lf 105563586494608) (lf 114363102478534) (lf 16980549821) (lf 105563586494608)) (node (lf 1466419) (lf 8120901719) (lf 3440975) (lf 1466419))) (node (node (lf 24740957921293) (lf 33539064504349) (lf 66528037642313) (lf 1277980)) (node (lf 48929945346069) (lf 99135754527527676485877768) (lf 68727597867123) (lf 48929945346069)) (node (lf 3825541159) (lf 132505178546321) (lf 3187075) (lf 3825541159)) (node (lf 3825639445) (lf 12765570287955625000986) (lf 3318163) (lf 3825639445))) (node (node (lf 10035244958226898321416) (lf 9298010295745849426076) (lf 7315677227) (lf 113262180548666)) (node (lf 50031738707979) (lf 5302214667) (lf 1135043461982863540) (lf 50031738707979)) (node (lf 3959775243) (lf 133605092909203) (lf 3178789) (lf 3959775243)) (node (lf 34638441930791) (lf 8389369941) (lf 3309929) (lf 34638441930791)))) (node (node (node (lf 10134610055) (lf 35737953542169) (lf 1585337443887579224) (lf 3252619)) (node (lf 14161436819) (lf 1630279) (lf 138554371571884) (lf 14161436819)) (node (lf 1237135) (lf 15906513101) (lf 2072763) (lf 1237135)) (node (lf 62125695639569) (lf 12617996333166656897046) (lf 3260741) (lf 62125695639569))) (node (node (lf 5033517067) (lf 33539064487979) (lf 127008828350631) (lf 3441023)) (node (lf 118207768879251) (lf 127008023044231) (lf 1990771) (lf 118207768879251)) (node (lf 1482921) (lf 1712209) (lf 1056831) (lf 1482921)) (node (lf 11289920813158069854226) (lf 8120901717) (lf 3342675) (lf 11289920813158069854226))) (node (node (lf 95118293049483) (lf 68723839311917) (lf 13282196226605859799080) (lf 1490998)) (node (lf 10330573028832560971784) (lf 13490512009) (lf 68727329415221) (lf 10330573028832560971784)) (node (lf 7046832169) (lf 63228026200147) (lf 3326211) (lf 7046832169)) (node (lf 12416622771) (lf 14698569931) (lf 3473761) (lf 12416622771))) (node (node (lf 14026940559) (lf 4228341815) (lf 199018852991018) (lf 136351925076026)) (node (lf 12550643867) (lf 113813212455051) (lf 66528306077785) (lf 12550643867)) (node (lf 1417261) (lf 7852433491) (lf 3326247) (lf 1417261)) (node (lf 34638307581975) (lf 8389369885) (lf 3457387) (lf 34638307581975))))) (node (node (node (node (lf 1204359) (lf 101717107859607) (lf 1135028616763703452) (lf 3408241)) (node (lf 5570224147) (lf 11806492703664705568816) (lf 7584194605) (lf 5570224147)) (node (lf 12550627467) (lf 1679437) (lf 13872528070709319761976) (lf 12550627467)) (node (lf 7315365933) (lf 16443416787) (lf 3408183) (lf 7315365933))) (node (node (lf 13356032135) (lf 136901614297269) (lf 194621209362531) (lf 3506553)) (node (lf 46731190542357) (lf 56630151012359) (lf 13577380161132188991536) (lf 46731190542357)) (node (lf 1253521) (lf 12322848423588720623686) (lf 68727329366077) (lf 1253521)) (node (lf 106114751733905) (lf 118761685926086) (lf 3342663) (lf 106114751733905))) (node (node (lf 11476787339) (lf 12685107355) (lf 127008761233574) (lf 100065222246416)) (node (lf 12282159251) (lf 5973286983) (lf 1666395641519685682) (lf 12282159251)) (node (lf 1324087979945549830) (lf 7583965261) (lf 1056893) (lf 1324087979945549830)) (node (lf 133603213631667) (lf 136903762043081) (lf 3490135) (lf 133603213631667))) (node (node (lf 9731956875) (lf 106115557187757) (lf 136904835915945) (lf 1785946)) (node (lf 1269787) (lf 1663051) (lf 13724936103172250435636) (lf 1269787)) (node (lf 15637749927) (lf 12470512451469814947858) (lf 3383707) (lf 15637749927)) (node (lf 12416622741) (lf 6241869909) (lf 3309923) (lf 12416622741)))) (node (node (node (lf 2617319431) (lf 101167352037526) (lf 778319) (lf 3506545)) (node (lf 12013707411) (lf 106115490054320) (lf 68727060930605) (lf 12013707411)) (node (lf 1286173) (lf 7315496973) (lf 136905574121688) (lf 1286173)) (node (lf 11879686285) (lf 14564368533) (lf 3162431) (lf 11879686285))) (node (node (lf 40133852274697) (lf 136901614297257) (lf 57731273252903) (lf 3391869)) (node (lf 954862087519273109) (lf 12027736550504451858438) (lf 132507057856689) (lf 954862087519273109)) (node (lf 12953297049) (lf 114912858300615) (lf 14020102025498824769596) (lf 12953297049)) (node (lf 864788446778294416) (lf 1777753) (lf 3457357) (lf 864788446778294416))) (node (node (lf 13624500363) (lf 846779546229620890) (lf 62129454243881) (lf 102264782405656)) (node (lf 14429642887) (lf 7047094345) (lf 134706483585203) (lf 14429642887)) (node (lf 100066833784966) (lf 132505178595533) (lf 1056881) (lf 100066833784966)) (node (lf 1482805) (lf 1794139) (lf 3440987) (lf 1482805))) (node (node (lf 13892706439) (lf 139101174472877) (lf 1117020816129196200) (lf 2031736)) (node (lf 50029725442059) (lf 5167996939) (lf 139104933028053) (lf 50029725442059)) (node (lf 15637749897) (lf 118211795902611) (lf 3522841) (lf 15637749897)) (node (lf 1499191) (lf 68725718605909) (lf 3457383) (lf 1499191)))) (node (node (node (lf 2617434119) (lf 66524816023607) (lf 6241853521) (lf 3506547)) (node (lf 14161207443) (lf 1745097) (lf 132507057627309) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 1121530463204868280) (lf 8117414155484147122316)) (node (lf 1450033) (lf 1761367) (lf 3547567) (lf 1450033))) (node (node (lf 5033287691) (lf 136902151184537) (lf 1612345298024710182) (lf 3359103)) (node (lf 47830433718279) (lf 127008023109831) (lf 132506990543024) (lf 47830433718279)) (node (lf 434217) (lf 114363102478478) (lf 16980484285) (lf 434217)) (node (lf 63225878454323) (lf 5973401625) (lf 3490127) (lf 63225878454323))) (node (node (lf 42333143965709) (lf 68723570860085) (lf 66528037642281) (lf 102265050841116)) (node (lf 10330573011789929414664) (lf 14027399367) (lf 66528306159701) (lf 10330573011789929414664)) (node (lf 2751782921) (lf 941365585509941392) (lf 3195139) (lf 2751782921)) (node (lf 7852204085) (lf 12765570287955624935450) (lf 3375457) (lf 7852204085))) (node (node (lf 10035389090457605750792) (lf 9298023808193998979228) (lf 7315480619) (lf 119859250413626)) (node (lf 10404224881745549475850) (lf 6107521035) (lf 1117027414004367540) (lf 10404224881745549475850)) (node (lf 1342104577746755594) (lf 1089990970819895442) (lf 3309861) (lf 1342104577746755594)) (node (lf 31339772698647) (lf 6241820701) (lf 3342697) (lf 31339772698647)))) (node (node (node (lf 11208351879) (lf 66524279119897) (lf 1585337443887579216) (lf 3375481)) (node (lf 7748434236364146507923) (lf 47834058006599) (lf 1974385) (lf 7748434236364146507923)) (node (lf 10335993998) (lf 15906611405) (lf 1990875) (lf 10335993998)) (node (lf 62126769446929) (lf 12617996333166656798742) (lf 3293509) (lf 62126769446929))) (node (node (lf 9597722763) (lf 33539064422427) (lf 127558852821190) (lf 3473791)) (node (lf 12282175639) (lf 963883583378350214) (lf 64329148555347) (lf 12282175639)) (node (lf 1482925) (lf 5436465229) (lf 778303) (lf 1482925)) (node (lf 102816619602099) (lf 8120901705) (lf 3391829) (lf 102816619602099))) (node (node (lf 774704907479523466) (lf 68723839311901) (lf 136905372803303) (lf 1523770)) (node (lf 12416393367) (lf 14564335817) (lf 68727597867093) (lf 12416393367)) (node (lf 7046897705) (lf 63228026216531) (lf 3350935) (lf 7046897705)) (node (lf 12685058227) (lf 120410684874907) (lf 3490145) (lf 12685058227))) (node (node (lf 7674638247921714299016) (lf 1432179870104240182) (lf 199018181902378) (lf 138550948364346)) (node (lf 14698127515) (lf 120410416439435) (lf 66528306077753) (lf 14698127515)) (node (lf 3288703019) (lf 7852466261) (lf 3162411) (lf 3288703019)) (node (lf 11437260579666835947542) (lf 121510733455517) (lf 3309933) (lf 11437260579666835947542))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67e322819f0cc1 0x1a161a1840f064d 0xe9a343c2df0535 0x17a2344c431053a) (w 0x18e42c9468b8c72 0x16562b285948d1b 0x1822347c6250c45 0x1972304c6230c4a)) (q (w 0x18942ed469184f6 0x108434ac6230d27 0x1a6622585028d2f 0x1a6e2b386370a81) (w 0x18da34ec6390bad 0x15042eb869f8c72 0x15da351c4210d43 0xa4c09c859f0baa))) (q (q (w 0x1a9e2b185ee8d4b 0x150434fc69f0c3d 0x84c10646998d32 0x1aae0b384708d53) (w 0x1812356c01d0671 0x19042a046af8c72 0x1ac61a684208c83 0x12aa359c2790cbd)) (q (w 0x181414384210a02 0x1602280c5930bae 0x4e40de85750c52 0x1606068811e837b) (w 0xc7625c831d0969 0x1ad616b82df0755 0x10d425286af0bd1 0x17a62a184830896)))) (q (q (q (w 0x112c2838609094d 0xa6a304c5430906 0x1abe16b82c1069e 0x12d20e4c1dd0391) (w 0x18c42ec46b788be 0x8dc14746b98c5e 0x1af62b3862c8d77 0x177a35fc2790509)) (q (w 0x17842db46c18bc2 0x1b0e31c85ca8b6f 0xadc19a46c58bae 0x18f631e85408d8f) (w 0x1b2608281090015 0x16162c986390b09 0x1702365c6250b89 0x1b3630f85c18c72))) (q (q (w 0x16d2367c60d0c7d 0x17042eb46d18d96 0x1b56318862e8da7 0x15e236bc5990525) (w 0xcea2afc1390abe 0x1b43314579874a 0x41c081800a8db3 0x1b7634886608db7)) (q (w 0x16c235cc6b90845 0x1b7e2eb85b18c72 0x18c42e646e18656 0xf54372c5c30dc7) (w 0x19c42f486688dcf 0x18da2f4c66f0cd6 0x97c2a082850d1a 0x195412f86708d1b))))) (q (q (q (q (w 0x1bae22584348dd3 0x12e2056c1e10159 0xb8423746af8d5e 0x12e2376c4b7096a) (w 0x182a377c2df05c6 0xed4337460b8ac6 0x18e42fc46f18cca 0x185631286148bf3)) (q (w 0xcec189c3130605 0x18e430846f38672 0x161e31885868c73 0x1af430846f58c26) (w 0x6e412d84c50a5e 0x158431946118a76 0x2a2b0c6230a5e 0x18ce06786238192))) (q (q (w 0x15d435ec6290aa5 0x141237bc1390006 0x18c430946f989ae 0x131437a81fe8df7) (w 0x18c42f546f58a7e 0x132421b86138c26 0x15542a980028dfb 0xb5e16b82c28aa7)) (q (w 0xcda2aac6d50c0d 0xa3a16bc33b05ae 0x85c330460784ea 0xd4414d42178cba) (w 0x15962b2858c8dff 0x47a2c6c4d50a5d 0xff429547018162 0x158e2b185888e07)))) (q (q (q (w 0x108c382c6950a0d 0xa0c2c281fe8e0f 0x17f630685fc8b0b 0x199a2b1c5630bdd) (w 0x18c42fd47098816 0x1c2e24084b28bf7 0x16642dcc6290b71 0x1c3e14983650e1b)) (q (w 0x1c1e1a6844b0e0d 0x16aa388c4490861 0xa4c17c85990c52 0x16ae037800a85f3) (w 0x14c2389c19f0cd5 0xe3c05747158906 0xb02057c09f03ce 0xeb41d481e785b2))) (q (q (w 0x1c6624184a88e2f 0x8322f6c6250bd9 0xcea38dc15102ca 0x9c1d6471d856e) (w 0xe2c14d471f8046 0x1ad618d86b50752 0x12cc25b816b08dd 0x1c8e15c83ac8e43)) (q (w 0x13e22c3c5870b99 0x7a6287851503d2 0x6c22e6c3bb0a09 0xf8a0d8c1b30276) (w 0x134c28741b38af2 0x5b423645798892 0x842392c50f0a26 0x18b429847278e36)))))) (q (q (q (q (q (w 0x1af42cc45678ace 0xac2ccc2930006 0x36c05380a3005e 0x85432646bd81b2) (w 0x103c33142158cba 0x101c14c84088e53 0x10262f0860e880f 0x144a307c1c70421)) (q (w 0x832395c50f02da 0x1a7c282472d8382 0x1cbe26a869f8a82 0x18ea398c6a10839) (w 0x1cce2a083d30dc6 0x1cd6205854707d6 0xb6016822301b5 0x6e41ea858703fd))) (q (q (w 0x16622c3c27d06be 0x1272174c2e905e6 0x904264431f863e 0x159c2e5473788fe) (w 0xe8c1ca456787a6 0x6a425a43a5874a 0x1ce624184788b97 0x1cee1cf86d30841)) (q (w 0x141c0cb84490971 0xc7a143c221050e 0xc7e25c84b30322 0x1bbc25a84970535) (w 0xf0c34b85068ddf 0xadc1d646978896 0x1cfe1f583d68e7b 0x1d060268045066d)))) (q (q (q (w 0xf543a1c6c50839 0x102620485de8e8b 0x4e4227819b094d 0xa4c2cf85d50aee) (w 0x14c41bf81d904ba 0x113e302862d0a56 0x1d1e22683490949 0x1d2621086df064d)) (q (w 0x107231fc63f0a81 0x10822e2c5c50d26 0x58c0a846938682 0x1d3631d85408e97) (w 0xfb4338826b0ca9 0xfac398426b87d6 0x18bc318863a8e9f 0x16862d082928c77))) (q (q (w 0x18bc31885d90839 0x150436785ee8c5f 0x17be335844b0862 0x107a367c06d023d) (w 0x12b42874751867a 0x1d5609286608ea7 0x18de31b869d0831 0x14c22e3c5e10b8d)) (q (w 0xc9a31dc5410c76 0x165c2c5469d867a 0xa1e14386608b17 0x961d380250751) (w 0xcd23abc2a50cc5 0x19823acc3370042 0x4a436e475b84a6 0x1d7e09286548ebb))))) (q (q (q (q (w 0x177c2f086350a61 0xd1409386448bbf 0x9416083a68ec3 0x1d9603586448ec7) (w 0x1d9e19a87590585 0x82c106802302a1 0x1b16362841e8ed3 0x119c22081650a29)) (q (w 0x119c0a584408ed7 0x12942aa852a8edb 0x110401382be8aab 0x1aac22342bf887e) (w 0x117c28746ab887e 0x1dc635986608edf 0x1454236c16708d9 0xeb406283cc8ee7))) (q (q (w 0x167c1494775874e 0x1dde34a85028b3f 0x10c421b815908b9 0xea405e864c88bb) (w 0x15023bcc3af0786 0x1b7c20f46378c6e 0x1c34149477b8652 0x1b8637084208e1b)) (q (w 0x19aa2e8c5e10ba1 0x17bc33445e18d32 0x17862f086688bdf 0x197a34cc7650671) (w 0x344348476584fa 0x1df608586b28d23 0x12d23bfc6a1083d 0x4a432647818892)))) (q (q (q (w 0x1e1615283268f07 0x10ca3c3c2b7074d 0xa7419547898286 0x1e3611585128f17) (w 0x1c4a047c08f0159 0x1b42d540ad8502 0x1c4e205873e8b57 0x1cea358c54f0d61)) (q (w 0x103c3a4473b881a 0x1cfe205874e881f 0x1a323a2c40b0e89 0x152c34b468d8a92) (w 0x14062a685008d2f 0x1c1a227c549089d 0x156c00145498a9e 0x156e2ae80028a9b))) (q (q (w 0xa2abc5570005 0x15d409c40038ab2 0x4e62bb81388ab3 0x9fa0edc58303b5) (w 0x166c149427f8b1e 0xa4e2ce82928abb 0xc4216ac5a905a9 0x16b418845758b5e)) (q (w 0xe062df83808623 0xc422a0c6430a81 0x18c41c043118c62 0xb5631282d48703) (w 0x15b22bac60d0ae9 0x165c2b7456d8b2e 0x15ce2cb85728adf 0x168a2bbc6290bc9))))))) (q (q (q (q (q (q (w 0x18a42bf45838c52 0x9fe314827e8aff 0x15722abc62b0aad 0x1874001455d8c56) (w 0x15ee301857a8007 0x1532149c6030525 0x17542cf454d8baa 0x15a62c885688b1f)) (q (w 0x156a2bec5910af9 0x151c39f455b8b22 0x161e20885868b23 0x1e122cbc29d0669) (w 0x1b8c2d9459b85e2 0x1984115865c8b3b 0x34432e459f84fa 0xbc439945a384fa))) (q (q (w 0x114422986a48b53 0x82c066874a88a7 0x25c39345ad841a 0x8fc23e45af800e) (w 0x11f617e800a847f 0xcb22dfc2fb0ecd 0x1b941ec45d58da2 0xcd402483028bcb)) (q (w 0x64424e46038672 0x18fa306c4b30972 0x17f633587390bfa 0x198a30ec3590e79) (w 0x189617382f10d8e 0xf62314c55b0b79 0x120c31d462b81ce 0x120c33546318cd6)))) (q (q (q (w 0x190e28f86668c77 0x2a368c3590739 0xeb2383c0cb01a6 0xa9c1954733857a) (w 0x16741e9473f80ca 0x1d2614e83268b3b 0x159e24182f10acd 0x8d611982350281)) (q (w 0x65c2988481096d 0x1a363a6868d0daa 0x14aa3a5c4830a55 0x1b541e984c308e6) (w 0x168e2d1865e8e9f 0x167e32f86b30b3d 0x12400282c30671 0x334063800a8f0b))) (q (q (w 0x1e4605c839c8f1f 0xfcc12f85610a09 0x163c2fa425f89aa 0xce403683028ac3) (w 0x1e56024800a8f27 0x19c23cbc51d0ce1 0x1234352479989aa 0x1b241f1448d891e)) (q (w 0x1e6e2918666891f 0x144a3cec4830949 0x841d6479f89a6 0xa4614883668f43) (w 0xa743d1c359074d 0x60424847a587a6 0xd9a3d3c47f08f2 0x5415743678e1a))))) (q (q (q (q (w 0xd0c1948685055f 0x18de1a186368f53 0x140c3d5c15f08b1 0x19323d7c69f0f5b) (w 0x19823d8c3a90182 0x156c2d347b38506 0x1ea41b18035002a 0xf4c1eb86850652)) (q (w 0x3041d447a98686 0x1ede26183590f6b 0xf623dcc1a50281 0x169415747378e6e) (w 0x105c2ae8329064e 0xcf43904417877e 0x19840cf85008f77 0x1954326812f025a))) (q (q (w 0x107c21083ed0786 0x14063d28684833f 0x190434d86c1033d 0xdda0cfc66f0686) (w 0x1e961d583a7012e 0x1d8420f47bd856a 0xad4230843e8ec3 0xf0c3b0864c8f7f)) (q (w 0x1cc433786410d82 0x1f0e062814e8f83 0x1f161f681210ca9 0x1f0433783c30c9a) (w 0x4c4143864c8f8f 0xcf41a28645025a 0x19bc32086c10842 0xa1e215843e825b)))) (q (q (q (w 0x18f42ca868f0259 0x1f041f686550a82 0x4b63e3819f0cd6 0xeaa0cfc2b5087d) (w 0xabc19342b58182 0x75c27242af8652 0x51a3e0c5030a0e 0x55c006814783ee)) (q (w 0xb5419584350a0e 0x15ec149834108a2 0x1d52006c68f0bda 0x74c2c7813904ba) (w 0x140c296815f08a2 0x16ec1b484d50e5e 0xff41fc8655001a 0x199c240851b0ce2))) (q (q (w 0x16dc3a686d50d1e 0xe7c043837b0c82 0xa9431e86cb0736 0xc34184832682af) (w 0xdc032855a83ef 0xd5419583270c8a 0x1eea12ec4b3067a 0x442ad42d5885a)) (q (w 0xde1958327006e 0x21c01b825d05a9 0xa94378839f0736 0x112422885a10cca) (w 0x146c33884d50a06 0x7dc00685bb06d2 0xe7c1bd808702ae 0x1b2c34785b70736)))))) (q (q (q (q (q (w 0x19bc152863d0c82 0x1bc4332812d0cce 0x57c272869e801b 0x186c3e08459026e) (w 0x1a3c2ae858f0be6 0x146c33341378c7a 0xe7c043836882af 0x109c23c83250736)) (q (w 0x1eb439741f78902 0x179c2dc81f709aa 0x15742c786d70be6 0xcfc0ab867107ea) (w 0x1994096866f0682 0x1b2c006849f0de2 0x1d342fd863d0d1e 0xda401b85bc83ef))) (q (q (w 0xde1cd839f010e 0x1b0437881f70841 0xa7c01b40878c82 0x14a414240378682) (w 0x65c0d685030cc2 0x191425984b70892 0x15042ca833d068a 0x1eba0fbc63d0d1e)) (q (w 0x108212ec63d0d1e 0x1b0424f813703ee 0x1b2c32085b7006e 0xc3421040378c7a) (w 0xde32086c1006e 0x4de2ae85f304b9 0x19c41fc84d50d26 0x199c33780370a36)))) (q (q (q (w 0x127c3788665025a 0x21c32086c1001a 0xde28d8670801b 0x4b4333800d07ea) (w 0x140c3d58504801b 0x1972043c55d0be6 0x131c0da81f3041a 0x1a8a0f9c2130162)) (q (w 0x1bc4006866b0686 0x130c0468364801b 0x16e421281f7898a 0x135428184510dae) (w 0xfe431e868f0c2a 0xd041a1813707ea 0x108426a83f507f2 0x199c337851f0cda))) (q (q (w 0x1b040068397025a 0x4b433380370c82 0x34e0698732826f 0x198212ec3730015) (w 0x11cc2968253025e 0x148c32f8425082e 0x13541fc83bd072e 0xf0c32683fd0caa)) (q (w 0x1b542db81f70cce 0x18f43a686410c2a 0xfe426a86d70b72 0xdc1de83bf072e) (w 0x199c006866f026e 0x199c28f866d025a 0x4de398800d825a 0x17da0f9c1f30739))))) (q (q (q (q (w 0x18bc29742d58abe 0x197c0d6875a8613 0xd143228523096e 0x7dc23982af067a) (w 0x157436b85a50b72 0x14ac29784810912 0x190430a86d50b6e 0x199c216863d0e9a)) (q (w 0x13541de83b5077e 0x1c340fb430d8cda 0x1b5429584250912 0x19a431e874d0c2a) (w 0xefc33684d5061a 0x1ec2186c3bd076a 0xc341b883af0786 0x4b433386f1001a))) (q (q (w 0x18a209bc66f026e 0x130c26281f7011a 0x10dc01984fd028a 0xa74005865d0862) (w 0xea41d38025018a 0xef41da83af0ef2 0x55a046c3c30c9a 0x4b609b8671025a)) (q (w 0x1dfa09bc4d50e95 0x4b43358343001a 0x4b615e83aa801b 0x2f606180bd0015) (w 0xe6a061c23f07ad 0xa5c3de41f7854a 0xa54230860c847f 0xc3628e865e857b)))) (q (q (q (w 0xa6a192c1c70415 0x116a1aac40107fe 0xfd41fc83658ac2 0x107c210815d05a2) (w 0x182c36084a50952 0xa3a1b4c63f0c82 0x1ba4346437b8456 0x19821ffc6550ce2)) (q (w 0xffe09183ff0256 0xff412d85df083d 0x105e09186548803 0xffc1a2864507fa) (w 0xd0c335833d0ce2 0x157a1ffc3450c8a 0x16840ad8199043a 0x94c1e086bf0506))) (q (q (w 0x48432286610c9a 0xfe432a8123024a 0x107c21083fd07ea 0x1504360859507fe) (w 0x199c291865f0c82 0x9c0a7415b8ce2 0x7320ccc441087e 0x876108820f03ba)) (q (w 0xea20adc15702b5 0x1e2a012c0250c46 0xf0608f83ab00c6 0x12cc0b487b906ad) (w 0x8dc33043ff896a 0xf1c1e2829a88a3 0x11661cc84c2878f 0xafa0cfc465033d)))))))) (q (q (q (q (q (q (q (w 0x1a1a230c43f05b2 0x7a2232c38b0636 0xe9a294c29708d2 0x94c141425d84ba) (w 0x5760ae83648507 0xd9625284a905a2 0x14b627882270a21 0x8422a0c5d70ec1)) (q (w 0x15e42524561838a 0x1b542ee860b0a56 0x1dac0a045798bb2 0x16561a1841e8af7) (w 0x6240d745b98cd6 0x120c25f85548313 0xbc433585fd0686 0x19b40ad83eb0b52))) (q (q (w 0xe42448598835f 0x11fc23c82a70542 0x117c33484250862 0x17b42fd8713035e) (w 0x1d341ae83630ba2 0x342d486410c7a 0x56c1f582f10cda 0xffc33540398892)) (q (w 0x13cc29584810906 0x145414b829909a6 0x1a6c31681e90a1e 0x56c1f5800d0646) (w 0x156a01cc6710072 0xf642d0803501e6 0x5600a835f053e 0x6be13882730281)))) (q (q (q (w 0x6bc29c84ef0f49 0x147432f80150cca 0xf941f383ed0caa 0x5614e83cf0cda) (w 0x18dc1af82c70f51 0x120424280150b52 0xd0c34284a50652 0x10b422f84670cd6)) (q (w 0x112401c82f1001a 0x17442db869b0c0a 0x9c6336815b0c82 0x1cdc0ba83630ab5) (w 0xf9c28e85a10cbe 0x16a2139c47f07d2 0xa8433282730f46 0x10c414e82a5054e))) (q (q (w 0x17ec1388669084a 0x1d342e885ed0c2a 0xbc433686410c7a 0x9c6224803902b6) (w 0x57214fc4950af5 0x1a1425484a50592 0x120414f866b0686 0x1d220aec42d09f6)) (q (w 0xa7e259843f067a 0xa7400a81650885 0x19ac1a186850652 0x1454278815d053e) (w 0x561f383e90a1e 0x6e432e822b0f65 0x134c10984c5047a 0x147432f850f0a2a))))) (q (q (q (q (w 0x54334842508fe 0x16dc2e886150bf6 0x18f43a685930c0a 0x10ac336869b0c82) (w 0x3401c815b05e2 0xa7c335401584e2 0xc1c0ae8501047b 0xd74332819f0536)) (q (w 0x18142db85d106be 0x19b434d86410b52 0x540ad82f10856 0x9c428784f109de) (w 0xc320aec039001a 0x143c26984c50482 0x18542fd83d708fe 0x190431e874d0ba2))) (q (q (w 0x540ae8669084a 0x19b4006803904e2 0x164200ac15b05e2 0x56c00a8039875e) (w 0x9060d7853882bb 0xf941f684810caa 0x18141a18637094a 0x117c233869b0cd6)) (q (w 0xebc0ad84490a12 0x340ae8671002a 0x1a1424c823c84e3 0x10fc3b6829d0282) (w 0x5400683c70a5a 0x16dc138815d0ce2 0xc8c230423d8c82 0xa7e2158271002a)))) (q (q (q (w 0xc9c335833d0971 0x66414e81630d0a 0xa7c11e843f0882 0x9c421586410b6e) (w 0x7da11ec15b05e2 0xebc39841f786be 0x9ca00ac01504e3 0x109417882a70542)) (q (w 0xd040098272853f 0xa7c193832d086e 0x10940ae8671002a 0x17b430a85fb05e2) (w 0x18f43a685b70ba2 0x56c11e86690c82 0xcf425b40158cda 0x5763b5819882b7))) (q (q (w 0x50211ec2df0579 0xedc210429f892e 0x1e72153c2310c9a 0xe432143ff8686) (w 0x5428c8671002a 0x14ac19e870a8073 0xfac2eb862d0832 0x1dbc269869b0887)) (q (w 0x3431b866b08be 0xffa233c3eb0072 0x117c34d866b0c0a 0xc9a1ffc00d0892) (w 0x22c1b38341058e 0x16a4244871306f2 0x143c269852b05e2 0x190431685b70ba2)))))) (q (q (q (q (q (w 0x3400a84bd0d36 0xffc23383eb0072 0x16a41ac876288cf 0x175c1f585b8892f) (w 0x125a24cc6710d36 0x34191849908d2 0x119c33283eb0072 0x175c2ca44678ce2)) (q (w 0x125e338869b07d6 0xc9c1bc82c706cd 0x5a43dc43678832 0xcf41a284bb0c8a) (w 0x1224389808b06ce 0x125c33582f10b52 0x134c276852b0902 0x1744233850f0a2a))) (q (q (w 0x19042eb862d0b6e 0x3400a84bd0d36 0xd9e33883eb0072 0xcfc01a80130b31) (w 0xcb41ad83610682 0xbc42d4859b0e26 0x19042e885b707d6 0x17b41528435054a)) (q (w 0x11241ff863d0cd2 0xe4287800c867f 0x12cc1cc869c801b 0x18b429584810886) (w 0x16a4241866b07d6 0x34269852b05e2 0x1a6c320862d0b6e 0x19c41b3833f07d6)))) (q (q (q (w 0x5428c80150c86 0x56133828e801b 0xcda01cc4690c19 0xb9c2cb433f80d6) (w 0xd6e07884168683 0x1b0c1cd834107a5 0xadc21f43418b82 0xf601e82f886cf)) (q (w 0xc7c3068317091d 0xb643b342f98966 0xd640124379866a 0x1094218402587a6) (w 0x1b1c1ffc29d0cd2 0xffc1d34417866a 0x1cd41ffc3590f0e 0xa0a221c41705ce))) (q (q (w 0x4841088661042a 0x3241d4809d024a 0x19a421a81430b56 0xcd419b86c7053a) (w 0x198a141c00d0cc6 0x17b4224800d0886 0x16aa221c66d0c7a 0x13cc289446786de)) (q (w 0x68c11a8141091f 0xae435683aa892f 0x110e22186708933 0x14ac24084b30c75) (w 0x143c269869b0c5a 0xf4a221c6710886 0xffe20b82e707fe 0x16840a0817d0abd))))) (q (q (q (q (w 0x19ac32e844d045e 0x197c25981b70372 0x13c4224851d0a66 0xa6c0ac835d060e) (w 0xac421b84c3098a 0x19a43d28425053a 0x14541b384d309de 0x10ac1ff84490a1e)) (q (w 0x110c1e7800d0cc6 0x18542f686410ba2 0x1972221c66d0c7a 0xcf43bf4145828a) (w 0x110e1388443089b 0x47a279c5ab0675 0x117c0a8450181ce 0x1454107855588d6))) (q (q (w 0x19741a682310cd6 0x154c03580bb0c8a 0x107c1d080b10106 0xcd419b8759053a) (w 0x19aa041c00d0cc6 0x2ee224845f0f3a 0x2ec28a82a702b9 0x112415484308177)) (q (w 0x134c044850f0aa6 0x22621284c30992 0x130c26481d109cd 0xd44277829a854f) (w 0xd94335834f0ede 0x2ec33882a708e6 0x20c19e80890cd2 0xbb436b82930c32)))) (q (q (q (w 0x13ec00686630856 0x18142eb83b10766 0x18542f685c70d36 0x1cc41db864d0c7a) (w 0xf4c1ea803b05ce 0x19b41af86410ba2 0x20e3a183d28077 0x9c4221803b0cc9)) (q (w 0xbec3a884168077 0xa6c22485d70bda 0x67c1b3869b0c7a 0x19943c3836b0856) (w 0x22600686630cda 0x19821b2c3b70f21 0x94412981970d76 0x19ac3188483094e))) (q (q (w 0x1a6c302844908be 0x1454118815c8887 0x144c0cd845082bb 0x60c26984dd0abe) (w 0xd1c253852b0b42 0x117c33586310906 0xedc326815d0892 0x2ec31683b30762)) (q (w 0x1cc434d85d70c0a 0x224215851b0ce2 0xec33382710cda 0x14ac306863a8113) (w 0x143c0f484d30532 0xa7412e40bb8ce2 0x109420b843105fe 0x146c05d41838932))))))) (q (q (q (q (q (q (w 0x66e33681830892 0x197401981bb0ab5 0x31431985a70992 0xe9c1d582ab06b2) (w 0x10cc14e82c70036 0x66a062c6650862 0x18b42f6841f067a 0x199434d863d0bae)) (q (w 0x66e333800d0cc6 0xa14398852708b1 0x12dc0cb84970cc2 0x14a423584810536) (w 0xb9c17d85fd08f2 0x1124218829d066a 0x3433186710176 0x1a6c3168593084a))) (q (q (w 0x17ec31e86150bda 0x66c28d866d0e9a 0x175c3a886670cd2 0x9c401d80890d36) (w 0x12643ca83388077 0x12a2044c2b70d8e 0x6415640bb8812 0xeaa0cdc39d0736)) (q (w 0x1e1c15b8089012e 0x6ee37887308113 0x7a614b82b10f49 0xf0c1d580bd0c99) (w 0x126400540bd875e 0x1a3c354850684bb 0xd6404e83d30b9e 0x53c14c87070eea)))) (q (q (q (w 0x12400f83030016 0xce431283af05c6 0xec33780890d8e 0xadc22381670892) (w 0x34331842b06ce 0x34439e42858cce 0x343318467055b 0x53a228c01f029e)) (q (w 0xf4c0028359055a 0x114419d82e70606 0x59c20c85d70d86 0xa6c19e8667088e) (w 0xec15b86ab069e 0x10ac1b3828505c2 0x1f0a142c00d0cc6 0x2f41d5864d000a))) (q (q (w 0x1cf205ec3af0786 0x2c0a7836b0196 0xbec17f801f0536 0x224363833905c6) (w 0xda156c167056e 0x176c347850309aa 0xa14156833d0832 0x111c2248167017a)) (q (w 0xec33782b706ce 0x34331842b0cda 0x1072142c03b0376 0x13f43db42ad8d2a) (w 0xf0c32683ff06d7 0x198c3338731075e 0x19042e88425001a 0x19a431e86150bda))))) (q (q (q (q (w 0x60a1ffc66d0cde 0x2341ac84c309fa 0xffc1e78731075e 0x17b4212800d0cc6) (w 0x19bc334863d0c2a 0xdac062408d8cda 0x10641d783c30c9a 0x341cb808d067a)) (q (w 0x17b434d85d7084a 0x19bc334863d0c2a 0x5fc23d408d8cda 0x55409c8487094e) (w 0x136428384330b1e 0x112c1a4834709ae 0x1814212866b0bc2 0x18f42f6869b0c3e))) (q (q (w 0x316334874d0bf6 0x1692046c08d0375 0xa1404641558aba 0x9b40a0403b8076) (w 0x1b0420e408d84de 0x60e1af834082ff 0x138a142c151041d 0x11121a0c58f0c36)) (q (w 0x1d44044436b8892 0x143c265815c87ff 0x19941db864d0886 0x148432f86a107fe) (w 0x19c40068663075e 0xbb41a0415d8cde 0x1d1c29580c306fe 0x181431685d10bf6)))) (q (q (q (w 0x1a6c320874d04ae 0x197c33384830c62 0x19ac25e85210a3e 0x5760ae86690ce2) (w 0x7660ec837f0681 0x95e1ba80cb0751 0x76629881d90a55 0x146401d815d0e61)) (q (w 0xadc15a415d8076 0x19341d7800d0cc6 0xd0627d86f10786 0x191422781330cc1) (w 0x1814252834d068e 0xefc33884830d36 0x19a422583c30c9a 0x57433587310682))) (q (q (w 0xcda0aec03b0a32 0x1bfa1a0c2fd00da 0x13341b3437f869e 0xffe22f876f0f0e) (w 0xea4289820509a1 0x972221c36d09d6 0xe212ec34f0682 0x50201cc29b06a2)) (q (w 0x5a414f44458352 0x12cc25c860d09da 0x5a622f876f0a2a 0x1d9c3c2851f0605) (w 0xe214fc039052e 0x95c221800b0682 0x126433783ff0852 0x95e0068663075e)))))) (q (q (q (q (q (w 0x941ba84730d11 0x147c333834104ba 0x76424084b30892 0x175c25e841f059a) (w 0x19042e8869b0c5a 0xffc334863d0bda 0x34331866f075e 0x2540e44025860e)) (q (w 0xea428984d10a42 0xe41b684eb0393 0x10a43388257004a 0x198c33783af07fe) (w 0x110c0e44025801a 0xd3c01c836d09d6 0x198c1ff8429004a 0x961d7866f001a))) (q (q (w 0x164009800f00e9 0x3d407886450ab6 0x15a4290865f06b6 0xe642248197086a) (w 0xf5c25984b706c2 0xb9c18b848b07a6 0x1d9c2d081d90cce 0x12f414a83070b7e)) (q (w 0x19a433283b10766 0x18b42e885ed053e 0x1a6c320863d0ad6 0xebc012867102d2) (w 0x113400686630cde 0x14640ae803b0e62 0x1e4c363400f8076 0xdb41bf4013856e)))) (q (q (q (w 0xa0a012c7870112 0x96c061865505ce 0x1204295853109fa 0x107420f833d0e42) (w 0x1b8c31e85ed09f6 0x180a02cc74d0bf6 0x16419e82950562 0x164c2eb862d083e)) (q (w 0x147c32f86670d36 0x3433180250a42 0x48432640258ce2 0x1d627d81ba80b3) (w 0x1d2061c0bf0419 0x57401d8271004a 0x3e01d8519001e 0xf2012c4090841))) (q (q (w 0x17ec305847b0e8e 0x10943a6863f0bfa 0xee3358483001a 0x183201ec45f06cd) (w 0xa7417d84310892 0xf8a03ac339066e 0x2f207ac3ad0666 0xadc1b3844708c6)) (q (w 0x21a05ec03d0cde 0x187c2108503059e 0xdcc07a415d8bae 0x16120b4c5ab0192) (w 0x197410a82530372 0x48405880d10cc2 0x3fc0b4811f024a 0xda20b4c5230cbe))))) (q (q (q (q (w 0x175c1a686b1076a 0x19ac01d84830d36 0xcf41ac82f88077 0x175c2e384210736) (w 0xaec22f869b0c82 0x10ac22f843f053a 0x199409186450076 0xf941fe865502d2)) (q (w 0x19b4333800d0cc6 0x3c1f583f507f2 0xccc08f41bb8ce2 0x7261ac80b107c6) (w 0xb240f9843f073e 0x140c04385050892 0x13d41ca4087885a 0x27c09081c10796))) (q (q (w 0x53c14d80c70152 0x7c1ee82fb0b56 0x111c19a833908c6 0xaf421580ff087e) (w 0xe7c0e4839a83b3 0x108419e81d9053a 0x18e404386270d82 0x19bc26a815d0b82)) (q (w 0x127c215842d0376 0x3fc09186450076 0xff432a81690cca 0x199c006866307ca) (w 0xfac1fa83f90cda 0x11fa043c671001e 0xcd42ad82e702ea 0x1cba07fc29d0552)))) (q (q (q (w 0x117400b8159028e 0x3fc21b8431073e 0x16ac2be85f50102 0xd2c03a85a10b1e) (w 0x17ec2f68421067a 0x1d3431e85d70b8e 0x19a4212869b0c82 0x127c291865f010e)) (q (w 0x199409186450076 0xf941fe865502d2 0x19b4333800d0cc6 0x3c1f583f507f2) (w 0xedc02c40178ce2 0xf940b48665002e 0x199c336800d0cc6 0x19c41fe865507d6))) (q (q (w 0xfac333851f001e 0x1a6200bc00f0ce2 0x175c21086b1067a 0x19ac00686630d36) (w 0x1661c183768077 0x124005801d0e7a 0xadc36380890672 0x198c15b803a8093)) (q (w 0x25c3c3403b801a 0x199203ac2b70756 0x2443ba403b8076 0x7c14c8117029e) (w 0xce400980490632 0x10fc22381670d8e 0x1e1a009c2b70856 0xa6c29c8387071a))))))))) (q (q (q (q (q (q (q (q (w 0x6bc009834f095a 0x10fc01e87bf02ce 0xf9401d842b088e 0x199c1f68655002e) (w 0x3433182b7001e 0x24c39e40138cca 0x134189403b8136 0xec02485ab0676)) (q (w 0x198c33282b70026 0x6c2184013801a 0x11e413984a10866 0x109406282a707a2) (w 0x19042e886690a4a 0x17b43a686fb0bf6 0xd242c7861b0c7a 0x3c1f483e70cd6))) (q (q (w 0x5c34d85d70842 0xd8c00d855a807b 0x5d421984310c02 0x197c22484910e6e) (w 0x11fc28e84b30302 0x180c173849308f2 0x199c1f48525066a 0x27a024c425093e)) (q (w 0x134c0da83a501f2 0x130c264836f0152 0xb9c1e883370b56 0x120424984790536) (w 0xac421884490966 0x108419e8049053a 0x17442fd86fb0bda 0x19043a6863d0bae)))) (q (q (q (w 0x19a401e84250d36 0x1954332866d0026 0xf9400b866707da 0x4e0068663001e) (w 0x8c0a782070a25 0xeac1c386ab02ce 0x111c21f80bd0f4a 0xebc15b8787047e)) (q (w 0x9cc0688144807b 0x130c1ac83d10752 0x1124168850f09a6 0x17bc21884370cde) (w 0x10941d78017001e 0x1bec2fd86410ba2 0x19a431e85ed0e9a 0x112c3d182a6810f))) (q (q (w 0x186c155801b0866 0xb1c36b858f0b06 0x14943358087053a 0x3c1f383e9002e) (w 0x10941d7800d0cca 0x18f42f6874d0df6 0x1d4c120401b8cd2 0x1932043c4ef0e56)) (q (w 0x21c33783c3056a 0x1241a783510536 0x199c1f6865507ca 0xf443d34049875e) (w 0x17fc22e84fd0986 0x10c4168858f0bea 0x6c24f8049053a 0x17442fd86fb0bda))))) (q (q (q (q (w 0x1094320874d0c7a 0x4c215803d0cd2 0x149400686630cca 0x19b41f383e9002e) (w 0x1082009c00f0cce 0x160c0cd401b8eee 0x171c30b403d8dae 0x10841a4803c8093)) (q (w 0x1a6c32085d70b8e 0x53a043c00d0cd6 0x58c0c881410a5a 0x108419e84b90966) (w 0xaec1cd86cb0bb6 0x117c21f8441053a 0x124c26982408113 0x10fc301850308c6))) (q (q (w 0xe6c01e829d0592 0x175c2ed85c10d1e 0x45a048c663085a 0x5740f586c30c56) (w 0x6bc29c84d309ee 0xa6424982e70632 0x10fc301833508c6 0x127c216842b0cce)) (q (w 0xb9c19f40938cde 0x6ba04bc35b07b2 0x26e259853908c6 0x3e403080a9022d) (w 0x35a030c5ab00da 0x2ac32680b70056 0x45c079855b0142 0x13402183d90066)))) (q (q (q (w 0x18419b82e70606 0x125424985370536 0x19141a585a10136 0x1b8c0ae84d3012e) (w 0x17242e185c10ade 0x24c14e82b30736 0x147432f80910842 0x127c1f6865507ca)) (q (w 0x10b404380890cde 0x10ac00783e907ce 0x4c336866706be 0x1860068663002e) (w 0x10fc0a584ad0481 0x134c0928217088e 0xa7416485070a06 0x1704347839b007a))) (q (q (w 0xcf421085d70bb6 0x198c044866f085a 0x34216808700c2 0xf9c1f4801707ca) (w 0xd7c00783ed0caa 0x10ac333866d0026 0x9cc17b855a801b 0x6415180850b42)) (q (w 0x1bec1ce839b0992 0x1d342e385d10bf6 0x3433484250c82 0x3c1f383e9002e) (w 0x199c336801306be 0x19343e2800e801b 0x199c009800d076e 0x5c28c80170a36)))))) (q (q (q (q (q (w 0x3e1af839c801b 0x2a009c35f0735 0x1b941d0401785fe 0xeec337401987a6) (w 0xa2c2848538807b 0xa3a030c4b70966 0x14dc11a8511095e 0xf5a042c533092a)) (q (w 0x19542eb80f10d86 0xe2c14d84050836 0xebc03082e307ca 0x214259851d0cbe) (w 0x152c33785470ce2 0x153c33585510cc2 0x2262788512810f 0x19141a28087046a))) (q (q (w 0x5ac0d181ad0282 0xbc404284b70966 0x152c33785510cc2 0x151c338854f0cd6) (w 0x5042788516810f 0x12e424a81a9046a 0x23414740918966 0x24e258850d08d6)) (q (w 0x2340a084f10a71 0x24c25a85cb0346 0xd5a049c08508ca 0x142c29c831b0256) (w 0x12c4235808d051e 0x8d204bc08505c2 0x25c25a85150346 0x198c04380850126)))) (q (q (q (w 0x152c33785510cc2 0x151c338854f0cd6 0x1112043c00d0cce 0x21403040978346) (w 0xa4c30c84e680c3 0x6e41ae834b098a 0x1bec32e83d50836 0x3c410785d10d82)) (q (w 0x5441d185f10bd6 0xcd41bc84170caa 0xc1c18a84050eb2 0x19a414d81cf084a) (w 0x117c23481410c8a 0xa340d181ad0892 0x197c25b84b302d6 0x146428e80850cda))) (q (q (w 0x199c03083e50716 0x152c33785510cc2 0x153c33585470ce2 0x15443308093075e) (w 0x151c338854b0cde 0x502030c54f0cd6 0x12dc0d182350112 0x226048808508d6)) (q (w 0x214395808d0a71 0x7fc2b18430810b 0x1ad41d380b1053a 0x199405c85868123) (w 0x197432681b90122 0x8ac11b842501e2 0x19b432f84490426 0x146428e850f0a26))))) (q (q (q (q (w 0x100c1c2865507ca 0x13bc3b78669010a 0x2241a783510536 0x19bc335867100c2) (w 0x152c2a785470cc2 0x21c333800d0aa2 0x342a3803680c3 0x1b5438a400d80c2)) (q (w 0xfac01bc41d0bb2 0xebc335800d0a7a 0x19541a6840080c3 0x120c09581250c8a) (w 0x3429e85230cbe 0x129c293874a810b 0x14f4128828f032e 0x176430586d500c2))) (q (q (w 0x199c1f5841d0bba 0x19ac006853d010a 0x1862868449075e 0x2161fe85df0839) (w 0xda030c0610ce1 0x944092865507fa 0x5ac0b6828f006f 0x19ac006853d08e2)) (q (w 0x18417183af0ce2 0x1444269874a80c3 0xe3427c40878a7a 0x19c2048c5110113) (w 0x1b54006866b010e 0x19541fe841d0bb2 0xebc338853d024a 0x2ec3584087801a)))) (q (q (q (w 0x1840434093869a 0x83c06381cc810f 0xff4184409b8416 0x2d417a854c813f) (w 0x37406d840f0146 0x2a629e82d30592 0x168417580570621 0x1d1c2d040578152)) (q (w 0xf1c1b383070cd2 0x10bc22d40a98a7a 0x1cec26082cb0402 0x199405c836501b6) (w 0x136c02b86630152 0x15bc27d866d0856 0x175c2e085e30b16 0x176436a852b094a))) (q (q (w 0x120c254819d07fa 0x1ac42ee860b0a7a 0x17dc006834d075e 0x9842af81390a42) (w 0x120c2548531033a 0x17742ec860b0daa 0x19541a686b107fa 0x14f409581250c8a)) (q (w 0x5f42cf8213075e 0x197411b864d046a 0x19ac043800d0456 0x1a9202bc0610ce2) (w 0xd2422b84df04c6 0x129c2958531068e 0x176430586d50952 0xff40e7841d0bba))))))) (q (q (q (q (q (q (w 0x4c40d086550282 0x14f40498645034e 0xa3c2418197001a 0x14f401b866f075e) (w 0xde33583af001a 0x148423d81730cbd 0x16842bb855f084e 0xd1c27084df0dae)) (q (w 0x12a4282845708aa 0x17e4305868f094e 0x14f42eb85dd0bb6 0x18633686090906) (w 0x1ce423d82ef02ed 0x15dc2bf85a1084e 0x98c12d85590abe 0x138426f848d0a62))) (q (q (w 0x112c22b845509aa 0x1b5434785070a0a 0x175c2ec85db0bf2 0x49432a83fd083a) (w 0x84c1d7800d0a7a 0x14c42518506810f 0x19bc04380368153 0xde338866b00ae)) (q (w 0x15e27084df0919 0x176436a853d026d 0x115c1118506810f 0x120c04940ab8a7a) (w 0xa3c0cb812b0c8a 0x19c4006853d0cd6 0x2ee07883d48127 0x1b5404982510e29)))) (q (q (q (w 0x3429e841d0bb2 0x1992049c6710cd6 0x112425540bd876e 0x107c2ee85150c16) (w 0x14f40958645069a 0x14ba062c197001a 0x115c27e848d04c2 0x182c36a84ab0952)) (q (w 0xd3420f85dd0bb2 0x4bc09986550c8a 0xef41df83c30c9a 0xa3c0cb80c50cde) (w 0x14ba062c00d0a7a 0x1912079c53d0f3e 0x107c07fc34d0256 0x14f407986350d82))) (q (q (w 0x3160628251001a 0x31433783c30f05 0x19c401b866b0126 0x3161fe875e8127) (w 0x182049c6710126 0x176c347850509aa 0x2a2030c00d0a7a 0x176c03086d50d1e)) (q (w 0x186006853d0bb2 0xd3420f84830af1 0x3429e812b0c8a 0x3ce290866c8153) (w 0x195412d80870cbe 0x14f420e8061024a 0x84c338866b001a 0x24c33580a90cde))))) (q (q (q (q (w 0x19c40628671006e 0x19bc06280a880c3 0x4a432680610786 0xde01b86710cd6) (w 0xcea030c2b90755 0x21e39182b907be 0x1b9a049c3ed0e89 0x56a054c01306be)) (q (w 0x1b0429584230902 0x31631086270daa 0x4be15285d503ed 0x4c61af85e503ed) (w 0xcec232804507c5 0x1c52099c2ff066a 0x17a09bc34d0d72 0x17e25b8321031e))) (q (q (w 0x1bd20a2c6130985 0x1c420a3c4d50436 0x134c2c4850f0d4e 0x56629f86f503fe) (w 0x2a02cc0590755 0x59c0a74095812a 0x7320a7c43f088e 0x56e108820f044a)) (q (w 0x19920aec5ab0e51 0xadc0a74169881a 0x5ce0e6820c82d7 0x108a0bac6c90e11) (w 0x1c220bbc7190812 0x21e08c8175010e 0x1c720aac1550555 0x84c0ac4175802e)))) (q (q (q (w 0x6e40a3866f0a26 0x19343368671084a 0xe4432e865f0cd2 0x5d406080b10536) (w 0x148c2c080c9019e 0xac414e851b0a3e 0xcdc18d833b0746 0x5c04387090366)) (q (w 0x47c38480c9019e 0xb6c1d54017810e 0x1c7c10e408785c6 0x1ca2060c51f07c2) (w 0x840f34017802e 0x1a920a3c3ad0752 0xdcc384415989b2 0x5a0bac73d0016))) (q (q (w 0xd2c387415d82ba 0x1b0437d84230992 0x112420b85f10bd6 0x136c09b866b063e) (w 0xc1c32a861104b6 0xa6c1aa84250372 0x197c33686710c8a 0x1ca403583970a76)) (q (w 0x147c29183cf002e 0x19a41ed83e50a36 0x46c07a838b0102 0x1ca41d683310562) (w 0x5741b983a9075e 0x20632e8017023a 0xf3411583550269 0xac4040820f01c6)))))) (q (q (q (q (q (w 0x3d41d683a90716 0x1ac08e811b06e6 0x2060ae80170e52 0x4de1b7838b0751) (w 0x4740ba80810e11 0x5c394806f00da 0x19141a685e88103 0x1abc27c85110cd6)) (q (w 0x7040b2816702c6 0x54409b829d0e4e 0x1cf407a83ad02a6 0x1c241b9851f0a36) (w 0x1bc04081430016 0x474394806d00d6 0x5e0b480170236 0x83c10580cd0129))) (q (q (w 0x4ec0b186068103 0x82c0668151027a 0x3142824095841a 0xb0a062c4d50786) (w 0x15437b40f585b2 0x28c08a405580a6 0xff420e413781d6 0xfb436283d68277)) (q (w 0x1d120a9c53f0a7a 0x99c0a0415d86be 0x93c29081ca82d3 0x646094866082eb) (w 0x66e178834502a5 0x1ed20cec0e30f69 0x14120d3c3ad03ce 0x7c0a841af855a)))) (q (q (q (w 0xd14178877a8367 0x6420dcc53f0a7a 0x8440e281bb8d66 0x27c03a86f08383) (w 0x1ba4336807109aa 0x1474290811f0ce2 0x24003853f0a7a 0x49c32a866f0d66)) (q (w 0x5440c8812101c6 0x704003822d0462 0x1a3c1b585068383 0x4b437884210bb6) (w 0x4b6337853f0a7a 0x199437882a50dc1 0xeac0e4c53f0a7a 0x7c010812d0cd2))) (q (q (w 0x148c1bb412d80c6 0x69c1d582c1052e 0x544334860f0392 0x16ac331834500c6) (w 0x1e5a0d3c1270c8a 0x148414341c987fa 0xa7437885070892 0x16c4347832b0782)) (q (w 0x72420f85d70bb6 0x19141a2812d034e 0x48409380e30caa 0x8b4109853f0a7a) (w 0x18c118866f0d66 0x6440e085ab0cc6 0x37e06f875d023e 0x38e1f583ed0cb5))))) (q (q (q (q (w 0x1502069c0d3028d 0x14fc29e83d50d86 0x19941af80f2825b 0x1df43338359033a) (w 0x6760c880df0d66 0xebc37880610cc5 0xfb40ce8745025a 0x40c07e800b0caa)) (q (w 0x1df43598667020e 0x37c07381910a7a 0x1863ae80bf0462 0x1954331819b0c89) (w 0xec09580df8cce 0x39c35987270cc2 0x2c04c810501f2 0x1cf40d9403b81a2))) (q (q (w 0x24e29e809281f3 0x39c393871d01bd 0x3ec02680d10256 0x1143b882030212) (w 0x39c06f41058076 0x1dc4095810901f6 0x1384229412d8076 0x141c33f82ed09be)) (q (w 0x1a3c24a83d70a0a 0x175c2ed867b0d86 0x5f40ca841d0a92 0x19f40a083c307da) (w 0x195c33b86790c92 0x84c29f853d0c9e 0xcf4200419180c2 0x19ac24a87410ce2)))) (q (q (q (w 0xfb41e184810a92 0x19343228669032a 0x50433786670caa 0xa24096871d0322) (w 0x8ac114828d0256 0x84c29f853d0ee2 0x13402580e700c2 0x114084804101f6)) (q (w 0x41410881dd0076 0x21c237403b81a2 0x14f41a286e08083 0x3c404940458a7e) (w 0x199c32a864d0786 0xf0c022404b8cde 0x19d4324867d009b 0xdc4036804b0c9e))) (q (q (w 0x18c04e81cd0016 0x13436c408786b2 0x1c4337864d0c8a 0xa740438727056e) (w 0x18c06883a90756 0xdcc1ac804a809b 0x562043c5ab0e7a 0x19b405582eb0df2)) (q (w 0x125416483710cd6 0xca428385050096 0x16c434783590ce2 0x175c2ed83ad0802) (w 0x654210829d0902 0xfc0238345008a 0x14fc29e80710cc6 0x195433780630426)))))))) (q (q (q (q (q (q (w 0x5f432280610c9a 0x19ac1a68696808b 0xeb419884b90127 0x1c9c0208669013a) (w 0x191402285ab010e 0x14fc0a0866f0c9a 0x8ac06880610426 0xebc32f8229044a)) (q (w 0xa340958289009a 0x1dc4092822b044a 0xee030803b0b02 0x1061ac83710095) (w 0x34c08f80c10219 0x197c09280410e46 0x1dc40ad800500c2 0x11601d800701a2))) (q (q (w 0x193432280930cd1 0xf84025404d8cde 0x47c1ac865f024a 0x1dc4022801f0e3e) (w 0xee01d80d100c2 0xee01d822b0ee1 0xec022c27d0cb9 0x21e05a86bc8097)) (q (w 0x12c01d87650ce5 0x12e17883268077 0x24e38f802700b1 0xd9a057c0af0751) (w 0xa6a03ac0750a1a 0x64c19080af06de 0x1ec03e8277080e 0x1d403883050246)))) (q (q (q (w 0x54408f824f033e 0x147400380090206 0x8e4290842b0a46 0x19c09a407b82ca) (w 0x9a408f801f0016 0x24c00540b5848e 0x2d412781070183 0x344030807b0282)) (q (w 0x148c36e820302ca 0x30203dc03b0a42 0x79412781070206 0xec291852100f6) (w 0x1ee36e820301a2 0x2d636e82450421 0x1a603380690015 0x1b7401d80d10169))) (q (q (w 0xec1268580816b 0x1b74068807b0422 0xfc08b81348183 0xeac010800b020e) (w 0x3441c18389070a 0x8e201fc37700d2 0x10ac220816d0a1a 0x84005806d028e)) (q (w 0x148c01f83a9075a 0x15840ee80b50182 0xec03d860f0422 0xfe36e80d100c2) (w 0x1ee02380210015 0x924005871f0421 0xeb403d8581020e 0x48c038407b81a2))))) (q (q (q (q (w 0x2bc08f816501f2 0x2408181c50ac2 0x1ee068807b000e 0x48c03e84070641) (w 0x62c03a8071060a 0x63411c819f0536 0x1474215817b027e 0xdd42d7811f02ca)) (q (w 0x7142b0837306de 0x34400380090206 0xec36e803f00f6 0x92c108400980c2) (w 0x47c023800b003e 0xec36e803f01a2 0x14841bb40478012 0x84401383ab0706))) (q (q (w 0x41c08582490016 0xfc03d8009008e 0xec03086dd01a2 0x93c04e81748013) (w 0x147418e8036807f 0xec29f850d078e 0xa6a023c009051a 0xcc4199872500be)) (q (w 0x5ac27c840703d2 0x47c215851d00e2 0x3241b783750756 0x8408f405f800e) (w 0x2c06783ab00e3 0xfc0c6817900be 0x2c15c80de807f 0x46408381030756)))) (q (q (q (w 0xec023803f01ce 0x4ac11a82330456 0xec29180090512 0x11e0678070807f) (w 0x33c0ba81790015 0xa2401f83ad0192 0x241158233046a 0x324057405f8076)) (q (w 0x1c60bc824b0016 0xf1428686ef006d 0x1c40ba80c90752 0x14fc28e805f008e) (w 0x8cc115803b00c2 0x24144828d046a 0x1c8c06f4047807e 0x46408381030016))) (q (q (w 0xfc291804701ce 0x494004803b0256 0x1674196403f8012 0x1e6c01d40478a7e) (w 0xdc062866c80bf 0x14f432686710cde 0x148403082130a7e 0x17c071803f051a)) (q (w 0x147401d8009024a 0xff434140098076 0x6ba01dc0e30cb2 0x3a01fc53f0a7a) (w 0x19b41db805f8b8a 0x2e429f853d0c9a 0x199c01d865d0c9a 0x49428e85230a42)))))) (q (q (q (q (q (w 0x18400486650dba 0x1d6132816880e3 0x1ee323827b0c95 0x144428982e308d9) (w 0xe3414b877280fb 0xf5a057c07d09f2 0x51421840b585e2 0x5611580148183)) (q (w 0x194a062c22b0a29 0x1942069c3b5076e 0x2740e640e38786 0x1a0204ec1e3099e) (w 0x832069c0d301c6 0x1e3406883a9013a 0xedc33786650b3e 0x1143b8864d0786))) (q (q (w 0x6ea04ec23b075e 0x82a04ec09d0476 0x1322071c09b048a 0x1261af800f0092) (w 0x1c6207cc6db0b01 0x150c2c640fb8a8a 0x3e208800e820b 0x97a01bc017006d)) (q (w 0x104c09841098a86 0x662088018821b 0x5da08cc547013d 0x5c026412d8a8a) (w 0x6e2a5801a809b 0x1002009c4110025 0x104405441318a8e 0x4be20a812e8153)))) (q (q (q (w 0x1e8209fc4110305 0x18c3804145803a 0xfec0c386a4828f 0x28c089811107ee) (w 0x3c40ae40e981d2 0x5fa088c09d0a7a 0x141c338862707fa 0x8940a0866f092a)) (q (w 0x14f410982290456 0x44e022809d0a7e 0x21629f853d0109 0x2140acc5370ce1) (w 0x1954089828f04a2 0x12e42248125013a 0x44e19e84b70902 0x56e04e825b0109))) (q (q (w 0x44e11d81130ee1 0x1cb20aec23b0ee1 0x4c43384169818e 0x5020b5c481092a) (w 0x7320b6c229044a 0x1e0428340998132 0x10840b585db0d1e 0x84c115816d0cde)) (q (w 0x11404e853f0a7a 0x5ae32a815d0226 0x6f40bac4770485 0x88c078813702a6) (w 0x19b428f85070cce 0x46427084d50892 0x19c425a815b07fa 0x9f40be826f0326))))) (w 0x15942b9825102ba 0x10842ed868f0bc6 0x14fc089853d013a 0x1378cde)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(4,14429921343),(6,770110),(7,12618090910408166268950),(9,12618090910408166268998),(10,9187347846252058771629),(11,95),(12,27808651550416138681237526),(13,4464634540575400067152),(18,1661898637552844880),(22,84629271881429188815798289),(27,16913400001),(28,9298280541962209190092),(29,138553096110173),(30,136345415245849),(31,4464634533977927442488),(32,614091709662140502060919414843),(34,12214329403),(35,227808473316528056540720521230),(36,284755831186615783449415794710),(37,12322848429636101726278),(38,9150666050924545441848),(42,15717511525130361974661126),(43,37783396502006285545832488),(44,73148055835491134084399250),(47,316947410142773538019747749910),(48,12416393279),(52,9799082127),(56,102816753827903),(58,106115557187752),(61,864791193677455376),(62,9187577558973266985127),(64,101167352037514),(65,38689094629935190389702730),(66,4612172455569883889693),(67,46524764892700989860755427303318700039),(68,1135041812513890484),(70,139101174472872),(71,116560246309013),(72,76171514204269013099806900),(73,73148055835466941607329927),(74,623991300155740482876634185884),(75,132504104632497),(76,1089973376486105243),(77,8929061902373466046630),(78,5973205051),(79,38690238436155800706056221),(84,34760011924706101771681818),(85,113643491664796120766554137),(86,131951059542065),(87,623997044361407791257462669479),(90,12765570287955624976410),(93,104575551798932480008347677),(94,14362026009),(96,35063091988392191936053318),(97,101167352135833),(98,1121523865061171383),(105,136353804386393),(111,8043708243432173985818),(113,8929075413172348158118),(116,47189804811292510751736979851627880460),(121,1532018),(122,1035947225669755014),(124,968376736503939206),(125,1657393389933035568),(127,12952936529),(130,14020088512500852293692),(132,309521584070549424159477661725),(134,284757342233196325944452268058),(136,34760011924705550405165085),(137,1085464272655867963),(140,4612208487667115458589),(150,4612194975768721883184),(151,284757342233196325944452268046),(152,4612172458869559615517),(153,8080651300866537078923),(155,5030634325932788828293968074874905),(156,222104838832168),(157,12987084357369613451293),(159,1022601344229814078840305811543),(162,118211594018951),(163,10334953487),(167,1040455772025569414),(169,3357667750071486357530),(170,25995004526041467670028294),(171,2072666),(172,15906349180),(173,563009331277553693),(174,12885418043),(180,101167352160403),(181,8892163906226560163899),(182,106115288719532),(185,73146875104243433853862034),(186,94904698567759420258140186),(196,864788446711185552),(204,1044962122311057576),(216,131954281685136),(220,3394610780563585507342),(237,129359342613637189834522644),(286,1135039612752437449),(309,103916398944347),(319,1751935443647545398),(322,8486331036854419374214),(328,12470512451469747757074),(343,6775131975356348764950071230414920),(351,8560329705974331457736),(362,198465338834984),(363,8486466158039661658246),(372,27506161805062804009533446),(390,2072634),(402,1094477526137757862),(435,1044962122311327951),(444,8486479672687237652682),(445,1121502422705299632),(448,126034796753829742013726740),(483,136903762043084),(558,891425031574052344718489616454),(560,8560329705974532849870),(574,932357836431835270),(583,1121515068766748853),(588,972895730972352647),(633,113813011087506),(640,10067492891),(660,9298280542513911234761),(662,1139547610493149365),(678,222652312666118),(682,1121528814004134022),(683,216055242899462),(684,213308745809960),(685,224851335921670),(687,224853617901608),(688,842273746773524627),(690,3547451),(691,2596457948432857965714303527542844),(694,3547409),(695,3547417),(697,3547421),(698,128452353245149422426865676),(704,118209782169742),(711,222656742391880),(716,3099395317538511470598),(719,136901681422399),(720,224306009833544),(721,118209983471679),(725,13892731023),(726,1035929081647349937),(728,3383631),(736,3383639),(742,113643749955257344492765209),(758,3449191),(765,3416427),(769,981899081869263046),(773,3481969),(775,1094477526070509718),(782,1040449725315334227),(796,3383667),(837,3383655),(839,3449209),(840,118207633956927),(850,3099395317540793450536),(856,1585329197550338065),(859,1121528814205984944),(862,5679292589441038684265956960772106),(864,3514721),(865,3383643),(869,3449175),(870,3088727),(871,113809789468811),(872,12618523257621661278230),(873,2892119),(874,3416445),(878,12886392895),(879,2892111),(881,3416411),(884,138548934615101),(885,13208413754460270542886),(886,9150670557827942449320),(889,981898531508961418),(893,3416435),(894,34760417784597621097512998),(897,14020102025498824900637),(898,13023977843318680387640),(905,1558314196654440474),(907,8486470663288824971398),(909,8486326530505945825414),(913,968389382498336903),(915,1035928531555762310),(924,1630371792168960074),(925,4722762847470978908182),(927,100949106390483070995275783),(930,4722780864069048614938),(935,567652471836961082712777695856753157824594),(939,113256610586695),(942,12215066687),(943,1581084),(948,1035929081647349928),(950,1121523315976364201),(952,12886425663),(964,1612380482799722594),(966,1121530462130938039),(967,12282159242),(972,138546586230899),(978,8929206035155875692742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1862150,get4 s1862150 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1862150 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19b433286d109a1 0x135405885a30872 0x77c338820d0416 0x14fc0a0808d0dda) (w 0xa3c022809d0476 0x57425a84d30cde 0x9d428c80e282ef 0x12d40bb813d02ce)) (q (w 0x10842eb85c10476 0x14fc089853d013a 0xa3c094864d026e 0x574092865502d6) (w 0x4c40ac4137808a 0x140c09b81318902 0x176c347828f0caa 0x274092816b0842))) (q (q (w 0x57429f81130a7a 0x14fc09841378cde 0x73400381508263 0x54a0acc1df01c6) (w 0x147c33380f102ea 0x2540ad81b502b2 0x117c235808d0ce2 0x4c425a8449026e)) (q (w 0x94421085e30aca 0x49432a816b051e 0x27411d853f0a7a 0x44e022815d0226) (w 0x27a098c2c10755 0xda04fc53f0a7a 0x4de089815d0a32 0x47c10681e30131)))) (q (q (q (w 0x26c0b385108133 0xdc046826d0a6a 0xdec09b81130476 0x4de0ae80450456) (w 0x199433383ed0221 0x462088c6550cda 0x27429f825b09aa 0x2cc03980d682a7)) (q (w 0x4e42a680a301d2 0x129428381d7030a 0x15cc2b7801b0956 0x2ac2ee860b0bc6) (w 0x27421085db0d1e 0x57200dc53f0a7a 0x1ce2928113006e 0x49428d85190221))) (q (q (w 0x2c406d40ab82ba 0x52c0b8820f0052 0x2aa014c28f011a 0x112402680290012) (w 0x176c2b7868f0a0e 0x193432286b10bc6 0x1cc33881290256 0x11404e853f0a7a)) (q (w 0x19bc089866b02ba 0xa8c00d4029826e 0x1e3c39d80330552 0x195404e853d0162) (w 0xd34094864d024a 0x1140ae812b0c8a 0x19ac09b866f0896 0x3b412140338226))))) (q (q (q (q (w 0xaa415184750036 0x50c0da86eb0866 0x1954019820f041a 0x84c1478251024a) (w 0x1a2c2f185650052 0x19bc22584a50bae 0x182c29e834d026e 0x4ac32286b10bba)) (q (w 0x14fc094864d013a 0x1140ae81130cd6 0xeb4020866c8037 0x1bac219829d084a) (w 0x1994068820f0286 0x49401482130036 0x191435885d70d16 0x14fc094809d0256))) (q (q (w 0x19bc225804502ba 0x19a4089866b026e 0x11428c80e30296 0x84c147808d04da) (w 0x57401b815d0052 0x65c07d401b8226 0x146433640298036 0xe0428d866706ba)) (q (w 0x193424285a1014e 0x157c09281290caa 0x19c404e818703a6 0x1a92019c2790cc2) (w 0x193408a821f014e 0x10609281290caa 0x49432a80f102ad 0x121c02082790cc2)))) (q (q (q (w 0x15cc13c8661090a 0xa401986710bc6 0x12a422b845509fe 0x6c0cb85dd0c16) (w 0x14f429f84190bb2 0x7440ba4029813a 0x90a020c4e504aa 0x13042af82590302)) (q (w 0x163c30d804109b2 0xf5c1be830b0b42 0x55c078853f0176 0x1b0c2f185650caa) (w 0x141402b86710bae 0x182c25485db0d1e 0x27429f84190bba 0x49429e801b032e))) (q (q (w 0x198422b84550052 0x2940ed402984f2 0x116a020c1b704aa 0x442cc405785aa) (w 0x29c051830f00a6 0x37406d807900ee 0x106020805702c2 0xac03b801101ad)) (q (w 0x45404580ed0aae 0x17cc0db81d5098e 0x57c019845b00ae 0x10b40cb809d0082) (w 0x1954336852509a6 0x684322817d024a 0x4a4326801b0282 0x1444274809b0296)))))) (q (q (q (q (q (w 0xdc02284490a5a 0x8ec337859f093e 0x262008c2790cc2 0xf2403b80d100c6) (w 0x191400882c505a6 0x52c0a081a10252 0xe3429684e90136 0x167c0628511006e)) (q (w 0x182c25480290cde 0x15b42b785730c72 0x175c2ee85d90d82 0x14fc29e84190bc6) (w 0x8ec00d8197013a 0x112402282790cc2 0xfb43af4011893e 0x4401b851b0cce))) (q (q (w 0x127c13c866101fe 0x70c082866c8023 0x14440f686d50cde 0x46420e84d30bb2) (w 0x14fc29e825b07fa 0x1140b68449013a 0x19ac0d181a90282 0x195400d828b0022)) (q (w 0xa613c8661024a 0x444078836701bd 0x146c28c842b0cce 0x19ac00d81ad0892) (w 0x198409286550022 0x13fc06c402b84f2 0x8342b7866f0162 0x2840f085e30a22)))) (q (q (q (w 0x464014841d09a6 0xac338825b07fa 0x49409486550c9a 0x112404e853f0a7a) (w 0x6a40a0804502da 0x1984008866b0346 0x19c2008c01b04f2 0xa61fe83ed02ae)) (q (w 0x27429f853d083a 0x14f407f84aa8057 0x9e4330801b032e 0x175c01540118022) (w 0x94008402b8caa 0x14fc29e866b01fe 0x4613c8661013a 0x9e4330801b012e))) (q (q (w 0x34430e80de804b 0x199c08880f10e8a 0x27429e851b0a32 0x19540088029035a) (w 0x6c13c8661008a 0x82c21e84f28067 0x5a40e184d101be 0x14f43a28359004a)) (q (w 0xf5c17381ad013a 0xac361853f01e2 0x195400880290cce 0x6c13c8661008a) (w 0x83c21d8510804b 0x54c06883ad0cde 0xd64012866d0222 0x14f433380f10e8a))))) (q (q (q (q (w 0x46426980450052 0x27432a825b0a7e 0xa622f8510804b 0x147c33681530cde) (w 0x96c08c84d3004a 0x1954008809d0a7e 0x4401986708023 0x9e4330801b051a)) (q (w 0x4613c8661024a 0x44406887230509 0x1d1406f83590a32 0x146c33383ed01e2) (w 0x1954008809d0a7a 0x68c0b681a9024a 0x198400d81ad008a 0x1e24107402584f2))) (q (q (w 0x3c43a280d1097e 0x19a402286670222 0x175c34586550022 0x14f429f809d083a) (w 0x1d5c332402b8cda 0x83c04085a30266 0x10c41ac8143053a 0xac21284c90866)) (q (w 0x19bc288878d0892 0x1a2c31c866d02a6 0x134c2eb81b50386 0xff404f841d012a) (w 0x14f4012867104b6 0x44334809d0a7e 0x6a40a081250caa 0x8ec02281a302da)))) (q (q (q (w 0x9600d82790cc2 0x84c030822b0099 0x4413c8661008a 0x1c06681728057) (w 0x13a404d816302a2 0x112c337852d0a22 0x177430584ab0892 0x19141a6802b0d62)) (q (w 0x14fc29e80370256 0x6c0cb8045013a 0x19a413c86610476 0x46012866b0022) (w 0xc200dc0090419 0x68c00a402585ca 0xc61e180848057 0xce1e183fd007d))) (q (q (w 0x50201fc2630271 0x4041274041837e 0xc94011820c808b 0x104106404d838e) (w 0x3a011c0230292 0x7410740538776 0xb7c28a401f803e 0x6fc27c405785c2)) (q (w 0x32c1064073838e 0x83c0a5804080ef 0x2440624079841a 0x22428a408188d6) (w 0x4432f40858a22 0x24600b808d801a 0x117c0cc40958a3a 0x3c369841a812f))))))) (q (q (q (q (q (q (w 0x30a04cc0b9076e 0x78c057409b80c2 0x1b74006407d80fa 0x27e1c88072813b) (w 0x14441c582e30791 0x6ac0a040a18a26 0x117c28a40a3834a 0x1060208768814b)) (q (w 0xe001857101ed 0x109437e40a78116 0x9c38b40ab854a 0x102057c20f075a) (w 0x202020c22b0056 0x312040c229027a 0x5bc01240b988be 0x6e068801a804b))) (q (q (w 0x12a05dc01104fd 0x151c381404b8826 0x20604a80808187 0x17a04cc40d0131) (w 0x104c05a405f8816 0x1262088048816b 0x3e206bc3450651 0x34408d810b0126)) (q (w 0x51401080588127 0x1660c681408043 0x36637186fb0e9d 0x17a06ec4250091) (w 0x71400540df87d6 0x1d603a808c81c7 0x13542ac82230065 0x3a613082630cda)))) (q (q (q (w 0x462076c5210119 0x2ec26a83c301d2 0x3432a866d0c9a 0x19c414081ef0252) (w 0x1474076866f024a 0x71403b408d811a 0x71c38d860e80ef 0x71406587268177)) (q (w 0x71438d85608197 0x3b605f813481d3 0x4c2078c393022d 0x1c5c1bb82970706) (w 0xb6416e80e481ef 0x3ee215844681cb 0x422010c0070041 0x404340ff8442))) (q (q (w 0x21e00283028003 0x159a080c7990cd9 0xbc439c4109802e 0x27600b809c8223) (w 0x316062846b0081 0x2d401a8065014d 0x16c4361832907a6 0xbc41a2841f0bae)) (q (w 0x5c0064035802e 0x29e00b8420801b 0xf4a089c01707a9 0x5c20f4119802e) (w 0x4a600b83a08237 0xcaa098c0170651 0x5c1964133802e 0x4e600b82ae826f))))) (q (q (q (q (w 0x35a09ec0170e7d 0x5c09d40d7802e 0x1d600b80748277 0x23206cc01701b1) (w 0x5c041408d802e 0x20e119848e802f 0x3ea00ec01d0041 0x112010c14d0576)) (q (w 0x1732022c269038a 0x14e02984d50d9a 0x46207dc3eb01b1 0x35a0a2c5c30dc6) (w 0x14f41a2811b0dbe 0x9e01386f281af 0x40c0268093041d 0x14f40064093819e))) (q (q (w 0x3d404383788293 0x1402043c603078e 0x3d6097810d00c6 0x292086c2f10261) (w 0x4ea014c0290112 0x1b4c00740898e0a 0x232007c3b7014e 0xbc407a40a58456)) (q (w 0x4c1af8144814f 0x10604080408027 0x38a040c09f0141 0x3c403940a1819a) (w 0xe3c08b409f813e 0x9a402e83c90102 0x28408380bf01a2 0x214235814108d2)))) (q (q (q (w 0x2060df8205038e 0x28c03f83530601 0x148c08e813500a2 0xa6408380bf037e) (w 0x1402080bf004a 0x11ac0a080a102f2 0x8140df8029010a 0x199a071c081038e)) (q (w 0x19b4332866901ba 0x38c02d813481bb 0x11a405f80810792 0x50405080d10082) (w 0x6fc014808508d6 0x1932040c1c7040a 0x10407640bd817a 0x8140e381bf0052))) (q (q (w 0x9a402e809e8053 0xd4c29183008083 0x19c02d807f00a2 0x2fc01281070146) (w 0x6fc0a08179000a 0x1cc14c80410052 0x11ac0a080810a26 0x8140df81c7010a)) (q (w 0xa628e80a1020e 0x34405881b501b9 0x2fc06880bd038e 0x199400986668083) (w 0x48c01d80bd0cda 0x65401b80138362 0xb9c02182fd0936 0x5409a404382f2)))))) (q (q (q (q (q (w 0x560c7805d00b6 0x9409a801300fd 0x41c02882e7000a 0x14741348042800b) (w 0x1b4083801500a2 0x99c021401382f2 0x1441978013000a 0x14740a08179002a)) (q (w 0x111c220876d053a 0x8240df806d0082 0x41c05f80d10052 0x160e3842b0142) (w 0x19ac3338343001d 0x198c326866d0cca 0x52405f80d10162 0x160e38029000a))) (q (q (w 0x52405e826b00bd 0x148c002400f8cca 0x8bc2358084800b 0x83c03c807c8027) (w 0x71c0a0822f0026 0x19ba009c005037e 0x12dc23584810062 0x5603a82510972)) (q (w 0x19bc10d83c30111 0x120425a844908d6 0x46c2ec86d50a62 0x94403a8015067a) (w 0x7bc3ae864d0a7a 0x561fe827b0cc2 0x195400a8071051d 0x7bc008865f024a)))) (q (q (q (w 0x40200ac27b0cc2 0x193410d80330a42 0x197c09286550eba 0x9ec33081ef0022) (w 0xbc06d40258ce2 0x7d4000c00102aa 0x4fc219843103fa 0x178c2eb856f0d16)) (q (w 0xebc043813b060e 0x144428984490962 0xff429e84d309b6 0x122400084368053) (w 0xd740fc81f103f6 0x36426280c306be 0x15bc34586390daa 0x4ec2f185d70bb2))) (q (q (w 0x621283fd0a7a 0x474064847d066d 0xa7406083590752 0x12c401c87a50932) (w 0x145404186650892 0xa400083af076e 0x19a421285230cce 0x504215866d012e)) (q (w 0x68c14681a90a42 0x943378037002a 0x19143ae864d0ce2 0x197c09286550256) (w 0x9ec33081ef0022 0x4418640018cc6 0x842000c001002b 0x2c2d5824d004e))))) (q (q (q (q (w 0x42c08381030f1e 0x9632e80110cbe 0x47c03780e90b55 0x19b4007824e804f) (w 0x2c429186670a42 0x34416b804f017e 0x3343c780c70b56 0x3e008865f004e)) (q (w 0x6d4002803d0091 0x2fc332864d001e 0x109401380b101a2 0x199c290866d0cd2) (w 0x3e008865f0a46 0x19bc330822100a5 0x14332864d011a 0x1b3c2c080b1017e))) (q (q (w 0x14f40e2800b0b56 0x1882013c0110cbe 0x14f411085cd01f6 0x19c4080866106be) (w 0xd3409640298cda 0x1adc05e866b015a 0x1140c4805907d6 0x19bc1138141026a)) (q (w 0x4432f86610052 0x6c33286670ce2 0x59405286450c9a 0x834108800b00d6) (w 0x9c04d86cf023e 0x148c333800f0042 0x4432f85210cda 0x2f406f40298ce2)))) (q (q (q (w 0x199404d80290162 0x3c01080270036 0x1484291866d0cce 0x19c4008865f0a7a) (w 0x19743318015004a 0x1410740018002 0x1c06540058416 0x560238000801f)) (q (w 0x2003c00701d1 0x6e4000401b81ae 0x9605c80c48043 0xda013c5450211) (w 0x16b425d4029812a 0xa5402b823d093a 0x23401480950456 0xe3406883c8805f))) (q (q (w 0x15540708511005e 0x8c009820d004a 0x25411580050056 0x160488029011a) (w 0x2ea009c1d3007d 0xa4409c4023809a 0x22c2ad85a70b7a 0x19ba012c7130232)) (q (w 0xa632a864d01fe 0x117c31681050cdd 0x9c08c866b0d86 0x195437482f107e6) (w 0x14843b8402b8a4a 0xa2018c66d005f 0xafc335852901a6 0xc8c015802708c2)))))))) (q (q (q (q (q (w 0xfcc332835f097a 0x9e29286e90caa 0x4018866100c2 0xa5c04780e48053) (w 0xafc21f80bf0136 0xd7c014802b004e 0x198400083230cca 0xfcc01040278062)) (q (w 0x18c03486450caa 0x1dc107814d01f2 0x1dc4013800901a2 0x1b7401884bd0856) (w 0x1ec1f580348043 0x429e80110246 0xa013c021021e 0x1d1405980b705e6))) (q (q (w 0xe1af805f002e 0xd7c29e80bd002d 0x5e00082f10cca 0x48c031801b0c89) (w 0xbc33680170b02 0x3f4090800105e2 0x2f400140178ee2 0x14f400885210cda)) (q (w 0x484326810f0002 0x82001c6650ee2 0x461f58027002e 0x5600a81470031) (w 0x17ec2f6811108b9 0x163c2d985b50bea 0x18c1dc83bb026e 0xfc4212811f014e)))) (q (q (q (w 0xa941af801507de 0x4a200bc00105e2 0x15cc365811501aa 0x2a408985d30b9e) (w 0x2bc332401986be 0x4191835906be 0xa8403181328037 0x39c07582e9023e)) (q (w 0x136c00d81130232 0x1b0c36a813d0a5e 0x46c2eb85d90b62 0x19b40938645068a) (w 0x14f403080bf0046 0x44334809d0002 0x149433086e90ee2 0x1992010c65507e6))) (q (q (w 0x6d40a180f70156 0x8341078007003e 0xc8c1e7811f0036 0x1dc4334809d0002) (w 0xbc400a4007897a 0x1a4433282a506be 0xfcc33086690002 0x199200ac0110caa)) (q (w 0x540038009002e 0x8432680110cd2 0xa9400c40078062 0x2404940158002) (w 0x2c01880150cca 0x1c0738103020e 0x1ba41f980210c9a 0x27433085250caa))))) (q (q (q (q (w 0x1e3b880110cd2 0x3c07b801d0b01 0x4191866501a2 0xc425e8771013a) (w 0xe5c1f580028013 0x1dc400380fd0012 0x15d2001c3cf0022 0xb435e80550912)) (q (w 0x14f410d850509c2 0x864009852e800f 0xc1c2d086bd06fa 0xebc003866f078e) (w 0x156c08f83a70162 0xa7415083590a9a 0x39c07780eb00c6 0x2d4086804b0232))) (q (q (w 0x15bc2ee813d05e2 0x175c36185b10bc6 0x193432a85d90daa 0x176c347865d0eba) (w 0x4ac32283450236 0xf3c092803b0002 0x149400180050a7a 0x33c215814e800f)) (q (w 0xa74012811f097a 0x39c077806300ca 0xbc405a810d0096 0x19542eb86c30b62) (w 0x4ac32283450236 0xf3c092803b0002 0x1c33485250a7a 0x1e00180050cca)))) (q (q (w 0x1934003809901e5 0x19141a280910cba 0x1d74092812b0076 0x140008525079e) (w 0x19c400686670006 0x429180908003 0x12a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  intro h23 h48 h55 h59 h61 h79 h80 h87 h95 h97 h111 h112 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u53 := (R (R (R Z4029 u23 23) u87 87) u117 117)
  have good : Claims4 f s1862150 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1365 u59 59),Z2364,Z3817⟩,⟨Z406,Z1606,Z2753,Z4122⟩,⟨Z650,(R (R Z1899 u97 97) u117 117),Z3091,Z650⟩,⟨(R u18 Z1083 18),Z2140,Z3553,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1413,(R u48 (R Z2460 u16 16) 48),Z3859⟩,⟨Z459,Z1752,Z2871,Z459⟩,⟨(R u80 (R u79 Z804 79) 80),Z1955,(R u127 (R u125 Z3163 125) 127),(R u80 (R u79 Z804 79) 80)⟩,⟨Z1222,(R Z2196 u59 59),Z3641,Z1222⟩⟩,⟨⟨(R u65 Z225 65),Z1464,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨(R u79 Z545 79),(R Z1795 u97 97),Z2922,(R u79 Z545 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2016 48),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1264,(R u48 Z2241 48),Z3716,Z1264⟩⟩,⟨⟨(R Z296 u66 66),Z1519,Z2679,(R (R Z4019 u23 23) u87 87)⟩,⟨(R u80 Z598 80),(R u98 Z1837 98),Z2978,(R u80 Z598 80)⟩,⟨(R u18 Z986 18),Z2077,Z3333,(R u18 Z986 18)⟩,⟨(R u82 Z1322 82),(R u125 Z2321 125),Z3763,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1381,(R Z2379 u112 112),Z3828⟩,⟨(R u1 Z423 1),(R u80 Z1644 80),(R u53 Z2761 53),(R u1 Z423 1)⟩,⟨(R u79 Z659 79),(R u34 Z1910 34),Z3111,(R u79 Z659 79)⟩,⟨(R u82 Z1103 82),(R u98 Z2152 98),Z3577,(R u82 Z1103 82)⟩⟩,⟨⟨Z141,Z1425,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3866⟩,⟨Z492,Z1766,(R Z2883 u55 55),Z492⟩,⟨(R u80 (R u79 Z809 79) 80),(R Z1982 u55 55),Z3196,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1226,(R (R Z2219 u111 111) u123 123),Z3654,Z1226⟩⟩,⟨⟨(R u65 Z233 65),Z1490,Z2647,Z3902⟩,⟨(R u79 Z551 79),(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),(R u79 Z551 79)⟩,⟨Z951,(R u48 Z2028 48),(R u63 Z3268 63),Z951⟩,⟨(R Z1282 u81 81),(R Z2271 u112 112),Z3724,(R Z1282 u81 81)⟩⟩,⟨⟨(R u79 Z331 79),Z1534,Z2690,(R (R Z4028 u23 23) u87 87)⟩,⟨Z624,Z1854,Z2992,Z624⟩,⟨(R u82 Z1007 82),(R Z2089 u33 33),Z3380,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),(R u48 Z2331 48),Z3784,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),(R u63 Z2394 63),Z3833⟩,⟨(R u65 Z441 65),(R u34 Z1720 34),(R Z2779 u50 50),(R u65 Z441 65)⟩,⟨(R Z692 u16 16),Z1929,(R (R Z3119 u123 123) u128 128),(R Z692 u16 16)⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3613,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1430,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z512,Z1777,Z2904,Z512⟩,⟨(R u80 Z817 80),Z1991,(R Z3201 u61 61),(R u80 Z817 80)⟩,⟨(R Z1232 u87 87),(R u48 Z2224 48),Z3680,(R Z1232 u87 87)⟩⟩,⟨⟨Z244,Z1500,Z2655,Z3929⟩,⟨(R u79 Z557 79),(R u34 Z1813 34),(R Z2962 u123 123),(R u79 Z557 79)⟩,⟨(R (R Z966 u81 81) u87 87),Z2043,(R u63 (R u48 Z3274 48) 63),(R (R Z966 u81 81) u87 87)⟩,⟨(R u18 Z1297 18),Z2281,Z3739,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z349 u87 87),Z1545,(R Z2699 u114 114),(R (R Z4033 u23 23) u87 87)⟩,⟨Z628,(R u53 Z1866 53),Z3004,Z628⟩,⟨Z1021,Z2102,Z3445,Z1021⟩,⟨Z1342,Z2337,Z3791,Z1342⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1402,(R u48 Z2456 48),Z3847⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z2799,(R u65 Z449 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1938 98),(R u127 (R u125 Z3151 125) 127),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1196,Z2172,Z3632,Z1196⟩⟩,⟨⟨(R u1 Z211 1),Z1446,Z2624,Z3881⟩,⟨Z522,Z1790,(R (R Z2910 u119 119) u128 128),Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2009 u111 111) u119 119),(R Z3229 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1248,Z2232,Z3697,Z1248⟩⟩,⟨⟨(R Z272 u2 2),Z1508,(R Z2670 u50 50),Z3951⟩,⟨(R Z588 u16 16),(R u98 Z1827 98),Z2969,(R Z588 u16 16)⟩,⟨(R u18 Z974 18),Z2064,Z3321,(R u18 Z974 18)⟩,⟨(R u18 Z1306 18),(R Z2302 u61 61),Z3759,(R u18 Z1306 18)⟩⟩,⟨⟨(R Z379 u16 16),(R u63 Z1557 63),(R (R (R u53 Z2721 53) u55 55) u61 61),Z4059⟩,⟨(R u79 Z645 79),(R Z1874 u33 33),(R Z3016 u114 114),(R u79 Z645 79)⟩,⟨Z1057,(R u34 Z2119 34),Z3496,Z1057⟩,⟨Z1352,(R u48 Z2343 48),Z3801,Z1352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1369,Z2374,Z3823⟩,⟨(R u1 Z417 1),(R Z1629 u16 16),(R u53 Z2755 53),Z4132⟩,⟨(R u79 Z656 79),(R (R Z1903 u97 97) u117 117),(R Z3092 u59 59),(R u79 Z656 79)⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3569,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1414,(R u48 (R Z2461 u16 16) 48),Z3860⟩,⟨Z460,Z1754,Z2872,Z460⟩,⟨(R u80 (R u79 Z805 79) 80),Z1958,(R u127 (R u125 Z3166 125) 127),(R u80 (R u79 Z805 79) 80)⟩,⟨Z1223,Z2205,Z3642,Z1223⟩⟩,⟨⟨(R u65 Z227 65),(R Z1472 u61 61),(R Z2644 u123 123),Z3886⟩,⟨Z547,(R Z1796 u97 97),(R (R Z2933 u59 59) u61 61),Z547⟩,⟨Z917,(R u48 Z2019 48),(R u63 Z3265 63),Z917⟩,⟨Z1265,(R u48 Z2242 48),Z3718,Z1265⟩⟩,⟨⟨Z300,Z1520,Z2680,(R (R Z4022 u23 23) u87 87)⟩,⟨(R u80 Z610 80),(R u98 Z1839 98),(R Z2989 u50 50),(R u80 Z610 80)⟩,⟨(R u82 Z997 82),Z2083,Z3335,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R Z2324 u111 111),Z3764,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1389 u95 95) u123 123),(R u63 (R u48 Z2385 48) 63),Z3829⟩,⟨(R u1 Z424 1),(R u80 Z1646 80),(R u53 Z2762 53),(R u1 Z424 1)⟩,⟨(R u79 Z660 79),(R u34 Z1911 34),Z3112,(R u79 Z660 79)⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),Z3579,(R u82 Z1108 82)⟩⟩,⟨⟨Z146,Z1427,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3868⟩,⟨Z498,(R Z1768 u33 33),(R Z2884 u55 55),Z498⟩,⟨(R u80 (R u79 Z811 79) 80),(R Z1983 u55 55),(R Z3198 u61 61),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1227,(R (R Z2221 u111 111) u123 123),Z3661,Z1227⟩⟩,⟨⟨(R u65 Z237 65),(R u125 Z1491 125),Z2652,Z3903⟩,⟨Z554,(R u34 Z1803 34),(R u125 Z2943 125),Z554⟩,⟨Z952,(R u48 Z2029 48),(R u63 (R u48 Z3270 48) 63),Z952⟩,⟨(R Z1285 u81 81),(R Z2274 u112 112),Z3733,(R Z1285 u81 81)⟩⟩,⟨⟨(R u79 Z335 79),Z1536,Z2691,(R (R Z4030 u23 23) u87 87)⟩,⟨Z625,(R u53 Z1855 53),Z2994,Z625⟩,⟨(R u82 Z1009 82),Z2091,Z3392,(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),(R u48 Z2332 48),Z3786,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,(R u63 Z2396 63),Z3835⟩,⟨(R u65 Z443 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2793,(R u65 Z443 65)⟩,⟨(R Z693 u16 16),(R u98 Z1932 98),(R (R Z3120 u123 123) u128 128),(R Z693 u16 16)⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3614,(R u82 Z1120 82)⟩⟩,⟨⟨Z194,Z1433,(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨Z516,Z1778,(R (R Z2906 u119 119) u128 128),Z516⟩,⟨(R u80 Z820 80),Z1997,(R u125 Z3208 125),(R u80 Z820 80)⟩,⟨(R Z1233 u87 87),(R u48 Z2228 48),Z3682,(R Z1233 u87 87)⟩⟩,⟨⟨Z249,Z1504,Z2656,Z3938⟩,⟨Z558,(R u34 Z1815 34),Z2965,Z558⟩,⟨(R (R Z969 u81 81) u87 87),Z2047,Z3317,(R (R Z969 u81 81) u87 87)⟩,⟨(R u18 Z1299 18),(R Z2297 u61 61),Z3741,(R u18 Z1299 18)⟩⟩,⟨⟨Z365,Z1546,(R u53 Z2706 53),Z4034⟩,⟨Z637,Z1867,Z3007,Z637⟩,⟨(R u53 Z1032 53),Z2103,Z3458,(R u53 Z1032 53)⟩,⟨Z1344,Z2339,Z3794,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1404,(R u48 (R Z2457 u16 16) 48),Z3848⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2800 u114 114) u117 117),(R u65 Z450 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1942 98),(R u127 (R u125 Z3153 125) 127),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1200,(R Z2191 u59 59),Z3633,Z1200⟩⟩,⟨⟨(R u1 Z212 1),Z1447,Z2630,Z3882⟩,⟨Z532,Z1791,(R Z2911 u128 128),Z532⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),(R u82 Z906 82)⟩,⟨Z1251,Z2233,Z3703,Z1251⟩⟩,⟨⟨Z276,Z1510,(R Z2671 u50 50),Z3960⟩,⟨(R Z590 u16 16),(R u98 Z1828 98),Z2971,(R Z590 u16 16)⟩,⟨(R u18 Z981 18),Z2065,Z3325,(R u18 Z981 18)⟩,⟨Z1311,(R u125 Z2310 125),Z3760,Z1311⟩⟩,⟨⟨(R u80 Z381 80),(R u63 Z1560 63),(R (R (R u53 Z2722 53) u55 55) u61 61),Z4061⟩,⟨(R u79 Z646 79),Z1880,Z3071,(R u79 Z646 79)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R u34 Z2122 34),Z3503,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩,⟨Z1353,(R u48 Z2344 48),Z3803,Z1353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1370,Z2375,Z3826⟩,⟨(R u1 Z420 1),(R Z1630 u16 16),(R u53 Z2756 53),(R u1 Z420 1)⟩,⟨(R u79 Z657 79),(R (R Z1904 u97 97) u117 117),(R Z3094 u59 59),(R u79 Z657 79)⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),Z3572,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1421,(R u53 Z2499 53),Z3861⟩,⟨Z471,Z1763,(R Z2880 u55 55),Z471⟩,⟨(R u80 (R u79 Z806 79) 80),Z1959,Z3177,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1224,Z2211,Z3644,Z1224⟩⟩,⟨⟨(R u65 Z231 65),(R u125 Z1480 125),(R (R Z2645 u119 119) u123 123),(R (R Z3900 u23 23) u87 87)⟩,⟨Z548,Z1799,(R (R Z2934 u59 59) u61 61),Z548⟩,⟨Z937,(R u48 Z2020 48),(R u63 Z3266 63),Z937⟩,⟨Z1273,Z2252,Z3719,Z1273⟩⟩,⟨⟨Z307,Z1527,Z2681,(R (R Z4023 u23 23) u87 87)⟩,⟨Z615,(R u98 Z1841 98),(R Z2990 u50 50),Z615⟩,⟨(R u82 Z998 82),(R Z2086 u33 33),Z3339,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),Z2329,Z3765,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1390 u95 95) u123 123),(R u63 (R u48 Z2388 48) 63),Z3830⟩,⟨(R u1 Z426 1),(R u80 Z1649 80),Z2767,(R u1 Z426 1)⟩,⟨Z669,(R u34 Z1916 34),Z3117,Z669⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3596,(R u82 Z1109 82)⟩⟩,⟨⟨Z158,Z1428,Z2594,Z3873⟩,⟨(R Z510 u66 66),(R Z1769 u33 33),Z2897,(R Z510 u66 66)⟩,⟨(R u80 Z814 80),(R Z1984 u55 55),(R Z3199 u61 61),(R u80 Z814 80)⟩,⟨Z1228,(R (R Z2222 u111 111) u123 123),Z3672,Z1228⟩⟩,⟨⟨(R u65 Z238 65),(R u125 Z1492 125),Z2653,(R (R Z3922 u23 23) u87 87)⟩,⟨(R u79 Z555 79),(R u34 Z1810 34),Z2946,(R u79 Z555 79)⟩,⟨Z963,(R u48 Z2031 48),(R u63 Z3271 63),Z963⟩,⟨(R Z1286 u81 81),(R Z2275 u112 112),Z3735,(R Z1286 u81 81)⟩⟩,⟨⟨(R u79 Z341 79),Z1539,(R Z2696 u114 114),(R (R Z4031 u23 23) u87 87)⟩,⟨Z626,(R u53 Z1860 53),Z2995,Z626⟩,⟨(R u82 Z1011 82),Z2093,Z3399,(R u82 Z1011 82)⟩,⟨Z1337,(R u48 Z2333 48),Z3787,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1400,(R u63 Z2399 63),Z3837⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),Z2794,(R u65 Z446 65)⟩,⟨(R Z694 u16 16),(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128),(R Z694 u16 16)⟩,⟨Z1126,Z2166,Z3619,Z1126⟩⟩,⟨⟨(R u1 Z205 1),Z1438,(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨Z520,Z1780,(R (R Z2907 u119 119) u128 128),Z520⟩,⟨(R (R u80 Z829 80) u112 112),(R (R Z2005 u111 111) u119 119),(R u125 Z3210 125),(R (R u80 Z829 80) u112 112)⟩,⟨Z1235,(R u48 Z2229 48),Z3683,Z1235⟩⟩,⟨⟨Z261,Z1506,Z2664,(R (R Z3943 u23 23) u87 87)⟩,⟨Z569,Z1824,Z2966,Z569⟩,⟨(R u18 Z972 18),Z2056,Z3318,(R u18 Z972 18)⟩,⟨(R u18 Z1302 18),(R Z2299 u61 61),Z3756,(R u18 Z1302 18)⟩⟩,⟨⟨(R Z374 u16 16),Z1551,(R u53 Z2707 53),Z4053⟩,⟨Z638,(R u53 Z1868 53),(R Z3013 u114 114),Z638⟩,⟨(R u53 Z1043 53),Z2106,Z3488,(R u53 Z1043 53)⟩,⟨Z1346,(R u48 Z2341 48),Z3799,Z1346⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1406,(R u48 (R Z2458 u16 16) 48),Z3854⟩,⟨(R u65 Z452 65),Z1746,(R (R Z2804 u114 114) u117 117),(R u65 Z452 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1943 98),(R u127 (R u125 Z3154 125) 127),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1201,(R Z2193 u59 59),Z3637,Z1201⟩⟩,⟨⟨(R u1 Z213 1),Z1452,Z2636,Z3883⟩,⟨Z542,Z1792,Z2912,Z542⟩,⟨(R u82 Z907 82),Z2011,(R u63 Z3236 63),(R u82 Z907 82)⟩,⟨(R Z1259 u17 17),(R u48 Z2235 48),Z3706,(R Z1259 u17 17)⟩⟩,⟨⟨Z281,Z1515,(R Z2673 u50 50),(R (R Z4017 u23 23) u87 87)⟩,⟨(R Z591 u16 16),(R u98 Z1829 98),Z2972,(R Z591 u16 16)⟩,⟨(R u18 Z983 18),Z2070,Z3327,(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),(R u125 Z2319 125),Z3761,(R u82 Z1316 82)⟩⟩,⟨⟨(R u80 Z388 80),(R u63 Z1566 63),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4063⟩,⟨(R u79 Z647 79),Z1882,Z3085,(R u79 Z647 79)⟩,⟨Z1076,(R u34 Z2125 34),Z3506,Z1076⟩,⟨Z1358,(R u48 Z2345 48),Z3806,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1375,(R Z2378 u112 112),Z3827⟩,⟨(R u1 Z421 1),(R Z1631 u16 16),(R u53 Z2757 53),(R u1 Z421 1)⟩,⟨(R u79 Z658 79),Z1905,(R Z3096 u59 59),(R u79 Z658 79)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3574,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1424,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3863⟩,⟨Z472,Z1765,(R Z2881 u55 55),Z472⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1979 u55 55),Z3195,(R u80 (R u79 Z808 79) 80)⟩,⟨Z1225,(R (R Z2217 u111 111) u123 123),Z3651,Z1225⟩⟩,⟨⟨(R u65 Z232 65),(R u125 Z1483 125),(R (R Z2646 u119 119) u123 123),Z3901⟩,⟨(R u79 Z550 79),(R u34 Z1801 34),(R (R Z2935 u59 59) u61 61),(R u79 Z550 79)⟩,⟨(R (R Z938 u17 17) u23 23),(R u48 Z2025 48),(R u63 (R u48 Z3267 48) 63),(R (R Z938 u17 17) u23 23)⟩,⟨Z1274,Z2257,Z3722,Z1274⟩⟩,⟨⟨(R u79 Z328 79),Z1528,Z2682,(R (R Z4024 u23 23) u87 87)⟩,⟨Z618,Z1852,(R Z2991 u50 50),Z618⟩,⟨(R u82 Z1000 82),(R Z2088 u33 33),Z3341,(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),(R u48 Z2330 48),Z3773,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1392 u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3831⟩,⟨(R u65 Z440 65),(R (R Z1654 u95 95) u128 128),Z2768,(R u65 Z440 65)⟩,⟨Z671,(R u34 Z1924 34),(R (R Z3118 u123 123) u128 128),Z671⟩,⟨(R u82 Z1114 82),(R u98 Z2158 98),Z3606,(R u82 Z1114 82)⟩⟩,⟨⟨Z159,Z1429,Z2604,Z3874⟩,⟨(R Z511 u66 66),(R Z1770 u33 33),Z2898,(R Z511 u66 66)⟩,⟨(R u80 Z815 80),Z1985,(R Z3200 u61 61),(R u80 Z815 80)⟩,⟨(R Z1229 u87 87),Z2223,Z3675,(R Z1229 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1494 u95 95),Z2654,Z3924⟩,⟨(R u79 Z556 79),(R u34 Z1811 34),Z2948,(R u79 Z556 79)⟩,⟨(R (R Z964 u81 81) u87 87),Z2040,(R u63 (R u48 Z3272 48) 63),(R (R Z964 u81 81) u87 87)⟩,⟨Z1288,Z2276,Z3737,Z1288⟩⟩,⟨⟨(R u79 Z344 79),Z1541,(R Z2697 u114 114),(R (R Z4032 u23 23) u87 87)⟩,⟨Z627,(R u53 Z1862 53),Z3003,Z627⟩,⟨(R u82 Z1012 82),Z2094,Z3439,(R u82 Z1012 82)⟩,⟨Z1341,Z2335,Z3789,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1401,(R u48 Z2446 48),Z3840⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z2795,(R u65 Z447 65)⟩,⟨Z722,(R u98 Z1937 98),(R Z3123 u128 128),Z722⟩,⟨Z1182,Z2170,Z3620,Z1182⟩⟩,⟨⟨(R u1 Z207 1),Z1439,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z521,Z1789,(R (R Z2909 u119 119) u128 128),Z521⟩,⟨(R u18 Z891 18),(R (R Z2008 u111 111) u119 119),(R u125 Z3212 125),(R u18 Z891 18)⟩,⟨Z1242,(R u48 Z2230 48),Z3686,Z1242⟩⟩,⟨⟨Z262,Z1507,Z2665,Z3945⟩,⟨(R Z587 u16 16),(R u98 Z1826 98),Z2968,(R Z587 u16 16)⟩,⟨(R u18 Z973 18),(R Z2059 u112 112),Z3319,(R u18 Z973 18)⟩,⟨(R u18 Z1303 18),(R Z2300 u61 61),Z3758,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z378 u16 16),Z1552,(R u53 Z2710 53),Z4055⟩,⟨(R Z639 u15 15),(R u53 Z1872 53),(R Z3015 u114 114),(R Z639 u15 15)⟩,⟨(R (R Z1044 u17 17) u23 23),(R Z2115 u97 97),Z3495,(R (R Z1044 u17 17) u23 23)⟩,⟨Z1349,(R u48 Z2342 48),Z3800,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1410,(R u48 (R Z2459 u16 16) 48),Z3858⟩,⟨Z455,Z1751,Z2859,Z455⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1948 98),(R u127 (R u125 Z3162 125) 127),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1202,(R Z2195 u59 59),Z3639,Z1202⟩⟩,⟨⟨(R u65 Z221 65),Z1455,(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨(R u79 Z544 79),(R Z1794 u97 97),Z2920,(R u79 Z544 79)⟩,⟨(R u82 Z910 82),(R u48 Z2013 48),(R u63 Z3246 63),(R u82 Z910 82)⟩,⟨Z1262,(R u48 Z2240 48),Z3708,Z1262⟩⟩,⟨⟨(R Z294 u66 66),Z1516,Z2678,(R (R Z4018 u23 23) u87 87)⟩,⟨(R u80 Z597 80),(R u98 Z1836 98),Z2977,(R u80 Z597 80)⟩,⟨(R u18 Z985 18),Z2076,Z3328,(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),Z2320,Z3762,(R u82 Z1319 82)⟩⟩,⟨⟨Z402,(R (R Z1574 u15 15) u23 23),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4064⟩,⟨(R u79 Z648 79),Z1893,Z3086,(R u79 Z648 79)⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),Z3517,(R u18 Z1077 18)⟩,⟨(R Z1364 u59 59),Z2362,Z3816,(R Z1364 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
