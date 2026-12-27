import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2500257 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102266795671606) (lf 90119) (lf 90119)) (lf 1400875) (lf 936862535504150670) (lf 66528306077753)) (node (node (lf 43431850270727) (lf 138554572243056) (lf 43431850270727) (lf 43431850270727)) (lf 132504104607919) (lf 12617996333166656897094) (lf 3244315)) (node (lf 5838921751) (lf 66524279136297) (lf 6510338127) (lf 3359055)) (node (lf 2214830097) (lf 12027736546106405347334) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 11208302727) (lf 126456320278586) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 101553310987325458780586000) (lf 14020102025498824900668)) (node (lf 82209907429036952849072136) (lf 3557187603) (lf 53332287348761) (lf 3211559)) (node (lf 48932092846089) (lf 1414163272303001626) (lf 123709823778976) (lf 3211609)) (node (lf 106113677893777) (lf 7047094345) (lf 1080994218401956012) (lf 100065222246416))) (node (node (node (lf 900812294652502150) (lf 123159127523406) (lf 900812294652502150) (lf 900812294652502150)) (lf 1433647) (lf 8855378520966094717072) (lf 8658034801)) (node (lf 5570453523) (lf 3557187605) (lf 123709622509721) (lf 3309875)) (node (lf 3959644179) (lf 68723570860061) (lf 15503777959) (lf 3539303)) (node (lf 30239724216359) (lf 1486246156249423882) (lf 70926084153393) (lf 105563317338136))) (node (node (node (lf 15944059559947) (lf 1966192) (lf 15944059559947) (lf 15944059559947)) (lf 35737416622121) (lf 7852499029) (lf 3449251)) (node (lf 99516339658901) (lf 1396146674501828630) (lf 68725987057749) (lf 3440961)) (node (lf 121506840682651) (lf 1581232) (lf 136905372803273) (lf 3539313)) (node (lf 1035923583082487942) (lf 13758980237) (lf 203416228479026) (lf 1277980)))) (node (node (node (node (lf 1204363) (lf 1490998) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 53331750412361) (lf 13872528070710125199416)) (node (lf 3154239499) (lf 106114751733905) (lf 119311441649815) (lf 3408159)) (node (lf 118207768879251) (lf 66524279119897) (lf 778319) (lf 3539279)) (node (lf 4362346521) (lf 127008023109831) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 11208417415) (lf 138550948364346) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 123709085573321) (lf 139104597410012)) (node (lf 7674638247921714299016) (lf 3959840787) (lf 53332287332377) (lf 3309867)) (node (lf 119307817394327) (lf 102816283967642) (lf 194620672491619) (lf 3375457)) (node (lf 123705863905425) (lf 15638012103) (lf 1974479) (lf 117657408552976))) (node (node (node (lf 1812062219) (lf 136353267253326) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 5839151123) (lf 8657969217)) (node (lf 12013707411) (lf 4094074901) (lf 136904298930389) (lf 3473719)) (node (lf 102814874558603) (lf 68723839311901) (lf 62129454243913) (lf 3391851)) (node (lf 56628540203047) (lf 1679437) (lf 13577380161132188794928) (lf 123155503644696))) (node (node (node (lf 86321394720907) (lf 128657893703776) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688721) (lf 16443416787) (lf 3383707)) (node (lf 954862087519248530) (lf 100617260679318) (lf 68725987057693) (lf 3547567)) (node (lf 990879889489084556) (lf 696397) (lf 1925227) (lf 3178869)) (node (lf 7046766631) (lf 14832738445) (lf 8121131061) (lf 131951865233436)))) (node (node (node (node (lf 4764803079) (lf 131953610063926) (lf 4764803079) (lf 4764803079)) (lf 10994520702001000833034) (lf 62127843434513) (lf 136905574121688)) (node (lf 5301723143) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3522847)) (node (lf 118209782145171) (lf 66524279021593) (lf 106390194929471084095537184) (lf 3162451)) (node (lf 6510092321) (lf 1035941177416278150) (lf 13429788193594314162220) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 132506252353741) (lf 139104597410012)) (node (lf 1543675923) (lf 102816485367955) (lf 66526963769369) (lf 3440943)) (node (lf 972865490711134356) (lf 102816283967642) (lf 57731273482279) (lf 3514795)) (node (lf 1008894837687255184) (lf 14027399305) (lf 1925295) (lf 128652524994576))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 14228807826) (lf 3187075)) (node (lf 12013756563) (lf 16443154581) (lf 123709622395033) (lf 3359035)) (node (lf 102264984453258) (lf 35738222010417) (lf 66528037642313) (lf 3342701)) (node (lf 10847144907794660253702) (lf 5167996941) (lf 16175145169) (lf 136349643374616))) (node (node (node (lf 112711552835723) (lf 128658296356966) (lf 112711552835723) (lf 112711552835723)) (lf 62126769446953) (lf 14564368533) (lf 3457297)) (node (lf 3691192343) (lf 100617260679318) (lf 139103322218701) (lf 3293509)) (node (lf 1812127759) (lf 1745101) (lf 1630362445917470762) (lf 3252619)) (node (lf 7046897705) (lf 44535523106831) (lf 13724936103172250435636) (lf 105564793733166)))) (node (node (node (node (lf 2617434119) (lf 113262180548666) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 62128917192777) (lf 16712007896)) (node (lf 113809185431687) (lf 1466419) (lf 53332287348821) (lf 3260709)) (node (lf 963870385950048390) (lf 33539064487979) (lf 123709890961569) (lf 3359063)) (node (lf 53330676293657) (lf 5973286983) (lf 139104396091597) (lf 3277185))) (node (node (node (lf 92919001391241) (lf 136352327729216) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 123709085524113) (lf 8658067577)) (node (lf 3422740499) (lf 102266662445202) (lf 136903762043093) (lf 3211569)) (node (lf 1269787) (lf 68723839311931) (lf 1612345848116068390) (lf 3359079)) (node (lf 1482921) (lf 1663051) (lf 1080992568866095278) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 792729753094504590) (lf 7852433491) (lf 3293443)) (node (lf 15944596496403) (lf 31339772796951) (lf 8265118743802991411352) (lf 3522875)) (node (lf 51131384569883) (lf 11806492703664571351088) (lf 13282196226605859799080) (lf 3441009)) (node (lf 127005875314855) (lf 7315628109) (lf 7852417075) (lf 102265050841116))) (node (node (node (lf 918828892453707914) (lf 131957099724906) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783085) (lf 1761367) (lf 3178773)) (node (lf 5838659603) (lf 35737953558569) (lf 139103053652125) (lf 3342663)) (node (lf 1288081172622131214) (lf 47834057990151) (lf 1062978719843958954) (lf 3473785)) (node (lf 11879653513) (lf 12322848423588720590862) (lf 138555110105268) (lf 126455514972206))))) (node (node (node (node (node (lf 141838208024582) (lf 105565330604086) (lf 141838208024582) (lf 141838208024582)) (lf 32438747504683) (lf 1712209) (lf 66528305946681)) (node (node (lf 3154255887) (lf 138555109113976) (lf 3154255887) (lf 3154255887)) (lf 106114751766673) (lf 12617996333166656897046) (lf 3391773)) (node (lf 47832446984199) (lf 66524279136281) (lf 794719) (lf 3440975)) (node (lf 4362346525) (lf 118211393167559) (lf 68726792478797) (lf 3391869))) (node (node (node (lf 13355786375) (lf 128655343566906) (lf 13355786375) (lf 13355786375)) (lf 1053937981860438154) (lf 101553901283135817486237712) (lf 14020102025498824769596)) (node (lf 114908697043081) (lf 32439284424723) (lf 66526426882121) (lf 3309863)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 123709555343520) (lf 3244381)) (node (lf 123705863938193) (lf 7047159881) (lf 1135039063399170220) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 26941189349415) (lf 1728595) (lf 8658034785)) (node (lf 82814444134824463330082835) (lf 7852171315) (lf 136903762043081) (lf 3326259)) (node (lf 3959644171) (lf 35738221977629) (lf 1044962122311188646) (lf 3178857)) (node (lf 56628003282983) (lf 113813212455051) (lf 62129454063665) (lf 113259898847256))) (node (node (node (lf 24740957921293) (lf 2031736) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688745) (lf 7852433429) (lf 3482023)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 53332555767837) (lf 3473729)) (node (lf 720662262378037388) (lf 1581216) (lf 136905372803241) (lf 3359091)) (node (lf 1384489) (lf 14832771277) (lf 2007157) (lf 123155772080156)))) (node (node (node (node (lf 9799024774) (lf 123157516910646) (lf 9799024774) (lf 9799024774)) (lf 58827831894059) (lf 62127843434569) (lf 13872528070710125068344)) (node (lf 5301723147) (lf 132504104607913) (lf 118761685926086) (lf 3440927)) (node (lf 100615582834823) (lf 35737953443865) (lf 1843297) (lf 3244369)) (node (lf 6509830169) (lf 118211393151111) (lf 62129722466349) (lf 3359103))) (node (node (node (lf 13355901063) (lf 113262583201856) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 114912858284177) (lf 16980541676)) (node (lf 7674638256168252850316) (lf 11289668611578937106450) (lf 66526426865689) (lf 3326251)) (node (lf 119307280507017) (lf 12550815914) (lf 1884387) (lf 3440993)) (node (lf 123708011454617) (lf 13490512009) (lf 1974447) (lf 1179664))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 1522263958689046546) (lf 8657838145)) (node (lf 10403111059) (lf 7852236853) (lf 123709622493337) (lf 3506487)) (node (lf 85772310036618) (lf 95509714830349899919687724) (lf 62129454243881) (lf 3457387)) (node (lf 56628003266567) (lf 5436448843) (lf 13577380161131920359472) (lf 126454038577176))) (node (node (node (lf 112709673787531) (lf 131956428636256) (lf 112709673787531) (lf 112709673787531)) (lf 35737416605713) (lf 14295916693) (lf 3211529)) (node (lf 1237015) (lf 12282380454) (lf 12839492372788570325020) (lf 3178821)) (node (lf 990878240020267148) (lf 178126521466952) (lf 59930564976683) (lf 3277173)) (node (lf 3825606697) (lf 15906480269) (lf 8389566517) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 10994736874783114616842) (lf 62128917192781) (lf 16712106216)) (node (lf 43433863536647) (lf 8855234388183685070992) (lf 118761685827734) (lf 3178789)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 106390194929471084095471648) (lf 3277139)) (node (lf 53328528777241) (lf 1035945575462789254) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 9740205152083120300038) (lf 126456722931776) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879686315) (lf 123709085556881) (lf 139104597410012)) (node (lf 1812111379) (lf 102816619585683) (lf 66526426767385) (lf 3457327)) (node (lf 972861642219094152) (lf 35738222026805) (lf 57731273252903) (lf 3539297)) (node (lf 1008911880453062808) (lf 15638143177) (lf 1892559) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 128657222615126) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 1744981) (lf 3195139)) (node (lf 14161240211) (lf 134152566751380) (lf 136904298930329) (lf 3391803)) (node (lf 1286173) (lf 35738222010401) (lf 66528037642281) (lf 3285391)) (node (lf 10847144912192706764806) (lf 6241787981) (lf 16175145137) (lf 138548666662936))) (node (node (node (lf 95118293082253) (lf 131956831289446) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 16443482325) (lf 3490065)) (node (lf 5838675991) (lf 35737953558581) (lf 123709890863261) (lf 3342661)) (node (lf 10551960966120767406094) (lf 14228750536) (lf 1630362445917274154) (lf 3375481)) (node (lf 11879653543) (lf 43435743043599) (lf 139104933028053) (lf 113261375242286)))) (node (node (node (node (lf 4764917767) (lf 117660227125306) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 53331750363153) (lf 2072701)) (node (lf 783705509597364358) (lf 32439284441139) (lf 66526426882133) (lf 3309861)) (node (lf 1253401) (lf 33539064487963) (lf 123709890896033) (lf 3424599)) (node (lf 88521223381137) (lf 7047028807) (lf 139104396091565) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 138551351017536) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 132505178546321) (lf 8658067569)) (node (lf 5570224147) (lf 1482805) (lf 119311441764505) (lf 3244337)) (node (lf 1946378259) (lf 33539064504349) (lf 1612345298024710182) (lf 3408231)) (node (lf 1482925) (lf 58829174317131) (lf 1974385) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 1835104) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 5704933397) (lf 3326211)) (node (lf 10182981059645553156114) (lf 31339772698647) (lf 9150562459341049888920) (lf 3277117)) (node (lf 85835946946058649289785356) (lf 11806492703664571351072) (lf 136905372803303) (lf 3457393)) (node (lf 100617059360903) (lf 14027432139) (lf 203417436569682) (lf 105563585773596))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 106114751783081) (lf 48934106587159) (lf 3211543)) (node (lf 47832446984211) (lf 35737953558553) (lf 1008927826794610844) (lf 3195211)) (node (lf 1288081172219478030) (lf 56630151012359) (lf 1941613) (lf 3539321)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 136355885252788) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 53331750412365) (lf 66527500640313)) (node (lf 5301739535) (lf 132504104607917) (lf 12617996333166656798742) (lf 3490077)) (node (lf 84023517546404981246148614) (lf 35737953542169) (lf 6376054863) (lf 3457359)) (node (lf 6509830173) (lf 113812943986823) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 10134610055) (lf 131953878499386) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 123709085573325) (lf 14020102025498287898684)) (node (lf 6493974569610265067656) (lf 3959873587) (lf 66526426882073) (lf 3162411)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 1013430876934635680) (lf 3342685)) (node (lf 123708011454621) (lf 14027399367) (lf 1974507) (lf 105562780467216))) (node (node (node (lf 1006739467) (lf 128656685744206) (lf 1006739467) (lf 1006739467)) (lf 26941189349391) (lf 5839167571) (lf 8658034753)) (node (lf 10134659219) (lf 4094107701) (lf 119311441666201) (lf 3359031)) (node (lf 10404224881745549475850) (lf 68723839311925) (lf 1908841) (lf 3211625)) (node (lf 56628540153895) (lf 113263389532298) (lf 13577380161132188991568) (lf 117657945423896))) (node (node (node (lf 42333143965709) (lf 2064508) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622097) (lf 14564368595) (lf 3514795)) (node (lf 117110136316053) (lf 1396146124410372118) (lf 68725987057741) (lf 3506497)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 136904835670185) (lf 3391859)) (node (lf 3288670247) (lf 15906513101) (lf 8389599349) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 62128917192783) (lf 13872528070709319761976)) (node (lf 43433863536651) (lf 132503030800529) (lf 972895731106496662) (lf 3473695)) (node (lf 118207768879239) (lf 66524816023593) (lf 53332555800657) (lf 3260753)) (node (lf 4362346513) (lf 127008023044231) (lf 13429734148749316948012) (lf 3383707))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 132506252353743) (lf 16980541660)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 66526963769417) (lf 3359023)) (node (lf 119307817394325) (lf 12550815898) (lf 1917155) (lf 3473761)) (node (lf 123708011454609) (lf 14564335817) (lf 1925351) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 1753174) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417102) (lf 118211795902611) (lf 116061638501487749844697152)) (node (lf 12013723795) (lf 12148170901) (lf 136903762026649) (lf 3522871)) (node (lf 102265051635858) (lf 95509714816837451367415836) (lf 66527500755017) (lf 3178861)) (node (lf 56628540137479) (lf 6241755211) (lf 16175177937) (lf 128653061865496))) (node (node (node (lf 95118293049483) (lf 136354475212896) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446957) (lf 14832836821) (lf 3244301)) (node (lf 1677910035) (lf 12282380438) (lf 139103322218709) (lf 3195205)) (node (lf 990879889489035404) (lf 1679561) (lf 58830516477995) (lf 3309941)) (node (lf 3288670217) (lf 1695823) (lf 68727597867093) (lf 138548935098396)))) (node (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 10994736881380184383498) (lf 53331750395921) (lf 16712106200)) (node (lf 5301985295) (lf 8855301943827497320592) (lf 118211594469526) (lf 3195173)) (node (lf 819738705199775878) (lf 94300641436780481642561560) (lf 106390194929471083827036192) (lf 3293523)) (node (lf 53330676293661) (lf 1646665) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 128655746220096) (lf 84122371432583) (lf 84122371432583)) (lf 11611234445) (lf 132505178579089) (lf 1056863)) (node (lf 5570207763) (lf 102266796671155) (lf 103972048106303450790821912) (lf 3506479)) (node (lf 972865490711134344) (lf 35738222026797) (lf 1612345848116297798) (lf 3162467)) (node (lf 160532187676712) (lf 14564270217) (lf 1892527) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 131955757547606) (lf 11476770955) (lf 11476770955)) (lf 11879702699) (lf 5973385299) (lf 3227907)) (node (lf 14161436819) (lf 1499191) (lf 136903761928345) (lf 3473723)) (node (lf 33537319477275) (lf 35738221944865) (lf 13282160193960348811304) (lf 3375473)) (node (lf 100617059377319) (lf 7315529805) (lf 132507057660081) (lf 95667980976156))) (node (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 14832803989) (lf 3522833)) (node (lf 47832447000599) (lf 31339772813337) (lf 139103322218653) (lf 3162439)) (node (lf 1288081172622163990) (lf 1630279) (lf 1630361895557480490) (lf 3424633)) (node (lf 11342766217) (lf 12322848423588720623686) (lf 139104933028021) (lf 1425454)))) (node (node (node (node (lf 4765048839) (lf 1523770) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 62127843385361) (lf 68727329366077)) (node (lf 1187857) (lf 3691421747) (lf 53332287348809) (lf 3326245)) (node (lf 48929945346057) (lf 33539064422427) (lf 123709823844560) (lf 3490135)) (node (lf 106113677893785) (lf 4899528713) (lf 132507057627309) (lf 85771570872336))) (node (node (node (lf 900803498022609030) (lf 117661569302606) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906218125) (lf 132506252353681) (lf 8658067553)) (node (lf 3422773267) (lf 3825639475) (lf 123709622509769) (lf 3162419)) (node (lf 1946378251) (lf 68723570860085) (lf 15638257831) (lf 3424615)) (node (lf 12081004712) (lf 58829174300683) (lf 62129722695729) (lf 100065759117336))) (node (node (node (lf 11476885643) (lf 1884262) (lf 11476885643) (lf 11476885643)) (lf 35737416622125) (lf 6241853525) (lf 3350935)) (node (lf 86321931657363) (lf 30239992635415) (lf 9150593986187708924056) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 11806492703664571285536) (lf 136904835915977) (lf 3482023)) (node (lf 127005875364007) (lf 14832738507) (lf 203417436569650) (lf 113260167282716))) (node (node (node (lf 1140973579) (lf 138554169589866) (lf 1140973579) (lf 1140973579)) (lf 132503030849705) (lf 48934106488855) (lf 3424537)) (node (lf 3691175943) (lf 66524816023607) (lf 1135028616360984732) (lf 3244363)) (node (lf 1318945) (lf 56630687883271) (lf 68727060930667) (lf 3187075)) (node (lf 15637749897) (lf 14027448519) (lf 138554908508340) (lf 136351119769646))))) (node (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 62127843434573) (lf 13872528070710125199448)) (node (lf 43433863553039) (lf 132503030833297) (lf 12617996332616565440534) (lf 3359007)) (node (lf 100615582834835) (lf 66524816023605) (lf 778327) (lf 3490127)) (node (lf 2214797329) (lf 127008023060679) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 114912858316945) (lf 139104664527069)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 66526963769429) (lf 3244331)) (node (lf 119307280507029) (lf 102816351084699) (lf 7181492323) (lf 3318163)) (node (lf 106113677861009) (lf 14564270279) (lf 1974503) (lf 113259361976336))) (node (node (node (lf 5033271307) (lf 131955220676686) (lf 5033271307) (lf 5033271307)) (lf 26941189316623) (lf 5704933395) (lf 8657969249)) (node (lf 10403094675) (lf 7852204085) (lf 136903762043033) (lf 3424567)) (node (lf 102814874558611) (lf 68723839311917) (lf 66528037642343) (lf 3342697)) (node (lf 30239724199943) (lf 128656552321162) (lf 13577380161132188991536) (lf 1245208))) (node (node (node (lf 9887797121271134789642) (lf 126458870415456) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 62126769446959) (lf 14832804051) (lf 3547567)) (node (lf 954862087250813074) (lf 100617327796375) (lf 53332555702301) (lf 3522881)) (node (lf 990879889489084564) (lf 12953452704) (lf 1080992019110232232) (lf 3424627)) (node (lf 3825541159) (lf 15906611405) (lf 8121131093) (lf 128653330300956)))) (node (node (node (node (lf 1006706695) (lf 128655075131446) (lf 1006706695) (lf 1006706695)) (lf 58827831861259) (lf 53331750412305) (lf 136905641238745)) (node (lf 3154239495) (lf 132504104607889) (lf 118761685926038) (lf 3490079)) (node (lf 118209782161559) (lf 66524816023577) (lf 106390194929471084095537232) (lf 3342673)) (node (lf 6509830161) (lf 963883583378350214) (lf 13429788191944845393964) (lf 3408255))) (node (node (node (lf 7305658333200028598407) (lf 1572928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 123709085573265) (lf 16980476124)) (node (lf 1204243) (lf 100617462112403) (lf 53332287234073) (lf 3408175)) (node (lf 720660063086346376) (lf 12550750362) (lf 1892455) (lf 3490145)) (node (lf 864779649611399312) (lf 15638077641) (lf 1925327) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 123159664394326) (lf 2885902347) (lf 2885902347)) (lf 1360113478899384334) (lf 14363033811) (lf 3162371)) (node (lf 14161207443) (lf 16443154611) (lf 136904298930377) (lf 3211577)) (node (lf 102265051635850) (lf 1581121) (lf 66527500754985) (lf 3244397)) (node (lf 10846928735012546469894) (lf 7315497035) (lf 16175177905) (lf 131951596797976))) (node (node (node (lf 112710479093899) (lf 138553498501216) (lf 112710479093899) (lf 112710479093899)) (lf 35737416572945) (lf 16443449557) (lf 3244303)) (node (lf 1677910023) (lf 12282282134) (lf 123709890928797) (lf 3227973)) (node (lf 2214813711) (lf 1745097) (lf 1630362445917470794) (lf 3342709)) (node (lf 7046832169) (lf 44535523139599) (lf 68727597867061) (lf 100067235512366)))) (node (node (node (node (lf 4764852231) (lf 105565599039546) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 62127843418129) (lf 136905574121688)) (node (lf 81605370723237347941498886) (lf 8855301943827497287824) (lf 1777753) (lf 3227941)) (node (lf 963853893275631750) (lf 1531963) (lf 123709890961617) (lf 3342675)) (node (lf 53328528744465) (lf 5436416071) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 131954281152576) (lf 92919001325703) (lf 92919001325703)) (lf 15906218155) (lf 132506252353737) (lf 25636634718)) (node (lf 1812127763) (lf 100067639189650) (lf 123709622509781) (lf 3522863)) (node (lf 972865490711117960) (lf 35738222026781) (lf 1612345848116297766) (lf 3342691)) (node (lf 1417385) (lf 8560262142083443769480) (lf 1695919) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 136353804124246) (lf 13624254603) (lf 13624254603)) (lf 11879702695) (lf 6241820755) (lf 3260675)) (node (lf 1220629) (lf 31339772796967) (lf 9150593986187843240136) (lf 3506491)) (node (lf 51129505521691) (lf 35737953509409) (lf 13282196222757367775272) (lf 3408241)) (node (lf 100616656707719) (lf 5436448781) (lf 1085497268139327664) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 138553901154406) (lf 112711552966797) (lf 112711552966797)) (lf 91882494649641645356941328) (lf 16443416725) (lf 3424531)) (node (lf 3691175955) (lf 66524279136309) (lf 139103053717661) (lf 3211591)) (node (lf 1288081172622163982) (lf 56630687948871) (lf 15906726059) (lf 3449251)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 136905641074869) (lf 123156980039726)))) (node (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 129205167055019) (lf 62128917192721) (lf 14020102025498824900700)) (node (lf 82209907429036952849072140) (lf 3959857203) (lf 66526963769431) (lf 3162407)) (node (lf 48932092846103) (lf 1414163272303001642) (lf 123709823844512) (lf 3539287)) (node (lf 123705863938201) (lf 5973352521) (lf 139104127393965) (lf 95667175669776))) (node (node (node (lf 900812294115631238) (lf 1687630) (lf 900812294115631238) (lf 900812294115631238)) (lf 1062946280693907596) (lf 8855446076609906966728) (lf 8658067521)) (node (lf 5570256915) (lf 4094074931) (lf 136904298930391) (lf 3277107)) (node (lf 3959660571) (lf 68723570860077) (lf 128108608413863) (lf 3457383)) (node (lf 1368103) (lf 1486230763086635018) (lf 62129722499121) (lf 102264782405656))) (node (node (node (lf 13624369291) (lf 1917034) (lf 13624369291) (lf 13624369291)) (lf 62125695688749) (lf 7852466261) (lf 3416479)) (node (lf 99516071190675) (lf 1396146674501828646) (lf 1810525) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 11806492703664302850080) (lf 136904835915945) (lf 3506545)) (node (lf 127005875298439) (lf 15906480331) (lf 203417436438578) (lf 117658213859356))) (node (node (node (lf 1140973575) (lf 136355548954736) (lf 1140973575) (lf 1140973575)) (lf 106114751783057) (lf 47834326425623) (lf 3490073)) (node (lf 5838659591) (lf 31339772715033) (lf 6510338135) (lf 3342667)) (node (lf 2214830105) (lf 12027664488512367419398) (lf 62129722712141) (lf 3219847)) (node (lf 1044931881915957384) (lf 13893165199) (lf 2039929) (lf 138550143057966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22163d682690fed 0x221e13482730fe1 0x221c3cf82670f49 0x103428083f4910f) (w 0x222e041824c9113 0x1a1a446c78d0e71 0x223e36f86878f1a 0x1cf4358c7770d61)) (q (w 0x219c2a3886c9123 0x225625887ca9127 0x1f3a44bc78d0dbd 0x226643f886b0962) (w 0x1b9a44dc05b0135 0x225443346e78cce 0x1994372489590ea 0x1dd2372c68f06be))) (q (q (w 0x1b86370889d8eee 0x227e3ba87770eb1 0x1ab2262c4c506e5 0x1ddc39546ad8f1a) (w 0x140c28a472b8eea 0x181a450c1910eeb 0x1a1c39448a38a8e 0x18da453c179114b)) (q (w 0x1dca454c6690f16 0x1e3439448ab8f1a 0x22be3c6878a915b 0x1454458c6370e52) (w 0x22d63c686d09167 0x22de439841f0f5d 0x14ec39fc6630e7d 0x22be45787729173)))) (q (q (q (w 0x1dcc30448bb8c6e 0x1b1645586c4917b 0x1e2c455c78d0ea9 0x230631b85cb117f) (w 0x10ae213842b06e5 0x1d3a461c6670d21 0x163c34b88c58ee2 0x163c46286ee918f)) (q (w 0x1cc433948c586d6 0x23260e4824a8ce7 0x1d52465c1db05dd 0x4e419748cd8d5a) (w 0x2346133835e919f 0x1e5a469c7950c6d 0x1a4634886370cce 0x2356359875d0d19))) (q (q (w 0x1f8246bc3370fd1 0xbb246cc35b066e 0x65c28a48db81d6 0x140c42d4197883e) (w 0x237e105824c91bb 0x23860c8818d0f59 0x1454471c6050b95 0x1b7c394875506be)) (q (w 0x21341c4885c91cb 0x1af63be86bc91cf 0xd62474c2fd05bd 0x154c2e348eb8672) (w 0x22ac39c426384c6 0x22ae2a084928e73 0x5e2476c8d502ed 0x1b7a477c18b01e2))))) (q (q (q (q (w 0x1dc437748f1916a 0x23d6263861891e7 0x5e247bc4d30c31 0x1cba447c35d111e) (w 0x1d7438248f98e62 0x23ee21b85228e0b 0x1ad4383c7310e0d 0x198633086c691fb)) (q (w 0x1a2447fc7850da5 0x216c325882e9203 0x51c0a4800a9207 0x19743794147903a) (w 0xdca482c69d06d6 0x148c27884ed0852 0x1e4431b49078a3e 0x13c421285208f23))) (q (q (w 0x241c26884cb06e6 0x13c427683729213 0x131625d84c49217 0x532486c6630d65) (w 0xdca0a6c14f0012 0x1994365414f884a 0x1c6a487c68f05c6 0x2446345871b8eee)) (q (w 0x1e3438c4913890a 0x2456330868a8e33 0xdcc2fd83e50c51 0x172c3338760922f) (w 0x1acc3ae87929233 0x2476127891b8c6e 0x93c48fc6670d6d 0x245e48b85209243)))) (q (q (q (w 0x1a3a491c7850f05 0x131c30a46658cca 0x24960fd86128d1f 0x202c41882fd10d9) (w 0x1b3c3bf8694924f 0x9e40de46cf836a 0x24ae375836a9253 0x19760da865d0d39)) (q (w 0x1a7632f87650bbd 0xcaa494c27b1251 0xcaa496c3610466 0x1ca2497c32d00ba) (w 0x2a498c24f0d5a 0xa041b04933843a 0x231e46381b4926b 0x1c0249bc2a50641))) (q (q (w 0x24e639487018f1a 0x147249dc4371215 0x158448583730862 0x24f630a86190be6) (w 0x24fe43b855b1101 0xfe44a0c7050d19 0x18f431c886c9287 0x1904323886c928b)) (q (w 0x202c3218812928f 0x1ac635886c69293 0xd8a363c4bf0c31 0x1a340bc494b8356) (w 0x5e2359c6b30cc6 0x141c42649139226 0xce419b87ec929b 0xd7444b878a929f)))))) (q (q (q (q (q (w 0xcdc3f248978c6e 0x151c29c49519042 0x1b96372817892a7 0x21a2189c6cf0625) (w 0xb3407449558a4e 0x219c321887492af 0x256e359824e92b3 0x123a4aec4f902d5)) (q (w 0xae24afc4bb089a 0x4fc3f24961859e 0x1cc43ca49639042 0x259634881788f2b) (w 0x251c435864310fd 0x259e156832a928f 0x41c4b4c2b305d9 0x25ae331875a820f))) (q (q (w 0x25b61a0820b0645 0x1d9a4b7c26506bd 0x1e343b147678eee 0x1e362f286228ec7) (w 0x25c640481c910b9 0x25ce10082990655 0xd6a4bac7730c19 0x23c419049778dbe)) (q (w 0x25e6358825091e3 0x1a4c4bdc77d0c9d 0x8344bec1b50006 0x1e143b2497f840a) (w 0x260e10582509303 0x1cee3b287850e75 0x1d9643d82fd1069 0x193e328864f0005)))) (q (q (q (w 0x88c328c23306c1 0x1d5e4918756930b 0x18324c3c5e50bbd 0x1aba362c2e30d8a) (w 0xb824c4c6d30f0a 0xa2c1b0498b854a 0x209c10587fc931b 0x199e33386d8931f)) (q (w 0x14ea36cc3410fc1 0x22d43c049918392 0x2656274861e9327 0x172a4cbc2fd06bd) (w 0x18324ccc41f04d2 0x198c371499b8a8e 0x1d6e1af86e38eb6 0x172a4cec5e30c59))) (q (q (w 0x11bc2fd499f883e 0x268e167862c9343 0x17ea4d2c75d0e95 0x1e143a449a7859e) (w 0x17562ea85a08e93 0xc7a4d4c57b0c5d 0x233412649ab8cce 0x26b6239862e919b)) (q (w 0x14d2388c77d0e21 0x179442549af8a8a 0x26ce216851c9363 0x26d63fd82650f65) (w 0x26d24dbc24104ce 0x18d44cd49b5910e 0x18962be86249337 0xdca4dcc29905d9))))) (q (q (q (q (w 0x12542478383096e 0x123c1d383909377 0xe0c24949bd892a 0x15f42e449bf897a) (w 0x1cf63bb873c9383 0x12524e1c3410fb5 0xdca4e2c029005a 0xb420049c788da)) (q (w 0x11bc1b949c9804e 0x11bc1da83729397 0x273e02f83c6939b 0x274625b84bd06e5) (w 0x92a4e9c38b0929 0x133c1b946b18d62 0x275e14c82f093ab 0x27662bc85ad0a55))) (q (q (w 0x171c12585310ae1 0x198c3aa86af0e96 0x1b4c36a86690cbe 0xd042be83230da2) (w 0x182a32fc20b0c6a 0x19a62f28663894a 0xa5614b81b70529 0xa5e41985271069)) (q (w 0x1142357c5450c31 0x10a40a746d188ce 0x1b4e486824c829f 0xd9a35bc9190d6d) (w 0x25ec37546d584b6 0x25f2375c36b0006 0xdca3a5c29b0546 0x11942284919886e)))) (q (q (q (w 0x147a4edc49312f7 0x6d24eec52307c6 0xeb428f4905920a 0x11bc31449df8a42) (w 0x173621885cd06e6 0x1fca314c1fb0525 0x26d42d487a704ca 0x1ac635882e4936b)) (q (w 0x14521c7c3a7071d 0x1cc43af49e1883e 0x23c6478835c8ebf 0x1fbe3f780830f41) (w 0x278e1f183e90151 0x279628380f302e9 0x22be31b88af0c15 0x22c428849e78bca))) (q (q (w 0xb8448a817893d3 0x18fc1a4835a93d7 0x147c0d1844093db 0x27be1b8836f0a3a) (w 0x1024f8c57d0add 0xd8a4f9c0230756 0x23cc38549f5833a 0xdca385c42106d6)) (q (w 0x2752479c4d10996 0x10c448c49d58992 0x2466167832a8863 0x5d24fbc8a50a29) (w 0x6043dc49f9827e 0x1d7c39749fb8f36 0x152420c85c48e5f 0x120c48881788ebf))))))) (q (q (q (q (q (q (w 0x27f620485149223 0x7824ffc4b10a21 0x1e5438e4a0183e6 0x18da3cac4850c6e) (w 0x13a44f44a038f1e 0x1e0c3c2878e940b 0x1e3e30f87838c6e 0xdaa072c0e50265)) (q (w 0x1e0431046f38de6 0x28260d58908940f 0x143e3c588ad0a1d 0x1ce62e287390a69) (w 0x1e5238ec7310e39 0x199c3cb478b8202 0x22b631b83250f2b 0x1e5c366c6e90d99))) (q (q (w 0x123a505c63705c2 0xb92506c48b0056 0xe442454a0f8d9a 0x125c2454a11941a) (w 0x229645281769427 0x185250ac40d0b91 0x12fc28e4a17897e 0x286e45d88a29433)) (q (w 0xbac176802903c1 0x287e0808174943b 0x28861f383e50a39 0x22fc31b4a2386e6) (w 0x28962a38534917f 0x1862513c0cf05d9 0x1bbc1b54a298abe 0x17143ab861e8ddf)))) (q (q (q (w 0x28b62ad86109457 0x159a517c3750921 0x1bc41b54a3183ee 0x28ce11788c48de3) (w 0x1562395c72b0c0d 0x28d629a853b03d2 0x18da51bc4bf1421 0x1e5431b450f8a1e)) (q (w 0x28e608082e08f2b 0x22223cac7950641 0xe24245488986ee 0x28f604281769477) (w 0xd7a51fc37507f1 0xa41754a4185f6 0x250c0bb4a4385da 0x3244ab4943810a))) (q (q (w 0x228e32088a292af 0x23ba450c64b1141 0x4244af48ef8a06 0x1de03b895c92bf) (w 0x65a4aec34f1369 0x190413141978c8e 0x26d632389e084c7 0x17324f0c4ef13dd)) (q (w 0x14244a145178a2e 0x239632288e48b9b 0xa32cc6590005 0x194c001465b8cb6) (w 0x195632a80028ca7 0x30a001c6570005 0x1a4c0da40c38cee 0x19de34a81b48caf))))) (q (q (q (q (w 0x6d2349c6970369 0x1a6c0da46958d32 0xdae376836a836b 0x18da34bc7970c6d) (w 0x1e6432646378f26 0x1a0e3c286828c9b 0x30a33ec7770cf9 0x1d7433840c38eee)) (q (w 0x19fe398867e8ce3 0x19d2342c7310d09 0x1df439a46758dd2 0x1a6e3be86f48d33) (w 0x1a9234fc77d0d3d 0x1dfc37d46a58efa 0x194e3bf86528dd3 0xdaa33bc77f0ced))) (q (q (w 0x1dc432a436b8efe 0x1a4e3b886928cab 0x1c32376c7710ddd 0x1d4c00146ef8ea6) (w 0x1a563a986948007 0x196237ac7270e29 0x1c9c37846598e4e 0x1aae36e86aa8de3)) (q (w 0x196a361c6dd0d85 0x11a44d3465b8dba 0x17561f285d48dbb 0x287a37dc63f11d5) (w 0x10dc28b470d8a0e 0x145e283878a886f 0x1c56251849b0de1 0x171c31083510c11)))) (q (q (q (w 0x22a44b589230ee6 0x782393c6371406 0xcdc1ad47318042 0x1d4e1cf89048e6b) (w 0x1d762a6854f1209 0x52a3b8c05d0445 0x1df6196877780ba 0x17223bfc8a90dbd)) (q (w 0x1c540da4785917e 0x3fc07c865a8f17 0xd1c32e479382f2 0x1e664b585c88f2f) (w 0x1482475c77f06bd 0x13cc21989438346 0x1d5e3ab8620934f 0x18324f7c6df06b9))) (q (q (w 0x1e1250fc35f0dc2 0x44c00547858afa 0x7cc1754a458222 0x234c3328174948f) (w 0x2041bd83f89493 0x1dfe3bf835a8103 0x18b2525c57d0f1d 0x3ac5244a4d88d2)) (q (w 0x294612d8360949f 0x236a529c0eb0925 0x178c2ed4a558532 0x3cc0c3891094af) (w 0x196c3a34911894a 0x296e3488a3c94b3 0x29762c485871209 0x171252fc2990bb9)))))) (q (q (q (q (q (w 0x3cc4b24a61917e 0x29962f9862c94c7 0x188c533c5e30c29 0x29ae19c889694d3) (w 0x1b8e1af86e30b95 0x143a513c0d5144d 0x196c37c450f881a 0x13dc27c837294db)) (q (w 0x1d42537c62f09ef 0x6641ad4a718cba 0x29ce2be861e8333 0x124c24580cf08a1) (w 0x16363a7858c94eb 0x124a53bc28f06c9 0xf341fa4a79821e 0x4c32d4a7b87a6))) (q (q (w 0x29f61fc83f5009a 0x13aa53fc2d90555 0x29da391c6ed0e46 0x1341e04a818342) (w 0x5d21fac3f907ea 0xf645194a8381d6 0x28ce2a385c50b96 0x15ba542c3750925)) (q (w 0x1d1a543c3d9079a 0x17945394a898cba 0xe361c684929517 0xcba546c6df06bd) (w 0x2a461108a8f8292 0x188a549c4310a41 0x8cc3b846038c06 0x86c1974a95865a)))) (q (q (q (w 0xdbc1d28a74952f 0xdbc1c38a749533 0x2a7622185de9537 0x4d409b80c501d1) (w 0x26764ce88ae818b 0x2a7e34986a70425 0x124a550c8b10a25 0x18521c3c3870986)) (q (w 0x2a964f48aa3892e 0x121e22480f9090d 0x2a9e26184b906e5 0xdca554c1130719) (w 0x1862266c4d5099a 0x158430c44d58ab6 0x2ab62fe86149557 0x5e2557c5970c5d))) (q (q (w 0xd6a08ec0a1023a 0x14fc1774ab18672 0x2ace08786190926 0x184a55ac33906b9) (w 0x19643514ab78bea 0x2aee2fa862c9573 0xcac19780d1056d 0x24432d86fe957b)) (q (w 0x121c1fc83f50116 0x1d9c2ed43f586ee 0x110c2484abf8f22 0x2b0e09c8a489583) (w 0x4d2562c5630c31 0x6e42fe40398072 0xee42bc4ac78ace 0x2b2614385d68af3))))) (q (q (q (q (w 0x18aa565c0f102e9 0x149c29a4acd8b36 0x9d433b86b8959f 0x1ae62f9861484eb) (w 0x176c2f082c30be1 0x2996532837295a3 0x172230bc5e30c2d 0x16543174ad38e5e)) (q (w 0x29d256bc37315ab 0x1bda56cc36f0706 0xdbc27d46f786d6 0x9b4138865c95b7) (w 0x153c0e2853695bb 0x2b7e16b8608838b 0x171a570c10102f1 0x184c1b0854504b6))) (q (q (w 0x2b960d0836295c7 0x135a573c3dd138d 0xaaa26bc36d06e2 0x1cbc28a4ae98d7e) (w 0x2bb6107857495d7 0x1452577c3df0c5d 0x1664317472b8e56 0x2bce1b885a095e3)) (q (w 0x145430685c306bd 0x22a447c889d0dbe 0x172a2e1c8d30f22 0x242c56b4af58e5e) (w 0x2bde2fa861495af 0xa141458ab70379 0x1484267890a95f3 0x3c44f54afb8a46)))) (q (q (q (w 0x2bfe333832295fb 0x18aa580c42513a9 0x11bc2fe4b038476 0x26d2583c613160b) (w 0x2a569c41f15a6 0x124a067c029019e 0x1a9410a4b098716 0x8741974b0b8cae)) (q (w 0x2c3e2608492961b 0x297251fca3f0925 0x204a2a9c5510aa6 0x50c32d4b118bca) (w 0xd141ad4b138282 0x98432b4b15860e 0x13bc1b94b1784ba 0xc141ad4b1989e6))) (q (q (w 0x9840da4b1b8666 0xcdc4f74b1d84ba 0x87c19749ef9152 0x2c86187860a963f) (w 0xfda489c0f31225 0x10bc29049399272 0x2c964d388f29647 0x29c05581f913e5)) (q (w 0x99c2a38a1e83f3 0xcbc068832a93e7 0x249c26387c8943f 0x264c312492785f6) (w 0x93a4b6c34112da 0x2b1c30a4993837e 0x1cec2ed4ac78c32 0x264e48f89928e77)))))))) (q (q (q (q (q (q (q (w 0x124a593c2cf056d 0x15c2067c48b019e 0x26942e385370486 0x2ca631a896b0e7e) (w 0x233235bc6b7049d 0x2a466c9c10416 0x16143104b2b819a 0x2cbe114897c965b)) (q (w 0xb7a598c1dd05dd 0x26241914b33854a 0x2cd610588689313 0x124a493c9271015) (w 0xe2e1c589d308ca 0xbb259acb35103d 0xbbc0f081b90572 0x72c0e1897c966f))) (q (q (w 0x18ac1f384fa8387 0x149c2ed4b398c5a 0x2cf613487a29677 0x15142f187570b8d) (w 0xdfa3abc6190c2a 0x247c12546f78dee 0x2d06167862a967f 0xd82520c2671481)) (q (w 0xea42494b43850a 0x90c18f4b458766 0x21c1274b4785be 0x2d2e26e848e9693) (w 0x219a590c4a51641 0xcf418f4b4d8392 0x13bc0a7429b8536 0x2b9c290433d8a46)))) (q (q (q (w 0x2d3e2cf862e95cf 0x275a5a8cb0115f5 0x149c42f49d7837e 0x2d56239861496a7) (w 0x25f25abc3a70725 0x1772030c06100c6 0x20c3d340638a4e 0xddc1fc4b59812a)) (q (w 0x2d7620885ca96b7 0x202a5afc09512c9 0x24e428a4b4d969a 0x1e9249cc647081a) (w 0x1f725b0c831031e 0x1fa25b1c819027e 0x14425b2c825027e 0x23845b04b6789d2))) (q (q (w 0x2d8620683f691c3 0x211c439837707f5 0x2dae133882a96d3 0xce44d5c9ab0d2d) (w 0x2dbe04a882a96db 0x8445b8c6590d51 0x2dd615b832896e7 0x2dde31584730bf5)) (q (w 0xddc4164b798c5e 0x2ddc5574b7b9066 0x26b42fd4b778b2e 0x150c2d6852c935b) (w 0xe441b7845096fb 0x26b42fc4b7f8926 0x103c20f88468bf3 0x2dfe4bd8b7e935b))))) (q (q (q (q (w 0x2e063f584b10f71 0x2e0e43184b10f8d 0xbc25c2c0d50571 0x11341b94b8783b6) (w 0xdc42288b4a889b 0x13a44324b4b86da 0x17943db4b898fc2 0x2e362e7862a9717)) (q (w 0x2e3e28f89dd09f9 0x16825c8c5271019 0x2e2442d4b9387ce 0x18ac5c9862c9713) (w 0x2e5624b851e9727 0x4562478a0d0229 0x10ce219843906e5 0x13dc1f1890b09f5))) (q (q (w 0xecc51843e388e6 0x18625cbc6130c2a 0x17f4237836f1462 0xf4c3a94b99972e) (w 0x171411681eb058a 0x18ec2e386210c3e 0x2e6e20685128ea7 0x99c5cec5470b8d)) (q (w 0xaf405c8a7e973f 0x2e862c9862e94ff 0x18ba5d1c5610bad 0x14721f1c62b07c6) (w 0x164c3154ba58862 0x1cee39d8534974f 0x114453a80070721 0x18ec2be8a609753)))) (q (q (q (w 0x2eae105857094c3 0xdca5d6c8fd049d 0x190c4414baf8aba 0x159a4a2c94510de) (w 0x18da5d8c5a90b66 0x1efa45cc5271172 0x1ef25d9c827094a 0x1f225dac813094a)) (q (w 0x21b25dbc49f094a 0x2ede5db87d10942 0x2ee642784b10f89 0x11025ddc2cf1709) (w 0x215a5dec36f06e2 0x20f25dbcbb71772 0xbaa5dcc7c30942 0x2eec1764bbf859e))) (q (q (w 0x28425e0c615091e 0xd825e1c48b0752 0x11a42284bc584f2 0xbac06682b8978f) (w 0x16843194bc985de 0x2f361b884ed1797 0x23ea5e7c3b1007d 0x2d625e8c36d11e6)) (q (w 0x2b2a5e9c42d087a 0xea430c4acb82fe 0xddc42e4bd58916 0x18645db4bd7890a) (w 0x8745954bd9892e 0x17225edc32d065e 0x1d545eec4df1352 0x143e20688a90a1e)))))) (q (q (q (q (q (w 0x2f7e14582850379 0x6f202bc05700f1 0x53a03cc2830512 0x148a5f0c521096e) (w 0x2544024be393a2 0xa642f182d297cb 0x574190862301ae 0xd0434188ff1246)) (q (w 0xb4e11d85d481af 0x2ad22eac0d30da1 0x18ec4e046d18c7e 0x1e3631c878c9383) (w 0x2e1a312c63b0c49 0x142451e4ab58226 0x2a661d68a98947b 0x2c52243c507090d))) (q (q (w 0x141c5704b158c72 0x249e1a7892695c3 0x2dda5c3c6471735 0x19045cf4b778376) (w 0x66632581989737 0x25b25cfc4c317a9 0x190450d496d8c76 0x279e31c89e69437)) (q (w 0x2442515c63b1455 0x191c56949118a0e 0x244e283891295a7 0x1e4a395c6430e55) (w 0x18e439345078a0e 0x1d5e31d87568e4f 0x143a1fac50907e9 0x191c3af450f8a02)))) (q (q (q (w 0x1e4e2618ad88ebf 0x2e1a5b0c50116c1 0x19045454b878a02 0x24e628089389517) (w 0x29aa520c6491481 0x18fc5b64a6b8c7e 0x27ce32489f296db 0x28ca466c63b1199)) (q (w 0x191c2874a338c82 0x2f5611b85a08a1f 0x2f9e32a866f012d 0x14e25f4c5270a6d) (w 0x1c0f04beb86ee 0xddc43b4bed8572 0x7745cb4bef9096 0x21dc2a3888297e3))) (q (q (w 0x119c220851c97e7 0x2f225fac36f06e2 0x1a840e74bf783b2 0x2a26544855697f3) (w 0x21025fdc1f31791 0xbb25fec7ad0822 0xd8a5ffc613059e 0xd043c64c0182fa)) (q (w 0x21c42a3887a9807 0x2b4e2be8ad2980b 0x123a603c5e510b1 0x1c0a54c0988d2) (w 0x12e625c86149817 0x1002606c1610361 0x15145f44c0f878e 0x2c1e58386189823))))) (q (q (q (q (w 0xcb2609c0cb0659 0x30560dd89670ee2 0x1c06581e105d1 0x306608782ec982f) (w 0x2b3260dc59b0c5d 0xd8a2fcc59b0bf2 0x107452e4acd835a 0x307e15681bc983b)) (q (w 0x2202610c4690bf9 0x2fd453a4c238bca 0x259c1298360984b 0x309e34a86da92cf) (w 0x52a614c27b06c1 0x17e50f832f00be 0x2b1a615c5271449 0x151c3044c2d88e6))) (q (q (w 0x1aae35586f2985f 0x30c609e813b0cb5 0xca2619c0ef0cb5 0xa2460f4c35855a) (w 0xac1774c378506 0x75c60f82ec9873 0x1cbc4e04c3b8052 0x30f656e86f28e5f)) (q (w 0x1b7636e85d50c59 0x123c24a83a7138d 0x30fe20889c0938f 0x2e4c5bc8af30bf5) (w 0x9c01282ee9883 0xebc1d68618804f 0x12fc2698116875b 0x310e15685fc875f)))) (q (q (q (w 0xbb261ac1491869 0xacc1948c458196 0x310411d8b78988f 0x312e33b8bf89893) (w 0x52a626c11105d9 0x76460f4c4f982e 0x1e32628c2ed05de 0x2c1a3c1c6390f06)) (q (w 0x128c303478d8ac6 0x154e31c8a5d0aa6 0xc0c25280f50d89 0x17f42348a0c8d8b) (w 0x85c50f4a0d960a 0x210c0e4880498a7 0x315e09f87e098ab 0x174c57c4c5982ee))) (q (q (w 0x149c42e4af986c2 0x31762d587f498b7 0x317e08080f10f89 0x3186400820b101d) (w 0x22ca631c6431541 0x14241fc4c658c86 0x1efc079881a98cf 0x1ef4079880698d3)) (q (w 0x62c3d6480798be 0x23f41fb4c5f830e 0x20c3d848fd849a 0x1a5a636c20b18d7) (w 0x72443a4b3f967e 0x2544534c6f9026 0x18ec31b4c71970e 0xddc04a83fa98e7))))))) (q (q (q (q (q (q (w 0x31de08082e298eb 0x93c125804b165d 0x31ee09f8aca98f3 0x1d6e133875b1735) (w 0xb9263ec26706b9 0xfac2d14c7f8546 0x79c16381b48b47 0x320e04a88409903)) (q (w 0x1f22642c09512b5 0x22432c4c878312 0x2a8e2f18aa29913 0x322e4db8887106d) (w 0x1f2a646c4f311e5 0xbf44754c8f8312 0x324613f836491d7 0x136a649c0cd091d))) (q (q (w 0xa0c1b244db88de 0x325e26f8168992b 0x182264cc08302ed 0x138437848bb9176) (w 0x66618781989937 0x1e5a64ec5e50c41 0x179450d4797868a 0x139427086f2993f)) (q (w 0x27f625689fc9943 0xbba64dc4e51935 0x32960ef8ca38216 0x74a64ec57d1939) (w 0x329e125824d002a 0x6f2654c01903a1 0x1a7c6534cab83aa 0xf644624ca78cae)))) (q (q (q (w 0x144c09c88a4918b 0x32b64d28570914b 0x2972657c65b1941 0x286a658c4a7095a) (w 0x180c4f44cb3980e 0x22a44bb88a90f02 0x25de0a1864e8c07 0x185265ac55b0c25)) (q (w 0x1a4c2c64cb789a6 0x2bfe57f86968b1b 0x1dfe28181910efd 0x2c9465cc42f0a45) (w 0x147c2778432964b 0x269c4798cbb8a46 0x107c2748aa0997b 0x32fe31d88dd109e))) (q (q (w 0x193a660c4330a45 0x10944794cc381fa 0x4c1cf86ea998b 0xf5c02284630162) (w 0x5d428885130c46 0x1e040af815d02ee 0x22d4342866511f2 0x4fc27483210dae)) (q (w 0x11631e85030682 0x17c2058c4131879 0x1a7c32b415f88b2 0xf5e2f18a9c873f) (w 0x134c2f984330a49 0x2a4c264851e88c7 0x17c6238816c8a07 0x147c29084cb0865))))) (q (q (q (q (w 0x1b5e15287948d0b 0x2a8245ac641185d 0x23fc49b4a9d883e 0x15143094c3d8d12) (w 0x33261338a6a998f 0x14dc29d839b0ab1 0xc040e082de9997 0x50415188ac999b)) (q (w 0x9440b882e48547 0x33460e0897c999f 0x50c19f8ccf038e 0xa6c15188ad063e) (w 0x1a5c33386cd123e 0x3dc07e897c8537 0x25de0a089768547 0x3dc6614cd38cae))) (q (q (w 0x26ae10589aa9987 0x13cc0a789d50a45 0x13cc4ea4cd589de 0x178266bc5210a46) (w 0x14a40afc5dd02be 0x195c32e86990ede 0x336612d824e8d33 0x92a644c08f1911)) (q (w 0x10f44a14cdb8406 0x33760d68b229287 0x147a66fc4970a39 0x192c3bf4ce19216) (w 0x338e0778b128eff 0xdae1b587210969 0x2e6225ac20b063d 0xc82390cb97059e)))) (q (q (q (w 0x137c4f44ce594aa 0x159c1d9861499cf 0x1642674cab70bea 0xf3c2c84a7194e2) (w 0x33b6133889699d7 0x1642677c3b90801 0x15d432e83cf0ea2 0x151c4604cf19756)) (q (w 0x33ce0ea8bc89183 0x197467ac7471995 0x125c35785ca99ef 0x1034454850f0eaa) (w 0x33e601880a08a1f 0x2f2267dcc891639 0x275428f4cfd8376 0x340607582ee99ff))) (q (q (w 0x237a342c1a90d09 0x19b24c4c20b1312 0x17943f6466d8caa 0x341617e87d69a07) (w 0x4ca683c40f1165 0xa641964d098042 0x343624f88629a17 0x1452687c265132d)) (q (w 0x342c1704d11914e 0x1ec4b24d0b8202 0x195434081449a27 0x5e446a8250828b) (w 0x235632c8b1c8d03 0xd7a68ac0830f55 0x5f45614d1784de 0x346608088089587)))))) (q (q (q (q (q (w 0x22021a6cc270699 0xd243ee4c27883e 0x34761bb89909a37 0x186268fc2f30cad) (w 0x13c1284d218aca 0x349604289649a47 0x349e3fa8b6f12c9 0x2192694c08312c9)) (q (w 0x34544b24d2b8c7a 0x34be20f87849a5b 0x26b43d3840d0f65 0x1c1c23e83f8935b) (w 0x34c646988b312ca 0x144420f849f10fd 0x2d7c4244d338a26 0x34de2398c429a6b))) (q (q (w 0x20fa69cc63b10d5 0x136269dc515081e 0x1854309846d0766 0x12400b81449a7b) (w 0x5e42418485017e 0x1ca4461871913ca 0x5e238cc0f30e66 0x35060798d3f812a)) (q (w 0x1bca6a1c4570e45 0x1c344044d459862 0x352604187b29a8f 0x22ca6a5c1c91239) (w 0x246415b4d4d881a 0x28561338a149a9f 0x2dba6a8c0eb16bd 0x11dc0744d5384ce)))) (q (q (q (w 0x2bd45c340c7818e 0x11dc4ab4af5881a 0x1fa41a488809aab 0x356602c814a9aaf) (w 0x1bca6adc64f0e99 0x52a273c4e709c6 0x7826aec32f143e 0x264c1774d099a12)) (q (w 0x357e1a487829327 0x2d6a6b0c13f1491 0x29225d6c1c9175a 0x264a6b1cb5f16c6) (w 0x259434b8d6581d6 0x35a610588ac9acf 0x359a6b5cb591acd 0x20c6b34d6d812a))) (q (q (w 0x35c60df82ee9adf 0x21326b9c31d0499 0x307c50e4d199a32 0x302e0028c0a9aeb) (w 0x32826bbcc1f0659 0xb3c0de4d798f2e 0x35f66aa81369af7 0x35fe1b985650379)) (q (w 0x22ca0b2c07502c9 0x7dc5e44d81892e 0x263c43d4d838c32 0x36162b188f4931f) (w 0x942082c67b0209 0x384098467b9236 0x361e11981bc9237 0x3626322826711d5))))) (q (q (q (q (w 0x33b24bcc97905c9 0x7245f54ced8c92 0x26be4d786189b17 0x3636422857d108d) (w 0x2122682cd050fd5 0x27ba6c7c80505fa 0x10244594195832a 0x192c0ca4d91893a)) (q (w 0x7d60fa8730832b 0x292398c2a5168d 0x1ae09584cd00d6 0xb9218ac6cf0629) (w 0x1562367c32b0532 0x1114375455994b2 0xeec20481cb088b 0x121c45c8481077a))) (q (q (w 0xddc24f8c7516b6 0x1e4438d86370e0a 0x2d1e0c287da94b3 0x2d8a560c4971581) (w 0x2d644d681771a62 0x230c0be819d034e 0x34c642683630d2e 0x20726c9c1c917d1)) (q (w 0x191c4304d9598b2 0x3666695885a9b2f 0x21ea6cdc13f02ed 0x367643e887915f2) (w 0x1f8404a818518b1 0x367e461881d107e 0x20844128c2f104d 0x1e8c10587b0985f)))) (q (q (q (w 0x6140c7879c9b43 0x36960dd8b929b47 0x369e323863d1101 0x36a640c88df1089) (w 0x36ae412820b10f1 0x36b60dc81bb0525 0x20626d7c1a714ed 0x2545b14db1812a)) (q (w 0x36d60d383629b67 0x6f259ecb3d1049 0x1e9a6dbcc1f182a 0x31626dcc84704d2) (w 0x6144fc46918d22 0x216465f87a89b77 0x1f8a65fc8550fbe 0x4fc3ce4dbd8302))) (q (q (w 0x36fe5b282690f46 0x370642580450fb9 0x370e0dc8bfb06c1 0xbbc6e2c1f306c1) (w 0x372620f87aa9b8f 0x20746e5c8df10bd 0x6e40fd8b069b9b 0x1f026e8c3611b9f)) (q (w 0x1ea26e9c1910316 0x358440e4dd59a52 0x3cc3e34dd78fc2 0x1ee26ebcdd71bb3) (w 0x6c26edc18b030a 0x37761b18361051e 0x27de6a0840d13ed 0x21226efc37710e5))))))))) (q (q (q (q (q (q (q (q (w 0x1cca6f0c7c30962 0x10344304d9f9b3e 0x379625888269bc7 0x4726f3c25b1ad5) (w 0x220a08ec8c30cea 0x1efa6f4c7d30962 0x2d644b24de59bca 0x37b627487ea9bd7)) (q (w 0x37be3ee84e91095 0x37c644084e90fd1 0x37ce3d589b510c1 0x37d63e984a110b1) (w 0x1e6a6f6cded1105 0x37de0bb89e50106 0x37ca64ccc990f51 0x6841b34df39162))) (q (q (w 0xbba6fdc2891bf3 0x31443904dfd8e42 0x378420688989bff 0x380628585110a26) (w 0x380e0c7818b0f35 0x2a0a702cd8d1095 0x4fc06b82ed0d12 0x2a0e0f281d281af)) (q (w 0x58c0b4847501cd 0x23c0a08cae9c0f 0x3252657c4190112 0x27dc4304e098342) (w 0x259465788b293ef 0x20742d488611492 0x62c0798b5f107e 0x2d644d68d10995f)))) (q (q (q (w 0x21841348ad29c17 0x2192706c7ab10be 0x12840c589e9195e 0x17e60dd85f8995f) (w 0x383e0c58b5f107d 0x350c2414e1181e6 0x54c38d83d30832 0x27a43c888b310c2)) (q (w 0x186c70885a91bae 0x12840c5811b195e 0x6847064caf81e6 0x21945c485a906c6) (w 0x142c70885af13d2 0x28726a1c4a10316 0x5846ee4dd7986e 0x6f460a8ba106c6))) (q (q (w 0x2be42fc8c1f065a 0x62c4fb883e9bbb 0x167c5ea49f78942 0xcbc196862f183e) (w 0x29244f4813909be 0x350c6ee89f70b5e 0x46c2858241195e 0x27de07984a10316)) (q (w 0x1eac43087191369 0xa2414581b102a6 0x32bc18b836106c6 0x46c28584a113ee) (w 0xb44de47198316 0x12524fbc2ef092a 0x5d22a0c2ef0a82 0x2332657c1791b66))))) (q (q (q (q (w 0x2336041841f04d2 0xd8c1b082890361 0x184c26185669a87 0x8e40b54db38c2a) (w 0xa0c1b04e1186c2 0x384670881b09c27 0x38563d5826910c1 0x34ee3d58b831a75)) (q (w 0x1a1c39489ff10c5 0x34ea4ffc50b1712 0x256a453cb59114e 0x350a70bcb5914a2) (w 0x309a6a1c2891bf2 0x309e28a87ab1c1a 0x27a46f28dbb1701 0x46c2858b8913fe))) (q (q (w 0x34540bc49ff8316 0x6ec14983609703 0x38360c58d629bf3 0x62c7068ae51c2d) (w 0x37bc06b87dc9c1b 0x96c64288191096 0x2c1c6fc8ae506c2 0x28742d985a70a7a)) (q (w 0x35e17581bf0482 0x25b6274813f12d9 0x35e075818b01ad 0x1143ef81a11ba9) (w 0x14426eac8591036 0x37e40d08b891b3e 0x142c1208cb50b66 0x367e30a849706c6)))) (q (q (q (w 0x93428a840f1b41 0x367c2e98db29b43 0xd841b186131baa 0xa6406682b9059e) (w 0x3ac38c818b01ae 0x1ca45c1851081af 0x2545c481790d0e 0x142c453883f1502)) (q (w 0x3782453c18b0236 0x2a060c5811b16be 0x38326cfcae51ac5 0x28742d981bf01d6) (w 0x34b26d9c24105d6 0x3756075818b051e 0x37bc28a840d1be1 0x1ca47008a811bdf))) (q (q (w 0x62c08d8caf0d0e 0x37546fc81a10b5e 0xd8406b80eb0482 0x36cc06682b906c6) (w 0x36a45408da09bab 0x1a34343890d0e52 0x3ac0c58b5902f2 0xd8412d828f0b52)) (q (w 0x37e40d089fe9503 0xae41b18dd51502 0x3ac06b8db3019a 0x156c58340d78482) (w 0x2a065ff8b0693ff 0x1c826d0c5d306c1 0xbbc5408da10a7a 0x29441274da185da)))))) (q (q (q (q (q (w 0x34ec6d4c733123e 0x36ce0c5811b16b2 0x24726eac28f06c1 0x36846d9491d84b6) (w 0x36ce06b82ef037e 0x2712700c5a91baa 0x1143f549db93b6 0xbba706c8271106)) (q (w 0x384c0de4e1781ae 0x215465988509c33 0x2202659c857176e 0x37046d84e1b93ce) (w 0x14426e0c24f012a 0x370435a88f91bde 0xd8c1b081a104b6 0x9046fc82ed0532))) (q (q (w 0x24e604a89389b83 0x1c01689db1965 0x90470b85ad03c2 0x1c6406b8da10a16) (w 0x38324edce010236 0x38646e084b115ca 0xbb41778299037e 0x62c06b8da11c02)) (q (w 0x2fb2659c5b31b66 0x36ce17682ef1bf2 0x1ed443d88cd10fd 0x36ca6e0c8271106) (w 0x32cc1208e0101ae 0x340c45187e49b67 0x20a4105887c9a07 0x36ac68184e91bdf)))) (q (q (q (w 0x14443c88b3f113a 0x68412d88b11c1a 0x124c24b836306c2 0xa640df81e1005a) (w 0x9040c582ed05de 0x276c4268cb31b66 0x1c6406b8da11c02 0x106425486f281af)) (q (w 0x13c0bb48b18826 0x1a5c332891f04a2 0x2cda4edc08911a6 0x32ce51382ef005a) (w 0x20f25fbc1b917ed 0x289c4fb87a91a0e 0x90445380eb166e 0x350c5fb87190316))) (q (q (w 0x2c1c0eb850b0236 0x35c0dc8bc903ee 0x350c6f948a78b52 0x229c0c5811b0a16) (w 0x289c24748a781ae 0x25940758b371a0f 0x2f6430c87b50106 0x9045e481d703ee)) (q (w 0x350c24b8bf70372 0x142c06b88a70962 0x35d206bc18b0236 0x35c2d388a79686) (w 0x10346884da18482 0x344642a883d012a 0xd8260ac2ad1829 0x14f45834db3986e))))) (q (q (q (q (w 0x20fa6f9c5ad182a 0x38060bc8df9812a 0x2e2428887331186 0x142c0758e0b15ca) (w 0x37ce6f982ee9c1b 0x385e6d9892d0379 0x38366d0818b1c19 0x2d644d68da90a29)) (q (w 0xbbc0df8db31b53 0x62c06b8e0d05da 0x38762d98e0d9b42 0x287270fcdb305d5) (w 0xecc5564db39b66 0xab4583856706de 0x228a710ca1d155b 0x1ed445b87b31716))) (q (q (w 0x23e46d98c269717 0x383412085af11a6 0x35c0c58da11c3a 0x36ce0dc878c984f) (w 0x382c706c28906c1 0x6dc62880eb0b66 0x20c7068b8a9c3b 0x1dcc45980eb12ca)) (q (w 0x38746e88dc71152 0x62c06b8c27131a 0xf2c02886ea984f 0x124c1ba83fb07f2) (w 0x3ac07680ef02ee 0x62c6f08d35012a 0x2edc25784a9092e 0xfe6258811b0a16)))) (q (q (q (w 0xbac2fb853f14e9 0x185430c8c1f037a 0x6c40a4816a9a6b 0xa0c11c847308ee) (w 0x6ec1b085fd06c6 0x2aa4088800b1a6a 0x125c30a850b109a 0x46c5c182411be6)) (q (w 0x17f638c8c2701ae 0xe2451d846914e9 0x172420986f69477 0x15c412482450a76) (w 0x21ea37bc5270afa 0x23c37b8d358b5e 0x1d5443f80eb12ca 0x1cf450187491152))) (q (q (w 0x34d237bc3ed0f22 0xbb414c85e10a4e 0xfe437b848f0886 0x280c33287071302) (w 0x37a45db889511a6 0x36842fe8e2107f3 0x62c08d850b0482 0x12bc254849701ae)) (q (w 0x35e38c8c270962 0x28a45c145fd931a 0x37441fc46f7892e 0x12c406b85fd0dee) (w 0x309c24b84a9095e 0x1c640c5811b0a16 0xfe6454897481af 0x3ac1b0828f1701))))))) (q (q (q (q (q (q (w 0x21322fec8d30cca 0xae451385a913ee 0x137c2fe82ed1346 0x1c6406b85a713d2) (w 0x26346ee45fd8316 0x142c12085fd0def 0x2e0a2fec0d70236 0x35c08d85fd15f2)) (q (w 0x944541824c8bfb 0x1ccc32c891f0d46 0x103449c8515077a 0x3b4077820b012a) (w 0x344440d8853107a 0x2e4a28ac18b10aa 0xe9c26e46a39606 0xfe226ec48f092a))) (q (q (w 0x367c70549398a8e 0x3ac707497581d6 0x12e42284a838b66 0x6c225cc0d51776) (w 0xd841b180770506 0xae40de80d10192 0x1254553853f156e 0xbb45fb84b9091e)) (q (w 0x16b428a807785de 0x1c6408d850b05aa 0x2a0c2fe852f01ae 0x21546a6883c8193) (w 0x168423386328973 0xae45a584510376 0x2f2a581c0d51776 0x38441b14b4b8376)))) (q (q (q (w 0xae40de8e1901a2 0x11bc238846d1696 0x16b424784dd06e2 0x32458182ed17ee) (w 0x2a0c08d850b05da 0x14bc06b85ad0a2a 0x32616a87190bfa 0x32203bc0771099)) (q (w 0x32145dc40c98b66 0x14fc1b08a7504b6 0x1dc5e480eb037e 0x186430a85f50be6) (w 0x5da03bc4970a16 0x1994379817919c6 0x237c47e86b50776 0x254206836104b6))) (q (q (w 0x37946f0898f10f6 0x46c28580771132 0x12a412085ad0316 0x3242d984b1095e) (w 0x1de2fe80d70e32 0x289c67389a30571 0x3264ba82ed13ee 0x1c15c43bb8972)) (q (w 0x2f240fb81e1143a 0x12e630c86150bea 0x234c0758707147d 0x378404a8b5f081a) (w 0x125c2858899176e 0x9041dd84970972 0x35c38c818b0236 0x2a9a1ddc0770bfa))))) (q (q (q (q (w 0x2c03d84010786 0x122445989650806 0x12e407581130222 0x3bc047896489bb) (w 0x177c22b86f30cb6 0x276c4c088610832 0x2bc50188b313d2 0x178c2fa83c90572)) (q (w 0xa640df8b97154e 0x213426e82ed05de 0x1376120818b0972 0x1bcc5898c310fb1) (w 0x217420c8a1b08c2 0x2b94047886310c2 0xf4c6968a4912ca 0x78228ac8b313d2))) (q (q (w 0x2c0c4e988999b8a 0x145407582ed05de 0x90428585af109a 0x13760c5811b09ba) (w 0x29244b2808f1625 0x2b44221848f01d6 0xf3c37886f30eda 0x1d244c08bab0aea)) (q (w 0x263c43d8a030a4e 0x16bc5db8de5112a 0x12a425784b10972 0x46c28584dd092e) (w 0x12e6120861b0316 0x13764d08c090bf5 0x1c6403b84b90775 0x385a03bc5fd01ae)))) (q (q (q (w 0x30540758e0b0512 0x11421ddc2410b5a 0xeec17685410566 0xd8435185f3109a) (w 0x31241b043bb8b5a 0x16b460a83bb0973 0x58431743bb8482 0x8cc11d8515865e)) (q (w 0x387c2a0cc1f0362 0x28a430c853d05d6 0x125c25c836106c6 0x9042d68c150776) (w 0x6fc6d443bb8a16 0x23f617682ef186e 0x382c4bac2891bad 0x9041b088fd01d6))) (q (q (w 0x58454b48fd8776 0x30dc60f81b1155e 0xd8c30c81fb143a 0x7cc60f49db86c2) (w 0x28fe1b082ed05de 0x276c6f08b771aa2 0xeec47e84970b72 0x62c08d850b0482)) (q (w 0x35c03b85fd0e32 0xa641448a1c8777 0x260420f85dd0f52 0x214c50188b30a4e) (w 0x150247ec85110aa 0xd8c1b08a1d1c2e 0xf7c68984008a83 0x13dc31785a105a6)))))) (q (q (q (q (q (w 0x6c430c84c30912 0x15040db828903f6 0x30542d9850b01d6 0x15061b083630b5e) (w 0x8ec0d8879314dd 0x15041768a3f186e 0xd8c35185e311fa 0x16bc2d9850b06c2)) (q (w 0x9042d78c150972 0x20c20f811c8a83 0x30dc42a87a90d2e 0x7ec2b38a1d0f26) (w 0x16cc1b0861904b6 0x17f42a084970482 0x1dc38c811b0316 0x305425c80d70776))) (q (q (w 0x17f403b83bb0b5e 0x6d203bc24101ae 0x36cc45340d784be 0x20c1348988823b) (w 0xac244838e84bf 0x15064fa8da28777 0x20c4da82691261 0x1c6611d82928bfb)) (q (w 0x220441280450fd1 0x21ec4b687ea91fb 0x1dc3e3493190fe 0x1e8c022879c9313) (w 0x6fc47e85fd0f6e 0x3ac17682ef0532 0x144439988c31702 0x142c1b1819d1712)))) (q (q (q (w 0x36522fec9891b6a 0x1ccc46187ab0106 0x142c4fa8b890a22 0x36bc2a080770f8e) (w 0x17f22a0c0770f8e 0xd8a2a0c5411802 0x156c30c8a810252 0x23f657287b88bfb)) (q (w 0x1f34466896d0f36 0x276e3df87d30f9e 0xae2537cdad06c1 0x354228803f01ca) (w 0x3064554848f1536 0x2a743da40e5821e 0x255a15cc87f1bda 0x3064247813108d6))) (q (q (w 0x233440d4957821e 0x14f45e44a8390b2 0x125c30c824114de 0x276c6da85a70a82) (w 0x2a5e2d685a700ee 0x1f3c3e688cd0f35 0x2152466c7bf0fa6 0x2a0e42987a91506)) (q (w 0x24c64418931104d 0x1f7c42c896d1035 0x24c424f885310aa 0x394541493192ae) (w 0x125c6e088cd093e 0x27d449840e597ee 0x2a5c07289db034e 0x150424b85a70b5a))))) (q (q (q (q (w 0xb3c55240e580ee 0x2e241b08285037a 0x36cc4fa8a1d1802 0x2e645e445418a16) (w 0x26242a08a6f119b 0x23f22a0c0e50482 0x350c50e8299008a 0x142c3df87d31802)) (q (w 0x1dc12085411b6a 0x151c4cc454181ca 0xb406a8b3691fb 0x3064249848f05de) (w 0x127c4268931821e 0x2e2443189e9092e 0x142c12089f51b46 0x39607285411312))) (q (q (w 0x366a2a0c02d03c1 0x29546dd496d8106 0x2b946ed87b9008a 0x1efc3e988d30cca) (w 0x2f22022c0e500ee 0x1124ccca1d17da 0x2e72022c0e51b6a 0x1edc3d887b30afa)) (q (w 0x21e4611806281cb 0x21dc64e887093b7 0x27d44c44a5590e6 0x2a5e4fc87e09507) (w 0x22b454ec20b10bd 0x3ac0b882ed0532 0x19945418c59152e 0x2a9640e85ad11a6)))) (q (q (q (w 0x32649884970191 0x5c407589b90649 0x207462c8a970416 0x199c469866510be) (w 0x2622192ca830d2e 0x9042d28aa50192 0x2622022c0450b5e 0x1142d785a51a62)) (q (w 0x1e6a022cc01064a 0xd840d0825b1a5e 0x1f342d387cf06c6 0x32603b87d30b5a) (w 0x13a44f48aa30f1d 0x1f3c2be80c90f72 0x1f4c2d687cd0b4e 0x374471040c980ee))) (q (q (w 0x32408ec11d064b 0x11403b82410fa2 0x1ed40758d288193 0x2d0c2fe8daf18a2) (w 0x218452588648bfb 0x27a424b86150bc6 0x142c4fa8b8910be 0x36d415c49318b5a)) (q (w 0x3242fe893113ea 0x90408e40c9808a 0x30040648863008a 0xd845ac8cd88193) (w 0xbbc0d38389037e 0x213408789570926 0x27a448f8497093e 0x142c5c480c90d2e)))))))) (q (q (q (q (q (q (q (w 0x325a08ec98913ea 0xb444c42b980d2 0x2134087849305de 0x2e244f48497093e) (w 0x26244fa850b0482 0x932064c0c9023a 0x107c6f8411d91da 0x1dcc4f488b31716)) (q (w 0x127c65f43899152 0xe262ff850b0712 0x14522fecc010191 0x1bdc14987190466) (w 0x14561b181b106c2 0x16cc620850f0f85 0x17f41b0825b0b5a 0x1862287c0770f9e))) (q (q (w 0x1bde1b1817d1b02 0x1bdc3e888bf11f9 0x1f3c20f850f0f96 0x6e40db81fb0516) (w 0x142c120879b0a2a 0x1142fe836100ee 0xcbc26f88a480ef 0x26b45ac82330c5e)) (q (w 0x169c2d982930e32 0xd8c0be83610482 0x1dda287c0450bfa 0x307c195832d182e) (w 0x342417745159686 0x27a4524849701d6 0x1dde1d683e28def 0xcbc26f81390ded)))) (q (q (q (w 0x8cc317862b1aaa 0x14541498719125a 0x5f41b082410a1e 0x17f403b89f506c6) (w 0x1e64430450f808a 0x2d6409c81770d1a 0x15dc2d7832f135a 0x18645bc8c490af6)) (q (w 0x5f412d8a3f0252 0x7ec0db81b906c6 0xd84287828b00ee 0x313a03bc5fd008a) (w 0xcb460a82210b5a 0xa2461b81bd0656 0xd8403b8ae50506 0x28fa022c0450482))) (q (q (w 0x1de1b186190252 0x143e3e784a110a9 0x2c1a2fec62510c1 0xec402046f794de) (w 0x273a020c0a50156 0x8f42d143b187ba 0x31e16880c6847b 0x2d6a2d1c2411915)) (q (w 0x2be42fc47998a0a 0x3360668c12914b 0x3212476c50518e9 0x192446848fd8a12) (w 0x24c628089fc91a3 0x2e724abc63d1329 0x2be46d949898c82 0x11962328bf4932b))))) (q (q (q (q (w 0x2c924dcc0d1182d 0x66c65e49cf8336 0x14162828d4093fb 0x31c23adc6490eb5) (w 0x14245af45018a02 0x13fe27f8d329507 0x24c252dc50914b5 0x191c57a49318c86)) (q (w 0x28563248a149547 0x343a552c1b91b05 0x19144754aa98c8a 0x1e1631d878491d7) (w 0xcba035c12900d5 0x21ca57ac3610466 0x2e2a4edc87f13b6 0x15f43d84b03883e))) (q (q (w 0x308c3314b258b8e 0x198e3e7887f10aa 0x6f259bc98910c1 0x8cc1114b4b846e) (w 0x2d7e2fc8a3e96b7 0x2e161768b8513ed 0xbb45a0c5cf1681 0x2d7c2d48b8506c2)) (q (w 0x2e162be886896bf 0x17bc2f683111839 0x181c30685c70b96 0x2e2e022885a8bdf) (w 0x2e7604a85a91081 0x1e743dc808314c5 0x2ee625287d294c7 0x234c3328df71931)))) (q (q (q (w 0x34a43d14bbb8272 0x37dc531813f18d2 0x298e4698665109a 0xacc51f8005022d) (w 0xcbc1968af50446 0x35aa5ddc2411776 0xd8412d8bbb0b5e 0x2e2c4a581ad02fa)) (q (w 0x252c0d2817d14c6 0x1ec2531cb8b035a 0x2eee1058dab04d2 0x22fe2be88bf1311) (w 0x2f2e4ec85af0789 0x2fca5d9cbb31035 0x147a1fcc3f913ce 0xd8a2f8c4ef0be2))) (q (q (w 0x61c3e34a6394c6 0x61c3ce4bed8f56 0x30260bf89f897eb 0x27ee4fd817f17e9) (w 0x2a4e28f84cb1525 0x1e6248bc90b122d 0x12943e64bf58822 0x9ec3fa4c1390a6)) (q (w 0x30762da87f4982f 0x305e5318c1706c1 0x227e4c4889f1145 0x1cba613c2b30015) (w 0x21ec3da84ff083e 0x21b442b888310fe 0x21a43c08a8a89ff 0xe24454886f10d6)))))) (q (q (q (q (q (w 0x96c0be8b8909fe 0x179444f438984fe 0x21a443384ff8afa 0x2182397c86f10d6) (w 0x1ca43d587c7032e 0x2edc12d872f1152 0x21ec56987b4832f 0x65c436888310fe)) (q (w 0x9fc1c4819d176e 0x386a0cbc17d04b6 0x65c1b0438987f2 0x1fd42da8a630fea) (w 0x327c433419794c6 0x65a1fcc86f10d6 0x65e53187f50b62 0x76c1298c47022d))) (q (q (w 0x2ba2397c2eb05da 0x307c397489f8006 0x12943e5472f84f2 0x1cbc1b04ad390a2) (w 0x65c0d587f5182e 0x129427f472f94c6 0x206c41488251042 0x279227fc8230f7e)) (q (w 0x301c3e98ae9827e 0x301e4c48a1b0afa 0x295643b834114a9 0x286c60385e510f9) (w 0x216252acd0314aa 0x2b4c4c4857d1772 0x279252aca551826 0x295442a87cf16ca)))) (q (q (q (w 0x1d543b987810cca 0x294427f88a911a6 0x1fac0798d6089ff 0x13fc42b87d1104e) (w 0x6ac0d2817d0e5e 0x16c43fa4197832e 0x1ee460187d289ff 0x298c27f81968e5f)) (q (w 0x1fd20cbca63183a 0x298c0cb8857926a 0x36f43d6419786c6 0x298c3fa49e59b46) (w 0x148c5e7813694ab 0x2ee61408366826f 0x6843f24bcf8fea 0x22de4598a05116e))) (q (q (w 0x219a20ec41d0de1 0x22de0be8877116e 0x300e437849f10b1 0x21b443788bf10d1) (w 0x359a45fc86b10ce 0x35bc3da4c0798d6 0x305e6b787ae9827 0x304c60b8d6f01c9)) (q (w 0x22fc0d688a90eaa 0x96c3fa817d008a 0x2a641b948bf86c6 0x2774291851f09de) (w 0x179444988ba89df 0x22fc1b048bb90de 0x304e6b68840917f 0x5f460981ad1bcd))))) (q (q (q (q (w 0x96c02288bf0b5e 0x47c45e4c4f86c6 0x224c5418a1b1152 0x21bc3e488410bca) (w 0x22f6435886710da 0xacc232c46508a1 0x259407582ed13ee 0x22f40d68b590b5e)) (q (w 0x16bc627836702fa 0x22f60228197117e 0x22ee43588bb10d9 0x28430481210c0d) (w 0x1d843ac8675113a 0x1fd2050c41116ba 0x4ec0304121917a 0x1c040b9809f0102))) (q (q (w 0x1d542f488c30cea 0x10442e580a10ec2 0x2b0c1b14061810a 0xbac07582530652) (w 0xd8449482ad05da 0xdd452940a18242 0x22fc5e28caa8243 0x306408782ef055a)) (q (w 0x4ba0b9c1970142 0x1140748c1302fa 0x2c3c06787f50976 0x784002802d0042) (w 0x43c177825b03e6 0x21ac4428c12819f 0x69c0d587f50192 0x16c4067836702fa)))) (q (q (q (w 0x27d415681730b5e 0x65c0508c19020e 0x2f240f989988143 0x33e44a88b68193) (w 0x3022074c1a509dd 0x6ac3e5896319ca 0x10720b9c7e51042 0x107c3cd4197882e)) (q (w 0x69406744178962 0x1076050881c819f 0x372425881a70e5d 0x2e2442d85130a22) (w 0x22a43c0872902fa 0x36b406444b1883a 0x17bc08f86088977 0x1eac3e385e513f2))) (q (q (w 0x5f412d8c7312d6 0x230c2a387e106c2 0x17be45487730d2e 0x17bc3f2834102e5) (w 0x199c25881ab035a 0x107405086971186 0x286432836310c2 0x2c0a0b9c1b919e5)) (q (w 0xd8412d85cb082e 0x105e45487730a8e 0x12ac20eca5d0ea5 0x179418883090966) (w 0x105c45d87c907f2 0x22a44b585470f02 0x6840ce8c73019e 0x21840508363034a))))))) (q (q (q (q (q (q (w 0x67420b886e819f 0x22a43aa81a50342 0x33c1b188771102 0x292a050c8630142) (w 0x16b443485e51712 0x9a46b340cf808a 0x6fc48e83608613 0x2d646f580eb05de)) (q (w 0x16cc0be80cf035a 0x1eda067c7f50142 0x21bc0d680950612 0x33c42587ff008a) (w 0x218405085b302fa 0x296a067c0a10b6a 0x4fc1904309827e 0xd8a1fcc3410623))) (q (q (w 0x22146b740cf819e 0x6940d0886b0f5a 0x1fd402280cf02fa 0x25449040cf86c6) (w 0x33c2da80a0882f 0x11443740a190c6 0x26346ba40cf8ffe 0x5e2255c0a11686)) (q (w 0x12c617680eb173a 0x12c2259c0eb1505 0x19944c085dd0532 0x234c50185e50a4e) (w 0x1fd4022886710d2 0x149c60340cf819e 0x280c4c085e50bba 0xa641b0825b182e)))) (q (q (q (w 0x6b43fa898d143a 0x1eda258c17d019e 0x12c441487ed12da 0x199406781a5035a) (w 0x16940be87f511a6 0x218c1b184ab0142 0x28449a80a10b4e 0x33e4dc814a8143)) (q (w 0x2a255cc150971 0x218a258c1b11522 0x37aa25cc85d166e 0x151c03045ef82fa) (w 0x1eec3f987d50f3e 0x17bc3fd87fd0ff2 0x12c414981a503c6 0x43c089811112ea))) (q (q (w 0x5f412d8a3f01d6 0x295425585af16ee 0x1861b183610142 0x30545d081610a29) (w 0x6f460f8363065a 0x284030898d0bf2 0xba40758ac280c3 0x307c624832d12ce)) (q (w 0x284030827b04f2 0x1842d8836306c2 0x35a2030c061126a 0x207c4348299027e) (w 0x2b940d68a1d0fc6 0x11406484bb0372 0x32603083630fea 0x13b424583fd0a39))))) (q (q (q (q (w 0xba64d085fb08d2 0x18b428c8ad91215 0xd82258c5b905d2 0x6b460940c98192) (w 0x1fd4022825b0976 0x3242d7836102fa 0x2872064c36300c2 0x2efc5c944bb948e)) (q (w 0x5cc0de836104ae 0x18406480a1178a 0x17be13f83608a2b 0x145233aca6d06fd) (w 0x21aa064c0c90b62 0x145643f8855093e 0x14ea380c5e90eb9 0x110c1ba85e113ae))) (q (q (w 0x2e0a397c48f0926 0x2e2c3fa4753821e 0x1fd42d48cae8f77 0x1f923eac1a502fa) (w 0x19943ea47f393f2 0x298c5af88d301d6 0x18406480a10fea 0x32449a83630f76)) (q (w 0x1842d684aa80c3 0x36fc12640a18142 0x1a5c332891f02ee 0x1fd45ac820b11a6) (w 0x1f9c18487b08193 0x16cc40e80c9108a 0x6940be80610b5a 0xd8c05087bb035a)))) (q (q (q (w 0xd94169862e8143 0x282064c4f50a42 0x1842d380610b6a 0x2861598c4c80c3) (w 0x2f6a169c18f1369 0xcaa184c1170196 0x392255c2eb04a6 0x1e62072c547133e)) (q (w 0xc3c4f947bb881a 0x2a403481b28fab 0x354c12841b3815a 0x110c39d47f98496) (w 0x225a39dc52706ea 0x328464d8797163a 0x275c2ef47fd93d2 0x35da3ffc9530bca))) (q (q (w 0xcb244ac32f0432 0x25452c48b7984e 0x22f657585ca9177 0x213245fc191105d) (w 0x8c44c4491d891e 0x1bcc56e865d112e 0x286c186830708c2 0x217445487551272)) (q (w 0x31944f484130832 0x21746b889529243 0x21343a9849306ea 0x1cf44908497093e) (w 0x1d4e030882f0f22 0x20aa490c191168d 0x64441949538322 0x1d4c03088be92cf)))))) (q (q (q (q (q (w 0x364420d80968ea7 0x196c32a86f30cde 0x218204bc01301f2 0xc4a337c8630ea6) (w 0x11dc0b547538a96 0x25b6110832e88ef 0x22ec4bac5a9107d 0x25b442f8b0d0fea)) (q (w 0x22ee426885d0cde 0x3ac397897b1379 0x16a442e883f1506 0x25b442f85270e5f) (w 0x1d9c39e80090cde 0x22ee45d885d0f22 0x21943f08b891abd 0x19bc45d8c5c92db))) (q (q (w 0xc342a687fc9177 0x17944f38b150c0e 0x22a436f8791113a 0x267e159832c8ffb) (w 0x26f245dc8bb116d 0xc3468b49b596fe 0x149c4d485709373 0x217c3a484df0416)) (q (w 0x21942d28a0313d2 0x127c40e885d0ffa 0x184417884d18ba 0x22ee45d87fd8cde) (w 0x1e443b3873d0e5d 0x1fd42d2885f0a4e 0x26f2397c85d0cde 0x19bc0888a270b52)))) (q (q (q (w 0x16ac337472f8e5e 0x22ec4ebc72f1353 0x22de58688b69177 0xe9e1d383ab0265) (w 0x25b21d5cb7b1055 0xc5c285882f028e 0x1cbc3fe88bb00c2 0x344622472f9352)) (q (w 0x1bf41df857492db 0x25c32a897f012a 0x5dc27180ff01f2 0x1f8442685271492) (w 0x234c332885d10be 0x22cc1e98a030e92 0x16a44da409793d2 0xc1c04b84e3949e))) (q (q (w 0x27a426f899d061a 0x4e40218149105e 0x22ec33780610016 0x25b433785a50e5e) (w 0x138c42640979176 0x127c33788bb0272 0x34c48e44e3812e 0x125c45d84e30196)) (q (w 0x275c3fe8097093e 0x111204bc061117e 0x25c43140cb8892 0x138e31a88f0888b) (w 0x322284c509107d 0x6243e140c9834a 0x1cbe4d880628dfb 0x197a271c94f09c5))))) (q (q (q (q (w 0x21943d5826918ae 0x218442f881d0fc2 0x1c22889d28cbf 0x44c284838b8716) (w 0x315c12f47fd929a 0x217c3fa881d0f56 0x207462b84e284bf 0xc3c37144e384ce)) (q (w 0x1b6440e48bb8a8e 0x23740d281ad04be 0x138e271882e84bf 0x18b236cc6351175) (w 0x197a45dc8dd1216 0x237412f852109e6 0x197e43287f510c2 0x23c646e890b0a39))) (q (q (w 0x20bc187857d0eb5 0x29bc174862c923b 0x26fc4858cdd0b6e 0x23744a685090222) (w 0xc3c0be875a85d3 0x18bc3e389170af6 0xabc24784c1096e 0x16dc3fa82ed144e)) (q (w 0x4444df890b10ba 0x1d6e43188dd0a12 0x11364df844d1375 0x2184174875b105d) (w 0x11342128a19129a 0x2c08889bf1216 0x25343fe88dd0a12 0xdd42218a1285d3)))) (q (q (q (w 0x22745128b3b0c0e 0x1e043c3888d0ec6 0x1d6e2a385270c6a 0x1e1e08880d505d9) (w 0x1fd44b4825f1239 0x1f1c2db817d10ba 0x1094290851d0982 0x23742848111089a)) (q (w 0x245e430894d10ca 0xa6432f89fb09c5 0x1fd4176896903f2 0x218442e85b707fe) (w 0x146426083e909e6 0x217c48b8787092a 0x142446e844d084a 0xba4683894d0222))) (q (q (w 0x25343fe800b0222 0x218c25f8ac683f3 0x26fc226837103f2 0xba4284800b0222) (w 0x7e64a687fd11ba 0x7e4174c5af0a11 0xffe3ad8a8a83f3 0xffa226c4431675)) (q (w 0x268445d43ff8bca 0x33740d281af14de 0x14840be87d5105e 0x12dc25e87c7029e) (w 0x218442e84970982 0x253428485b70fea 0x12c20d7c86311ba 0x125646e85b714de)))))))))) (q (q (q (q (q (w 0x1f1c0878a4d1375 0x125441788870db2 0x100c2178425029e 0x6bc483851d02fa) (w 0x14242db886110ba 0x6be43188dd129a 0x6ba24ac4bd15b1 0x253428484951216)) (q (w 0x16c19741af91ba 0x226417744b180b2 0x97c25884010912 0x1fd40be87d5105e) (w 0x53c1e185b70a42 0x130425b89d10f8e 0x25343fe88dd092e 0x2184284885d03f2))) (q (q (w 0x7e60d7886510c6 0xff42f2844d0915 0x17143aa87630a12 0x237431a851d0806) (w 0x25340fc857d0a8e 0x6bc432885d10c6 0xffa0fcc85f10c2 0x6bc0fc886509be)) (q (w 0x218442e894d10c6 0x53c47841af90be 0x122a0fcc8dd0d72 0x11cc2348a1907fa) (w 0x12fc50b81f9158e 0x25342848495035e 0x6be28485af11ba 0x6ba0fcc3ad0881)))) (q (q (q (w 0xe420d7c5090b52 0x16cc0d7425f8752 0x113618788d0835f 0x20ba0d7c1af0a11) (w 0x6ac41744b1835a 0x6be0d78808896f 0x1fd225ec5a90a11 0x1de459484e38b6e)) (q (w 0x15f42f285091146 0x217429388610a8e 0x237425e85b319be 0x197e42f88630a12) (w 0x227429b8adf00c5 0x1d543ac888d0ec6 0x21742a385270b8a 0x10b443085b30afa))) (q (q (w 0x18d442f865f0806 0x17940d7850911ba 0x197e43282e910c6 0xc0c17e84b70f8d) (w 0x185225bc1af11ba 0x237425f85091476 0x1abc39c46d9929a 0x149c234848b06ea)) (q (w 0x15f436c885d0c2a 0x100c432863510be 0x253425f814f10c2 0x26cc174850911ba) (w 0x237432f84bf1432 0x138a174c509129a 0x1dcc44685370392 0x16a4430899b0a8e))))) (q (q (q (w 0x12dc2d9885d0a4e 0x142428e8521092e 0x218c42f88dd035e 0x12de4a688dd1432) (w 0xff431684690915 0x12dc212814f13a2 0x23741748509129a 0x12c2174c5090b5e)) (q (w 0xffc42e43fd84ce 0x217c25e88610b66 0x242c432886309be 0xba44a68509092a) (w 0xffe28485af11ba 0x18521c1c3831215 0xff470a4425985a 0x6bc46e81c9049e))) (q (q (w 0x1abc29c43fd90c2 0xff403d840106ea 0x1e041ee891f111a 0x72430f83730f12) (w 0x1fd42be85e308e6 0x16dc430861510ba 0x18d442f85a90b66 0x148c0d7850909be)) (q (w 0x21941ff894d097e 0x16bc46e82e91216 0x12fc2848ad90a12 0x6be4a688dd07fe) (w 0x12fc0d78b55029d 0xba44a6850907fe 0x1af91ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(19,12282093703),(28,7969754636150751019153),(32,435805674616520401644369838214),(34,7121267441558950232111),(43,918845935957803149),(47,111612980969628),(48,1116998822741934174),(49,1666395640982986802),(53,616559730283776518244101374091),(59,75264192429558412059443353),(60,106114953126033),(64,100949106390483070995275783),(75,614087779472288341232139903070),(80,118210050842771),(88,279803768429039432424491483185),(97,127242468005662085500534803),(98,65289816489413132611166344),(99,134700644655253),(100,1139539363686260893),(101,3210107309380807507974),(102,12550594707),(103,69519986919890859850948746),(107,14905478146905801613352),(114,500937519657846347408922769385158903341104),(116,1013428677844148381),(130,118477903405421912725274630),(131,102816619372691),(138,7969961829223346929810),(142,28411527860067136100843534),(144,118761684787223),(155,557138305871506982509401473158),(162,2139948428184489377798),(163,86322065752122),(166,12483526811),(167,123709286916303),(175,112443752373287389384572978),(178,66498483964537087903039633),(185,102266863739049),(202,3579091724402713559069),(203,1824019977129828369),(204,11806461196059701379097),(215,95),(217,4543774792309250173201555955736712),(218,222104838832168),(225,31131758528153741401669642),(226,13208413748962376736809),(250,126455515504777),(252,9187559527530716823696),(286,138554573168781),(303,1049465170840576134),(305,13577348635934796931113),(314,33851841631294956146851856),(330,1080969475564880016),(331,1053968769527603264),(333,316950432457173936011221524522),(337,2029376059480614297610),(348,5903665253400680947805),(361,12987016787982040104977),(388,7896048732895475589254),(392,1414163272303001629),(393,36269877760486248263516184),(394,36270136028414079079350296),(402,623997044287575758625586995374),(414,8302030247448095752349),(422,37478951172067865624117276),(437,36271058496239748084465688),(449,9335065932723656450247),(451,1121523315238314134),(452,5111781310923741751129993231663160),(453,118211392749703),(454,1040450275608019079),(455,977398780709625990),(463,162181455118376),(467,905332936777318548),(469,8486466157489234174016),(470,16711819465),(471,9187491977930661314694),(472,128657693171867),(477,119310837670039),(491,203426094538802),(497,139104060317896),(506,846851936088311591789258203212),(508,1414199006430904349),(523,1950102072582332454),(526,4237642504136466491769222900821201007961079848),(530,76171514195260714602135752),(533,116562259992721),(536,132506252378321),(537,123709286916241),(539,1139543211977154769),(546,74961887142613322904117342),(550,96718530190178666863132697),(561,626472924550591456755938697361),(562,8855450581309045489808),(571,9039895505144227512460),(579,188022327394323),(597,842273747579052207),(601,680113917779107872),(602,11585037196439035723823),(604,13577920662914649129008),(605,1035928531555983534),(610,119311441690777),(614,136903761952921),(618,136905372786904),(619,1117015867454570701),(621,9150688561780017922200),(622,1117027412192166038),(625,1695790),(627,1837521980522823709),(631,1013428677843878045),(635,139103053611165),(639,1925166),(640,34155733486838173420224534),(641,1121528813467697312),(642,10551929466763308433433),(643,15090724729618744590346),(647,8855401009271242760281),(650,9150666047630171045977),(651,576509136654090295),(672,1035937327380496551),(681,62476251402708055010567876863376916520),(684,297139463225581012236298698758),(700,1062978719843696715),(710,33853944816841031007174696),(721,1080969473349263407),(737,2596448044912654372142095438118944),(742,2951834874649145196561),(746,14832787611),(759,12953444497),(760,1013427024885424268),(764,139104865886381),(766,14020606428656486285372),(769,2596457950850820294415752003813408),(779,136904768684149),(786,14020088508102268911676),(788,8855486591412219510928),(795,28455207006),(806,120897341779946266543521856),(807,213856219643910),(808,12953428139),(809,216055242899462),(810,218254266155014),(811,213308745809960),(812,222652312666118),(813,224851335921670),(814,224853617901608),(816,3449143),(817,7626810007715084128178996790558776),(818,3514655),(819,3547451),(820,113643749973274491781316633),(822,147885521977350),(823,74962256289190917616443486),(824,3481873),(825,3514641),(826,25994783138088232987738118),(827,216057524879400),(829,4722789847075960176654),(830,3449113),(831,3514649),(832,28411490944058791521599502),(833,3416349),(834,123709823328401),(835,3383583),(839,136905573982361),(840,5755960663430689718286),(841,218256548134952),(842,220455571390504),(843,28992077918),(844,7504798598752546588746912274677800),(845,3187015),(846,229255959691314),(847,3186983),(849,1139544862251368625),(850,3186987),(853,164382626119752),(854,3383599),(855,16711876713),(856,16624574910307145563291670),(857,1364642366287429646),(859,316946806048744545341571121166),(860,139104932790485),(862,3186995),(865,3350835),(866,38690090808156164995727385),(867,136904768757975),(870,3547447),(871,11437823592292419944470),(872,11806479192865622065184),(873,1914056233065988110),(874,12953321521),(875,4722789854223926747162),(878,1139547059328016539),(880,3088705),(881,316946806048744554688024018976),(882,316941062212147251711582584846),(883,3547457),(884,3219787),(885,3099395317538511470598),(886,218258695880776),(887,3285329),(888,222656742391880),(889,224306009833544),(890,3318099),(891,76171514195261812234371216),(893,11806479192865622130736),(894,927825091357057057),(896,36574323054390371930439724),(898,3481935),(899,3514703),(901,29017319088589939268976656),(902,1288077325875019802),(904,3187027),(906,1824024375511933004),(908,8855504605810728960144),(909,3449175),(910,3514711),(912,9298280541413661106343),(913,4575211411229903487004),(915,309521584107542002496432750657),(917,299616552193190518950048956448),(919,916151798998420677817390448690),(920,777520038636113978410867761199),(922,96718788228419618752167965),(925,7785422279210133422183),(926,3449191),(927,3481959),(932,3416427),(933,17833685210871661313736710),(937,2434168958625181997713866424156184),(939,75263601827462591728287792),(942,36573880323514957748928556),(943,13577312604388663763017),(946,9150639008432972570679),(947,3449203),(952,1053937981860438171),(954,12987084341976047943712),(955,139104932954321),(958,842270998330048658),(959,53330676514872),(961,563016480183779388),(962,4612194984015461744688),(965,36573289955642605348159528),(966,1135044011469734057),(967,4722929496601989464156),(968,28186771550),(969,136903627759817),(970,4722789854223926706202),(971,1842040971433844776),(972,12322888959833724805134),(989,100949475365906288218857486),(1002,299615645461891771488432029721),(1015,819750799357165583),(1017,708171221461708928260222746646),(1020,91281500304216125042147366),(1023,61484056360821860128728594972676866118),(1027,117659959230487),(1067,16174817326),(1090,8264925050529462878257),(1091,864786795631353905),(1092,100949475365906288218857546),(1093,1360113478899417105),(1095,316941062212165266110092066830),(1096,2941231),(1097,9150621011627119288416),(1098,842273746907775115),(1099,4722789856972772868128),(1100,1035934028845604998),(1101,783720353071489158),(1102,3449209),(1103,17531416866987303042629638),(1104,1585320401054597185),(1105,13872496542763753201752),(1106,139104395731117),(1107,72846267003352858871840936),(1108,27717009502),(1109,1040450275608158358),(1110,4722789853673566847002),(1111,4722911482202540408888),(1112,15053052124237174284313),(1113,4722803383716452892704),(1114,13872496542763753201720),(1115,842273747377537158),(1116,4722848424660931493926),(1118,2596428235151942711924782415609888),(1119,12885696545),(1120,38690090848697360352673840),(1121,3547423),(1122,37480722275694266527842348),(1123,37480722275684918531293224),(1124,11142297321521979711530),(1125,100617059221639),(1126,76171514195260712253055156),(1127,12550750235),(1128,11806425149669892284448),(1129,28723642462),(1130,19646963250823611354791942),(1131,8855139778499468304443),(1132,96719821529817821747806240),(1133,12282380311),(1135,11142315338119512449038),(1136,123158188392481),(1137,911162559004888571988586995760),(1138,8356652372349728772538716756770848),(1139,113812808974422),(1140,11437526296992653131814),(1141,4464535439940503601184),(1142,12322888959833657655343),(1143,1288082823433101326),(1145,123709622419609),(1146,136904768675993),(1147,136904768757913),(1148,3514721),(1149,1085491219751575712),(1150,2914801762269296590870),(1151,3416379),(1152,2580767),(1153,15033958529),(1154,3099395317540793450536),(1155,1139534415280070816),(1156,1139534414675706009),(1157,139103322218696),(1158,3481903),(1159,1292563883072208918),(1160,4464503924086947323918),(1161,3247018808625516978190),(1162,2547999),(1164,134702725243050),(1165,7969808679346547925142),(1167,3547439),(1168,105563586043937),(1169,3416445),(1170,136905573671081),(1171,67707852753721205614714937),(1172,106114953126063),(1173,213310893555784),(1174,106115422896301),(1175,12550815883),(1176,12987052816778052313120),(1177,842269349062525062),(1178,16174817455),(1179,1414163272303042586),(1180,38690090848697360352739384),(1181,1139543211977187537),(1182,1139547611097473240),(1183,9298280537558256320614),(1184,2744607),(1185,1085491220019650705),(1186,138555109933185),(1187,136355549806721),(1188,1117015865105063990),(1189,15101075609),(1191,1134992872366907451),(1192,8486340029205837258813),(1193,927847082864787489),(1194,1053965465020031072),(1195,14020088509751603503133),(1196,1117019166458519654),(1197,28411527860064937077555214),(1198,783705505234690097),(1199,118211795427475),(1200,134702658117778),(1201,1035930179346415643),(1202,576512431497592846),(1203,1035933474257379361),(1205,3481969),(1207,96718788228417968880746513),(1208,126456051392551),(1209,12549775403),(1210,1974350),(1211,213858971246598),(1212,16624574905800796888285198),(1213,14564352146),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1216,3416435),(1217,11142315338119445266446),(1218,1053948427355119754),(1219,1666400589724663858),(1220,13577348635934797389872),(1221,1396148323836420118),(1222,16174817449),(1223,9150639005139001606187),(1224,13208332681418425950255),(1225,15975704609030874193934),(1226,136905372475561),(1227,96718788480624496352821280),(1228,8486340044054479618216),(1230,76472675234545006568734776),(1231,102816619380883),(1232,136355885293748),(1233,139102986346675),(1234,3481963),(1235,123708816728209),(1237,38689574254271261716135983),(1238,1080977169931051089),(1239,13208990271837423026246),(1240,1135020363916157006),(1242,8486470661086043586694),(1243,1080943079768596527),(1244,96718788480624495413166097),(1246,8486470663288824971398),(1248,13577366650333239574576),(1249,7084252354570109820987),(1250,118211594215559),(1251,995413729243398294),(1252,936862535503896711),(1253,134704738697416),(1254,134704738697353),(1255,1013423726149181585),(1256,123709622509772),(1258,136904298930380),(1260,129758144315562),(1261,916151800548483178192161341490),(1262,123709555318944),(1263,123709823721632),(1264,8855450584058294812829),(1265,8154384215269987958920),(1266,123155772473377),(1267,563016480183746616),(1268,4722803383716721393696),(1269,28411823044005510519111694),(1270,11806479192865420607517),(1271,38689094508320405579890717),(1272,13356005721448725102666),(1273,299615645461891771489036132384),(1274,12953297049),(1275,8486470663288825241750),(1276,10551960980964577091606),(1278,123705595469969),(1279,1135044011470151860),(1280,1035925232752582790),(1281,27918336094),(1282,38690238350587407785787421),(1283,15200693646216236204092),(1284,1139534414675976345),(1285,4722789852024635015190),(1286,1135041810701648007),(1287,1950088878576943126),(1288,8486475169637500305608),(1290,111225344855148633803726895),(1291,136905574064343),(1292,1121520017039089872),(1293,4464634545523806421080),(1294,1035928531555958952),(1295,12550750355),(1296,130307229155533),(1297,1067476821242183880),(1298,13208413754460270772294),(1299,14161469587),(1300,136904701575337),(1301,37783212016548400826384464),(1302,1121530463808970968),(1303,972895731106103367),(1304,1080992019110232231),(1305,61147003124512628533347499552801423432),(1306,891425031574052344718489616454),(1307,75264118786712700272099528),(1308,1396163716999209010),(1310,1288072926284955665),(1311,869297544702034070),(1312,96718234826095207838384153),(1313,12282380423),(1314,118209782145162),(1316,576512431497625622),(1317,38690238436166247341867100),(1320,1581105),(1323,203426093613138),(1325,576504185160417297),(1327,203421664575586),(1328,4612194984016132948048),(1330,1139547609688015048),(1331,16711876725),(1332,114857140314786375599358012),(1333,4612109392530448449568),(1335,1080970025589129360),(1336,37480832969660159670714408),(1337,114852675792886373922201692),(1338,118761685942470),(1339,132504104468625),(1340,972895730301067417),(1341,12322848430735546228806),(1342,1012735900909727103666564030482),(1343,1378133375638200343),(1344,1135044010865778838),(1345,576504186167099414),(1346,118761685434439),(1347,1630361895557636173),(1348,36271648864101102147436584),(1349,14020088512500718198876),(1350,15200693613226860347424),(1351,102815746990219),(1352,129205166907531),(1353,1085491220019675289),(1354,8633918497494803005611),(1355,10552240223384739512342),(1356,14430118089),(1357,127008090284233),(1358,128646820257835),(1359,32038452888361113923944458),(1360,4722803383716721328160),(1361,34155991763780352463994912),(1362,1121515066954801321),(1363,136903762043084),(1364,96718529974000387191210001),(1365,136905372664009),(1366,623997044287575755326783643816),(1367,139103993299117),(1368,96718788498638895130804256),(1369,9187518998982964994201),(1370,968374537145409671),(1371,139104932921525),(1372,162179173138438),(1373,139104932823221),(1374,102816552485034),(1375,576524530555273298),(1376,968382781602865235),(1378,136905372663977),(1379,76171514195260714266558664),(1380,8892393620597372199057),(1381,10551960978765352484889),(1382,15101075601),(1383,1612347497450889286),(1384,112443752373287389384835154),(1385,8486466127797655748697),(1386,139103993299149),(1387,1139539913442230472),(1389,1008927826257715356),(1390,1842034374364004401),(1392,1288077325875019790),(1393,111230362982079011971014764),(1394,12953297041),(1395,8302012228651271651488),(1396,10551929455767185498137),(1398,13355924648406880313355),(1399,139102986543307),(1400,139104395952333),(1401,1080994218402029740),(1402,106115422855322),(1403,139104932790453),(1404,139104932995265),(1405,1139547610023592096),(1406,28411823044005510519136270),(1407,4722789854223926640666),(1408,1121520016837714127),(1410,138554908549300),(1411,138555177107636),(1412,972895730904776839),(1413,32038674276311596202786826),(1415,1013428126947156118),(1416,1116992771535577142),(1417,224854087524358),(1418,11806479223652350337056),(1419,1747432393037717551),(1420,123709890822301),(1421,96718788228419618550841369),(1422,1819489987075645487),(1423,129205167055002),(1424,113643749955257344492838937),(1425,1013430876330262673),(1426,7464506133608252709602844006023184),(1427,134702389682322),(1429,98416425255046),(1430,114852675792886373519163437),(1431,18438037404183536125165574),(1432,127005875363990),(1433,1396148323836420134),(1434,8634085135073625366571),(1436,1139544861177446556),(1438,8855274904080005603375),(1439,4722789847626051567654),(1440,1139543209024053425),(1441,16174817453),(1442,128107534688406),(1444,11142189231282564939793),(1445,130304208887976),(1446,8486511180284925698087),(1447,139102986543277),(1448,9335174021313870815392),(1449,15704318051),(1451,1035947225669755014),(1452,113259361722383),(1453,1053939631262097546),(1454,111225898279992691517685777),(1456,12322934001327489499150),(1457,927843788289327131),(1458,1080966175620202523),(1459,871548477895258300936769241117),(1460,6774919088359350094984720541106190),(1461,7600923311624432263215),(1462,4612109392530448465962),(1463,927847080649941007),(1464,164378196393990),(1465,17531121683048928624328710),(1466,6899902037667010003090),(1468,139104865845428),(1470,127558852591782),(1472,10552186180188405760022),(1473,136349643186265),(1474,8634085101539662078048),(1475,12987016787981905813536),(1476,138553498763357),(1478,139104597450929),(1479,9298172441827256565916),(1480,1035927977034801206),(1481,1139544862251368620),(1482,123709823385689),(1483,1121530463741853863),(1484,9298280541413661114535),(1485,111225640025577860217970735),(1487,136903627784393),(1489,9187564045973885362352),(1490,1085491220020134100),(1491,139104597450987),(1492,69521204589671502350762184),(1493,13355929156955920621615),(1494,2089320948200596116642836349575182),(1495,1121524415823773900),(1496,128106997809320),(1497,9150548933144977547322),(1498,9150404799260976144438),(1499,1117015867252736089),(1500,132504104591520),(1501,594281947880267333963476230187),(1502,1080981022584717456),(1503,134702456807590),(1504,9187451444436852465814),(1505,8597218685024632193230),(1506,12953444525),(1507,16443400338),(1508,102266863780006),(1509,1062978718367301770),(1510,76473561182725834091962540),(1511,132504104468526),(1512,1085491218744606873),(1513,1085491219280551951),(1514,1080994218401956011),(1515,103371643502711450154688534),(1516,1044958273214808153),(1518,111230510033570062058258480),(1519,132504104632497),(1520,8302025744398761451680),(1521,1013428127618662560),(1522,927841582420713487),(1523,23575750664013640577925126),(1524,1612347497450889254),(1525,13208337187767973437478),(1526,10201727009),(1527,9298194954321929101383),(1528,9187577558970112794791),(1529,9298276032309361516649),(1530,100949475365900790123339790),(1531,127006076756137),(1532,14462490573459618586630),(1533,837770148085899433),(1534,8265069165717538734161),(1535,1121523862846480534),(1536,1581089),(1537,9298167937122211668057),(1538,9150639029324163661929),(1541,10470252679),(1542,8265136729060617158800),(1543,70729835225347756234227850),(1544,1612416766884765734),(1546,1053945129424298158),(1548,118209782366361),(1549,139104395952301),(1550,1892398),(1551,842273747646120104),(1552,138554908500148),(1553,1135039055613829232),(1554,594279228904297684617370583184),(1555,842273747645841542),(1556,12953444521),(1557,13208413754460539248710),(1559,7626800101776549144912080545464376),(1560,224852074258438),(1561,1841985993033531402),(1562,6899906541816393212043),(1563,7121285486199533084817),(1564,109413689245831),(1565,842273747176317063),(1566,1292566082364039194),(1567,111225787599529898527817745),(1568,9335169525961721282732),(1569,9298262511619103187123),(1571,102816619511955),(1573,16322417233370934451429382),(1574,118209782366355),(1577,102816082665619),(1578,8486430115490425069607),(1579,10469466139),(1580,10552240223384739512334),(1581,15435915363),(1582,1974318),(1583,123154966257689),(1584,8633913996085943459883),(1585,4464548966684787605536),(1586,4464548966684519170080),(1587,1504246261309030414),(1588,963872585039691799),(1590,8633724777281158995983),(1591,9150620988537844391975),(1593,233104854622302),(1595,1396163716999208998),(1596,6125438744705404038538038238920710),(1597,10551960980966120595481),(1598,96718788444595699669393440),(1599,11437247068317056942099),(1600,1819518574713471015),(1601,1008919572671488015),(1603,1008889885857685537),(1604,222654258888719),(1606,1013431426757140633),(1607,1035911484024561697),(1608,106114617442449),(1609,972895731106341011),(1610,106114483224721),(1613,1824026575072108616),(1616,1837537373954220104),(1617,100616455266439),(1618,127005875183751),(1619,6125540256393235927987932551790632),(1620,10847144907794660253719),(1622,1914089222441812010),(1624,309521583996843517607345029160),(1625,69521020050158875686846614),(1626,136905574195431),(1627,136905574064281),(1628,1013428677307007121),(1629,1013428674152865937),(1632,1013428677642551441),(1633,213858702778378),(1634,1013429227197423769),(1635,16712106089),(1636,37783101250491923128770592),(1637,891425031574052344718489354278),(1638,11437526291494759424041),(1639,767614100285683728870908674075),(1640,136189122091238943172161781766),(1641,2176950012070290743302),(1642,9187491980133442781341),(1643,1121520016233332893),(1645,11142099159290017587238),(1646,1013430876330533009),(1648,1139534415280013472),(1652,9335174029561080225960),(1653,13429788193594314154028),(1654,4169387534761486311456),(1655,936862535235256395),(1656,492749472607348385689250130003689879191592),(1658,1010267275345448851108805279782),(1659,7261399777570449922909246547361830),(1660,673463562581079987266189926414),(1661,2398310943704054120463),(1662,102266863722662),(1663,1121520017038999712),(1664,12282282007),(1666,9150404801458388541468),(1669,11437823583498474553399),(1670,136345952133207),(1674,9664061455),(1676,14362787863),(1677,7600761188634916823101),(1678,108202661326189092844003375),(1679,14314966166514163875880),(1680,136903694819497),(1681,11142045110595588571147),(1682,4722789864667475001361),(1683,510089331044961625543394197526),(1685,16912490593),(1691,9298262516566905512115),(1692,1080987064529297504),(1693,7140022261010161706786314215211040),(1694,9187577550176570228888),(1695,10551960991960700026902),(1698,3099395317539249807366),(1699,1288129554824822810),(1700,1080943082922696719),(1701,38689426680315922522431502),(1702,38689795628729638756933664),(1703,9039746869315570581650),(1707,9298239962829606625341),(1708,85772310036623),(1709,200662080110598),(1710,102815746982026),(1713,510087516992149416944947429398),(1714,15975704552955713871886),(1721,91276150149420264703877134),(1724,37782510950181813489213480),(1725,134702188298408),(1726,74054676251068184176828552),(1727,9187528003982458257580),(1730,1121528812796190873),(1731,98967926169768),(1732,36574175430877293685628960),(1733,108202698242195238399959087),(1734,8855491110951476633678),(1735,9150512902143969075257),(1737,13208350699117684908079),(1739,16107184225),(1740,16913268865),(1742,8633945489401927565418),(1746,1139544862251368629),(1747,138554572284001),(1749,8855491099955487432747),(1750,1080963428250927248),(1752,927843781712404495),(1754,12953264273),(1755,8633918500243380732072),(1756,8855364976073895190575),(1761,106115355828393),(1765,11142887295272188502030),(1766,11142887365091176865806),(1767,138555176657065),(1769,105563317608481),(1770,16174817425),(1772,10201260055),(1775,8855473044873370263623),(1777,131947905556559),(1780,9298275989428407902297),(1783,9298212957725321977899),(1786,9298122867041077305433),(1788,13824811023),(1789,106114214764689),(1790,76171514195260712051695766),(1791,5111783786802234149630074586194070),(1792,10552465403365302730774),(1793,83572548182049),(1794,9298240005716868702286),(1795,54407565547911714012545164),(1796,106114483200145),(1798,12953395345),(1801,12953428113),(1808,623997044287575755326783602856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500257,get4 s2500257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204443981c911d1 0xff60e281b485d3 0x122a174c2e90ff5 0x6bc45443a5874a) (w 0x190431c888087ff 0x12c62fe885e892b 0x12de31c863b10fd 0x12f60c681830f39)) (q (w 0x6bc4b280850f55 0x2143db4509907e 0x380c62f87c88bfb 0x197e4a988408c6b) (w 0x1b6643481911069 0x1f8239ccc871061 0x5fc3e047598306 0x6243dc475b8fb6))) (q (q (w 0x180e0d786028ec7 0x19ee0d781c90cf5 0x335a3bcc8bf10b5 0x12544414787834a) (w 0x1d8e0c187628f13 0x20fa3fdcb8510d5 0x6a429147fd9bc6 0x6343d3488d8872)) (q (w 0x191441748a99056 0x60c3f148bb90c6 0x5d246ec9211062 0x2b6a478c1af121e) (w 0x99c1ac490f86da 0x21243208846922f 0x218c3208860923b 0x210432188489243)))) (q (q (q (w 0x263c3218868929b 0x254e18b87f50416 0x218c4b4c64310b5 0x266e0d08c9092db) (w 0x1d6a46bc8d7106d 0x346c425475b8ec6 0x1fb40c1883a8ec7 0x12de25b87889353)) (q (w 0x1e263ee817f0f85 0x26ce432863f105d 0x26ee3d781c90f41 0x2dbc419867b1005) (w 0x4566498114937f 0x28ba086c10d0719 0x1cc111438d8886 0x18f442549d380d2))) (q (q (w 0x36342b849d79082 0x21ba4fdc84b108a 0x11b45084a138ff6 0x2d641264a2f88ce) (w 0x21cc0e488109477 0x369c69c886e948f 0x293e0c8886c949b 0xcaa529c6a306c1)) (q (w 0x28bc5d4477d8efa 0x26c44244a2f9422 0x5d60d7817494ab 0x12020bcc1af02f1) (w 0x6bc2884481835e 0x5de0d781768a23 0x144a0bdc1af02f5 0x6bc2424513835e))))) (q (q (q (q (w 0x120e0d78482890b 0xfda472c1af11c9 0x6bc1fd43f7835e 0x223e0d7888e87f7) (w 0x2592359c1af0d65 0x6bc4ad4965835e 0x1b960d786e492b7 0x27a24f5c1af13d5)) (q (w 0x6bc4f349e9835e 0x27e60d789f893cf 0x22ba505c1af1415 0x6bc39348af835e) (w 0x1a5e0d786968e4f 0x280a3c8c1af0f21 0x6bc4694a03835e 0x18de0d7863691a7))) (q (q (w 0x22b252cc1af14f9 0x6bc52448ad835e 0x2060d780809493 0x2da252ec1af14f5) (w 0x6bc5354a63835e 0x22ce0d788b294d7 0x2982536c1af16d9 0x6bc45c4a61835e)) (q (w 0x29ee0d78abe9173 0x27ba395c1af0e55 0x6bc55049ef835e 0x286e0d78a1a94fb) (w 0x1e3a550c1af1595 0x6bc62c478f835e 0x1e0e0d78782957f 0x31ea3cac1af0f29)))) (q (q (q (w 0x6bc4754ac3835e 0x2b2e0d78c6491d7 0x31ca56cc1af18c5 0x6bc4d54adb835e) (w 0x1e160d787849357 0x225a56fc1af1991 0x6bc14d4897835e 0x2bae0d78b3e8537)) (q (w 0x2eb2581c1af1a95 0x6bc6934b0d835e 0x2bfe0d78afe9653 0x65259bc1af1a49) (w 0x6bc6c44195835e 0x2bf60d78afc9677 0x1b5a59fc1af19d9 0x6bc08e46d7835e))) (q (q (w 0x1160d78044823b 0x24e21c4c1af0711 0x6bc5254939835e 0x1a060d786809497) (w 0x2f5a348c1af0d21 0x6bc54b4b47835e 0x2d560d78b80952f 0x34ea5afc1af16cd)) (q (w 0x6bc6b14b67835e 0x2db60d78e0096d3 0x182502c1af1409 0x6bc45e4061835e) (w 0x25e0d78096917b 0x3532337c1af0cdd 0x6bc2e14b77835e 0x23060d788c08b87)))))) (q (q (q (q (q (w 0xb4a5bdc1af1a7d 0x6bc3f942d3835e 0x26760d7899c8fe7 0x256a0d7c1af0889) (w 0x2dfe04184458392 0x30e25c0c71d0909 0x61c3d2402d805a 0x2e2e1678998970b)) (q (w 0x2e7626a8615143a 0x21325d0c9d50c31 0x24d45ce4bad8f32 0x2d1c4ba4b9d931a) (w 0x20245ce84970b4e 0x1a2c47f871b126e 0x2ba41a080f30d12 0x2be43f088650f8e))) (q (q (w 0x5f40d281ab18ae 0x16a45174937903a 0x18542ad8469174a 0x2e9625f8aab0c32) (w 0x2b0a5cec4bf1739 0xd045ce8809187a 0x21343e3881d027e 0x69449b87e110ca)) (q (w 0x28da49bcaf90356 0x28de25f8aab174a 0x28dc26ac4bf09a9 0x33408b4a378b52) (w 0x307c17682eb1876 0x2462561cb43132a 0x174c30985a50446 0x2d0c4ca81bd06c2)))) (q (q (q (w 0x2a5cec009126e 0x24be49b8b9d125e 0x6944978c0b0659 0x25c44ad492f926e) (w 0x6f41678cb51a2a 0x5f41b0825b125e 0x6ac5618807035a 0x24dc5a187f5146e)) (q (w 0x1acc126492f932a 0x24be49a892e8d67 0x219449bc63b10c1 0x2e760df8cca946f) (w 0x2e963d5808517e9 0x319a5ebc08502f1 0x12bc37941218242 0x9a460e4bdb8952))) (q (q (w 0x302663e8c1c980f 0x155c2e3856b0781 0x319c1fd840b080e 0x1a7c0e9800106f2) (w 0x197432b86ff0e8e 0x2434382824d0452 0x1a340f382c512d6 0x141447e888f0dca)) (q (w 0xde6133809501e6 0x1852203c0eb17ad 0x101c1774557977e 0x1adc3b081bf1186) (w 0x150a203c09516ba 0xe3e2af8a29071e 0x1d5428983d90b91 0x2c22209c4130e52))))) (q (q (q (q (w 0x25463345438226 0x1ade4a08c668ad7 0x5da372cb450acd 0x20c359488f827e) (w 0x115c05f86ea9613 0x2efe0f3824a968b 0x13c00c81e7165d 0x5dc127824d016e)) (q (w 0xb14461891f02f2 0x1c51389bc965f 0x82c368858e937b 0x2a260f88a888b1f) (w 0xd72609cbbf194d 0x305e373835f165e 0x3b409180b302e9 0xea451882ee8167))) (q (q (w 0x131c616c4930c32 0xbcc19983589873 0x80c1048659036a 0x93c12681c1038e) (w 0x1a5a61ec6e7123e 0x31260bd8c459186 0x1a5a627c3e513b1 0x4b40734c518dce)) (q (w 0x5ac0b48471059a 0x24197832d00aa 0x82c4564c598292 0x318e479852498bf) (w 0x222a632c34918f9 0x17c4ec488b84d2 0x25064a08bf498d7 0xe3a638c1870f81)))) (q (q (q (w 0x16bc1d8438f83b2 0x31ce28d83b18802 0x218263ac4f10c5d 0x21ea63dc82f0c92) (w 0x356c2c84c858a4e 0xf161ee83c4990f 0x2f5a645c24f0fe9 0x209235bc0850d6e)) (q (w 0x315c40e4c93854a 0x32664ea88ba992f 0x3d63e080f51005 0x240a64ccc991205) (w 0x26cc64c859918ea 0x32660c4850498eb 0x147a63acc7518f5 0x1ada64ec4f50346))) (q (q (w 0x2f0c3084c9f81e6 0x3382516ca2d194f 0x2ea422748fb91f6 0x2ea604a87f4889f) (w 0x22ea64fc377193d 0x31d463d8903127a 0xffc54648bb9366 0x26ce4868dcc9207)) (q (w 0x2592546c08302ed 0x22ec4b24c7580f6 0x32ae6228b5498f7 0xd6a657c1391491) (w 0x2a5c40e4c5198a2 0x17743b38790952f 0x32fe1ff8754997b 0x99c3714cc98b96))))))) (q (q (q (q (q (q (w 0x33660d683668dc7 0x337e485803b0189 0x1722670cd8f1055 0x25ac4714ce384e6) (w 0x212a471c6371206 0x22ec4694ce58c76 0x33b60c187dc99cf 0x280a679c2671205)) (q (w 0x6941b1469d8d3a 0x341e04a817a9a07 0x18da52dc18114b5 0x2c645494d098e0a) (w 0x42c0974a9397a2 0x234442a4037806e 0x2f4660b8696825f 0x343e0dc81bb0521))) (q (q (w 0x281a688c9a50c6d 0x281e2be863b07fe 0x144a06ac0d5056d 0x13444464d13883e) (w 0x1a1468ac90b111b 0x33ce3248cf29a2f 0x118a68dc40d0ee9 0x2bdc30a85f319be)) (q (w 0x17cc0a744638352 0x344a66fc51d0c5a 0x18aa5eec41f17ba 0x17d45c94d258af6) (w 0x24643154d278376 0x2a4e0cf8a929a53 0x30c2696c2d71995 0x34be0bb817901fa)))) (q (q (q (w 0x1dc619687710655 0x93c1288bbb1679 0x22ec46c882e9777 0x34c61e583be91b3) (w 0x12c009820712f9 0x199452481770646 0xc8e50188ff11a6 0x34ce24c849d0de5)) (q (w 0x5da69acaf91029 0x13a453e4d39988a 0x14641db44e98c7a 0x234a1dbc51b1216) (w 0x2e061bb851b9702 0x3c11682c912f9 0xd7c059812303da 0x1e3a007c179024a))) (q (q (w 0xd8c45d40b38bca 0x286425f8a2e8593 0x28be2ae86188f1f 0x96239ac1830e69) (w 0x42c1738b2b00b2 0x34ee0c187e89657 0x2922007c00f06b5 0x1fa445d88370306)) (q (w 0x1cf424b89ae9a7f 0xddc29387911702 0x350645d8a02935f 0x15d26a1c759105d) (w 0x60c41a45759a22 0xbf440b4d118fce 0x13445734d4b904e 0x350c46c4ae7885e))))) (q (q (q (q (w 0x2b9c65c48d9903a 0x353648f869695cf 0x354e0df8d51849e 0x20e43c18b2f13cd) (w 0x22ec34b8bd11076 0x96c48484df1a86 0x32e42698497139e 0x16dc3fa807b0d0a)) (q (w 0x16cc01a8b56939f 0xfa44e780a70802 0x32e434284c111e6 0xfa64a58ae7085e) (w 0x1a5a4e7c3d90b19 0x4041724a0f941e 0x22b615288ac95cf 0x1ed2597c2670495))) (q (q (w 0xfe26aac79b0606 0x7b40194d5b9202 0x4fc480817a8067 0xecc2b341ed87f2) (w 0xcd466981769203 0x230c07e82f305f2 0x1a5c4b28903112e 0x195a6afc34f1176)) (q (w 0x5c466183210666 0x282c4bb8d1e9ac3 0x199c3a58d611492 0x1d2e1a788bb0d2e) (w 0x1d2a4e7c22f139d 0xbe468fc08b0122 0xd741af8d5f066a 0xd3c45d83ff0dbe)))) (q (q (q (w 0x35864c2832e9abf 0xcba21fc9e1087d 0x67c2904d638296 0x3446ac4d6789ea) (w 0x132c2688ad681a3 0x134627a885a8997 0xfea45fcd43117e 0x20c4ad4ad7812a)) (q (w 0x12fc65b81169ab3 0x35ae0fd83609ad3 0x1fd46b6c04510b5 0x26c02c832e9adf) (w 0x2f141198c370137 0x9415681bd06c2 0x30dc44d809a9ae3 0x35c4614802506c2))) (q (q (w 0x16401288b68137 0x35c607589649137 0x149c65e4d7580f6 0x360620687849aef) (w 0x216a453c995114d 0x32bc1974d839b2e 0x363e5ac89649b13 0x28ea6c8c8bb1491)) (q (w 0x22ec5414a3b8b46 0xd9a6cdc83f1b2b 0x374c39c4d9f986e 0x5f431a8d9f0e73) (w 0x25564aa88669b3f 0x27026d0ca831081 0x99c41749c184ce 0x2f6428785450b96)))))) (q (q (q (q (q (w 0x2b1a287c8bb0eea 0xf741ef84d90c5e 0x10041e3836d06e2 0x20fc2d4850f0806) (w 0x23e431b896b1b2a 0x20fa1efc8bb11a6 0x22ec1ef85af1506 0x21841bc882e87bf)) (q (w 0x16cc3e3883f109a 0xb541ef852f0b4e 0x42c6cf88bb0bfe 0x309c01381130056) (w 0x21a21bcc85b01d6 0x217a1efc84f135e 0x15ec3178df514c2 0x137c5ec85450b8a))) (q (q (w 0xf7c2068b8716ee 0x234c4b588f9107e 0x16d4430885d0c6e 0x1fd42d885ab0b6e) (w 0x3ac45d8d9f06f2 0xde661381130216 0x1121efc92906c1 0x1fd4287c85b1b2e)) (q (w 0xf7c08581131586 0xde61568c2706f2 0x361c31781fb076d 0xede1978d610aee) (w 0xedc6e78af50379 0xd841b181a50296 0x7c15682b307be 0xede1bc8c270056)))) (q (q (q (w 0x2c644d381a319fd 0x24a43ad8a489253 0x16d414a832f0272 0x7ec5568d870aba) (w 0xedc45d810b01d6 0xab41bc8b07184e 0x177c05f86589587 0xc2c4c08049036a)) (q (w 0x29244b283450c3a 0x62444b89031a82 0x15f42c488350f9a 0x22ec65f4bd99176) (w 0x22ec5ec85c6997f 0xfbc2b9885e97b3 0x16dc12c8201107e 0x2ca4677857299ff))) (q (q (w 0x1fd41338245106a 0x35043a4896519fe 0x1d6a67fc4031176 0x33fc6b0c17d19ae) (w 0x33fe45d85c50806 0x2f6467f857d10bd 0xf8402b4bd9997e 0x2a411a822280af)) (q (w 0x1edc201832f19ff 0x1fd413380830b96 0x212c4d788769b2f 0x4e46cb85b70b6a) (w 0x21f40c48a4912ca 0x2f6442c87d31076 0x3ac14c8cbf10c2 0x42c013800d05ce))))) (q (q (q (q (w 0xedc45d802b003e 0x2c1c2a28c270226 0x26be56182ad06f2 0x1ae2483cb51120d) (w 0xf1a561c14f1602 0x2bbc4ea4b5189e2 0x2b0c2008b510a3a 0x2d3c5324ac38b72)) (q (w 0x157c2ae81bd1216 0x13c45a74b5196fa 0x292412a88ce969f 0x2bec307817d03fe) (w 0x2e4c31783e51442 0x2d3c0de8b4f09e2 0x85c6b148cf9176 0x159428e81bd09ea))) (q (q (w 0x186435c8373075a 0x2d4456188cf13aa 0x3ac15682b3135e 0xac00f802705ce) (w 0x233e61383b706f2 0x189c1e2821b13b1 0xeb42b2851d037a 0x185430c86b906e6)) (q (w 0x13c456a49af93aa 0x2d640bc49af935e 0x8f41f089d89443 0x2a40be8a20847b) (w 0xf6c62743e18a42 0x288458c875a87b7 0x8f41ed80a907c2 0x225c04a8762847b)))) (q (q (q (w 0x99c43043db97a2 0x1d6c59483db07c3 0x8f41008a3b1252 0x22ec34b891f1186) (w 0x2ab42b281fb0fea 0x16b42d789af160e 0x7c1db88cf0b62 0x3ac61380270216)) (q (w 0x2ca200fc2ad06f2 0x1d6c3fa88bb07c2 0x7c1b989d513c2 0x26bc5838aad0aca) (w 0xab407585b10b5a 0xedc1bc88cf0b5e 0x218211ecc270216 0x1474201823d1992))) (q (q (w 0x159400f89d5084a 0x26bc5838aad0a8a 0xab446785ad0b5e 0x7e1db88bb06f2) (w 0x17443fa8d611b35 0xab458385ab0b52 0x309c1db810b01d6 0x2bc211ec379003e)) (q (w 0x24f426789d51216 0x7e1bc801f047a 0x23743ad84d3026d 0x2be445d8a4902fa) (w 0x524063823f050e 0x2254315813900a6 0x140db859b0432 0x23842188afa818f)))))))) (q (q (q (q (q (q (q (w 0x1eba09bcaf902fa 0x31ec04187b11aee 0x2be445d828d026e 0x166421a85d6826f) (w 0xed409589cd007a 0x4dc3fa403d83fe 0x11bc2f1803d04fa 0x6f42b18ac50c26)) (q (w 0x3ac1568299018e 0x169c00f800505ce 0x133408b403d8b4a 0x167411f40c7954e) (w 0xacc06380710ba6 0x158c0de8219000a 0x7c156803d160e 0x23742e8852480e3))) (q (q (w 0x22ec6c4412b82fa 0x2a3c45380eb0256 0x86403886151a6e 0x27fc5838563037a) (w 0x7c2d582ad007a 0x18e031885e807b 0x4ae4c0807190ba 0x7fe2f181379a82)) (q (w 0x9f614c823d8c2a 0xa1e69b84771885 0xa3638e8b47107d 0xde60fd81ff0c25) (w 0x2ab41dac1ff0d45 0xf7c2da825906f2 0x87417382ad0532 0x31ea1bcc03d003e)))) (q (q (q (w 0x3ac1bc807b0136 0x2f0a04dc5b11b3e 0x185430c8bc70b6a 0x1408b809b097e) (w 0x26e3fa82b3003e 0xde615683df0fe9 0x22dc59585b50769 0x87404d80050532)) (q (w 0xde43fa801f0b62 0x7ec556409b807a 0x2c1c44d85b504b2 0x87401e82e7055a) (w 0x1fd404d8379803e 0x22540a48d428137 0xed60be8363003e 0x17cc30c81fd0189))) (q (q (w 0x5f43ad8cb709a6 0xcbc1f58bd4818b 0x13d40a4862f02d2 0xab41da80c51522) (w 0x5f41b1803d003e 0x31c0fc8524876b 0x2c640b4806f00d2 0x35f2037c0050292)) (q (w 0x1bc3ad8cb709a6 0xede0be856503fa 0x134c1edcd370a3d 0x1574037875b196e) (w 0xed458383b7155a 0xf400f82ad0566 0x310a037c17d06c6 0x38c0938615117e))))) (q (q (q (q (w 0x524034816302d2 0x1bc6cf88dd11c2 0x1be00f817d06c6 0x381c0938d2109ed) (w 0x16e2071c16302d2 0x13e462c43b59452 0x22541da80c7076f 0xed60028a910292)) (q (w 0x2df42dc822113b1 0xf741f38b390c1e 0x2df42dc43e186e2 0x18b4317860f0b2a) (w 0x1406383bb07c2 0x7ec1b081368777 0xa642cf81bd1452 0x186430a85e3055a))) (q (q (w 0xf9e1b08d9087c3 0x1684197823b0272 0x1bc07583e117aa 0x26c12083b50776) (w 0xacc173801f007a 0x2abc2ca8d7e87c3 0x17cc30c862f07c2 0xab41da83bb0c2a)) (q (w 0x7c01e809b0482 0x31aa1f0c2b305ce 0x7ec1f343eb8442 0x2a8c42d43e78c32) (w 0x3ac6c8443590c2 0x11bc323804488df 0x96c21a88471082 0x14c1f381bd047e)))) (q (q (q (w 0x1bc075832f0272 0x189c26f86190a8a 0xf8417383bb0c2a 0xf404d8241076a) (w 0xf9e00f82b3055a 0xdcc4f188bb1b1d 0x7ec2b281fd06c2 0xf9c02d8327112a)) (q (w 0x185430c85f307c2 0x3ac15983b50776 0x26c120801f05ce 0x2a0a1dac06f007a) (w 0x86411f43bb949a 0xeec4f48840847f 0x34dc1ddc615092e 0x1bc04d80eb09be))) (q (q (w 0xf861da803d149a 0x1854096847101cd 0xacc143816b02d2 0x1a46c7412d855a) (w 0x26c0758149025a 0xf8401e8a4d00de 0xeea1f3c3b5003e 0xf9c5268b8903fe)) (q (w 0xa642af81fb06c2 0xf4037809b01d6 0x7fe1da82ad160e 0x20fc430850110b5) (w 0x4b21ddc0eb1712 0x6f41dd814900da 0x7c15683e103fe 0xed4037809b007a)))))) (q (q (q (q (q (w 0x1b41108d8880db 0x7c07583b5149a 0x35a2036c06f007a 0x355c1ae412d960a) (w 0x1b7c2e381ff906e 0xed6346868712d6 0x212c41587630ead 0xed61da8b7b108e)) (q (w 0x1f744258c651055 0x1aac10a43bb908e 0x172c2be85870816 0x6a43db43e18456) (w 0x286429283e1022e 0x7fc5ae85cb0806 0x1b7c1dd80950d66 0x2db4346868712d6))) (q (q (w 0x140758317076a 0x99c41d40438086 0x3ac6ca41ff9102 0xeee5b58846876b) (w 0x2c1c2a28043076a 0x2862021c005025a 0xd8461b811703f2 0xdc469b803d1296)) (q (w 0x1b409686151886 0xacc156801f000a 0xf4021809a83f3 0x310c2298d3700de) (w 0x14036812d0c2a 0x22ec15982ad003e 0x185462189e103f2 0x1415682b3025a)))) (q (q (q (w 0x10e036803d003e 0x5ac0b4819f01cd 0x1be0a4832f00aa 0x45c1c7894b026d) (w 0x2f5429683e51432 0x1414c82211696 0x18b42f1862f007a 0xab400f806d0086)) (q (w 0x171c69f40e78566 0x22ec2a283ff0eaa 0x118c4a586190b46 0x288a09bc0eb09a6) (w 0x4dc08b84bf173e 0x39c1978139178e 0x18bc2f9857b00de 0x1415682b30c5a))) (q (q (w 0x1b401e809b003e 0xfac2dc406f8086 0x185430c86270aba 0x1bc27a890b099e) (w 0xf400f806d0086 0x1852021c09b0482 0x1ae2036c97b178e 0x35a430a406f8992)) (q (w 0x26b45fe886a8137 0x5f405288e081cf 0x217c56788e6814b 0x4de1ba87910e7a) (w 0x26e04d83af07b5 0x2c1c0fe81fb014a 0x16c0be80050566 0x7c10c81bd00aa))))) (q (q (q (q (w 0x31446e405b855a 0x1540de805b01c6 0xab415983270432 0x1560be8363003e) (w 0xcbc0a4890711b9 0xacc04d405b82fa 0x185204dc01f000a 0x1a41438163024e)) (q (w 0x367c46e88e10292 0xd8c02a805b0136 0x1560be8043003e 0xd840fd85b31559) (w 0xab4021803d160e 0x243c5d8861880b7 0x1c640d8862f0252 0xd8c1b08d87151e))) (q (q (w 0x31c1db81b08137 0x6dc0fd861900ee 0xd8c1b080050136 0x45c3c9890a80ef) (w 0x1dc1d7894b19be 0xf7c02d8361186e 0x7c00282ad0566 0x225202dc043007a)) (q (w 0xeb42b283a90762 0x16cc2d7827c80ef 0xe4a04dc04300b6 0xf941f140a58912) (w 0xdb41e180a50802 0x142d9809b018e 0x31d4159801f0086 0x16c45d805501d6)))) (q (q (q (w 0x22ec02a8d748137 0x109c0d940a580b6 0x316002812d018e 0x43c06281370915) (w 0x22ec583854508f2 0x1ac11e40c580da 0x1ae00280c5022e 0x20c3db8b250f65)) (q (w 0x1d5403585a312ca 0x2ab40fd81fd07fe 0x7c07582b30532 0x2c1c2a288bb00aa) (w 0x16bc02d87f5055a 0xf404d83790086 0x7e02185b3014a 0x1e346ff803d85de))) (q (q (w 0x10e00f82ad037a 0x1fb202ac5e912fd 0x5e202dc829111e 0x18d46ac406b81e6) (w 0x1e5204dc7ad110a 0x29607582ed0532 0x31642d8d2b0089 0x207a063cb5912b5)) (q (w 0x38e4c789530c86 0x49e4a68af913ad 0x2a22096c41118cd 0x10bc66b41378742) (w 0x6b464841638346 0x2f140ea8c1e82d7 0x31ca0d9c2ef05da 0x28042a0862f004e))))))) (q (q (q (q (q (q (w 0xd8c2d9832f1c42 0x20fa0fcc361036e 0x4fc52441fd8b6e 0x68410cc81f0fc6) (w 0x1141b1817d035a 0x37ec0d68218847b 0x5f4655836702fa 0x16cc5008a1d06ce)) (q (w 0xa407587f5008a 0x22144ad402985ce 0x3ac11e421990d6 0x9f66ad89f8847b) (w 0xa1e1b08dad1791 0xa63fa8029047a 0x8f61258c6d1775 0x92e03084bf1781))) (q (q (w 0xdb63d18c691ab1 0x1ee43ef808300d5 0x353411e406b8f3a 0x6fc3fa836104b6) (w 0xdb211ec02905de 0xd8c0be823d167a 0xbbc0df87f5159a 0x16bc014824b1296)) (q (w 0x7f441f87f51ada 0x7f603c83608053 0x349a11ecacd128d 0x2bdc1d985670b5a) (w 0xd8c0d68a4d156e 0x384c0de8029047a 0x36e4063423d9c1a 0x339442340c782fa)))) (q (q (q (w 0xde6490802886db 0x29bc1c7c5b31331 0x21142d689988727 0x2d8c5ac811d0416) (w 0x20644208db91a06 0xd8c537817d0726 0x191c6e1823d0fea 0x6f21c9c02910c2)) (q (w 0xece5e283a19a4e 0xeca1dacce90379 0xde46e183930b62 0x93c0df828686f3) (w 0x20c02d868d121a 0xd8c134817d034a 0xdb43db85b70fea 0x218431d8379149a))) (q (q (w 0x218a014c029047a 0xa1e432823d8c72 0x5e4634888f00d5 0xdb64a2806080d7) (w 0xa641f85a90051 0x29ba052c0a51491 0x12ea1bcc3630342 0xd841568c150b5a)) (q (w 0x18461483b28727 0x16c42db88410c8e 0x255465e43b390c2 0x12ec35182990bc6) (w 0xd8442085b30b5e 0xede1d987f5008a 0x9c31787770761 0x15040f0823b15ea))))) (q (q (q (q (w 0x7c1778a3f03e6 0x2104013c5b30976 0x211a1e1c02906c2 0xd841e18647004e) (w 0xa41d983b7128e 0xdb42d98324804f 0x29343fa80451082 0xca21d9c029004e)) (q (w 0xbac1b08253195e 0x2f140d9804301d6 0x29341b1817d0766 0x9e014802706da) (w 0x1b408b8b9f158d 0x17dc1298c47075e 0x7740de83610bea 0xbac0ea8bf103b6))) (q (q (w 0x252c5e281b3003e 0x1842db891c8087 0x1b601380290086 0x28c208bc92100c1) (w 0xf417542538a7e 0x1c8429e8a80807b 0x17544e3883c8653 0x7e406387c301e6)) (q (w 0x8ec1198af50c5e 0xca451f8361169e 0x252c03687f5003e 0x6fc0138363035a) (w 0x7e60148117007a 0x3ac06385af0ee1 0x1fd40fc892d05da 0x9c1b181ad00da)))) (q (q (q (w 0xa408b803d037e 0x169449a8c14804f 0xa45a18995037a 0x16bc4c2406d804e) (w 0xcac196805d126a 0xdb4452898d183e 0x1840138029024e 0x33c19640c780da)) (q (w 0x164c4c683eb183e 0x8f403040cf9686 0x694067886500da 0x9c2d38029018e) (w 0x1b44c68db680db 0x24d401380291686 0xbb2013c363004e 0x174521800b019a))) (q (q (w 0x20ca014c32b065a 0x1b645d88351aee 0x228a063c1bb1579 0x127c28840cf893e) (w 0x49e24f8774822f 0x36aa0fcc1d70079 0x6043d2423d84ce 0x22ea194c4bd0fb6)) (q (w 0x5fc574436d925e 0xece31e8b5e875f 0x31f21dbc63f1561 0x191c68943c38c92) (w 0xf7e3238d1a87b7 0x319204bc643012d 0x18e433443e18c92 0xf9e323841287c7)))))) (q (q (q (q (q (w 0x26e21f4c1a907d1 0x191c45e440b8c8a 0x61e0c38c9e8827 0x292a213c4b70cc5) (w 0x18f450244358c76 0x118e32088c088a7 0x10fa23bc6491811 0x192c2e1443f86de)) (q (w 0x8ae115858e8977 0xfaa25ec6490dc5 0x192c30143eb9522 0x39632180e48993) (w 0x26721c4c4950711 0x22ec1ae44958c8a 0x17fc04b435d869e 0x13363208938812f))) (q (q (w 0x2dda059c6390165 0x4444de44f98c8e 0xdc61b8843e8a03 0x26fa21fc8bb1651) (w 0x43c61c45259176 0xe262ff83888a5b 0x1b121c2c38506e5 0xcfc596453f8a8e)) (q (w 0x157e0d2851e867f 0x9da2b2c96900c1 0x218a13bc6930d76 0x19043d945658aca) (w 0x18e43da45678f6a 0xa1c030458f8f6e 0x16762d289208b27 0x266450e8b4106c1)))) (q (q (q (w 0x167e2c985a70b56 0x14042cf8c1f0ef9 0x15940d2802707da 0x14062d38593114a) (w 0x1fd403589b30d19 0xd8449a825b182a 0x22944c68501037a 0x6b40d281ab02fa)) (q (w 0x14062ce85930aca 0x24822c9c0eb02f1 0x9a44ad45018a02 0x1822cec0eb0fea) (w 0x24d42b345018a02 0x254042879f00c2 0x159401381ad0a02 0x6043f0406186c6))) (q (q (w 0x21722b2c7ab0a03 0x21343d5886117ea 0x26640df803c8b3f 0xd843fa825b049e) (w 0x6dc0dd8061178a 0x1edc20881868b43 0x21bc4a581ad0fa6 0x61e31d8647004e)) (q (w 0x168435a87070b3d 0x14bc23c80271c26 0x18646b581bc8b87 0x1e6c489849715ee) (w 0x252c0be80270822 0xa4a2e8c1ad00c2 0x28fc61d81f30612 0xc26030803d06c2))))) (q (q (q (q (w 0x174e29783b500c1 0x93a2fbc1b917f5 0x75429c87f50b82 0x174c0dc8bc9037e) (w 0x1c0c48f873d0612 0x6b42e887990e12 0x9c1bb84791296 0x7cc12b82928b83)) (q (w 0x1746030803d06c2 0x7543fa8885049d 0x247c2e88bc9037e 0xfb45fe87990e12) (w 0x14bc1da81b9004e 0xed470680610c8e 0xd8c29780610b82 0x17040c383628b83))) (q (q (w 0x18ec43241878b86 0x174e0ea87f48b87 0x2f240df81bd049e 0x5e4184868d121a) (w 0x2fda301c17d08f2 0x174a307c8670ba2 0x3cc3018bc904d2 0xc245fb87af0f96)) (q (w 0x252c307460388f2 0x38340de86470c06 0x2bcc3194603837a 0x69c69e84d90b5a) (w 0x29ba26cc061035a 0x33a42ae84d90b6a 0x6e42fa8ab715ee 0x136623c80610c06)))) (q (q (q (w 0x61e0c385c306c6 0xcbc2e1cc0b1401 0x1ad433281768c07 0xcbc0df8139049e) (w 0x183e0be8061007a 0x1aa31fc64710b5 0x1ad4332863f1296 0x183c5e481bf049e)) (q (w 0xd843fa825b0466 0x11e40a98e13178a 0x61c164817d0376 0x10c2ce849280d7) (w 0x18401e81bf097e 0x18642ae85c2830f 0x8cc4ea8373065e 0x2f141b08b4f00de))) (q (q (w 0x18401e88590612 0x94e1d482528613 0xc2425f8619030e 0x5f431d809d0362) (w 0x30b20c3c061007a 0x1864496853d003e 0x6b418484bf0ba2 0x6f2184c061007a)) (q (w 0x384c144827f0726 0x61c18487ad06c2 0x1b920c3c63b0c8e 0x23d426381f31156) (w 0x252c4278361021e 0x191c0c38061007a 0x1842fb83b4830f 0x1fdc13f81b08613))))))))) (q (q (q (q (q (q (q (q (w 0x21a42fa88df0d1e 0xc245fb85ad037a 0xc2612d881f00c2 0x1fd42d688df10d1) (w 0x96c1848bc50b42 0x223c346890d06c2 0x191c526881f109e 0x54c035818702fa)) (q (w 0x2f241298a748613 0x1bc25f861915ee 0x61c426825380c2 0xed6184815300d6) (w 0x17341ba8c250915 0x20a425f813f0822 0x6b41da88590f6e 0xfb40be81870612))) (q (q (w 0x18ec0a98061004e 0x2ea2035c36300d6 0x17f2184c027178a 0x33a21dac86f035a) (w 0x6f43fa859d8b6a 0xfb40d68dc316b2 0x1eb22d0c061004e 0x25404287f70bde)) (q (w 0xed418485a1004e 0x18ec3238363004e 0x6f42558392876b 0xd8418481f3183e) (w 0x18403583b5007a 0x9e4645406b90c2 0x18ec3f4430984b6 0xed668183938fda)))) (q (q (q (w 0x1842fa8bf114dd 0x170425f87de8957 0x7640fb87e50c32 0x1e740428061037a) (w 0x6943f684ab004e 0xd8c0d6863b00d6 0x1f7c0c3825283ef 0x1fd412d88fd01e6)) (q (w 0x2140fb8bc506c2 0x6943dc879d0fda 0x1ac013894b035a 0x18ec1b1817d037e) (w 0x11c3368066830f 0x1c1c04f83f707a2 0x11e07780ed0ce6 0xc243fa82190d6a))) (q (q (w 0x7cc0de8225178a 0x1f241b0808504b6 0x12ac0ce87ad17fa 0x61c52687e315ca) (w 0x1ac01383ed0c8e 0x19e1b1817d037e 0x1fd435a804711f9 0x6f41128bc50612)) (q (w 0x12ac1b0825b03e6 0x21ac526840f010a 0x6840d287cf0f66 0x5f403387e9033a) (w 0x1ac01381bf06c6 0x18401e8cfc808f 0x18401e8bc880cf 0x1f8c27c87e8813f))))) (q (q (q (q (w 0x27c57b8379092e 0xd8c0be806b004e 0x27e0308047149a 0x61e03081b90b39) (w 0xf4526809f1792 0x136204fc061008e 0x94c35b87df06ee 0xd8c2d0841102fa)) (q (w 0x19c56687e90f3a 0xf403580271a06 0x18402382ef01d6 0x27c03583b5013e) (w 0x9c59b87a8808f 0x1ebc4b18a5a80d7 0x11c0358b810fca 0x9c0d281ad02fa))) (q (q (w 0xd8c03084bf092e 0x3ac6fe82ec80d7 0x1fca035c06100d6 0x199439f80eb17d6) (w 0x234c31b82ed037e 0x11c46682cf0aae 0x18642a28615004e 0xd8c0d2817d00c2)) (q (w 0x35c4125406b80d6 0x2140be884d013f 0xd0405241f7804e 0x92e3db813f0433) (w 0x69403581f70f3a 0x11c1b1817d035a 0x5f4023809e80d7 0x25045eb409f86c6)))) (q (q (q (w 0x21404f8c691036 0x9c03587a31042 0xd8c0d6817d1296 0x22045b2821880d7) (w 0x1ac04fc7e9104a 0xd8c0d2817d008e 0x5f4023809e80d7 0x2cc204fc363034a)) (q (w 0x151437b41f79ae2 0x5f402387f5080e 0x27c6038411035a 0x9c1b1806b00c2) (w 0x5f4023808503ee 0x1ae013806b06c6 0x1ac3ce824b0f45 0x6940d6817d008e))) (q (q (w 0x6b43d5406b86c6 0x77437b409f86c6 0x21820fbc061007a 0x93c356875516ba) (w 0x151404f81bf008e 0x7743fa8b5903ee 0x6b4030806b007a 0x96c01383ed06c6)) (q (w 0x10c192409f86c2 0x10e04f806b00c2 0x33a40de8bc51331 0x180a035c0610bee) (w 0x17d40de8d87178a 0x1ac01e8b9703e6 0x1840218d0306c2 0x146429e861880d7)))))) (q (q (q (q (q (w 0x7740d687190c5e 0x18401e836303e6 0x3542035c06b0086 0x11c1f681ad16b2) (w 0xd8c01387f504b6 0x2b34149409f837e 0x1ac2fb809f00ce 0x2f140c381bc80cf)) (q (w 0x1ac2fb8067013f 0x2d22021c3610086 0x27a033c7ad110a 0x11c6b783610bee) (w 0x10c287406b8086 0xd8401e82570fea 0x2872035c06b00c2 0x27e03580610e42))) (q (q (w 0x27c0c3c1b91731 0x2a0a04fc06b00c2 0x27c17780eb1802 0x27e02387f5004e) (w 0x7b43f183791791 0xa6440f80eb012a 0x9c175803d05de 0x1fd4022886f00c2)) (q (w 0x7b60358043008e 0x19c70483f90fc5 0x2b6c501890d11fe 0xacc157881f037a) (w 0x21bc43580270532 0x10c02387f5008a 0x3682033c1bf00d6 0x19c17680eb1802)))) (q (q (q (w 0x7b40ec81df0016 0xfb43fa8045013e 0x19e0218047004e 0xb3c2ab89010c25) (w 0x16d403588cd02e6 0x18401e82eb00ce 0x5f40758508813f 0x11c39082ed06c6)) (q (w 0x27c035836104fe 0xfb403380610b6a 0x34245fa4067804e 0x3ac3728bfe813f) (w 0x18446681b912ca 0x213c0fbc06b008e 0x1eb44338085013e 0x9c021804710d6))) (q (q (w 0x259407987ca8433 0x2eb4428804713ea 0x7dc31b86910e0a 0xfb410c89ad008e) (w 0x1eac0138085004e 0x27c0fb881a8433 0x2144108825008e 0x27e10c80270f46)) (q (w 0xf40358a6f1731 0x28aa0fbc061013e 0x2a8c4378bfd0ff6 0x2e2409486190a8a) (w 0xd8461a825b0362 0x2f142d881d5037a 0x7dc10e88610366 0x9c1f6806700d6))))) (q (q (q (q (w 0x2e5c2f1804306c6 0x27e030809f007a 0x14035818703c1 0x17bc030803d00ce) (w 0x17bc04f4129813e 0x68413e87e28367 0xbbc1b1829901d6 0x21bc44c881f05d6)) (q (w 0x4a40d987f5008a 0x1ac0218047013e 0x1166008067000a 0x19e02285b503d9) (w 0x11403381dd1add 0x312021c0470086 0x215c021806115f2 0x6b453b40458086))) (q (q (w 0x5f4259802680cf 0xa043fa806106da 0x1ae021804506c6 0x2d640358d5305dd) (w 0xfb412d82810fea 0x1841b68067004e 0xd84021804506c6 0x10e4d181bc804f)) (q (w 0x1163e380f11011 0x21b418180f11415 0x14c0b640618f92 0x209a035c151029a) (w 0xfa04fc7bf061e 0x3160998131034e 0x218a030c0611015 0x2afc40e41298606)))) (q (q (q (w 0x5460788680829b 0x29f20b6c1f305dd 0x20020c7c18f081e 0xbf443f41b39a96) (w 0xeda0eac811106e 0x25442341ed85fa 0x1f641a4882883ef 0x1ac0b34219929e)) (q (w 0x92e1bb848080d7 0x122a129c0d10761 0x2bdc3e842578706 0x103470242af8fa6) (w 0x2792175c5cb0b8e 0x1d0a184c63513ea 0x377c42343258d36 0xde6080880c8683))) (q (q (w 0xe0e41b840d1055 0x14443ba84091941 0x13c1138a9e876b 0x281a1e8c321063e) (w 0x10e449443f98bca 0x10f41b8440799ae 0x277c4e543718866 0xdc221cc4f5193a)) (q (w 0x269c5f189d1085e 0x12062698cb886e3 0x122e04382691619 0x21ea0eec1dd1791) (w 0x12ae41a880f132e 0x2eba259c23b0c5d 0x136625984f109da 0x1eac5f68b7f0fe9))))))) (q (q (q (q (q (q (w 0x9e44a588091a32 0x96c45d80470506 0x20bc6a189ee808f 0x1f841d787c71296) (w 0x207401e8abc8507 0x1cfc29b81bf0506 0x11c34b86371186 0x151411981bb04b6)) (q (w 0x242c2b084f508f2 0x217c26c885d0a4e 0x29d442640478966 0x13b448583a9008e) (w 0x105c3a040478966 0x202442e81c91b16 0x266442687f5107e 0x2f2c2d78a7507d6))) (q (q (w 0x242c2ae83a90b62 0x6ec12d8545008e 0x13c42768233036e 0x11e30c84b30476) (w 0x20aa141c3771855 0x28921d7c7dd066e 0x105e42e886306ee 0x20ba259c20b15fd)) (q (w 0x1eaa26cc7c705f6 0xf2278c82f031a 0x63460b41d983b2 0x20dc45d85a30f66) (w 0x105c62d885e8a1f 0x14f64308417909a 0x20bc4318b210f8d 0x1f022abc8bb109a)))) (q (q (q (w 0x338a2aec82b0a0a 0xeb428e459d8822 0x16865a78a6513aa 0x21822e0c2670b91) (w 0xfb4217895d0b92 0x100c45d806d0b72 0x2ef468b85568b87 0x22742e185b30b9b)) (q (w 0x22ec31b896b0f22 0x170c2db85cc8b87 0x9c45d8791113a 0xcac14c857b0bc6) (w 0x18bc2cd8aaf046e 0x16844d0851d0bf6 0x11ba2e1c1bb0c5a 0x5f42e184dd004e))) (q (q (w 0x6ec2d089a10a3e 0x8dc19781390c5a 0x184425c446f8c5e 0x302c06883b116ae) (w 0x218413385c70a8a 0x22ec31b896b105e 0x16dc3fa8627004e 0x15ec11b832f0656)) (q (w 0x34623784f50b66 0x271c12b848904a5 0x13b42288b4f01a2 0x8dc50f832f0656) (w 0x13b40a7846f09ea 0x1dc60740d188de 0x1ec30c8bb10752 0x16dc3fa82671326))))) (q (q (q (q (w 0x1a5c14c806d10c2 0x178c0a781b70052 0x9c45d846f09da 0x3445bc862b13aa) (w 0x1de5a785b30376 0x2de403b801f0051 0xa62d781bb01a2 0x165c10d83eb1795)) (q (w 0x11c11f4077969e 0x52c5a7805313aa 0x16e46298217065e 0x11bc27a81bb16f2) (w 0x105a029c02900ee 0x27dc5f887910e7a 0x16e4430825905ce 0xcbc02c832b1176))) (q (q (w 0x13b450f84511aba 0x14c313823b046e 0x11bc27a80770052 0x14e014883f004e) (w 0x28ba02cc9d11535 0x2d3c0dd8b7913aa 0x1de237890b00a6 0x1eac68b8c990f8d)) (q (w 0x25ac03b857b0b3a 0x1fd467386370cca 0x16d44178861109a 0x22ec0148053107e) (w 0x1644854077804e 0x11bc5a7805300ee 0x242c2188ba280a7 0x166c4ea804709da)))) (q (q (q (w 0x2d3c23780530bf2 0x8e4053829480a7 0xe0434d867880b3 0x116c160803101b6) (w 0x30433e8123024a 0x12940bc89110d16 0x4433e81248063 0x2bf40bc80310d16)) (q (w 0xc618184a501e2 0xc3c3eb80270fb5 0x1bf441540778606 0x1e942d18c3e814f) (w 0x1dc3dc40d1906e 0x2c5c66d865680ef 0x19ea06dc2f305f2 0x31fa0a5c209011a))) (q (q (w 0xf542b7414f81f6 0x79c29b42398796 0x149c410423b83e2 0x2e44407423f9046) (w 0x95e24f88b284a7 0xfea14ac20b1191 0x1aa410a42c18e0e 0x20dc0c687b285cf)) (q (w 0x1e945498c708703 0x105e549879a87d7 0xfae1f58189031a 0x1ce2218c027105d) (w 0x20c60b445b804e 0x1454565446f84ca 0x33fa244c87f10d6 0x272417744b996b6)))))) (q (q (q (q (q (w 0x12e625c832e89bb 0xd2643b83490fc9 0xae200802b09b9 0x147a276c46f0f55) (w 0x335c2b7ccd51602 0x4ae0958a028b43 0x96015802509b9 0x1fd445d84f109d9)) (q (w 0x22ec2db86970862 0x22cc42d402b804e 0x21d4093886689bb 0xfac194412790a2) (w 0x21b44f9886a87d7 0x13b643687c9061e 0x182c11684610e01 0xc3c30681991206))) (q (q (w 0xffc3b986970dce 0x218c45989e907a6 0x1f1c01388bb0862 0x2edc22d843109da) (w 0x1f2c18784ba8333 0x66443a887310ce 0x666218845b176e 0x21d4439844d0f95)) (q (w 0x178c2d78b92889b 0x1f54213860b0052 0x6641ff8773061e 0x22ec34b86e7089a) (w 0x218c3e38431004e 0x2e6c1ea870a8053 0x128c24d826708c6 0x4ba213c7c50f9e)))) (q (q (q (w 0x218c21384a5061e 0x274218844d0052 0xffc3aa86970dce 0x142c01388bb07da) (w 0x1f1a014c02b0332 0x1fd421880290312 0xfa405640298b52 0xe12097c42f0352)) (q (w 0xe401784d708e2 0x16414881f3006e 0xd4097810b015a 0xa4201bc0270132) (w 0x9c2d4810b02da 0x8cc02f40398052 0xdc0cd80250072 0xe6014802b0b52))) (q (q (w 0xcba012c0570049 0xe40548025046a 0x16a401b819b1816 0xa40158099006a) (w 0x33241628752804b 0x99c59f88d108c6 0x23e416a81270912 0x22ec34b86e719ce)) (q (w 0x259c4494037804e 0x22ec1338cc908c6 0x6444354039949e 0x8c42e040398072) (w 0xe42448037167e 0x1d5409780250806 0x46c01a85a907fe 0x10c401388bb0052))))) (q (q (q (q (w 0x16cc3fa802b0132 0xec457740258b6e 0x10ac20084b9078e 0x16a43908b970be6) (w 0xac04c80050b5e 0x287401e8021005a 0xf2010c02503f2 0x86012802103be)) (q (w 0x9401081db0079 0x9653588648043 0xe3a014c46f0d2d 0x16a41768b97059e) (w 0x42c65181df03ae 0x21ba015c5b70042 0xde40f886b15be 0x1c8a01cc0211039))) (q (q (w 0x99c56f8057832a 0x27a420c848308ae 0x99c1ff83e71166 0xabc552899880b3) (w 0x17fc42684970942 0x2a65c58b9680bf 0x16407582ef03ae 0x290c45d871d00be)) (q (w 0x9c673886115be 0x10c442d87f5109a 0xe401585b70042 0x14522838a8073) (w 0x258408582ec80b3 0x101a02fc007196e 0x325c5aa81278346 0x22ec6738a490cca)))) (q (q (q (w 0x6e46748024825f 0x16a44308bc904ce 0x963fa85b30862 0x940eb80a91439) (w 0x962db85b30b52 0x9c0128c69025d 0x962db87f500be 0x940be85a10eb5)) (q (w 0x150a012c05f004e 0x84012805f897e 0x16401c402580be 0xe62d985a9004a) (w 0x116c01584c70a85 0x104a012c0250072 0x18f46ce402b84ce 0x124a01cc8bb0c86))) (q (q (w 0x9c6a1405f8a82 0x99c4718aca8153 0x22bc22e861e825f 0xd643cb86f30bda) (w 0x15441ff87810dbe 0x5b61ff87550b8e 0xc1c18686050839 0x1484662851e832b)) (q (w 0x75e1d28a108333 0x5e40ba807f12ed 0x7ce0d1837083bf 0x16f42df8cb10e55) (w 0x17c40398bcc846b 0x14844d384330872 0x2c6c669407389ea 0xabe1348b088523)))))))) (q (q (q (q (q (q (q (w 0x240a1b8c0f116f5 0x231a185c2610616 0xc6c170438587aa 0x1a5c36680f11492) (w 0xe3e20684e88717 0x31a1d2c1ab0331 0x27a21d8c21700a6 0x11f463343c789be)) (q (w 0x9621eac4f9081a 0xb1c62844138402 0x107656e8797140e 0x326c37884a713d1) (w 0x9ac20d8415036a 0xffc36f8b150816 0x314418d8a0a84d7 0x102e1a788bb1492))) (q (q (w 0x105618784a50929 0x1bb415084470bc1 0x29c43a6874f0c9e 0x8bc0f785bd0b22) (w 0x2bac1cd804d002e 0x1a5c48f8be904a2 0x280c4c086370e7e 0xa862938575079e)) (q (w 0x147a20dc2650f35 0x634535442789ea 0xce4534442b84e6 0x2140908bd68873) (w 0x111e01388068243 0xa9414dc20b0535 0x1d543948bdc889b 0xa042d88b9288b7)))) (q (q (q (w 0x11c6252886288c3 0x6f423082551231 0x31a13dc36104f6 0x9ee013827b042e) (w 0x1fd43238b4d0135 0x204452389788137 0x26e3fa809b1a92 0xabe43082af0f55)) (q (w 0x19440634461900e 0x26c4f44489804e 0x16b4196885b0532 0x125c28c81b102c2) (w 0x201c26f8af90c32 0xa2410081fb04f6 0x5f424481bd06c2 0x17d40138abd06c6))) (q (q (w 0x88c00482b68137 0x17d455e809b0ee2 0x26e244827b004e 0x26c0de892506c1) (w 0x6b469e44a18912 0x6e41b083630e32 0x26c315827b0942 0x2d6408e409b95f2)) (q (w 0xabe10082ae823b 0x2aec55e836302fa 0x201c57c80270fea 0xd84144802704f6) (w 0x122404d8abb037a 0x9c5378abc8137 0x1acc4b989ea8513 0x26ec29f87ae8943))))) (q (q (q (q (w 0x20c3cd87b50ace 0xc0c3e544a59a92 0x256c2508c6f0392 0x12860138a51094a) (w 0x181c2e385e31a49 0x1a2c346889d12d6 0x5e42a3864104d2 0x204c3d08811101a)) (q (w 0x201c2508bb50fde 0x21341b1817d0fea 0x1296013809b04f6 0xddc25cc5a91009) (w 0x1fbc3de880d1226 0x129404d884d176a 0x135e013827b02fa 0x1a2c10086610d9d))) (q (q (w 0x13b60e481790d02 0x14fe27685a916b1 0x2bf414c85a50ee1 0x1ebc3e580830606) (w 0x122426b853f10ea 0x1fd40be84a50136 0xd8c013880704f6 0x32bc19644a5959a)) (q (w 0x137c4f4806089af 0x251c26b82991346 0x2edc0138807004e 0x129404d836302fa) (w 0x202470684a080c3 0x1840de836302fa 0x9ec3fa88070912 0x186013884d0136)))) (q (q (q (w 0x80433580331191 0x124041832f0ca6 0x4447884ed0272 0x121424180b5073a) (w 0x19fc38e8123024a 0xb8c36486cb121a 0x219c40587c90606 0x1fd40be886d169a)) (q (w 0x129404d8bb706c6 0x111c13d8027109a 0xce2d480608023 0x30c447c84e70a21) (w 0x153417188f10d96 0x1b14181808f0fba 0x210c42484ed0342 0xcc62a87a7129a))) (q (q (w 0x2edc1b187f502fa 0x9c42684a50136 0x46008844704f6 0x244a019c08309d9) (w 0xcc43a80830062 0x4404e81b102a6 0x2edc1b187f502fa 0x9ec42684a50136)) (q (w 0x25645414011888e 0x230c1b840318fea 0xc41bb84850e3e 0xd8c3fa817d0022) (w 0x2134252809b176e 0x1e6a008c44704f6 0x1f2c27680831baa 0x1843fa817d0022)))))) (q (q (q (q (q (w 0x46223827b06c6 0x44018c0271011 0xcb41e380428023 0x2edc524813910b6) (w 0x3834244809b128e 0x6b4013817d100e 0x11c43e340339baa 0x169c0084061890a)) (q (w 0x5f415782888023 0x9ec3fa80110066 0x461b18027100e 0x69c6d680271579) (w 0x441b0827b06c6 0x2d6c2d7811c8067 0x1fd4019820100ba 0x5f41b0825b04f6))) (q (q (w 0x4e40088363034e 0x1dc41938d288067 0xa2c2d285cf037a 0x12241b0803300bb) (w 0x1ab422d403384f6 0x1ac204dc6471116 0x1acc5ac85b31376 0x202a05ac7a10202)) (q (w 0x2c2408088110136 0x96c3fa8027016a 0xcb414c832f0402 0x46423680c48137) (w 0x2d6c00284fb121e 0xb343158ba70b32 0x2f7c02182cf0562 0xcbc196809b0516)))) (q (q (q (w 0x5f40d581a70066 0x444fa836106c6 0x9c426827b0912 0x36ac3238b348023) (w 0xce3fa80e315f2 0x2af201cc6470071 0x37ba04dc0271a4e 0x22ec019881f0c7a)) (q (w 0xce42f820b0482 0x2d63db863b0f65 0x38e153829d12fd 0xb8c17081c1038e) (w 0x205431d88108233 0x22ea08ec8bb004e 0x198408c409b8136 0x1f1a091c1790d16))) (q (q (w 0x9a4222412581e2 0x9ee041888110ee 0x26e100809b146d 0x9c40886411025) (w 0x287c6a742899176 0x26c25b8a530656 0x26e10088bb004e 0x115c0cb8cf90de1)) (q (w 0xd2c0ad815d00ca 0x1b6c06c813b0186 0xbd40da869512fe 0x82c45d834f15fa) (w 0x704345863b040a 0x1a24341895b038e 0x3c40bc868d0ce2 0xb5c08c40658106))))) (q (q (q (q (w 0x256c345866100ca 0x2cf4078808302f2 0x6b43df87d90f46 0xcc6d581ab034a) (w 0x22ec013809b18c2 0xb240be885f0416 0x20c181812280cb 0xdb43df87a3131e)) (q (w 0x22ec01981ab035a 0x5f442f820b0482 0x217a04dc0650592 0x5e434586610232) (w 0x30e164817d0106 0xa2c2858c0d0085 0xcac19783610c9a 0x8041a782870c36))) (q (q (w 0x46c04e85bb0592 0x19404d8b430606 0x81417a86951176 0x30e06182ff10be) (w 0x366433863d10ed 0x72406c89191969 0x96c145895b037a 0x30c57c836d06c2)) (q (w 0xb240be82011686 0x20c45d809b00ca 0x1d1415e86768187 0x8ec66582e50237) (w 0x169c4338955169a 0x217c10280270232 0x17fc39e86610b76 0x22ec03282c906da)))) (q (q (q (w 0x7c408d8cca8247 0x7246c9852705ca 0x81408c85a710ee 0x2be42ff85bb10be) (w 0x48c31e88bb00ca 0x1f4208cc73d0cc2 0x25140d587d30c72 0x6ac3e3411b9176)) (q (w 0x2d0c02e83608247 0x46408d805d865e 0x20c0bc868b0186 0xb240be82010482) (w 0x30e45d809b00ca 0x1ed40d586430f59 0xb841b0828f1aaa 0x4e40ba868b0cc2))) (q (q (w 0xcac1978af90532 0x1eb208cc17d1176 0x37540adc7b70c7a 0x26c06181191176) (w 0x57610082c900ca 0x5740d6836d0b1d 0x22ec04d80c30232 0x26e03282c90402)) (q (w 0x204c31c805d1029 0x17645d802706da 0x202c4a4863d1a69 0x22ec013880100ba) (w 0x124c2f1873a80bb 0x1a3c2a2893f091e 0x16ec3e988f5098e 0x1cec06c40c3928a))))))) (q (q (w 0x151424784930bc6 0x23d4263868f0b4e 0x2514061863d0f92 0xe9c011803e8187) (w 0x1314011c48d0266 0xb340b085990362 0x6f402186dd1a52 0x2d0c1b0828b051e)) (q (w 0x22ec57c832f0656 0x3c407581230186 0x17404d8101109a 0x217c10582c900ca) (w 0xfe45d82410402 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,435608955239042172246866945141269950808074),(8,139102583791803),(15,1121499123834839191),(16,963884132261617799),(17,534855084482477764892679110800),(18,136903090692231),(19,1581239),(20,576496489585704977),(21,279805884528870633537433624608),(22,13356163207),(24,1581110),(25,8634085135075839959083),(27,623994323613987603633131610144),(28,128651518361697),(30,136901748514982),(31,1053945125799321643),(32,435805674616520401644369838214),(34,12215058455),(35,9335174021313803460781),(41,1139534413333717165),(42,299616854535100679027463176198),(43,2515258979331053197700459567472688),(44,118211393020039),(45,86447494099214436525146126),(46,72844200864419514696548406),(47,69521204589650608743833750),(48,12618689922693643943958),(49,1666460512773005362),(50,1080992562086797355),(51,132506252222609),(53,8117405149934361149586),(54,8634112159971266789426),(55,139104932864213),(56,1666460520423522354),(57,76473413581746694486466705),(59,702645112874147868),(60,106114953126033),(64,12322888955985366491143),(75,1035928528602734689),(77,8633657221087725182998),(79,9150422813657874776121),(80,118210050842771),(82,6752084824719307833370),(83,927847086555775009),(84,12282200097),(88,279803768429039432424491483185),(89,68727597793372),(90,1135039057157431312),(97,623994625845573141370728439832),(98,534850550383464911527149207686),(99,102816552427690),(100,1139539363686260893),(101,3210107309380807507974),(102,12550594707),(103,113643491678320666228826199),(104,7464521003396424265348751385165871),(106,116010692018355),(107,14905478146905801613352),(108,1135033564968001638),(109,960732746783178471124440047654),(113,32340795046248860879224838),(114,61149599567608196705159238151102537776),(115,1080987069696835665),(116,1013428677844148381),(122,7084369463005371957271),(130,118477903405421912725274630),(131,102816619372691),(134,1040450275608043655),(138,7969961829223347151000),(139,106390195037559124419862560),(141,1135043456344793112),(142,138554572283958),(144,827030392408698227366784401425),(146,10200997911),(147,136904298438801),(148,136343267500057),(149,1053968765232775218),(150,12322933991431280402446),(151,316949224232501746713751838752),(155,36271648864106050285371436),(162,2139948428184489377798),(163,86322065752122),(165,38689426612764127604891659),(166,1288131758478589966),(167,11437373171306787553299),(168,16624464202816157068238862),(173,1135030261064409104),(175,112443752373287389384572978),(177,1121520016166199441),(178,66498483964537087903039633),(181,123708011569297),(182,21270183533374756071569075401499476008),(185,102266863739049),(186,157232310468630),(187,157232310468622),(188,157232310435854),(189,157231907782670),(195,9298280541413661024423),(199,576514084792033297),(202,517290344743233387603466977292448157933625),(204,1013430876330262681),(215,9150620989088540393569),(217,9150449853955188408377),(218,222104838832168),(225,31131758528153741401669642),(226,13208413748962376736809),(234,9150666030035837517881),(235,8486475169637500330190),(236,1121523313359118505),(238,1040433780786364591),(239,14352854951277199802385),(246,96718677800160054364004384),(249,123709487816849),(250,126455515504777),(251,1080977167783157775),(252,1121499123834757255),(254,12953485457),(255,9298239982621621100591),(268,1135009371148263485),(277,60486364449180741304786930597185806368),(282,20771641892937597656682705808196436000),(284,1630361895557537869),(285,1612345298024603689),(286,72544183090809514660061227),(287,1053968769124950074),(293,12618036865563303231567),(297,1053968768856514614),(299,4722911471756710117408),(303,1049465170840576134),(305,13577348635934796931113),(309,2596457950850820235854112367050769),(314,33851841631294956146851856),(315,33852284366665173325643792),(317,5111761500856887597461936594403345),(318,4611951758295341178902),(321,108203325476540737525571663),(324,136355549028406),(326,15828342356412694454294),(328,53171716140775940716398939242125008902),(330,91277847448039477437923375),(331,1053968769527603264),(333,38690238395604160391561263),(336,2596455471344333240213639438614566),(337,2029376059480614297610),(348,5903665253400680947805),(352,1932087675817869326),(356,1310849),(361,1585329197751664657),(371,14905446625006609326090),(372,6288141257870824840332470433357874),(373,61149599567608198992587028488545640496),(388,123158255501345),(389,4722659242686699274265),(392,1414163272303001629),(393,36269877760486248263516184),(394,36270136028414079079350296),(401,2596413366571885129873384928395282),(402,2957639),(404,105563586428961),(414,8302030247448095752349),(415,114852675792886373519155245),(416,8855473096552094556231),(420,9298194926832661831741),(422,37478951172067865624117276),(430,1441187618913386528),(437,36271058496239748084465688),(438,1121528813467213953),(444,1035927976699158551),(448,1080969473349779489),(449,8855365002463449587776),(450,37480722275687667310362664),(451,1121523315238314134),(452,9298240003512141021240),(453,38687876996188294187581465),(454,972895727079022663),(455,4612194978516896579613),(457,1135039057962737692),(463,162181455118376),(464,9335174029561348587688),(466,1013430876330533017),(469,8486466157489234174016),(470,16711819465),(471,7600923335263932358715),(472,1139534413333651629),(473,12987070831177165439005),(474,1010265462251925877840346210336),(475,11806479192865622130720),(477,8855365002462174257199),(481,11806425149670160719904),(482,121509860958346),(488,6368939076971017257972522568499240),(490,826978101976098343806891646990),(491,203426094538802),(493,12987016787981905428497),(495,12987016787981637378080),(496,96718677764131256539545629),(497,13872514559909296537625),(499,15200626076826045120544),(500,1013423727491358865),(501,1085491218140495905),(506,846851936088311591789258203212),(507,1504246261309063182),(508,563016481458970684),(509,1504245711217672206),(510,1000363755068018761908720402476),(511,3383424),(515,1121520013012082833),(517,2398342472750273396758),(521,792729752825872427),(522,9335043359741347110937),(523,8892344039765488893968),(525,5608458752491461664792),(526,8295822478326691569783517565222944),(530,76171514195260714602135752),(531,1139534415279685789),(533,563012080190840849),(536,1499200),(537,123709286916241),(538,563013732679901276),(539,1139543211977154769),(540,940909693458729988909940875323),(543,7600923345158597246998),(550,4722929491650898485295),(551,8486475167988299972808),(553,563003285641101341),(560,594275903103631383754055172128),(561,544997684231667760),(562,8855450581309045489808),(567,15975456864322057404433),(568,136345415245849),(571,11806956600814805155872),(576,9187491972433707212945),(577,1540279456911474710),(578,1540279456911376406),(579,188022327394323),(581,279805581928444819058503049233),(586,9335043359741414219832),(597,6490985162157264901185089604812832),(600,14020606488581077958716),(601,4722848401019082498074),(602,11585037196439035723823),(603,138555110064257),(604,132503365599286),(605,36574175444400737622622240),(606,34155991687204313848209440),(612,37783396411922745173442592),(613,1139539913442271385),(614,544997684231733304),(616,139103053258848),(618,1121528813870391511),(620,105563317280823),(621,9150688561780017922200),(622,1008876691181404192),(625,1695790),(627,1837521980522823709),(628,563003285104230429),(631,1013428677843878045),(632,12886081569),(635,139103053611165),(636,508960090113040416),(639,1925166),(640,10469253137),(641,1121528813467697312),(642,10551929466763308433433),(643,15090724729618744590346),(644,927820696665718806),(647,130875075275209289555632142),(649,12987084341976316379168),(650,9150666047630171045977),(651,576509136654090295),(653,576509136654090262),(658,69520835551190734189486122),(662,9187559539076192723097),(670,108208011521562439939965007),(681,62476251402708055010567876863376916520),(683,13873068553797801017460),(684,297139463225581012236298698758),(686,708163969235181989925675720736),(687,1013430876934512797),(690,10470162465),(691,1117024658647949328),(693,1504246261309030447),(695,9187491973536373014685),(698,576519582752784426),(700,1062978719843696715),(710,33853944816841031007174696),(711,1135043455203942416),(713,157240296472590),(718,111225898279994890541080593),(719,100954161410922488376451086),(721,1080969473349263407),(736,111225898279994890608189487),(745,100616656707630),(746,14832787611),(764,139104865886381),(766,1134986279256711183),(779,136904768684149),(786,14020088508102268911676),(788,8855486591412219510928),(795,3473536),(807,213856219643910),(809,216055242899462),(810,218254266155014),(811,213308745809960),(812,222652312666118),(813,224851335921670),(814,224853617901608),(815,1008919579114192929),(816,3449143),(818,3514655),(819,3547451),(823,9150666050926625685601),(826,25994783138088232987738118),(827,216057524879400),(829,4722830383870988599310),(831,3514649),(834,123709823328401),(842,220455571390504),(843,3539072),(844,7504798598752546588746912274677800),(846,70376529477682),(847,3186983),(849,1139544862251368625),(850,3186987),(855,16711876713),(857,1771099123350495215630),(860,139104932790485),(862,3186995),(865,3350835),(867,136904768757975),(870,3547447),(872,11806479192865622065184),(873,1914056233065988110),(874,12953321521),(875,576493741612130330),(876,1053965470992777249),(880,3088705),(882,8855486620552029077654),(883,3547457),(884,3219787),(885,3099395317538511470598),(887,3285329),(888,222656742391880),(889,224306009833544),(890,3318099),(893,11806479192865622130736),(898,3481935),(899,3514703),(902,1288077325875019802),(904,3187027),(906,1824024375511933004),(908,8855504605810728960144),(909,3449175),(910,3514711),(912,9298280541413661106343),(913,4575211411229903487004),(915,37783396497502685851615297),(919,916151798998420677817390448690),(920,777520038636113978410867761199),(922,11806492703664504242205),(924,123158188458017),(926,3449191),(927,3481959),(932,3416427),(933,1318502717786347765770225310580742),(940,10469515297),(941,105563586494497),(942,36573880323514957748928556),(943,13577312604388663763017),(945,9298086840439994327101),(946,9150639008432972570679),(947,3449203),(952,1053945129088696492),(956,15033958433),(959,53330676514872),(961,68727597662268),(962,563012083009585200),(963,1121520016233603229),(964,927827295346475041),(965,36573289955642605348159528),(967,75264118786712700137881800),(968,3440768),(970,576493741612089370),(971,1842040971433844776),(972,12322888959833724805134),(989,100949475365906288218857486),(1020,91281500304216125042147366),(1022,131955220553809),(1023,61484056360821860128728594972676866118),(1027,117659959230487),(1067,16174817326),(1091,864786795631353905),(1092,100949475365906288218857546),(1093,1360149213027319825),(1094,123708548259985),(1095,1288061931168702478),(1096,2941231),(1099,576496490458251296),(1102,3449209),(1103,17531416866987303042629638),(1104,1585320401054597185),(1105,13872496542763753201752),(1106,139104395731117),(1108,927847086018904097),(1110,576493191587774490),(1112,15053052124237174284313),(1113,576514084523606048),(1114,13872496542763753201720),(1116,576519583088295974),(1117,1572993),(1121,3547423),(1122,37480722275694266527842348),(1124,11142297321521979711530),(1125,100617059221639),(1128,11806425149669892284448),(1129,3506304),(1130,19646963250823611354791942),(1131,8855301932278463569979),(1132,1441257446358351928),(1133,12282380311),(1134,123158188490785),(1136,123158188392481),(1138,1020099166546597742856454406176),(1140,11437526296992653131814),(1141,544971292731113504),(1142,12322888959833657655343),(1143,1288082823433101326),(1145,123709622419609),(1146,136904768675993),(1147,136904768757913),(1148,3514721),(1149,1139543211977146528),(1151,3416379),(1153,576496490189815840),(1154,3099395317540793450536),(1155,1139547610023583904),(1156,1139534414675706009),(1157,139103322218696),(1158,3481903),(1162,2547999),(1163,96718788444595699669467183),(1165,7969808679346547925142),(1167,3547439),(1168,16644964481),(1169,3416445),(1171,67707852753721205614714937),(1172,1121520015696437393),(1173,213310893555784),(1176,12987052816778052313120),(1177,842269349062525062),(1178,16174817455),(1179,16107184253),(1181,1139543211977187537),(1182,1139547611097473240),(1185,1085491220019650705),(1186,138555109933185),(1189,15101075609),(1192,8486340029205837258813),(1194,1053968771675086944),(1195,14020088509751603503133),(1197,1771099121151471960078),(1199,118211795427475),(1202,70370891841550),(1203,1035933474257379361),(1205,3481969),(1206,16644833409),(1207,96718788228417968880746513),(1208,126456051392551),(1210,1974350),(1211,213858971246598),(1213,14564352146),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1217,11142315338119445266446),(1219,1666400589724663858),(1220,13577348635934797389872),(1221,1396148323836420118),(1223,9150639005139001606187),(1224,13208332681418425950255),(1225,15975704609030874193934),(1229,106114617417873),(1231,102816619380883),(1234,3481963),(1235,123708816728209),(1236,1135012669683630113),(1237,4722848401019082522671),(1240,1135020363916157006),(1242,8486470661086043586694),(1243,1080943079768596527),(1245,8486322008206566809616),(1248,111225787599529898595065903),(1249,7084252354570109820987),(1250,118211594215559),(1255,33853944816850376856051752),(1256,123709622509772),(1257,8633859946850014077069),(1258,136904298930380),(1260,129758144315562),(1261,916151800548483178192161341490),(1262,123709555318944),(1263,123709823721632),(1267,68727597629496),(1268,576514084792107040),(1270,11806479192865420607517),(1272,13356005721448725102666),(1274,12953297049),(1276,1288061931168702486),(1277,896344759624742151614636867626),(1278,123705595469969),(1281,3408000),(1283,563013732679901244),(1284,1139534414675976345),(1285,576491542320398358),(1286,1135041810701648007),(1287,576490992228941846),(1288,8486475169637500305608),(1289,9298240005718076661856),(1290,111225344855148633803726895),(1291,136905574064343),(1293,544999334170386520),(1295,12550750355),(1298,13208413754460270772294),(1299,14161469587),(1300,136904701575337),(1302,75264635367604908268863694),(1305,61147003124512628533347499552801423432),(1306,891425031574052344718489616454),(1307,16913399937),(1308,1396163716999209010),(1310,1288072926284955665),(1312,96718234826095207838384153),(1315,8855473083357954695207),(1316,70370891874326),(1318,138554573062273),(1320,1581105),(1322,1135043459364593742),(1323,203426093613138),(1324,123624987840968476690931730),(1326,1504253408134668358),(1327,203421664575586),(1328,563012083009781840),(1329,827016490278240978391219650574),(1331,16711876725),(1333,562985691509030944),(1334,562985691509047338),(1336,37480832969660159670714408),(1337,114852675792886373922201692),(1338,118761685942470),(1339,132504104468625),(1340,972895730301067417),(1341,70376529608786),(1342,576514084792041504),(1343,1378133375638200343),(1345,576504186167099414),(1346,118761685434439),(1347,1630361895557636173),(1349,14020088512500718198876),(1350,1288055334098911249),(1352,129205166907531),(1353,132506251927705),(1354,8633918497494803005611),(1355,1288131758478589974),(1356,14430118089),(1357,127008090284233),(1358,128646820257835),(1359,32038452888361113923944458),(1360,1288059731944095769),(1363,136903762043084),(1364,96718529974000387191210001),(1365,136905372664009),(1367,139103993299117),(1369,9187518998982964994201),(1370,968374537145409671),(1372,162179173138438),(1375,1288115259294613518),(1376,968382781602865235),(1378,136905372663977),(1380,8892393620597372199057),(1382,15101075601),(1384,112443752373287389384835154),(1385,8486466127797655748697),(1387,1504245711217672239),(1388,544988887400448032),(1390,1842034374364004401),(1391,4612194960923368480800),(1392,1288077325875019790),(1393,111230362982079011971014764),(1395,1396163716932059174),(1397,576487143736950822),(1398,13355924648406880313355),(1403,139104932790453),(1404,139104932995265),(1405,1139547610023592096),(1407,576493741612023834),(1409,4722830383871055749134),(1411,138555177107636),(1412,1771099123350495215633),(1413,32038674276311596202786826),(1415,1013428126947156118),(1416,1116992771535577142),(1417,224854087524358),(1418,11806479223652350337056),(1419,1747432393037717551),(1420,123709890822301),(1422,1819489987075645487),(1423,129205167055002),(1425,1013430876330262673),(1427,134702389682322),(1431,11142342363015744405542),(1432,127005875363990),(1433,1396148323836420134),(1437,4464621008333423632416),(1438,8855274904080005603375),(1439,508942496047685664),(1441,16174817453),(1442,28110587807869520008265734),(1443,12618608822715979259926),(1446,8486511180284925698087),(1449,15704318051),(1452,113259361722383),(1456,12322934001327489499150),(1457,927843788289327131),(1458,1080966175620202523),(1459,871584748658467005222938746912),(1460,62266542601580736218923030),(1462,1288142746280001558),(1463,927847080649941007),(1464,164378196393990),(1465,17531121683048928624328710),(1466,6899902037667010003090),(1468,139104865845428),(1470,127558852591782),(1472,4722830402015615115286),(1473,136349643186265),(1474,864770297587572761),(1475,12987016787981905813536),(1476,138553498763357),(1478,139104597450929),(1479,9298172441827256565916),(1481,1139544862251368620),(1482,123709823385689),(1483,1121530463741853863),(1485,111225640025577860217970735),(1486,891425033308082321392344514600),(1488,136904768757964),(1490,12323073621713641726031),(1493,13355929156955920621615),(1497,9150548933144977547322),(1500,132504104591520),(1502,1080981022584717456),(1503,11142090152090762821673),(1505,8597218685024632193230),(1507,16443400338),(1511,132504104468526),(1513,1085491219280551951),(1515,1288072926284922897),(1517,1837521980254421017),(1519,132504104632497),(1520,8302025744398761451680),(1521,1013428127618662560),(1522,927841582420713487),(1523,23575750664013640577925126),(1524,1612347497450889254),(1526,10201727009),(1527,9298194954321929101383),(1529,9298276032309361516649),(1531,127006076756137),(1532,14462490573459618586630),(1536,1581089),(1537,9298167937122211668057),(1538,9150639029324163661929),(1541,10470252679),(1544,1612416766884765734),(1545,6125540257300004097690147737665578),(1547,130870942632526845019684878),(1548,118209782366361),(1549,139104395952301),(1550,1892398),(1551,842273747646120104),(1552,138554908500148),(1553,1135039055613829232),(1555,842273747645841542),(1556,12953444521),(1559,7626800101776549144912080545464376),(1560,224852074258438),(1561,1841985993033531402),(1565,842273747176317063),(1566,8782600290678451883182326737420302),(1568,9335169525961721282732),(1570,2351232),(1572,70370489188366),(1573,16322417233370934451429382),(1574,118209782366355),(1576,576496490458316832),(1577,102816082665619),(1578,8486430115490425069607),(1579,10469466139),(1581,15435915363),(1582,1974318),(1583,4722848400468722704410),(1585,8302025739450220544153),(1591,9150620988537844391975),(1595,1396163716999208998),(1596,6125438744705404038538038238920710),(1600,1819518574713471015),(1601,1008919572671488015),(1602,1117021358502240355),(1603,307042983687456023622700843014),(1604,222654258888719),(1605,1360182748199043086),(1606,1013431426757140633),(1607,1035911484024561697),(1608,106114617442449),(1609,1080966172666945587),(1610,106114483224721),(1611,12483526683),(1612,10551929466764516515865),(1613,1824026575072108616),(1614,1139534415279661201),(1616,1837537373954220104),(1618,127005875183751),(1619,75264635318065312367788238),(1620,10847144907794660253719),(1622,1914089222441812010),(1625,69521020050158875686846614),(1626,136905574195431),(1627,136905574064281),(1628,1013428677307007121),(1629,1013428674152865937),(1632,1013428677642551441),(1633,213858702778378),(1635,16712106089),(1636,576522881690370096),(1637,891425031574052344718489354278),(1638,11437526291494759424041),(1639,767614100285683728870908674075),(1640,136189122091238943172161781766),(1641,2176950012070290743302),(1642,9187491980133442781341),(1643,1121520016233332893),(1644,123708011577489),(1646,1013430876330533009),(1648,9150512907648506642489),(1651,3506368),(1652,9335174029561080225960),(1653,13429788193594314154028),(1654,927827290380312609),(1655,936862535235256395),(1656,492749472607348385689250130003689879191592),(1657,508942495779250208),(1658,1010267275345448851108805279782),(1659,7261399777570449922909246547361830),(1661,2398310943704054120463),(1664,12282282007),(1665,15101075613),(1666,9150404801458388541468),(1667,1288072927291588630),(1669,11437823583498474553399),(1670,136345952133207),(1671,1080969475833340078),(1672,1053947876390813729),(1674,1139534415615172753),(1675,139103321661585),(1676,14362787863),(1678,108202661326189092844003375),(1679,195614173428622344027323498511),(1681,11142045110595588571147),(1683,1139547611030438069),(1686,59822521210098784730594229708680224808),(1687,15090724712026558668814),(1688,1486232412488294410),(1689,1837521980254511180),(1692,70370891874318),(1693,1080949679992610849),(1696,3408064),(1697,12886179873),(1698,3099395317539249807366),(1699,1288129554824822810),(1700,1080943082922696719),(1711,2914878330061172637728),(1714,15975704552955713871886),(1715,1139534414742790297),(1721,91276150149420264703877134),(1724,37782510950181813489213480),(1725,134702188298408),(1728,4612194984015663063088),(1729,16107962497),(1730,1121528812796190873),(1734,8855491110951476633678),(1737,13208350699117684908079),(1740,16913268865),(1746,1139544862251368629),(1750,1080963428250927248),(1752,927843781712404495),(1754,12953264273),(1765,11142887295272188502030),(1770,16174817425),(1772,10201260055),(1780,9298275989428407902297),(1783,9298212957725321977899),(1788,13824811023),(1794,9298240005716868702286),(1795,54407565547911714012545164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc01981ab0f7d 0x17445d809b01e2 0x217c10582c900ca 0x21a2019c2410402) (w 0x22446c940398072 0x18f440a403f9192 0x10e45d80271016 0x3640218cc7007d)) (q (w 0x25140de82cf196a 0x22ec142828b04b6 0xb3c0198039171a 0x22ec1458285037a) (w 0xa146bd8b8c807f 0x204a02ec8bb0516 0x3c4032c8150c72 0xdb408d858f1612))) (q (q (w 0xd8c45d802702fa 0xa3c01f805d0137 0xfe12d80331176 0x6b405a81251611) (w 0x4744a582c902fa 0x96c01988bb149a 0x2b346d6405d807e 0x90445d8027056a)) (q (w 0x2c242b34119807e 0x5f40d581ad024a 0x96c45d82890592 0x12fc06a8114823b) (w 0x1a8c167811d1296 0x22ec01381190022 0x360c02e803f0066 0xc445d403f807e)))) (q (q (q (w 0x4561b088ba80bb 0x20c05a403f807e 0x60440386b28233 0x47645d80270106) (w 0x19645d802700c9 0x3ac07880c31099 0x22ec184895b15c2 0x56c04180430072)) (q (w 0xa3c46486b50cca 0x22ec0e4811504b6 0x169c06c80430066 0x72404181508073) (w 0xdb408d80650b1e 0xd9c45d404382fa 0x10e01980390086 0x10e02185a710b9))) (q (q (w 0xe40218cd91175 0x19607887be8087 0x10c147825b0135 0xe645d80390066) (w 0x10e45d8af912d9 0xe204dc8a50ee1 0x19c45d40438086 0x1ad4332814c80cf)) (q (w 0x5f412d8b59049a 0xcc064836306c2 0x10c033897507da 0x90401f80390136) (w 0x2a5419540399176 0x19e01c8d828087 0x1ee40788c0102f1 0x22ec01387d71296))))) (q (q (q (q (w 0x30e09f817a8137 0x252c0bc817f0f7d 0x192061c8bb0186 0x19601388011296) (w 0x300444740d99176 0x93435a86651176 0x30c06c803304b6 0x93435a86650136)) (q (w 0x454021803304b6 0x19c0648241007e 0x1b1c08e40439176 0xa4c05a839303f6) (w 0x9041b181ad034a 0x22ec25b894b0066 0x19e12d8039149a 0x16c447863b1049))) (q (q (w 0x22ec0be81a50726 0x8cc1958363149a 0x93435a866500ce 0x22ec01f803304b6) (w 0x22ec1b080390086 0x10e01c8920807f 0x7ec30c84bf08c1 0xd8c1b0817d035a)) (q (w 0xe401980271296 0x2d2019c0431176 0x16e5ac8083120e 0x22ec0d683a10231) (w 0xcc021803f0072 0x6b464a40338592 0x16a033c8bb0232 0x18ba02dc8bb192a)))) (q (q (q (w 0x45438c80470a32 0x6dc033805b035a 0xe412088bb0066 0x3522019c043007e) (w 0x16e04187ad0c8e 0x16c08a80791175 0x10c5268d27007e 0x16b4019c0390066)) (q (w 0x3c449b827a8073 0x7ec5d0403f816a 0x165c2ca83610526 0xcc12088bb0c5e) (w 0x186402386288087 0x904021851906c2 0xdb401c87c7007e 0x22ec16481ad02fa))) (q (q (w 0xcec14f83208073 0xe601c805c807f 0x2482019c5a50065 0x2132019c0330072) (w 0x252c01940398202 0x2be46cc40339176 0x360a021c8bb0066 0xcc4b680430066)) (q (w 0x45414089208067 0x10e45d80330fea 0xcc3fa82790229 0x349c61481bd1176) (w 0xcc3fa804315f2 0xcc27f40439176 0xcc42b40438086 0xce0218a371176)))))) (q (q (q (q (q (w 0x3112021c4110915 0xfe441b40478066 0x225a02dc83b106a 0x209441b88d71a76) (w 0x33b4415405d8066 0xcc04a8d3880cf 0x20ca04dc83f00f3 0x245a05ac7af031a)) (q (w 0xcc5b440c38066 0x3660198a828193 0x332208ac03311a5 0xcc4b241198066) (w 0x476117858c8237 0x48e0c681890f35 0x21e2099c42b1039 0xbcc1e84151980a))) (q (q (w 0x283a0adc1eb054a 0xcc45682a50492 0x12bc1f38d4482bb 0xcc1af41618952) (w 0x606019835882f7 0x18320cbc0330c15 0xcc30341b18066 0x7ee0198608836f)) (q (w 0x1712119c0330b91 0xcc2e3424d8066 0x9ee019862084f3 0x188a140c0330a25) (w 0xcc1ad42858066 0xa2601985ca850f 0x282a145c03313d1 0xcc28b42938066)))) (q (q (q (w 0xad601983fe855f 0x1e42164c0330d2d 0xcc50142cd8066 0xbfe019863685eb) (w 0x22ca19dc0331491 0xcc45c434b8066 0xd6e0198a7a86b3 0x1e521afc03314f9)) (q (w 0xcc4d5436d8066 0xe4e019889686e3 0x25ba1cec03315d5 0xcc58143a18066) (w 0xf1e0198afe874f 0x1b5a1ffc033185d 0xcc5b344458066 0x116e019866e888f))) (q (q (w 0x19ea0d7c033035d 0xcc28444618066 0x12260198c1688db 0x30f2245c0331205) (w 0xcc39a448d8066 0x129601988ac8943 0x3a191c0330645 0xcc5c0400f8066)) (q (w 0x13160198574896f 0x45a26bc03315c5 0xcc62441178066 0x13ee019851a89db) (w 0x1a72052c0330149 0xcc19f45098066 0x14460198c50867f 0x317a289c0330b39))))) (q (q (q (q (w 0xcc53945178066 0xed601983b48a33 0x12aa175c03305d5 0xcc0a544ab8066) (w 0xc2e019830a8297 0x12ca014c0330051 0xcc0c744b38066 0x4be019812e831f)) (q (w 0x11ba095c0330255 0xcc2e0446f8066 0x5b6019816c8a37 0x1372148c0330521) (w 0xcc1c544dd8066 0x1076019841c8717 0x95a135c03304d5 0xcc15042578066))) (q (q (w 0x10e601984388543 0x113214dc0330535 0x221c64540338066 0x14fe46b8824889b) (w 0x21ba2a0c6610599 0x17940fd45439bd2 0x159e17d85108aa3 0x32b22bac2a50525)) (q (w 0x21142c7c2ff0a4e 0x316c2b845919086 0x216a2cac2ff134a 0xa94573459d9a1a) (w 0x16de24b84dc8b43 0x170641183591041 0x2fa20d5c1ab0249 0x4dc13c45c38a8e)))) (q (q (q (w 0x1c4422541378466 0x171e0dc8ce88b8b 0x208c4108d931001 0x2c620c80b08b93) (w 0x172e40182a500d9 0x57a2e6cd931005 0x173441a45cf8ed6 0xa9428b45cd9066)) (q (w 0x12462ea84908ba3 0xd9a0c9c19308a5 0xad436f45d597be 0x28c63141818302) (w 0xee01d8b1900ea 0x136a03ac1a31975 0x2f842af40a393be 0x10a45f144db834a))) (q (q (w 0x69426d8b1909e6 0xcf619e851e8853 0x136e0d2856f0f0d 0xf966b383e50c5d) (w 0x2b22043c087074d 0x24ec57d443b8876 0x2372279c17d0a06 0x10ea281c5f915f2)) (q (w 0x13dc60d443b8ac2 0x140c470859b0876 0x17e427985f915f2 0x13ce04183a68877) (w 0x57a27bc1c90739 0x19743b587471a5a 0x140e17982f90d2a 0x7242b0c26119ed))))))) (q (q (q (q (q (q (w 0x16ec24585ab0fea 0x140c166873d044a 0x18ac2f185dd053a 0x166c112861b0b76) (w 0xb343b3873d0876 0x20bc2d285ff16a6 0x10ee2fc885d1686 0x15be0fd86e1050d)) (q (w 0x15ba21dc5a70875 0x11d4098456f85fa 0xb8465482de8263 0xc2618488e088eb) (w 0x6163f0818510b5 0x1f1a0aec15d09d9 0x166e3f0817f82fe 0x1f1c2cd818b09a1))) (q (q (w 0x17720c5c5651a2a 0x612268c5291902 0x2df441941858316 0x1514226812d0a66) (w 0x45408c891f0e0e 0x1fc42dd85a30592 0x4b20c5c7a50822 0xc0c4f3412d86ea)) (q (w 0x14ce17e82868823 0x20ea2b2c05b1071 0xbd22cdc2191386 0x163a2f6c6251246) (w 0x100c12645ef8afa 0x17ce24b81b68be3 0x17d617e849f0975 0x8ca2fbc1131195)))) (q (q (q (w 0x13ca119c41f04e6 0x2e143e3426984d2 0x33cc40b44f38246 0x300c44145fb904a) (w 0x166c10c88168c07 0x22046f7888a8433 0x181610584608b37 0x7ec0d885e50c05)) (q (w 0x135e2f184d68c0f 0xf2304c3531a15 0x18360dd860b9876 0x1b42307c2db0915) (w 0x184619c83b702b6 0xbfa30fc18d0915 0x8a458546218e7e 0xc4619b83108c47))) (q (q (w 0xf942908a930881 0xf964ef8d171212 0x3b4619444189ea 0x187e139861e8c4f) (w 0xe3629a838d0bc1 0x18a612e82610cb9 0x1ce43ad81f30245 0x18d65a284828247)) (q (w 0x1b7c1e181d50a21 0x33846794637856a 0x2542444639908e 0x18f6133863b8592) (w 0x193a31fc34f0c72 0x330a046c093011a 0x2341288079009e 0x23ac05c82bf162e))))) (q (q (q (q (w 0x21fc0ea82e305be 0x18e431f8811148e 0xbfc48682cd0cc2 0x5da049c34f0c6e) (w 0x330c6448251009e 0x2e415f8b17163a 0x243433282e905c6 0x45431b88eb0cc2)) (q (w 0x90452382cd05fe 0xd3c0ea887f1022 0xe640db42e98b66 0x5d22a6c54d0a6a) (w 0x339a31bc2e1122a 0x223a31fc56b0e0e 0xf1c3328641848a 0x1fa4412811500ba))) (q (q (w 0x17641b8d3b0a7e 0xd2a321c7470aa9 0x19621f8c4fb07e2 0x28e41728c81039a) (w 0x33ec1ce46458202 0x191e17f890d1306 0x2aa324c52710f1 0x10bc1f480ad0076)) (q (w 0xcf464681988077 0x54c64b40ab833e 0x3962dd80e4815b 0xd720ccc08f0cb5) (w 0x1b9c48f81771ae6 0xcf667382c90cca 0xf1a1f4c3eb11c1 0x7b443d43c7827e)))) (q (q (q (w 0x21f440788351046 0x192e15382e487d7 0x2fa2326c32310f9 0x297469946218c42) (w 0x194607d847d14b2 0x198e1cb83d31689 0xbf40cb85d905c1 0xb861f8811a832f)) (q (w 0x122c1a3830d0cad 0xad436f8b150726 0x206464c87be87e3 0x1f4c0238c988bb3) (w 0x2d9402e40479096 0x19a61de8aec80bb 0xc82335c29f0385 0x1f3a336c31f009e))) (q (q (w 0x6440c4886b13fa 0xe0641b8d3b0702 0xb661b682d90675 0x205a337c04b153d) (w 0xd4c18f46718322 0xb2433086671316 0x163a339c2a5059a 0xb0408a46798542)) (q (w 0x324c40842c186ee 0xc0c07886368cf7 0x137c24a4637854a 0x1a064cd87aa8cfb) (w 0x10141fb83cd06bd 0x2fda1e6c1150e0e 0xafc14341d983b2 0x23121fbc2ab060a)))))) (q (q (q (q (q (w 0xa0450a84a9095e 0x1224399876107be 0xf7e206809504ce 0x412254c10f1661) (w 0x79413a41058ca6 0x23ac4748333066a 0x122416444af8a66 0x1a1e07880d88d07)) (q (w 0x1a26101820912f9 0x104641384111051 0x6d2345c3030999 0x2a6458c468d9912) (w 0x13be26084ee8d1f 0x207a348c96710cd 0x1a3c28f46718ce2 0x315c222468f93a2))) (q (q (w 0x1a5e0c187d88d27 0x15d622283530ae9 0x1fd234dcc010ef1 0x3004417425984b2) (w 0xdcc06981648d3b 0x42406e895f091e 0x5961c884908213 0x27743478c011a85)) (q (w 0x5f409184c10a46 0x48e34e869b1802 0x1f3a248c68f17c5 0x125c49387c309f2) (w 0x1a3e091861911ea 0x1060dc8d0f0081 0xbec2b3838b0bf5 0x159e13386828717)))) (q (q (q (w 0x36c10182d7063d 0xd4c246808d0cae 0x247c1ab82f905e6 0xb5e36a83a6811b) (w 0xd62246c0911625 0x131234dc015002e 0x2efa351c04f00a2 0x85c3fa46ab83d6)) (q (w 0x1eac042883e842f 0x3e024800e8d5b 0x304a33ec67d0515 0x2c7c3fa46b1866a) (w 0x1dec1f188648d6b 0x1c6c0cb848287c7 0x18d20cbc89d0cc2 0xe5c00b804907a6))) (q (q (w 0xcec08d828b0e3a 0x137442d811509f6 0xa2c331834a89bb 0xcec08d8049002e) (w 0x5e08a871d0906 0x19fc33286df001d 0xad419d811b09b2 0x3e4178809022a)) (q (w 0x1c7442080170909 0x219a00bc115096e 0x5e00b884305c2 0x22c0bb80510581) (w 0x2974204824b0196 0x3fc461871b0e0a 0xb3417f828b0696 0x32e1bb84b70592))))) (q (q (q (q (w 0x742160c0eb1661 0xd440ad42e19572 0x13b2241c98b02b7 0x1a84329808b0286) (w 0x262c172830103a2 0x74616486cd054a 0x21320cbc19710c5 0x29741fa44858b3a)) (q (w 0x12de5c3840d06ee 0x13ee08080cb1009 0x167642184f910e5 0x4ae2f182990255) (w 0xef43cc80910dd5 0x103425b8a5d090e 0x121e5c383771112 0x167225bc4190695))) (q (q (w 0x1eaa00bc01709f6 0x62a099c8650266 0x143c24487a5025a 0x93c0df81150e0e) (w 0xb2448f87f50b46 0xf2c37f83c0825b 0x18420c5c0510cb6 0xbd447f82b50dbe)) (q (w 0xc221e5cadf0783 0x13ee0be83099922 0x11d22cecd190675 0x8f4127439f873e) (w 0xcc42f423d84a2 0xb06160833a8067 0x2132090c4970241 0x345c092447583e6)))) (q (q (q (w 0x62454987c68c23 0x1de431ac82f1a86 0x6cc4f388288ca7 0x2a4c0334663904e) (w 0x1fd232fc0a70cbe 0x2132160c0790582 0x95c5c187f50952 0x216c20684f9025e)) (q (w 0x169c41f886310c2 0x1144235806a8953 0x66c2478a9b0212 0x1eac26f80eb00d7) (w 0x2e0c14988d9109a 0x1b9c139835f092e 0x13e415282fd0bea 0x202416488eb081a))) (q (q (w 0x2074431886110b6 0x4262d384a9107e 0x327468b81f30145 0x15ec28987ab0346) (w 0x219427a862f0c5a 0x11dc1608339192e 0xb243738861103a 0x1eaa051c2b50eaa)) (q (w 0x219402282c19a2e 0xbf40f6898b0c3e 0x1b9c36680a31012 0x207443188610592) (w 0x28e2d38109107e 0x426139841f11c9 0x7b627a81a31645 0x1de4051c5b30145)))))))) (q (q (q (q (q (q (q (w 0x13c44fe87c6883f 0x107c05181891a86 0x82c60940a3905e 0x10142728280883f) (w 0x10165ed83b48503 0x114614083050cba 0x84a235cb590679 0x1c1c090421396e2)) (q (w 0xb2408a834b1186 0x4be206812e8243 0xcd41998271073d 0x12a60e98d22873f) (w 0x46c13682711a3d 0xdd431f45139abe 0x19fe68b879c8beb 0x48235bcd170f49))) (q (q (w 0x320c2b34121881e 0xe7e1cf8532881f 0x24c437984a70769 0x22c66143b58502) (w 0x1c8c495888f13f2 0x1b16103831e8d77 0x4fc19b82d90941 0x5e216cc2b50dbe)) (q (w 0x123419d44a181fa 0x3dc32d448d8236 0x3172246c48d01fa 0x36c42b346c797a6) (w 0x7cc5ac46c9904a 0x45433281790192 0xaf405c83228193 0x7ac09f831113f2)))) (q (q (q (w 0x86428883931a0a 0xb2433381150cca 0x2ac59184f282f3 0xebc25946cb82fa) (w 0x289c4da46cf80f2 0x217c36787f51196 0x2a5c0758c97091e 0x1b3e08a881d0cca)) (q (w 0x1fd4368c5f7012d 0x1b5e5b6886310b6 0x123c0d788cb1965 0xbba36dc85b0926) (w 0x6bc003897b138a 0x1b5c07586db10b6 0x20fa0d7c1150cca 0x2134242885d0196))) (q (q (w 0x28c0d7885b0146 0xcdc1e341af9012 0x63c1e686ba878f 0x12bc49885e7010a) (w 0x1b7c431885d00c6 0x45433282b50e52 0xa9416687670cc2 0x217c04a8604810b)) (q (w 0x20fc42d808510ba 0x6bc2d280a3103a 0x2162d485bb0c36 0x21820c7c4130fe9) (w 0x95a097c83f025e 0x20220d7c84d0ffa 0x4bc3fa81af0da2 0x4be051808510c6))))) (q (q (q (q (w 0x5dc252807b0825 0x6fc00c81e519a6 0x96c2058333066a 0x23ac17e853311d2) (w 0xa9404987f510c6 0x1b7c042812f05aa 0x198408a8665056a 0x4be42d80a3059a)) (q (w 0xc1c2f380b100ad 0x217425d88a30832 0x127c08b83d310c2 0x25c02c884d04ae) (w 0x15e15a87730e52 0x129403d8247031d 0x640f28cd302ee 0x102c1998335037e))) (q (q (w 0xbf429988e904b6 0x15c40482a511d6 0x199415a86df10c6 0x28c1668661022a) (w 0x21430d812f10b6 0x129c5194057903a 0x103427c8b871262 0x2c620f8870810b)) (q (w 0x23ac17e8b3b073d 0x1b7c439880d054a 0x45e1668661056a 0x273a097c11d04f5) (w 0x2c54142827b061a 0x179419c83b714d6 0x63e40f886d10de 0x9ec18684e50239)))) (q (q (q (w 0x29ac1db8b150992 0x1b7c43285e50672 0x218c40e82b50f02 0x1b7c3c0818f0ad2) (w 0x16ec2b48057056a 0x12b40ca81fa823b 0x1d543b98781094e 0x151c2f282b51436)) (q (w 0x209c41288291042 0x6be051845a831f 0x95e43083cb1011 0x28c0c78865035e) (w 0x6be02b8569023a 0xa64142cc191099 0xc3c1e885530f92 0x199c138845d060e))) (q (q (w 0x1e0c288880b0ee6 0x15bc15a82c914d6 0x286c2a383390e4e 0x21ac43780370bca) (w 0x6bc40f886d10ce 0x15c0518569023a 0x160c1358422806f 0xed41f880b306be)) (q (w 0x1b0c35e86ef1936 0xd7a08ec6bf0d82 0x35e4253875d0472 0x71433181fb068e) (w 0xaac16a82fd0a66 0x15342ee80c1023a 0x1cf43b38749162a 0x16ec37388f90ee6)))))) (q (q (q (q (q (w 0xd6c15a82cd1a82 0x63c16485e5022a 0x208c4148821047e 0x15c432411d904e) (w 0x81c2c28570831f 0xa7c0e18646835f 0x12cc1b881430282 0x9ae43d87f5131e)) (q (w 0x1394183830d025d 0x29ac26485110f02 0x12ca097c339056a 0x4bc2d587f519a6) (w 0xc1c186827b045e 0xad453585110f02 0xce42dd8097001a 0x20342a68904873f))) (q (q (w 0xc1c186833f04a6 0x1cf427284e105fa 0x144409787730f02 0xce415a82cd0992) (w 0x218c2f2839f0bca 0xdc08e85bb031e 0x150a097c0a300ae 0x63e24b860314f2)) (q (w 0x26401a810b005d 0x13e4187884b0fa6 0x220c04b818f0362 0x3ac560402f97e6) (w 0xa4c2f084bb0c0e 0xbc40a82a505fa 0x28943db81bf06ea 0x149c5f981090b86)))) (q (q (q (w 0x21dc441887d1102 0x1d9c39e82b50ee6 0x1d7c650402f859a 0x21fc312841d0afa) (w 0x1e043aa887510f6 0x8d443c4035856a 0x2414293854c812f 0x8bc04b83f910e6)) (q (w 0x132413d84e509c2 0x7ac01a85e5162a 0xbc19c8a6b076e 0x1b7c3b987810e7a) (w 0x47409782b5059a 0xbe01b80570146 0x2a1c01ac4571209 0x2c542a6833f03d6))) (q (q (w 0x1cf43a485110f06 0xd6c36f87730f02 0xb346a0833914d6 0x219c43785e5056a) (w 0x2554434881f10da 0x28c02b8037005e 0x15c467584c4805f 0x1d443b7815f0632)) (q (w 0x1d9c19983350cba 0x8bc2b84037859a 0x7943104057840e 0x1444245803703de) (w 0x13432c40978a4e 0xcec0bb84c50026 0x57c154831b0632 0xcd432e81b50ede))))) (q (q (q (q (w 0x1d9c08a86650666 0x2a4c3e54099859a 0x1f40bb41098fca 0x3bc07682910cb2) (w 0x6d432b827503be 0x1edc24b807480fb 0x3be092898a80eb 0x1f82085cdb10299)) (q (w 0xbc18787c71526 0x82c678411d866e 0x1f9c3f2812f8a4e 0x1ec409787ae829b) (w 0x9840a684f51286 0x122c2d587f504ca 0xcdc1998335023a 0x16942dd8863005e))) (q (q (w 0x20740518d410e92 0x4be1548322823b 0x9740a68641078d 0x19942dd85ab0fea) (w 0xc341838393022a 0x99420b414d8a22 0x13d44a185ab0fea 0x14441c9830f029a)) (q (w 0x35043a4881d023a 0x1694431802f0146 0x37bc1858cf0823b 0x2a4c2d587d30fea) (w 0x16ec10c8333066a 0x35043a4887d1052 0xc44154864c829b 0x1f4c54987ed027e)))) (q (q (q (w 0x1444183830f061a 0x149c1648667029a 0x474414887710fa 0x218c01780a30b4a) (w 0x5361188384823b 0xc341a889890512 0x1f2c0c7c547060e 0x109a0d8c30f0f9e)) (q (w 0x1f940efc4cb033e 0x77c0c7853e83cb 0x6c62b481b103ca 0x13d43d7841508e9) (w 0x21cc3f287cb0c3e 0x14fc46884fe83cb 0x153c4db807c846b 0x22d40fd8c9d0f9e))) (q (q (w 0x18b424a85e3092e 0x1b7c0f2823509ea 0x45433282b50ee6 0x122c19a8333066e) (w 0x14fc30f867e83cb 0x67c5ca8494846b 0x6c40f2823509ea 0x6c615a8755066e)) (q (w 0x19941e3866f111d 0x15ec2f841e5822a 0x68c317852104cb 0x1e6c0f2807709ea) (w 0x151c139826704da 0xad43aa87cf0f96 0x1de186830f060e 0x7963f482730cfd))))))) (q (q (q (q (q (q (w 0x12c00982a90425 0x223c1888245044e 0x45433283c713f2 0x79213ac2c90cce) (w 0xe4c03b827503be 0x218c2b481b10a22 0x207401780a3023a 0x1a8401481ce80ef)) (q (w 0x19dc512801d0f3a 0x1f9c29385c31a2e 0xb3439e853f12a2 0xc3c18687c705fa) (w 0x21842a382888363 0x6c46b3840310ba 0x1d5418783510f8e 0xcd41998337056a))) (q (q (w 0x77e00e8bf88363 0x170c29386770a6a 0x1f9c2a388d104e2 0x1ca148c53f12a2) (w 0x9bc03e40738346 0x1f3c03989b70f66 0xc6e03987ae84df 0x178c28e82650c65)) (q (w 0x151c26688b5092e 0x13d4137861f0636 0x1d5436f80ef0522 0x45433282b50ee6) (w 0xcdc166873d0cc2 0x6c424583350666 0x125c266886084cb 0x13d40cf851f10ba)))) (q (q (q (w 0xcdc0d88265046a 0x19dc0ef8a248363 0x149c2e1805704ce 0x77e3e687cf0f96) (w 0x4fc188812f04e9 0xc1c164866703ca 0x4be1c98511061a 0x4bc27a819f07c9)) (q (w 0xc1c187830d03be 0x6c428883930a66 0x218c017881d00ee 0x1cf415a86df023a) (w 0x28c6a08749059a 0xe2430f807480ef 0xad43aa8219031e 0x1d62b4888110ee))) (q (q (w 0x1f4c3db89fd0fc1 0xe4c187827304ea 0xbc2b480750a22 0x220441480a310c6) (w 0x108203ac11d00ee 0xe5c0e780790b36 0x1c3c35089770afe 0x19dc32b89890512)) (q (w 0xbf418683510cba 0xb2448f82b50eaa 0xccc00e887d1102 0x932097c829066a) (w 0x1bca0cfc2390afe 0x22d456e845f0732 0xccc097848b0712 0x170c41482b50ee6))))) (q (q (q (q (w 0x21dc43e8527144a 0x4be44082cd0e7a 0xc1c186826d1895 0x14441c98533167e) (w 0x289400e819f025e 0x1d443e85270b86 0x1dc43b888117e6 0x1b7c3aa873d0e92)) (q (w 0x28c15a82cd1a82 0x474431802f0a16 0x7ac182807c80eb 0x4fc01f831280ef) (w 0x2a4c0bc87eb05aa 0x9ac12080770fa2 0x1b7c333874900ae 0x350428881eb0cca))) (q (q (w 0x45415a85270592 0x209c43d833914d6 0x186c01780a310ea 0xfe2d285bb00ea) (w 0x1afc13d85850d29 0xc3454982ab0432 0x1de30d809f05fa 0x1d742c18a870165)) (q (w 0x279c0fd834708aa 0x177406080770a22 0x1e043b38749162a 0x35041ad86df0ee6) (w 0x208c11f82b5059a 0x17ca03bc5e51042 0x1f62eb851d0a8a 0x50c3cc80810209)))) (q (q (q (w 0x2dc08487dd0f3a 0x1b1c08d888f02ee 0x45438386650146 0x20621e842d0806) (w 0x20208ec4c11099 0x15ec3e3807d1526 0xbf418784df04f6 0x1e0c3b9878104b6)) (q (w 0x179415a8a6b0a22 0x169401f80770672 0xbe03a80a3005e 0x123c1ba84430ffd) (w 0x1c54426810f14f2 0xc342c38589036a 0x1c9c58a81b3013e 0x1dcc39e876703f6))) (q (q (w 0xb342a384970dbe 0x20844128a1b056a 0x1c54142403f8bca 0x6d41e881b70532) (w 0xce44398adf0b7a 0x154c1424077845e 0x228c1e8845d0532 0x202403b858d15be)) (q (w 0x7ac16486670ee6 0xf64288830705fa 0x1e0413d822f0f06 0x218c2f28339056a) (w 0x153401a407794d6 0x15f4439852706b6 0xf6411787c700ee 0x7ac183830f04f6)))))) (q (q (q (q (q (w 0x1e0c3b987810e7a 0xad41668a6b0a22 0x218c01f83390bca 0x20bc03a80a3005e) (w 0x2e414f8322805f 0x219a01ac33b06da 0x9b43a5403f8212 0x1d66af808b04e2)) (q (w 0x219c3e58d170f5d 0x21ac30887b280ef 0x2c741f8407d9022 0x2c540448c890c9e) (w 0xfea040c2b50dbe 0x27e07f87990316 0x323a087c779005d 0x60c05a87e513fa))) (q (q (w 0x2d6051802f021e 0x22d4251849b0329 0x21942f2812f9436 0x13c43e388611a2e) (w 0x62442680b50c6a 0xad43c087730eaa 0xbc08788630246 0x1efc68b8828805f)) (q (w 0xbc41740b58f46 0xa2413987aa805f 0x21842a282b50eaa 0xbc2d380e70c32) (w 0x39e2d380e70b6e 0x43e42d85a70ff9 0x1aca0bcc40f10d5 0x99c1ef811f0416)))) (q (q (q (w 0x2184112802b097a 0x25440e81bd0f8e 0x2acc57b8a290c36 0x1fd442d86af107e) (w 0x8aa015caf703ba 0x1f0c3138c130ea2 0x12246d880950112 0xf0c28d82c50462)) (q (w 0xf24430826711a2 0x230c4b58b6d154e 0x1ccc39686e7123e 0x216c26384971142) (w 0x14bc01585b50fea 0x15ac41f402b85aa 0x2db4383834b08fa 0x5e442681150cca))) (q (q (w 0x13aa015c02b183a 0x11740b88725079a 0xd2c1af8513091a 0x2b605688090286) (w 0x137c075806b0089 0xb641af85130fc2 0x2184015881d1012 0x169c01780e7021e)) (q (w 0x43c2db885b107e 0x1c34056886080d7 0x454332881d1012 0x1ac426883f10b6) (w 0xbc30d810f0056 0x9c40bd402b8b4e 0x11dc19c881c80d7 0xad436f886510c2))))) (q (q (q (q (w 0x1aa015c5a70056 0x244250406b85f2 0xa7c1e68a708123 0x199c04a84b51756) (w 0xe4c02b8c5d0592 0x149c04b823b006e 0x16ec2ff85a510be 0xb3439e883f103a)) (q (w 0x97c249409790ba 0x41447a84c7001a 0x50407584510f8e 0x1e406c825d0286) (w 0xb5423c85ab0fea 0x29ac0f58729107e 0xad436f881d076e 0x125c286843881cf))) (q (q (w 0x39c42680cb07ea 0x1c1c3c0881d0ad2 0x1ca414081150e3a 0x39e41f885d056a) (w 0x25425a866b1305 0xd43fa86690282 0x217c2d58527035e 0x29ac1db81eb01ce)) (q (w 0x199c3a480970672 0xb246a086df123e 0x217440e802f056a 0x29d201ac83f0056) (w 0x25e1ca83910d72 0x1c8a073c63d09fd 0x185a04bc865012e 0x2984503810f8a8a)))) (q (q (q (w 0x54c04b41798672 0x25e01785f70d9e 0x25c426849d090d 0x217c2938a8702f2) (w 0x1d2431e87f501ce 0x125c22e87070e3a 0xd7c08a8d410e52 0x20fc43082b50696)) (q (w 0xac40e885d0ffa 0xd642d8035005e 0x24403a80ad02ed 0x1ff441f880910c2) (w 0x1d608a866504ae 0x15a401a85a5103a 0x3dc00787c6812f 0x28b42258497098e))) (q (q (w 0x3e221880908f2 0x3c42684490c89 0x12342f184590e2e 0x19a402b80630bc2) (w 0x217c6af82a50a4e 0x207442e883f1012 0x1d2416687670cc2 0xe32007c02f1a82)) (q (w 0x3464080836b0a92 0x125c22e8a8701d6 0xa9428980f10a4e 0x218403a834b06be) (w 0x21743fe883f1012 0x1d9c3a4800f103a 0x17fc1668d410e7a 0x25c01a802b005e))))))))) (q (q (q (q (q (q (q (q (w 0x130c555400f90b6 0xd669980ca8057 0x45438383d50235 0x1d1c5ce82ee80af) (w 0x199408d850701d6 0x18e166873d022a 0x21da03ac3c110f9 0xcd43a5409794da)) (q (w 0x159c59f8143011e 0xad436f806b0ba2 0x18542218a56815b 0x4a407740e79422) (w 0xb3433084c10f8e 0x157c0d58a9681df 0x2a6c48581298a3e 0x54c077881c82a7))) (q (q (w 0x13f20bcc1150cca 0x147c4ee849108ce 0x5ee07581ab091e 0x3a60bd80e9152d) (w 0x130407784110f8d 0x45433280e9092e 0x5ac23640ef82f2 0x4045b687f502f3)) (q (w 0x1994077818b909a 0x3be0138809022a 0x3a20cac1e705c1 0x19940c584bf02a6) (w 0x3a601880ef022a 0x1fd4077c681152d 0x19942368b6d013a 0x131c0224153822a)))) (q (q (q (w 0x110c53385de8317 0x1d9c013818b091e 0xa940cfc0eb059a 0x4040cf884c8363) (w 0x54e40e82a502a6 0x20fc0a0801503a1 0xcec5b682e510c6 0x198408a86650236)) (q (w 0x1eaa0cfc2a5059a 0x20fc02281211b6a 0x67c080884d10b6 0x54c074852f004e) (w 0xb92074c031103a 0xa944c58141032a 0x3a62d980e88243 0xc0c4c586cd07c5))) (q (q (w 0x9f43f080ab0f8e 0x54e08082a510ca 0x1f1c31b8d03192d 0x218c42d81531412) (w 0x5ec260812482a7 0x3a660080e882f7 0x2fb43d580ab0a01 0x67e26d8c96832b)) (q (w 0x13420e7c16b0f45 0x2c4c10186590e6e 0x12d4336831f0282 0xb343b382a5088a) (w 0x7460e382c90cce 0x5740b7c16f1ae5 0x247c0be86d503a2 0xa9408082930592))))) (q (q (q (q (w 0x213416686610b42 0x57601388090246 0x1e22019c03310c9 0x16820e8cc971a0e) (w 0x2134404815d0392 0x333a0aec0270246 0x77615285d112e2 0xb24330891f0062)) (q (w 0x82c0748027059a 0x25f20efc7f510be 0xe3405d82cb0a96 0x1cf419085e10bba) (w 0xb2433382cd0ece 0x116422541e581d6 0x15ca112c5e10bba 0xd7c5c3831d1a62))) (q (q (w 0x1ca437f8ca10962 0xbd43a482b50f02 0x1fc077422b8afa 0x8ac58980fd0236) (w 0x2184432857d0ebe 0x216c42f814310ba 0x199415a875503be 0x1fe0748031022a)) (q (w 0x195c0c581c510c5 0x177466182cb03ca 0x12942938229041e 0x1d9c39e8445054a) (w 0x9c19d80fd059a 0x213442e886110be 0x454332807f0e1a 0x2a1a03fc0e90062)))) (q (q (q (w 0x15ec3af87230a4e 0xb4c26f845d0c5e 0x325c4cd87ab07b6 0x1ca409f885d10c2) (w 0xbd43a482b50eaa 0x892077c61b01d2 0x149c10780030e26 0xb343b382a5094a)) (q (w 0x3dc08a86650e1a 0x3bc42e833b01fa 0x217c074803100fe 0x77a03fc1df10b6) (w 0x1fe2d8807f09f6 0x3dc02582290425 0x5dc0098445094a 0x1140d382d681df))) (q (q (w 0x9a417287ab02e2 0x9c42e886112e2 0x3a416686610fea 0x333432b4045854a) (w 0x218c6668688827f 0x92459982c50362 0x129407b80fd109a 0xcec0bb870d088a)) (q (w 0x19943fa82a5008a 0x1fc1668661022a 0x77e25684b680ff 0x57203fc07f0061) (w 0x1fd20f2c7f50a82 0x19840be815d0612 0x24d403fc07f059a 0x82c01381dc82bb)))))) (q (q (q (q (q (w 0xb2448f82cd0cc2 0x57401887f501d2 0x115c145403190be 0x1424225845503bb) (w 0x80c0f581b5058e 0x72423083a71666 0x1cdc38b82250a52 0x3f40b88b130cb2)) (q (w 0x19840a08143054a 0xb920dac2cd0ece 0x6d2107c7f512e2 0xb34330820f0202) (w 0x6d615287f50ad2 0xd84147813f0f69 0x330c1248b33058a 0x8241018a8d02ee))) (q (q (w 0x129422286650cc2 0x6c41528115059a 0x1fc3fa8101109a 0x3a4018815d036a) (w 0x9c0da833b004e 0xc6074815d0062 0x202209fc5070069 0xc642d80270062)) (q (w 0xc40f2817d1771 0x19d2018c81d00fe 0x1fe08080fd01ee 0x38a0aec5ef0cf1) (w 0x198408d82e5011e 0xdf44bf40e3859a 0x152c153829d02ba 0x7242e482e50b82)))) (q (q (q (w 0x198441188011042 0xb9a0aec2cd0e7a 0xe9c02782270cb2 0x3dc07e817108c2) (w 0x5dc0288b6082e3 0x4c45c7408b8116 0x2ac1d284c10263 0x4940d5884d1412)) (q (w 0x6c601880eb0202 0x1efa0dac0271002 0x2ac4138bb30d16 0x6d454b84db0852) (w 0x199440088210062 0x6d60748027022a 0xc20f2c94b0249 0x73c3fa406580ca))) (q (q (w 0x206403280d917ae 0xc408a8665036a 0x6c44044065904a 0x10a464b41b1804e) (w 0x6d60d8833b0062 0x54e018850b02a5 0x21340a9819f0675 0x6c40328031036a)) (q (w 0x1a2a0a9c0271012 0x217443187c708e2 0x794018419f90c2 0x1120d8c0271012) (w 0x9c19d880902f2 0x1940a981b10062 0x19660085a5008b 0x10a40bcc19f1099))))) (q (q (q (q (w 0x9c40484db0156 0x472055c0e90062 0x5fa08ec1250202 0x10041ee87e111e6) (w 0x337424b82af06ea 0x1ec0be842f1972 0x20240808c9709da 0xc40138123109a)) (q (w 0xc40558153032a 0x27f420381788157 0x9c40481a503e6 0x2132074c0e90062) (w 0x2024092810109de 0x11b401881a5004e 0x2fb20a9c0ab01d2 0x3a60a980e913ea))) (q (q (w 0x202401881ab0675 0x1fd40198db082a7 0x213408084ed02d6 0x9c4048123192e) (w 0x1fd2019c0650062 0xcc68b81d102d6 0x40408a86650156 0x202409180e9109a)) (q (w 0x1ab40188027008a 0x2134404810109da 0x3a464b80450246 0x29da019c0270156) (w 0x2d645e74045834a 0x16a45f6846c80cb 0x20245498125008a 0x1160198031004e)))) (q (q (q (w 0x199409488fb0261 0x454075811d024a 0xcc0228c970676 0xc601388090062) (w 0x4042768a7700c9 0xc4091884d1012 0x325c01980270b52 0x5f40a94031808a)) (q (w 0x9c0228c970062 0xce15089908063 0x116421872f1091 0x1fd2019c0331755) (w 0x2cf4043406584fe 0x15e2043c8190f46 0x87c3fa40ab8af6 0x4760ed87f481d3))) (q (q (w 0x1fd2094c2410445 0x9042dc4131843a 0x5ae12a87f482a7 0x1fd20bcc24103c1) (w 0x314c3fa417f956a 0x67e120843e832b 0x7d20d2c2411b59 0x9044e941ab8482)) (q (w 0x6d64cd87f48363 0x17a0e7c2410ee1 0xec43fa405f8482 0x76e120844c83a3) (w 0x4b20f0c9330fe9 0x904020412d8482 0x5ce0b987f48083 0x21320f2c4fb0fe9))))))) (q (q (q (q (q (q (w 0x53c04641f58246 0x109c0c2851e811b 0xc4017418582fa 0x20a42f283fe8413) (w 0x84e018882e841f 0x186430a83d71785 0x34cc2c58232843b 0x216c26e8cd310c2)) (q (w 0x50400a8b1317ce 0x2b8408085a10092 0x87e42683ed0e1a 0x31e2111c031001d) (w 0x724172814f0206 0x188a119c3190457 0x20841d388c90096 0xcd41158698846b))) (q (q (w 0x33cc1628235054a 0x1b7c1338b3f00d6 0xb24366891f056a 0x2132115c2cd0ece) (w 0xb9424b8651043a 0xa940e484f9170e 0x20c441b882b0706 0x1ca401888171066)) (q (w 0x1c1c16486cd056a 0x8e61668767022a 0x151408c814d04f1 0x1d5430d82d50d1e) (w 0x4661628267056a 0x33cc08c822b1099 0x17fc5208b3f00d6 0x8e415a86df0c36)))) (q (q (q (w 0x536263821c8233 0x53c120c1030c9d 0xbec3e7814d109a 0x2ccc17280db0296) (w 0x209452388470cf6 0xb5411c811910e6 0x1d9c16486cd123e 0x13fc2b485af059a)) (q (w 0x2e45b841198412 0x12c0098229042a 0x232459982df05c6 0x1a620a5c1c9074e) (w 0xcd459983330382 0x30c0a58821054a 0x80c34c414d84ce 0x2dbc3dd4239863e))) (q (q (w 0x20cc41888371056 0x93608a87070062 0x30e133814b0185 0x206450a80ab1111) (w 0x90432b40ab903e 0xa940a7820305ca 0x30c17c82f30156 0xe9c464804b0402)) (q (w 0x99c29585690392 0xbe417982388157 0x2084152814d06a6 0x8242ff85690156) (w 0x2cca055c1f50c36 0x2365238847011a 0xb5412680ab104a 0x247c15a87550dbe))))) (q (q (q (q (w 0x1c1c16486670d9a 0x13fc1668767022a 0x2ae2d7811903ea 0x1684386801519a5) (w 0x269c3ad411995c2 0x61426989d509e6 0xe2c01480b48297 0x1e9211cc031102e)) (q (w 0x72413482e50c22 0xb243668833106e 0x12fc2d7821c8483 0x17fc2b4822b109a) (w 0x82416687670c36 0xb94014807c849b 0xa94120824d148e 0x186c16a80310472))) (q (q (w 0xb2436680ab0a16 0xbcc11a407d89fe 0x17ec1338b3f00d6 0x1b7c0188817104a) (w 0x8d6164891f056a 0x3d210ec4bf0439 0x87442680430d6e 0x20dc41581c905ca)) (q (w 0xb2436682d51066 0x10e15282cd0ece 0x21c037c06f0865 0x2ac410890715f6) (w 0x1f40be820909fe 0xb94009864e810f 0x195c0e483a7029e 0x19b418f82030d32)))) (q (q (q (w 0x5341a982f905e6 0x3d615281f504ce 0x21c4838043011a 0xc403e817d03ea) (w 0x186c2ff856905aa 0x247c15a86df0156 0x1d9c16486670d9a 0x10e10484ff059a)) (q (w 0x110c29c810f0a11 0x3ac249848f06ea 0x1cf416486cd05ca 0x25dc077407d859a) (w 0x8b419980fd0cae 0x230c3bf848b0816 0x25dc19d40878592 0x1f432b82db039a))) (q (q (w 0x87c1c984c7066a 0xbec179815b0fa6 0x2204007806b010e 0x84c1e0886f10ee) (w 0x1d5446186cd0cce 0xc415a82c90dbe 0xa9402182090ad2 0x2b7c4324087903a)) (q (w 0x8d4021821310c2 0x21e043808d8ad2 0x213403ec4c700f9 0x8ac3e980ab8392) (w 0x17fc56f8a4110ee 0x3be15282b50dbe 0x21c087c0310ef1 0x5361d68424810f)))))) (q (q (q (q (q (w 0x10c2b483c110c9 0x1e8a0adc81d0426 0x5f434b818d080e 0x5f466a86ca8407) (w 0x1a4c2038132843f 0xe0410188650672 0x82404380430062 0x56c021c17d0426)) (q (w 0x19b43274087811a 0x36c172814f0206 0xc41018816811b 0x1694021808682b7) (w 0xb1417c82328087 0x247c1c9848b1192 0x2062043c2c90d9a 0x28a101c8211a3a))) (q (q (w 0x1cc437d40a38062 0xce437386cd0cce 0x40c0e382e48467 0x10e2d68042846b) (w 0x57a11cc0310ce1 0x1da43a58527035e 0x25dc0a1812105e6 0x404570870d1472)) (q (w 0x1d2416486cd1186 0xb343b382a505ea 0x185426384d88483 0x177404c85e30a22) (w 0x1d9c15285ff0a4e 0x1b7c035861b059a 0x217c018885d056a 0x93610988610086)))) (q (q (q (w 0x168400a824110bd 0x1ac126884d15c2 0xad436f821310c2 0x10c16486cd1186) (w 0x90640e82090bfe 0xc4271800f0425 0xc540a18574849b 0x168451c81e70c8a)) (q (w 0x7d416486cd0202 0x17940d785eb054a 0x11242ee82f50e92 0xb343b385270bc2) (w 0x93212ac1f5054a 0x21c2126c0310ef2 0x21e443d8845010a 0xad43aa872910d2))) (q (q (w 0x45e08b8874810b 0xe212bc64910e5 0x210c08b8513043a 0xa9416a82570a4e) (w 0x1f8201cc2cd0ece 0x218409982d902c6 0xc4126882f0412 0x329a08bc81d0482)) (q (w 0x4042894133897e 0x8220b1c84d107e 0x177422185e30266 0x1d9c01c81630bc2) (w 0x1d4152824d059a 0x9040188117105e 0xe6430881d0086 0xbe018814b005d))))) (q (q (q (q (w 0x83a03ac039049a 0x56c01888270366 0x93415a877305aa 0x25f208bc0750072) (w 0x14d422481e9039a 0x19a42f085eb06b2 0xa5c2e583ab035e 0x20cc41d882b106a)) (q (w 0xbd43a4873d05aa 0x4ce1668767054a 0x34440c684070f61 0x95442e415b82fa) (w 0x4cc432815b0312 0x138c104803103ea 0x48c08b824d00ea 0x173a01cc0430072))) (q (q (w 0x1a6c4bf8695054e 0xbcc11e8b2f0452 0x7242a3854b0786 0x208c40b88250bf6) (w 0xc4410823f0b92 0x247c15a86df05aa 0xb343b3873d0592 0x2eaa03ac0390086)) (q (w 0xa5c2e682950b7a 0xb544198837106a 0x1f3411580aa822f 0x45c152887910e2) (w 0xbd43a4803900ea 0xb2448f82cd0e7a 0x21ec2ff80310086 0x1b7c43c8b3b1482)))) (q (q (q (w 0xe403a8117056a 0xb3439e82f50e92 0xc402182c9123e 0xa541a88b328157) (w 0x4ce15283710392 0x21cc0b1c971165d 0x45c055820b0266 0x247c16a803100ea)) (q (w 0xb3439e82c90d9a 0xe402182f50e92 0x45c40b40758c36 0x1cf4164891f0062) (w 0x10c17a8749059a 0xb0c1ad40ab8072 0x2cbc23f897f0bc2 0x26442a5810301f6))) (q (q (w 0x208c412815d0392 0xb54410823f0b92 0x1d9c39e82c9123e 0x2ac01c8043059a) (w 0x3d417e80c2822f 0xad436f887910e2 0xb2433386cd123e 0xe402182cd0ece)) (q (w 0x7d408b861b0156 0xde433940c380ea 0x45c061820b0266 0x247c16a807503ea) (w 0x2ac01c82c90d9a 0x1ec200881880eb 0xdd41dc83f30806 0x26444f889c1047a)))))))) (q (q (q (q (q (q (w 0x208c41288290392 0xad43aa8821047e 0xb3439e82c9123e 0xe402182f50e92) (w 0xfaa061c0750156 0xb54018887901de 0xe402182b50dbe 0x3be06180750156)) (q (w 0xa941058133012d 0x72404681f4812f 0x21c407782330672 0x30c152809710fa) (w 0x199c01c80ab00ea 0x10c164891f0d9a 0x50c00a81208073 0x16840808ae10e1a))) (q (q (w 0x1d624b8a84802b 0x1eda046cc1d0071 0x5f44d4818d080e 0x88c2d980388157) (w 0x2b443e40c38426 0xa6c43c40ef95be 0x207415280ef1102 0x11bc52080b481df)) (q (w 0xad436f82c9104a 0x2d60618213011a 0xbcc19a80ad0d31 0x1b7c03588d1167e) (w 0xa9430d85ff056a 0x2d443082cd0ece 0xe4051852f0c36 0x84c077808d0426)))) (q (q (q (w 0x4da01cc043011a 0x12aa051c57d068e 0x3342056c87904ce 0x2cbc199833501f6) (w 0x17441b880490ce6 0x247c42f8dcb0416 0xb2436682a5046a 0x2d613381f50086)) (q (w 0x17441b8835502dd 0x207415280b510f2 0x234164891f0426 0x148a01cc0390086) (w 0x1d5409b408d89a6 0x2cfc15a82f3068e 0x2d659d826719e6 0xd32061c4f51285))) (q (q (w 0x317401c40ef853a 0x8b413080ee81eb 0x1b34288848b05be 0x97446440ef8592) (w 0xd0c2b040fb840a 0x140c288848b01de 0x186c01c85bb047e 0x1d9c39e81c90bfe)) (q (w 0xb2448f80fb059a 0xc440b88210412 0x3a077c0431046 0x3e01c80310b52) (w 0x84a08bc6c50a05 0xdc08b400f801e 0x1cf416486670a4e 0x1d9c15282f50e92))))) (q (q (q (q (w 0xca01bc2f9059a 0x20cc14b820b0392 0xbd43a4873d106a 0xd443364033859a) (w 0x40c0a780870c9e 0x1f3406d807d109a 0x247c0e4813305ca 0xa9416486670d9a)) (q (w 0x169c01c407d85f6 0x3be07780f4810f 0x14443d780c312a1 0x3d401983a10392) (w 0xe402180311666 0xad436f800f0c36 0x30e07782c90d9a 0x81c2c78231063d))) (q (q (w 0x57c11d876b0d2a 0x1b44198297058e 0x1cf41648667106a 0x24f2081c2cd0ece) (w 0x120c1c94117897e 0x5408c8037066a 0x199c36688c30202 0x213417c82f30592)) (q (w 0x3c01c85bb022e 0x3bc15280c30206 0x10c30d82090bfe 0xcdc1b840158062) (w 0x5403e88710212 0xa94061810305f6 0xe4021803101de 0x3c10485ff0c36)))) (q (q (q (w 0x8e4007c0390b4e 0xb243668a38802b 0x54152800f03ea 0x40c01b86908187) (w 0xc400a82a50186 0x17fc30d80390b76 0x3c021885f0412 0x3e043800f005e)) (q (w 0xa1c24583450ac1 0xb3439e82b50dbe 0xbe17c8cf6802b 0x72407d801505e6) (w 0x205c11f88211052 0xe42dd80311046 0xb3439e82c9123e 0x2eaa01bc043001e))) (q (q (w 0xa5c01983710c3a 0xbd43a4883500da 0x1f41194033854a 0xcc04b887d10e2) (w 0x8242ff80f5006e 0xc4164891f0d9a 0x80a01bc043001e 0x1cf401c823f0b52)) (q (w 0x7d407a8043059a 0x53c3274039806e 0xce40e480db0cda 0x25c43e88710466) (w 0xe41528033046a 0x199c07a803703ea 0xc4164891f0d9a 0x190a007c043001e)))))) (q (q (q (q (w 0x21c00740338f2e 0x26201bc809001f 0x223c3dc40398476 0x247c19986b08087) (w 0x99c1648b3f19e6 0x13cc0f6875a80fb 0x57a043c17d1212 0x224644889f0eda)) (q (w 0x2a741ce4097811e 0x1f3204cc0890386 0x3e4076884d0a5a 0xaa40a085170676) (w 0x2c2061c4e30412 0xcf416283350132 0xc41338b3f19e6 0xb2448f84e3001e))) (q (q (w 0x16bc01b80c310c2 0x28a04cc213103a 0x2a7403e40a3858a 0x218429784e3001e) (w 0x16bc04c8213103a 0x2a410f810f0133 0x26410480370062 0x161448240998b52)) (q (w 0x2c604c82228153 0x363439340c38426 0x151c1418a551096 0x2d1a06dc2ff0e7e) (w 0x20fc1bb886315a6 0x1b9430c406180c2 0x82401b84bf02e6 0x2f0c30c40ed8186)))) (q (q (q (w 0x12fc54b81f308ca 0x3ac08880990186 0xdc16488c301da 0xe41c940ed8412) (w 0x10ac139861f0a4e 0xbfc39f87a7108a 0xcdc68b87b88073 0x315c07980a50432)) (q (w 0x30c0188127152e 0xdc10982c91186 0xde10480ed109a 0x26427f8ba50071) (w 0x20bc17f87050bfe 0x2134018881d006e 0x218442e820901da 0xe604c86c8806f))) (w 0x205c5b7888f0fb5 0x11aa052c0990062 0xe404c80310b46 0xed806e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(7,1523767),(8,139102583791803),(10,170161124152290926347941646155927305633824),(11,4868347825001918953359860426268704),(15,1121499123834839191),(16,963884132261617799),(17,534855084482477764892679110800),(18,136903090692231),(19,1581239),(20,35737282281489),(21,136905372655817),(22,13356163207),(23,487304290122605574295806784790333489512486),(24,1581242),(25,309518863618569940569451634728),(26,123314234066868357900632096),(27,1080990366888738848),(28,8855274860649296289824),(29,68009715026031669142495374),(30,136901748514982),(31,8892366527523834789912),(32,39880734544374034170391152789522792495),(33,86443952171176564472610830),(34,916151800548438126794470178866),(35,76169927378895325261996079),(41,1139534413333717165),(42,299616854535100679027463176198),(43,4169401057656271273998),(44,118211393020039),(45,76171182126824892632924220),(46,8855301948774091194415),(47,69521204589647310141702191),(48,846825948758482372526382702614),(49,30408524570062091048859392059753218058),(50,106114751537198),(51,927847086824210465),(53,11806425149669825126432),(54,8634112159971266789426),(55,1139547610023600273),(56,1666460520423522354),(57,9335133493865563267217),(58,118207567044679),(59,9335088385292863995920),(60,43433863675930),(62,279805278885238586821382062112),(63,2878016373708214689802),(64,309521582225676827615438168070),(66,5030631863655118206320157563633696),(67,1139534414675968033),(69,100955857984391787460165643),(70,1121520016233332889),(72,1288072927828508679),(73,614090803521155609590000640032),(75,61479310120978442180071005908338098191),(76,1695930),(77,113252852039706),(79,55497419014480169915064668454085869582),(80,118210050842771),(81,61147023404446352143336132103339712560),(82,10552375365458756755488),(83,927847086555775009),(84,309517956997911143298609086504),(85,76171514127685822959853601),(86,53174150463260288632216846802960637984),(88,123157785092128),(89,68727597793372),(90,309519165960705304820040720416),(97,15033909280),(98,534850550383464911527149207686),(99,102816552427690),(100,68010010381118367158501398),(101,3800466176732373311520),(102,12550594707),(103,113643491678320666228826199),(104,7464521003396424265348751385165871),(106,116010692018355),(107,14905478146905801613352),(108,43433863675926),(109,343045836792533026642072413210913033347137),(113,264935792871278699685022531606),(114,7464550726651088202417856934846512),(115,916150893189927583728709206114),(116,129205167022126),(118,8855473085559125581856),(125,91277847448042775972798509),(130,25993897478173524536410118),(131,102816619372691),(133,86445796998759650817335328),(134,1040450275608043655),(135,15033909281),(138,428),(141,2147663886),(142,100616522227758),(145,1761313),(146,10200997911),(147,136904298438801),(148,1053936882281431087),(149,134705879761075),(150,72542633375163835155218446),(151,63145956896956129301547624541071269953),(152,102815813951534),(159,5801024191612131744535280187719690),(162,2139948428184489377798),(163,86322065752122),(165,1139547610023460897),(166,76171514195260714602135761),(168,9150666053128802877545),(169,1080992568866095151),(173,75264266360652638584315937),(176,68457533935395648085185730682323935238),(177,91282385702895668034920490),(178,4665501443627175622582528554221702),(181,11879669806),(182,2535600816102105108162437013962792),(184,32040334510305875408936983),(186,157232310468630),(187,157232310468622),(188,1035920284480225327),(189,9298172441276224823319),(191,968374537145081902),(192,35738154893360),(194,139103322177569),(195,9298280541413661024423),(197,1121515618656763927),(199,7464233779847732975262144062267449),(201,563003285641076761),(202,102815948234798),(203,127248592495864880902365206),(204,1841998087325868042),(207,7600923284684316868630),(210,1080963428250681391),(213,126455045496879),(216,8633846428353745231919),(218,106113409359918),(219,1693419988130267224),(225,31131758528153741401669642),(226,13208413748962376736809),(231,1053945129088679983),(232,1139534413333635118),(234,9150666030035837517881),(235,8486475169637500330190),(236,136904701305001),(237,91280983579209279060885518),(238,436897548071493664),(239,544997683828957216),(240,842267148361449518),(242,123158254698529),(249,123709487816849),(250,704545),(251,1080977167783157775),(252,1121499123834757255),(253,1693419988130267192),(254,12953485457),(255,9298239982621621100591),(260,2031802),(265,1523776),(267,102815948431406),(268,1135012671697158205),(271,9187491972435854729249),(274,13652112885100960956434),(285,1612345298024603689),(293,12618036865563303231567),(297,1053968768856514614),(299,1080992568865325155),(300,792727004046802990),(305,13577348635934796931113),(308,508963386433069073),(315,33852284366665173325643792),(317,1711436585663037500),(320,12987070831176561827872),(326,15828342356412694454294),(331,1053968769527603264),(337,2029376059480614297610),(346,413),(348,5903665253400680947805),(352,139103321661456),(356,432),(358,420),(372,614090802672497257325397401632),(373,7464550728467797728579036809797680),(383,424),(389,292759817054060569),(402,2957639),(404,105563586428961),(413,2147696662),(414,58030837683970552075911182),(416,8855473096552094556231),(420,9298194926832661831741),(422,37478951172067865624117276),(428,58830784872486),(429,7785431122),(430,1441187618913386528),(448,131954281152545),(451,1121523315238314134),(455,4612194978516896579613),(457,35738154827808),(462,26391433527334),(467,463901001410535438),(469,8486466157489234174016),(470,16711819465),(471,7600923335263932358715),(473,12987070831177165439005),(474,123323420671536547729367072),(477,8855365002462174257199),(481,11806425149670160719904),(482,121509860958346),(486,436892599731879950),(496,96718677764131256539545629),(499,15200626076826045120544),(500,132504037228577),(507,6491128712119761822664052644716562),(508,563016481458970684),(510,1000363755068018761908720402476),(514,1010265462141119302712112185369),(515,1121520013012082833),(519,67707446465937140932272160),(525,5608458752491461664792),(536,1499200),(538,563013732679901276),(539,1139543211977154769),(541,139104395567159),(544,1139534411521564825),(547,106394622638973023098249248),(551,8486475167988299972808),(552,58488567355921001171205125268318715929),(553,563003285641101341),(557,1117024664419754081),(560,463901001343385614),(561,544997684231667760),(562,8855450581309045489808),(576,9187491972433707212945),(579,479174403896105774911953417842619031552032),(580,15975173128199684227086),(581,35737886392352),(596,50184320121860138040179832348880232454),(604,132503365599286),(610,58830449360938),(618,1121528813870391511),(619,13577925140668169986156),(625,1695790),(627,1837521980522823709),(628,563003285104230429),(630,1745010702),(632,12886081569),(633,105563317993505),(635,463901001410535466),(636,508960090113040416),(639,1925166),(641,503677388511116231227065908077701942927404),(642,10551929466763308433433),(643,15090724729618744590346),(644,7785300018),(647,130875075275209289555632142),(648,35738154893344),(650,9150666047630171045977),(652,14020088509751939129436),(658,69520835551190734189486122),(665,11806461178467179749408),(670,108208011521562439939965007),(678,113652235457531251960594505),(680,1693422187489067064),(683,13873068553797801017460),(684,297139463225581012236298698758),(686,708163969235181989925675720736),(690,76171477301774764258885692),(691,508942495175147534),(710,33853944816841031007174696),(711,59380809392170),(712,8634112167667311427626),(713,157240296472590),(714,126451085828138),(718,117659958247450),(719,100954161410922488376451086),(737,13208413754460539248678),(738,1751947539684941842),(739,1139547611030405301),(742,886435798775146797731880108079),(745,100616656707630),(746,132504104632480),(748,708163969013821061041228300335),(758,563012083009683516),(759,563012083009773610),(762,896321884332351535),(764,139104865886381),(766,1134986279256711183),(772,767579347320991777959719657505),(773,1121499123834781831),(774,1121499123834855559),(775,2398324453952643661847),(784,58830852251686),(786,14020088508102268911676),(788,1842007985212497967),(794,132506252214305),(796,5030631855191235327246594361122848),(797,355820107911782432),(798,508950192964624416),(799,864735114222420015),(805,1396146123604934675),(809,16174809121),(810,218254266155014),(811,213308745809960),(812,222652312666118),(813,224851335921670),(815,1085480772779491361),(816,3449143),(818,3514655),(827,216057524879400),(828,37480648475195075696345126),(830,76469022639588679740751904),(833,292760367212527630),(834,123709823328401),(835,355814610286411801),(838,1918673077040220094479),(844,7504798598752546588746912274677800),(845,58830784421895),(846,524321),(847,3186983),(849,58830448975883),(850,3186987),(853,1360118426701742121),(858,129205166882862),(862,3186995),(870,3547447),(873,1914056233065988110),(876,1053965470992777249),(882,8855486620552029077654),(883,3547457),(884,3219787),(888,222656742391880),(889,224306009833544),(890,3318099),(898,3481935),(899,3514703),(910,3514711),(912,9298280541413661106343),(913,4575211411229903487004),(926,3449191),(927,3481959),(940,10469515297),(941,105563586494497),(943,13577312604388663763017),(945,9298086840439994327101),(946,9150639008432972570679),(947,3449203),(956,15033958433),(959,53330676514872),(961,68727597662268),(962,563012083009585200),(965,36573289955642605348159528),(967,75264118786712700137881800),(971,1842040971433844776),(972,12322888959833724805134),(1020,91281500304216125042147366),(1027,117659959230487),(1093,1360149213027319825),(1094,123708548259985),(1103,17531416866987303042629638),(1105,13872496542763753201752),(1106,139104395731117),(1108,927847086018904097),(1112,15053052124237174284313),(1114,13872496542763753201720),(1121,3547423),(1124,11142297321521979711530),(1128,11806425149669892284448),(1130,19646963250823611354791942),(1133,12282380311),(1136,123158188392481),(1140,11437526296992653131814),(1141,544971292731113504),(1142,12322888959833657655343),(1143,1288082823433101326),(1147,136904768757913),(1148,3514721),(1158,3481903),(1165,7969808679346547925142),(1167,3547439),(1172,1121520015696437393),(1173,213310893555784),(1176,12987052816778052313120),(1189,15101075609),(1194,1053968771675086944),(1195,14020088509751603503133),(1203,1035933474257379361),(1210,1974350),(1214,1918659564040838266886),(1215,32340684347767820887670790),(1219,1666400589724663858),(1224,13208332681418425950255),(1225,15975704609030874193934),(1231,102816619380883),(1234,3481963),(1240,1135020363916157006),(1242,8486470661086043586694),(1245,8486322008206566809616),(1248,111225787599529898595065903),(1260,129758144315562),(1261,916151800548483178192161341490),(1262,123709555318944),(1267,68727597629496),(1270,11806479192865420607517),(1274,12953297049),(1277,896344759624742151614636867626),(1278,123705595469969),(1286,1135041810701648007),(1289,9298240005718076661856),(1291,136905574064343),(1295,12550750355),(1298,13208413754460270772294),(1300,136904701575337),(1306,891425031574052344718489616454),(1310,1288072926284955665),(1315,8855473083357954695207),(1320,1581105),(1322,1135043459364593742),(1327,203421664575586),(1329,827016490278240978391219650574),(1333,562985691509030944),(1338,118761685942470),(1343,1378133375638200343),(1347,1630361895557636173),(1349,14020088512500718198876),(1350,1288055334098911249),(1352,129205166907531),(1353,132506251927705),(1356,14430118089),(1360,1288059731944095769),(1364,96718529974000387191210001),(1365,136905372664009),(1367,139103993299117),(1375,1288115259294613518),(1378,136905372663977),(1384,112443752373287389384835154),(1387,1504245711217672239),(1388,544988887400448032),(1392,1288077325875019790),(1405,1139547610023592096),(1411,138555177107636),(1415,1013428126947156118),(1416,1116992771535577142),(1418,11806479223652350337056),(1419,1747432393037717551),(1422,1819489987075645487),(1427,134702389682322),(1431,11142342363015744405542),(1437,4464621008333423632416),(1439,508942496047685664),(1442,28110587807869520008265734),(1446,8486511180284925698087),(1452,113259361722383),(1457,927843788289327131),(1463,927847080649941007),(1465,17531121683048928624328710),(1466,6899902037667010003090),(1468,139104865845428),(1475,12987016787981905813536),(1476,138553498763357),(1481,1139544862251368620),(1483,1121530463741853863),(1485,111225640025577860217970735),(1486,891425033308082321392344514600),(1488,136904768757964),(1502,1080981022584717456),(1507,16443400338),(1511,132504104468526),(1517,1837521980254421017),(1522,927841582420713487),(1524,1612347497450889254),(1527,9298194954321929101383),(1529,9298276032309361516649),(1536,1581089),(1541,10470252679),(1544,1612416766884765734),(1550,1892398),(1551,842273747646120104),(1552,138554908500148),(1553,1135039055613829232),(1555,842273747645841542),(1560,224852074258438),(1565,842273747176317063),(1568,9335169525961721282732),(1574,118209782366355),(1578,8486430115490425069607),(1579,10469466139),(1582,1974318),(1591,9150620988537844391975),(1595,1396163716999208998),(1596,6125438744705404038538038238920710),(1601,1008919572671488015),(1602,1117021358502240355),(1603,307042983687456023622700843014),(1604,222654258888719),(1618,127005875183751),(1627,136905574064281),(1632,1013428677642551441),(1633,213858702778378),(1637,891425031574052344718489354278),(1643,1121520016233332893),(1648,9150512907648506642489),(1651,3506368),(1655,936862535235256395),(1657,508942495779250208),(1658,1010267275345448851108805279782),(1664,12282282007),(1667,1288072927291588630),(1675,139103321661585),(1676,14362787863),(1683,1139547611030438069),(1687,15090724712026558668814),(1689,1837521980254511180),(1697,12886179873),(1699,1288129554824822810),(1714,15975704552955713871886),(1728,4612194984015663063088),(1730,1121528812796190873),(1737,13208350699117684908079),(1746,1139544862251368629),(1754,12953264273),(1770,16174817425),(1772,10201260055),(1788,13824811023),(1794,9298240005716868702286),(1795,54407565547911714012545164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17403c83af167d 0xc4076812718ae 0x26410980390186 0x2bea01bc0370412) (w 0xc459f821900de 0x307401b406f824e 0x294093812c81db 0x1994061882b16de)) (q (w 0x3b4104803119ce 0x6a43dc40a58132 0x93c5ac812700de 0x243404c830b03ce) (w 0x1a64679826705fe 0xcdc19a820b0632 0x2cfc535807d0666 0x3c05282670072))) (q (q (w 0x17fc01b852f0186 0x3b410482cd0ece 0x174093850e806f 0x264164803103ee) (w 0x30c0768209006e 0x141404a8042806f 0x10e08780368073 0x330202ec11d05dd)) (q (w 0x134c65b868508e6 0xc402184070eb6 0x10e01b820902fa 0x2ef41d689dd06e5) (w 0xca42798cd709a6 0x5f404c803111c2 0xde02180370412 0x17c177404398ba)))) (q (q (q (w 0x92a02fc4c71b0a 0x102469986f303ba 0x17c42687990a0e 0x230c382871d0286) (w 0x45403c83cd01d6 0xdc06c82c905fe 0x200c4188b6f1066 0xc405888171056)) (q (w 0x42a007c099001e 0x1be01b8a930132 0x2a4c04c8b630135 0x25455f407d806e) (w 0xb24461806f00fa 0x824021800f1526 0x26441f400f806e 0x264555878e80df))) (q (q (w 0x18fc20184bf006e 0x124c1ba803100de 0x10c04c80c901d6 0x1f610480c3097e) (w 0x26e04c80310ab9 0x141419e81270835 0x339c33280950072 0x199404d85d900de)) (q (w 0x82401cc03119ce 0x30c04c8043001e 0xe2007c07d109a 0x30a01cc2090132) (w 0x824007803709aa 0x10c01c884c8087 0x156c06188f7183a 0x3e1048037001e))))) (q (q (q (q (w 0xc431a80310ef2 0x2c72007c00f006e 0xa3408a40318de2 0x1f74229884a806f) (w 0x2fbc1ac40399082 0x232021c87710fa 0xc5c007406f8352 0x2360b5836080fb)) (q (w 0x287c04ccb271725 0x3c04680c70656 0xfcc69784e68137 0x17bc44140a5970e) (w 0x1d942a840b190ea 0x203c43d887d02a2 0x2052061c2b50ee6 0x27ec2628a25014a))) (q (q (w 0xad439485270bde 0x269439f82c91186 0x210a052c1df05fe 0x294064c877071e) (w 0x13141f78d2e814b 0x220412b83b509d2 0x1ca40528811108e 0x29616488c3056a)) (q (w 0x163a058c0b110fd 0x2dca076c8671426 0x5dc08d80b70d46 0x96c113825900f6) (w 0x289417581bf003a 0x1d5429385470b86 0x1cfc16488c3056a 0x294064807d05fe)))) (q (q (q (w 0x255c25380a8803b 0x24c41d981c5053a 0x95c4ed8c230502 0x204442388731102) (w 0xad43c08729003a 0xb343b382ff0e7e 0x16c2998814803b 0x3b4434405b87f2)) (q (w 0x326156800e8153 0x3a076c2b1001d 0x88400740ef8436 0x3a6074800e81e7) (w 0x3a07ac327001d 0xcac00741038292 0x42e197800e8213 0x3a087c331001d))) (q (q (w 0x1f410a4111865a 0x46603e82aa822f 0x3a090c07d0421 0x4c40074133842e) (w 0x4de159800e8263 0x3a0a0c07d028d 0x2a440074107820e 0x51e50f800e8287)) (q (w 0x3a0a4c07d16e5 0x1f453f414f96ea 0x57660f800e82a3 0x3a0afcc3b001d) (w 0x65400740cd819a 0x5be03e834c82d7 0x3a0a2c07d0289 0x1ad400740a18142)))))) (q (q (q (q (q (w 0x6564cf800e82e7 0x3a0d7c1cf001d 0xf400741b383f2 0x7e00f800e807b) (w 0x3a063c0c7001d 0x1f444f405380a6 0x86010800e839b 0x3a008c011001d)) (q (w 0x78400741cf83a2 0x776304800e83a3 0x3a0f0c60d001d 0x182c00741e7984e) (w 0x7a603e83f6801f 0x25a0b8c07d02e1 0x94c2f0407d80fa 0x25e07b80b90176))) (q (q (w 0xf20f6c5d30079 0x2c442ed41f98e42 0x21d2101c253102a 0x3b46204207990a) (w 0x44409981d10413 0x1c04c420b89fe 0x13fc08881330416 0x14cc408420b8216)) (q (w 0x39442e405b80b6 0x19612d806510c2 0x39640685ef1029 0x129c1ec857d0e45) (w 0x13e45c381df0b2a 0xad439489db008a 0x77e05882cd0ece 0x6760ce81a1088d)))) (q (q (q (w 0x1f844fa81b5088d 0x13fc15a8729014a 0x346401b41b58162 0x6d409181f5093e) (w 0x13fc054885f0162 0x2054035816e836b 0x77c15f857d0b02 0x1b9c052805b10c2)) (q (w 0x1654058882f0592 0x20bc0c8805b8186 0x80405484e3036a 0x296085820b09fe) (w 0x2b642f184df0c61 0x1dcc2de85bf03f6 0x23ac17e857b056a 0x20bc404886110c6))) (q (q (w 0x16c30d80850b2a 0x138c10080e9011a 0x6740328364810b 0x1d54394801d0fc2) (w 0x217c04d8863056a 0x7627184ff010a 0x1960a380990211 0x21627f8085018e)) (q (w 0x524113822906b9 0x5dc07e804b012e 0x202402d882f0676 0x1d9c27f801d010a) (w 0xb2416686e71186 0x7627180a50272 0x13fc02dc53d107d 0x7409182ff0e7e))))) (q (q (q (q (w 0x1c8a00ec85b09c6 0x39c1ca86f31862 0x149c24b845d150e 0x217c27c8091170e) (w 0x202441f886110ba 0xad439482c91186 0xb343b382ff134a 0x2b42042c4ff0c36)) (q (w 0x1da4389845d0896 0xc27c8b870a4e 0x217442f808b1986 0x230c404883f10c2) (w 0x1c1c15a87290592 0xb343b38097022a 0x2140ba81770026 0x13fc30d85ff08f2))) (q (q (w 0x2172009c2c91186 0x126441f8861090e 0x213400b8085893a 0x1ca4383871d0026) (w 0x7427182b5022a 0x1fc3a18a348027 0x1a9409040179986 0x13843af82271256)) (q (w 0x22c2f7857d1b02 0x217442f8281170e 0xb24461883f10c2 0x1c1c15a87550e52) (w 0x38142c8401d822a 0x7600e8864811b 0x4e00984e309fe 0x216c00981e50ef1)))) (q (q (q (w 0x317422d401398ba 0x742048c85b0026 0x43a04dc133001e 0x3ac00f833b0272) (w 0x7c02e89b4803f 0x5ac0de405d8136 0x1760f685c700ba 0x20fc426808509f1)) (q (w 0x1c1c15a872910c2 0x7402e81150e3a 0x4c04884ff09c6 0x9c3bc885b18ba) (w 0x82408840138026 0x4cc0b981d118ba 0x317404c8110803b 0x4cc0b9801d000e))) (q (q (w 0x21942f7885e800f 0x80400ec86110ba 0x42c62e8173000e 0x203c0728810800f) (w 0x1ec42f787ae80bb 0x2f1a042c5fd0f66 0x6e4011409181a6 0x310468b82d10122)) (q (w 0x592011c4c11726 0x7cc342888d1816 0x28f404280918982 0x21340bb8023011a) (w 0x3ac08a86651a8e 0x4e419d8809024a 0x3a409984e318ba 0x8e00380130402))))))) (q (q (q (q (q (q (w 0x2440a38465091d 0x213407581250982 0x4c6a388090676 0x199401180070272) (w 0x1e62e84e3022a 0x8e0918011010d 0x48c0be8bcf00b5 0x138c17f873f000e)) (q (w 0x317400e408589fe 0x4040cb8497030a 0x20240fa8013105e 0x21427f82cd000e) (w 0x73c62e8064810f 0x21c10084ff0026 0x20bc06d885c80cb 0x1940fa80c30702))) (q (q (w 0x317443184e309fe 0x13ca003c007010a 0x1960be844100e6 0x1ce54c844f03ad) (w 0x13fc088812b1725 0x285a042c013039e 0x12fc0eb807308d2 0x18641d48a7480e7)) (q (w 0x12fc039878f06de 0x21e100810a80e7 0x7627f8085003a 0x4e427180730b39) (w 0x31740038013003a 0x46008814c810b 0x2ac3c283550bd9 0x52c1c0882f02b6)))) (q (q (q (w 0x148c20181230022 0x460be851f09be 0x1c04284ff18ba 0x138c01b408d8026) (w 0x23424b84d3100e 0x48c0fa8013000e 0x3246204007810a 0x1e6c49487b8806f)) (q (w 0x60c0c684cf09a6 0x13fc00980110312 0x7662e801c8023 0x16c0bf8c4d0015) (w 0x4c417f873f09c6 0x7427f800701ea 0x236c19d408598ba 0x236003801d0272))) (q (q (w 0xcea042c0850211 0x16a048c11d1a02 0xcec0758091136a 0x4dc17f873f0272) (w 0x13fc04284e3003a 0x48c02d401d800e 0xbfc39f84e3003a 0x20ba00ecc5d09fe)) (q (w 0x1c013808d0022 0x14c0fc4011803a 0x7b4009801102ba 0x307462e8007003a) (w 0x461de8658800f 0x21dc43e8bf31b25 0x9a43d54013902a 0x76430885d1012))))) (q (q (q (q (w 0x2e242be84d70a31 0x7202dc94b10be 0x1f0200ec00703fa 0x75463b40859a2e) (w 0x8dc620408d948e 0x58c417409196f2 0x149204cc2ff121a 0xba441b409b8126)) (q (w 0x2a604d8099014b 0x2360468099000d 0x198405481f51012 0x80400e8007059a) (w 0x2cec2f788328133 0x17404d80a50026 0xbfc39f80c30162 0x46c0b881768027))) (q (q (w 0x26604c810a80bb 0x217204dc01d105d 0x1c052c2671192 0x53c0578c788153) (w 0x1ac05482010492 0x2cfc67982c50dbe 0x24341648489011e 0x26c15a826705fe)) (q (w 0x1ae4308809000e 0x26e17f890d0149 0x892052c6a5022d 0x25fc32d829d0e2e) (w 0x38c04b80fd0202 0x7242f7854b041a 0x20ec41a85cd052e 0x2a617f873f1066)))) (q (q (q (w 0x2be43880a310ed 0x2c614e82f305bd 0x21e407d802f0029 0x52c3bc401584ae) (w 0x1aac64480d6805f 0xbfc4868461073a 0x80408740c78392 0xa9c14e80c701a7)) (q (w 0x72463b82e50532 0x40416686611066 0x2d3409387e4818f 0x35e00381c91376) (w 0xb94597829901a5 0x6440c1818d01ae 0x20240fa8101018e 0xb3433082ff121a))) (q (q (w 0x1b62063c381000e 0x31c03540d382b6 0x4a200ec099003a 0x229415b85a50012) (w 0x72035c10b0222 0x17a403640998b4a 0x25c07e897f053a 0x153c1ac867901c6)) (q (w 0x200c41a85cd0392 0xbfc39f88331072 0x7ea036c2cd0ece 0x12b43a185e90aaa) (w 0x14433e8cc312fa 0x25c078857300ee 0x2de408d81770af6 0x21c412e82470486)))))) (q (q (q (q (q (w 0x70417e8aa911d6 0x199463781c9038e 0xad43b986df022a 0xb343b382ff134a) (w 0xa9c6444077800e 0x35e43d8b1d11d2 0x35c06dc67906b1 0xbfc48684611192)) (q (w 0x35e16686610162 0x25c07e826112fd 0x199408d83a700ba 0x19840588767022a) (w 0x81c28140e5859a 0x122c1c988eb0452 0x16ec06b80e5048a 0xb343b382ff0e7e))) (q (q (w 0x25fc644825081af 0xb8c1538b1d01fa 0xbf447488eb03c6 0x35c43a8871037a) (w 0x16ec21d80770162 0x198417f890d0c36 0x2de203bc007059a 0x1222073c58f0af6)) (q (w 0x1772074c2490486 0x4142f486bf03d2 0xddc07ac97f0006 0x46c40280970036) (w 0xad436f82450b52 0x203c10682cd0ece 0x3a429b854f0a76 0xbfc39f82530592)))) (q (q (q (w 0x18ec25c4105901a 0x204c40780e7020a 0x1b40038077101a 0x74035861b0132) (w 0x330c3a14077800e 0x78c071820d1996 0x10ec4c881bd0cf2 0x200c41a82970392)) (q (w 0x1cfc30d85bb1066 0x16a4422410585fe 0x118404a80db0213 0x3ec281411d8392) (w 0x914084848b0a4e 0x72408e80e5012a 0x1cfc48685ff0b76 0x3ee166876705fe))) (q (q (w 0x4043e58d851099 0x16a442180d90d0e 0x186c21d80fb037a 0x72c1e78c8681f7) (w 0x2434128858f098a 0x3ec404410985fe 0x1dc2ff85a5020a 0x1ae00e800700d6)) (q (w 0x17608a866500b9 0x23ac58b8cc305c5 0x19845b78ce10162 0x1de0448095059a) (w 0x279c0fd83a30065 0xbf436f87730a66 0xa7417b82de8067 0x149c32c83fc8163))))) (q (q (q (q (w 0x25c07e820d040a 0x1cfc08d846100ba 0x724058876705fe 0x1a3207dc2cd0cc2) (w 0x25fc2c7839d045e 0x11429382a7038a 0x23c04a85a9108a 0xbfc39f80b101f6)) (q (w 0x72416687670cc2 0x196c67a4045800e 0x25c07e81ef041a 0x1d9c08d83a708c2) (w 0x1cfc0e48537059a 0x16a4424410585fe 0x81c43d8105012a 0x11600385bb008a))) (q (q (w 0xe8c2aa85c50e85 0x279c0fd850908aa 0x1dcc0e082db05ba 0x7ea08ec5e5056a) (w 0x9444bf830103de 0x2c608e80b1049e 0x46c570809701fa 0xad43b981150cca)) (q (w 0x1d9c33082ff121a 0x4762f28871059a 0x48604a85a91085 0x11443a8877023a) (w 0x25f2022c5bb000e 0x131434d8585009a 0x2d12026c4610b1e 0xafc3c1827b07b2)))) (q (q (q (w 0xd6208ec0c1039a 0x1a8c08e81cb0036 0x454332811b02ee 0xb343b385dd0f02) (w 0x1dcc17f873f0a9a 0x16a45f2411d856a 0x2c44407811d024b 0x80c40a82531026)) (q (w 0xb343b38045101a 0x1ac00e80070132 0xdfc0f88c768253 0x264429b8ccb0736) (w 0x149c082412b8392 0x25fc026405d80ba 0xb9405e82bd0476 0xe6c00b833b05c6))) (q (q (w 0x212c2938d9306b2 0x25404485a9108a 0x16ec0e4805d011e 0x198417f873f0bfe) (w 0x26442e8007059a 0x5e00e812900d6 0x6c1cd81ef0ab1 0x1361ac8621049e)) (q (w 0x9da00bc0171011 0x11841ab81eb044e 0x62401f406b874e 0xfe41989670306) (w 0xd9c1f4809d00d5 0x5f42dd83a704b6 0x17542d4865e80d7 0xb9414e806b012a)))))))) (q (q (q (q (q (q (q (w 0x4040be81c905c6 0xb3433081f51012 0x175401f406b800e 0x5c0be801d00d6) (w 0x762bb862a802f 0xbfc4868a511191 0x2a840b08192807f 0x96c3e588670fca)) (q (w 0xd840d381ad0342 0x21dc44587af06c6 0x199415a803f10e6 0x3417f890d022a) (w 0x3b4167800b003a 0x42c088820101e6 0x20ba006c007002e 0x42c10088610136))) (q (q (w 0x195a006c00d000e 0x34404401d814a 0x6bc1678da4801b 0x21c464403f8376) (w 0x2f6a035c36104b6 0x23bc024813b0332 0x1f94550819307ce 0x21cc43b87cb10ce)) (q (w 0x69c0d681a100d6 0xd8c1b0825b034a 0x45433282b5007e 0x1fa024c2ff121a) (w 0xd64106806b8736 0x2cbc1f680e31b26 0xba446882f9015a 0x186c693806d0126)))) (q (q (q (w 0x1cfc48682b50dbe 0x38a049c1c905fe 0x2a42a5863d00fe 0xe6c10682cd0ece) (w 0xd6417f873f1b26 0xba403b40998392 0x26443f883701f6 0x4e0e480c30026)) (q (w 0x8a404c80890039 0x234417c8b2f01ca 0xad436f80a9167e 0xb343b382ff121a) (w 0x5441b401d8392 0x4c2ff801d1102 0x243415d81c90126 0x21d2009c2ff0e7e))) (q (q (w 0x234417e80af1a4e 0x21cc4198267167e 0x1d5436f80490026 0x33bc2624013856a) (w 0x118c12483750806 0xbfc39f85c3144a 0x4c404401580f6 0x3600b8007001a)) (q (w 0x32009c6d305fd 0x3dc325401d8b4a 0x8340e082a28093 0x4c127811b040a) (w 0x1de09082ff121a 0x246a049c2bb000e 0x4f426387e50336 0x3c4661884d0f96))))) (q (q (q (q (w 0x46c570817701d6 0x322204cc1150cca 0x26404dc2470092 0xa458e8b170f5e) (w 0x24c12d83611066 0x3400b82bb008a 0x21c400382cd0cc2 0xaec03b4093803a)) (q (w 0x4f40b7853280ef 0x5dc04c8cc310ea 0x9743d7809b0236 0xa458e8b1704c2) (w 0x1dc12d83611066 0xaec43880930c36 0x454332800d002e 0xb3433082b50dbe))) (q (q (w 0x20d203bc007003a 0x45c6ea822906ba 0x1d1c09585270f62 0x195432d86a70df2) (w 0x12404780950106 0x12c2ff81c90b76 0xad436f84f7074e 0xb3433082ff0e7e)) (q (w 0x74022800700ee 0x16a45b7404b801a 0x174047808911aa 0x19842dd82bb0092) (w 0x96c1b081c9059a 0x5c02285ff0096 0x1c03b801d001a 0x12606b806c808b)))) (q (q (q (w 0x25d2025c08709ed 0x1c2ff805d012a 0x96c1b080490b76 0x724022861b0096) (w 0x1c00e800d00ee 0x81404b81c2808b 0x4c127811b041a 0xb343b382ff121a)) (q (w 0x200c12e81c28027 0xaec2ff8361009a 0x472024c25b0b76 0x12440982031622) (w 0x5dc00980970d46 0xaec40a81250236 0xbfc48681150cca 0x94c40682cd0ece))) (q (q (w 0x4940094049901e 0x4e407880d0576 0x19640e1801b0a75 0x46c0bb80970d46) (w 0xbfc39f81150cca 0x14ea025c2cd0ece 0x12c12382450cf2 0xd84401825d163a)) (q (w 0x12430d801304b6 0x1144068253101e 0x3400e82ff0e7e 0x3600b82bb000e) (w 0x340be83630ca5 0x31c330808c8027 0x42c1008363059a 0x3440481f502fa)))))) (q (q (q (q (q (w 0xca006c0070026 0x8a408b40138bca 0x36d45b787f90786 0x1e9c3e18c890d52) (w 0x2242d78c5503ee 0x3c407b8a8d02ee 0xcec33286df121a 0x169408a82b505fe)) (q (w 0x3409c800700f2 0x16bc40240178ad2 0x34003813900f2 0x152403f4017802e) (w 0x14da00ecd9306b2 0x1cfc12b899100d6 0x217a019c1c905fe 0x16a401981c9003a))) (q (q (w 0xcec03c82ff0e7e 0x45433281770112 0x3400b885d0272 0x1ac1ac401d800e) (w 0x72400e88451b26 0x1e417f873f10ba 0x19940bb80890676 0x3409c8017022a)) (q (w 0x16cc00bc809000e 0x123a00ec0071bf2 0x44404880d50316 0x213409c803f0216) (w 0x230c075810102ee 0x169c00382c90236 0xfe307824e8067 0x202400b801d0065)))) (q (q (q (w 0x21fa00ec0170b5a 0x7fc13382610026 0xd3c31c82b50c76 0xce2d680168027) (w 0x31461080df178d 0x28a4086848f0c2a 0x1f4c2b384c71076 0x27b2022c3871102)) (q (w 0x330c0a28b1705e6 0x124c1ba8ad7077a 0x99c43c87cf098e 0x3c407b80eb007e) (w 0x27d402d403f81fa 0xad43c087550f8e 0x1c1c01f882f10c2 0x213402281770dce))) (q (q (w 0x3c408a866515c2 0xb2448f811b01d6 0x1c00b801d0066 0x22c4274403f907e) (w 0x320c01c8aa11862 0x6840d687c30fba 0x2d45b78363034e 0x2540fb884b1c0a)) (q (w 0x14bc01f8b59011e 0x454332801d002e 0x53a01cc033000e 0x5a407080dd0362) (w 0x5643f0819b02ce 0x3442b28a8b09be 0x20e441a88370f82 0x22c0a2403f8272))))) (q (q (q (q (w 0x4543838665071e 0x1140bd885a808b 0x5dc08d80fd01ee 0x2c2022c1150cca) (w 0x11443c887f1846 0x1d543668865007e 0x4c15a87810ee6 0x3dc164891f0a5e)) (q (w 0x213408d80fd01e2 0x454332817715c2 0x27d43ee403f800e 0x1f0c059827b02b2) (w 0x381452a88491056 0x5dc078803f1096 0x1e0408a86650236 0x1c2978013056a))) (q (q (w 0x7400b80391bf2 0x942009c0070066 0x169c009401d92fe 0x202400b85b3002e) (w 0x18fc07580748027 0x5e20680d909f2 0x362019c1430ec5 0xe604a82c91aca)) (q (w 0x5c418403f84ce 0x2762022c8371056 0x3bc5578597078a 0x3e050800b001e) (w 0x14079801f1369 0x4c2d680a1001e 0x28343728612800b 0x3e0d981e10226)))) (q (q (q (w 0x26d400580f3003d 0x16b400280a1001e 0x1e5c20240058026 0x2122007c4510efe) (w 0xe400fc843031e 0x33cc59f82670eaa 0x9c0228049856a 0x140098569000e)) (q (w 0x12e430861b0b5a 0x9c022845b081d 0x18a41da405b800e 0x21ac43f8683162a) (w 0x16c0fb88471102 0x45416488f90dce 0x9c002804b008a 0x1600985ad000e))) (q (q (w 0x2182022c4310025 0x1c30d80450092 0x4c00280730ad2 0x6a409a40498b5a) (w 0x47c17787c70356 0x3ac45188b5092e 0x20e40cf85e5025a 0x20dc41d882b16de)) (q (w 0x9c15a87731066 0xb458787c28097 0xcc005830f0226 0x234413380391092) (w 0x218416486e70786 0x1403980490096 0x16b400380130142 0x20c402b882c800b))))))) (q (q (q (q (q (q (w 0xb641b882b16de 0x4e432a80f90675 0x8a408b810b0d4e 0x224047839d0402) (w 0xf441e8567037e 0x15a459f82670072 0x5dc028813e8067 0x21544398a63079a)) (q (w 0xcc0fb884710d6 0x4543328707005a 0x16b40098007004e 0x57c1774049800a) (w 0x2cfc31e801e8097 0x7e15a875519e6 0x215428a80cb10e5 0x7c028c84710d6))) (q (q (w 0x4c013861b005a 0x16b40028569000e 0x295406740578092 0x18f44218849107a) (w 0x14415a8773081e 0x9c0248057005a 0x16b400280070026 0x4b428280848093)) (q (w 0x19944158b6f105a 0x1c0098027022a 0x1f04201806e80a3 0x20b409685050f32) (w 0x1994419882b16de 0x15e01381150e0e 0x4c02b803310c1 0x1242d68005000e)))) (q (q (q (w 0x16e07c809e8067 0x21cc08d81770682 0x7c0fb884710aa 0x45402886650e0e) (w 0x142b480070c36 0x7e01980490b5a 0x67c1d5805b00f1 0x20cc4158b6f105a)) (q (w 0x27a024c1150e0e 0x18f442a88730682 0x25406c8079016e 0x1e2a028c1150e0e) (w 0x228c2c38589061a 0x29545cd8b150916 0xeec4238849107a 0x12402888431096))) (q (q (w 0xad437387550ee6 0x14019801f0592 0x15a40038013004e 0x2d640ed40058b5a) (w 0x1c01e8127037e 0x5c016401f804e 0x5e013882b1062 0x20fa016c037035d)) (q (w 0x4c00b8033807e 0x10c200bc861000e 0x1d540514037807e 0x211415a8cf3167e) (w 0x126425882b0776 0x146029815d035d 0x16e46185931325 0x12400380370025))))) (q (q (q (q (w 0x9c29781d900a2 0x17fc00b8005000e 0xcc02b40378026 0x1c009803700e6) (w 0x50415c4033802e 0x212c3b1800b086a 0x41c0d48ca51362 0x1e9c18787c31a2e)) (q (w 0x21140148cf3167e 0x4c022803f1092 0xcc00b8005000e 0x16002800702a6) (w 0x218200bc11d06b5 0xce2d38005800a 0xa6438980350449 0x72c17880030cb6))) (q (q (w 0x2dc351804d037e 0xf3448f876701d6 0xb2416680d900f2 0x20d44188833052e) (w 0x17fc013882b16de 0x424121804c8007 0x247c05b85270d46 0x217c42e80358592)) (q (w 0x1e430d85ff0b76 0xde04a85a501b2 0x21c401fc377013d 0x2dc08a870710a6) (w 0xe412e80368093 0x16ec2d280330006 0x25d40038013000a 0x6fc01e4037800a)))) (q (q (q (w 0x175a028c6a3009a 0x2b145d084370b32 0xbb406481bd0ac6 0xe406c825b01d6) (w 0xdc41f8053000e 0x3a01bc0050026 0x1f3408a88f90502 0x142007c87d10d2)) (q (w 0x17fc00780518a4e 0x97403c80d9016e 0xb2448f803904c2 0x3044024400f812a) (w 0xf406481bf160e 0x2174007805f05da 0x36403c873d01d6 0x2542d285bb059a))) (q (q (w 0x1a7c0e9801c801f 0xdfa00ec261162e 0x2fa4665839b064a 0x149c047824706b2) (w 0xbc42f58a5e8073 0x1a8c02681bf0386 0x46c0bb80eb016e 0x149c12e82610072)) (q (w 0xb2448f81150cca 0xe616687670e7a 0x19dc01e87451739 0x122c1a383450476) (w 0xb3439e85ff0726 0x5dc35180628093 0x15e08a86650bfe 0x160c1df86e90e89)))))) (q (q (q (q (q (w 0x91c2c784c51996 0xe402b8089048a 0x149c39e804904c2 0x210c422884b059a) (w 0x17fc2dd8003001e 0x100c2fa40038b4a 0xac25f878f0926 0x1c1c01f8852801f)) (q (w 0x36403c80b7022a 0x3c0288007012a 0x247c07580b710ba 0x9c16480d900f2) (w 0x16ec2d280950bfe 0xdc001883f000e 0x1400980070066 0x196434f84a88007))) (q (q (w 0x3e1308b1d162e 0x2b5c128856d0bb9 0x1af400d80190232 0x94200ecb17003a) (w 0x400c802b822e 0x2dc58b800f0d4a 0x1c1c00e400184ba 0x247c1668767022a)) (q (w 0x261a007c0950592 0x23c04080bf017a 0xb343b3833b0236 0x2e405d85088033) (w 0xde0478080803b 0xc62f485e70061 0xd201cc5a50009 0x21ec43a848904ba)))) (q (q (q (w 0xb2404a807901b2 0x122401880708093 0xf3449881110532 0xb343b3811511f2) (w 0x1e409c82c9012a 0x26d2018c04910b6 0x155a025c0530096 0x14615a87730582)) (q (w 0x23b407f801110bd 0x1442f48b1d109a 0x45438380290912 0x1e405b82c9012a) (w 0x2174025800701b2 0x3ac01381950062 0x12403c813901b2 0x3d2008c0070b76))) (q (q (w 0x90c1ac804306f6 0x97413086a30212 0x21dc43e84890a4e 0x1e405b80490022) (w 0x16ec16a809501b2 0xb343b382c90dce 0x1542ee4011800e 0x43c1ac82990036)) (q (w 0x98408482010486 0x4e405b86a304ba 0xb2408d81770912 0xb343b381150cca) (w 0x91c06d401b8a4e 0x3a45f44031848a 0x3242ee80e70c02 0x122c2fc81af0532))))) (q (q (q (q (w 0x2114293801b0062 0x4442188491096 0xb24166873d0ece 0x142dd80130072) (w 0x1140018033000e 0x122458a80008023 0x648f86e710ea 0x2ca00dc0b7007d)) (q (w 0x112c1b484570b1a 0x1bd435e8119130e 0x9741308b1d162e 0xe63738b150912) (w 0x45438382d50036 0xb2404a82cd0ece 0x6e06c8079016e 0x2c5c0e186a50055))) (q (q (w 0xae48f848904ba 0x1e4000801b10c5 0x16ec16a809501b2 0x62b480070592) (w 0x177423d8531036d 0xe41288119130e 0xac58b804f0d7a 0x45433281770912)) (q (w 0x1d9c15a8773123e 0xb243738b15059a 0xdc00dc019003a 0x212452a8019003a) (w 0xb542b480011086 0x630d80070b76 0x1b042ee81510a21 0x70c32c85eb068a)))) (q (q (q (w 0x1a8c12e804d0396 0x21ec43a82070912 0x247c04a82cd0ece 0x36403c80b70592) (w 0x21c400784888057 0x1e405b82c9012a 0x149c00b400f81b2 0x3c00bc5e50036)) (q (w 0x25401585e5162a 0xda007c2c90dce 0x295400b8019003a 0x400788431092) (w 0xcc02280110c36 0x4c16a80070006 0x16bc000c0050b76 0x21cc01a88788007))) (q (q (w 0x5dc02d825d04ce 0x199416485ff0236 0x7419d4005822a 0x8a463c816f0276) (w 0x5e459785e303c6 0xb1401e81bf172e 0x247c6798b3f04ce 0x3041ad400f8592)) (q (w 0xb142f1807d0bba 0xe4c245803d172e 0x21cc43c82570062 0x114002808f001e) (w 0x1c30d85a90b66 0xc01285ff05aa 0x4c00082cd0ece 0x162d980008007))))))))) (q (q (q (q (q (w 0x1c01e818702f1 0xc00285a9004a 0x82001c0130002 0x99c00a400f80b2) (w 0x21a443689550ace 0xb2008c86710d6 0xec3e5401780a6 0x1ebc1a4830f0346)) (q (w 0x149c00a401990ea 0xbb200ac88310fa 0x2e0f3800b019a 0x1a401d80411c0d) (w 0x40c00480070346 0xf843f087ab0016 0x99c03d8019002a 0x1b9c2b38cf3167e))) (q (q (w 0x116c00880170052 0x1c2d782c9004e 0xc002804510c2 0x400780130002) (w 0x600085a90026 0x13c2001c0ab10dd 0x602002cd43024e 0x218c13382fd03ba)) (q (w 0x1b340fa800710c2 0x199468381390592 0x7d40808007022a 0x55c312885e8013) (w 0x341c43287e102aa 0x454332883f10c2 0x2005c2b50f02 0x335c3bc400f8d3a)))) (q (q (q (w 0x2c00189c10806 0x5f41c080d3005e 0x7d415a87550202 0x40c8834f000e) (w 0xc004883e8007 0x440485ad001e 0x37e427640038b4e 0x40fa88090202)) (q (w 0xc0068139000e 0x1de2004c4310007 0x9c002400b804e 0x1600080030016) (w 0x192006c7590001 0x155a007c0270b5a 0x27f427840118246 0x1eda008c5e50022))) (q (q (w 0x218c008804713fa 0x6340fa82b50ee6 0x9c002800d001e 0xc00380090016) (w 0x9c00086530002 0x350c00040058006 0x7c1c04009804e 0x3764030400d804e)) (q (w 0x48c0fa81150e3a 0x48c4fe859e801f 0x254004800d001e 0x247c00581150e0e) (w 0xc00280070592 0x4bc42540098002 0x49c2208a551092 0x19c42380a71086))))) (q (q (q (w 0x2c00488a91056 0xad43aa87730f02 0x9c00081f502fa 0x9c32980050006) (w 0x5b2001c0010006 0x1de4000400586a6 0x2460080008013 0x1d6c24083288013)) (q (w 0xa005c17d043e 0x98c002400d8b5e 0x15f454583f907a6 0x218c42f82671382) (w 0x1d54430882f10ca 0x1c00682b50f02 0xc004800b0046 0x16a40008c010002))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h94 h95 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2500257 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4034,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1023,(R Z2006 u111 111),Z3086⟩,⟨⟨Z307,Z4164,Z307,Z307⟩,Z1217,(R Z2191 u59 59),Z3445⟩,⟨(R u15 Z531 15),Z1403,(R u63 Z2390 63),Z3680⟩,⟨(R u15 Z779 15),(R Z1769 u33 33),Z2757,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,Z2033,(R Z3199 u61 61)⟩,⟨Z378,(R u57 Z1245 57),Z2230,Z3500⟩,⟨Z585,(R (R Z1470 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3726⟩,⟨Z817,(R u34 Z1811 34),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4105,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1129,Z2060,(R u63 Z3269 63)⟩,⟨(R u1 Z426 1),(R u18 Z1296 18),Z2256,Z3560⟩,⟨(R u15 Z630 15),Z1510,(R u119 Z2639 119),Z3792⟩,⟨Z922,(R (R Z1877 u33 33) u45 45),Z2877,Z3925⟩⟩,⟨⟨⟨Z249,(R (R Z4129 u45 45) u109 109),Z249,Z249⟩,Z1187,(R u34 Z2134 34),Z3333⟩,⟨Z497,(R (R Z1364 u31 31) u59 59),Z2341,Z3616⟩,⟨Z701,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2690,Z3832⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z3951 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4040 u45 45) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,Z2016,(R Z3093 u59 59)⟩,⟨(R u15 Z314 15),Z1225,Z2205,Z3462⟩,⟨Z542,Z1410,(R u63 (R u15 Z2402 15) 63),Z3688⟩,⟨(R u15 Z783 15),Z1789,Z2768,Z3879⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2042,(R (R Z3224 u125 125) u128 128)⟩,⟨Z402,(R u57 Z1254 57),Z2236,Z3524⟩,⟨Z598,(R (R Z1494 u94 94) u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3758⟩,⟨Z821,(R u98 Z1828 98),(R u127 (R u119 Z2840 119) 127),Z3907⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4112,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,(R u57 Z2080 57),(R u63 Z3273 63)⟩,⟨(R u65 Z440 65),(R u18 Z1305 18),Z2261,Z3577⟩,⟨Z652,Z1516,Z2653,Z3803⟩,⟨Z935,Z1905,(R Z2883 u55 55),Z3931⟩⟩,⟨⟨⟨Z275,Z4136,Z275,Z275⟩,Z1192,(R u98 Z2151 98),Z3341⟩,⟨(R Z510 u66 66),(R (R Z1388 u92 92) u95 95),Z2345,Z3620⟩,⟨(R Z721 u94 94),(R u34 Z1723 34),Z2700,Z3842⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R u57 Z2969 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1044 u17 17),Z2021,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z318 15),Z1230,(R Z2220 u123 123),Z3467⟩,⟨Z554,Z1414,Z2458,Z3697⟩,⟨(R u15 Z787 15),(R Z1795 u97 97),(R Z2779 u50 50),Z3883⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,(R u18 Z1094 18),Z2051,(R (R Z3228 u94 94) u125 125)⟩,⟨(R u1 Z408 1),Z1267,Z2242,Z3539⟩,⟨(R Z614 u92 92),(R (R Z1498 u94 94) u125 125),Z2598,Z3763⟩,⟨(R Z825 u79 79),(R u98 Z1838 98),(R u127 (R u119 Z2847 119) 127),Z3913⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1155 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3318⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),Z2267,Z3589⟩,⟨(R (R Z670 u79 79) u109 109),Z1617,Z2664,Z3817⟩,⟨(R Z940 u17 17),(R u34 Z1912 34),(R u119 Z2891 119),Z3938⟩⟩,⟨⟨⟨Z283,Z4153,Z283,Z283⟩,Z1200,(R u98 Z2158 98),Z3395⟩,⟨(R u15 Z518 15),(R (R Z1393 u95 95) u123 123),Z2369,Z3639⟩,⟨(R u15 Z735 15),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u18 Z985 18),Z1965,(R Z2991 u50 50),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4053,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,Z2028,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z333,Z1235,Z2224,Z3493⟩,⟨(R Z564 u79 79),Z1452,Z2474,Z3716⟩,⟨Z796,(R u34 Z1801 34),Z2793,Z3890⟩⟩,⟨⟨⟨Z184,Z4077,Z184,Z184⟩,(R u82 Z1114 82),Z2055,(R u63 Z3265 63)⟩,⟨(R u1 Z420 1),(R (R Z1286 u81 81) u121 121),Z2252,Z3546⟩,⟨Z618,Z1504,(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨(R u82 Z907 82),Z1852,(R u119 Z2855 119),Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1176 u95 95),(R u34 Z2125 34),Z3325⟩,⟨Z460,Z1344,Z2271,Z3596⟩,⟨Z681,(R Z1628 u31 31),(R Z2673 u50 50),Z3828⟩,⟨Z952,(R u34 Z1922 34),(R u57 Z2922 57),Z3945⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4158,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1210,Z2170,Z3412⟩,⟨(R u15 Z525 15),Z1399,Z2375,Z3651⟩,⟨(R (R u15 Z749 15) u31 31),Z1764,(R Z2751 u125 125),Z3862⟩,⟨(R u82 Z1008 82),(R Z1983 u55 55),(R (R Z3013 u114 114) u121 121),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4035,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1025,Z2011,Z3087⟩,⟨⟨(R u15 Z308 15),Z4167,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1222,(R Z2193 u59 59),Z3452⟩,⟨Z532,Z1404,(R u63 (R u15 Z2392 15) 63),Z3683⟩,⟨(R u15 Z780 15),Z1777,Z2761,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1072 u81 81),Z2034,(R Z3200 u61 61)⟩,⟨Z392,Z1247,Z2231,Z3505⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3745⟩,⟨Z818,(R u34 Z1813 34),(R Z2805 u114 114),Z3902⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,Z1130,Z2064,(R u63 Z3270 63)⟩,⟨Z429,(R u18 Z1297 18),Z2257,Z3561⟩,⟨(R u15 Z632 15),Z1512,(R Z2644 u123 123),Z3793⟩,⟨Z924,Z1882,Z2878,Z3928⟩⟩,⟨⟨⟨Z261,(R (R Z4131 u45 45) u109 109),Z261,Z261⟩,Z1189,(R u34 Z2137 34),Z3335⟩,⟨Z498,(R (R Z1366 u31 31) u59 59),Z2342,Z3617⟩,⟨(R Z718 u94 94),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2691,Z3833⟩,⟨Z970,(R u98 Z1942 98),Z2965,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4041,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1038,Z2017,(R Z3094 u59 59)⟩,⟨(R u15 Z315 15),Z1226,(R (R Z2217 u111 111) u123 123),Z3463⟩,⟨Z546,Z1411,Z2435,Z3691⟩,⟨(R u15 Z784 15),Z1790,Z2769,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),Z2044,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z403,(R Z1256 u17 17),Z2239,Z3525⟩,⟨Z600,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3760⟩,⟨Z822,(R u98 Z1829 98),(R u127 (R u119 Z2841 119) 127),(R (R Z3908 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4113,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2086 u33 33) u45 45),(R u63 Z3274 63)⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2262,Z3578⟩,⟨(R (R Z666 u79 79) u109 109),Z1522,Z2654,Z3806⟩,⟨Z936,(R u34 Z1906 34),(R Z2884 u55 55),Z3934⟩⟩,⟨⟨⟨Z277,Z4137,Z277,Z277⟩,Z1196,(R u98 Z2152 98),Z3352⟩,⟨Z512,(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2354 u45 45),Z3632⟩,⟨(R Z722 u94 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2710,Z3847⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R u57 Z2972 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1046 u17 17),Z2025,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z319,Z1231,(R (R Z2221 u111 111) u123 123),Z3488⟩,⟨Z558,Z1418,Z2459,Z3703⟩,⟨Z790,(R Z1796 u97 97),Z2781,Z3884⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4073,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1103 82),Z2052,(R (R Z3229 u94 94) u128 128)⟩,⟨(R u1 Z411 1),Z1273,Z2243,Z3540⟩,⟨(R Z615 u92 92),Z1501,Z2604,Z3764⟩,⟨(R Z826 u79 79),(R u98 Z1839 98),(R u127 (R u119 Z2849 119) 127),Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4119,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,Z2117,Z3319⟩,⟨(R u65 Z450 65),(R (R Z1337 u92 92) u94 94),Z2268,Z3591⟩,⟨Z671,Z1618,Z2665,Z3823⟩,⟨(R Z941 u17 17),(R u34 Z1916 34),(R u119 Z2892 119),Z3939⟩⟩,⟨⟨⟨Z287,Z4154,Z287,Z287⟩,Z1202,(R u98 Z2160 98),Z3397⟩,⟨(R u15 Z519 15),Z1395,Z2370,Z3641⟩,⟨(R u15 Z746 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨(R u82 Z997 82),Z1971,Z3003,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,Z2029,Z3177⟩,⟨(R Z347 u79 79),Z1236,Z2226,Z3495⟩,⟨Z565,Z1453,Z2476,Z3719⟩,⟨Z814,(R u34 Z1802 34),Z2794,Z3895⟩⟩,⟨⟨⟨Z185,Z4078,Z185,Z185⟩,(R u82 Z1115 82),Z2056,(R u63 Z3266 63)⟩,⟨(R u1 Z421 1),Z1288,Z2253,Z3547⟩,⟨(R u15 Z619 15),Z1506,(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨(R u82 Z910 82),Z1855,Z2859,Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4124 u45 45) u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u34 Z2126 34),Z3327⟩,⟨(R Z484 u2 2),Z1349,Z2273,Z3602⟩,⟨Z692,(R Z1629 u31 31),Z2678,Z3829⟩,⟨Z960,(R u98 Z1932 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,Z1213,Z2174,Z3424⟩,⟨Z528,Z1400,(R Z2377 u109 109),Z3663⟩,⟨(R (R u15 Z750 15) u31 31),Z1765,Z2753,Z3864⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),(R (R Z3015 u114 114) u121 121),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,Z2013,Z3091⟩,⟨(R u15 Z309 15),Z1223,(R Z2195 u59 59),Z3456⟩,⟨Z536,Z1406,(R u63 Z2399 63),Z3684⟩,⟨(R u15 Z781 15),Z1779,Z2762,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2039,(R Z3201 u61 61)⟩,⟨Z400,(R u57 Z1248 57),Z2233,Z3517⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),(R Z2487 u128 128),Z3749⟩,⟨Z819,(R u98 Z1826 98),(R u127 (R u119 Z2834 119) 127),Z3903⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4109,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1132,(R u57 Z2067 57),(R u63 Z3271 63)⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2258,Z3572⟩,⟨(R Z643 u45 45),Z1513,Z2647,Z3794⟩,⟨Z926,(R (R Z1900 u97 97) u109 109),(R Z2880 u55 55),Z3929⟩⟩,⟨⟨⟨Z262,(R (R Z4132 u45 45) u109 109),Z262,Z262⟩,Z1190,(R u98 Z2145 98),Z3337⟩,⟨Z501,(R (R Z1367 u31 31) u59 59),Z2343,Z3618⟩,⟨Z719,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2693,Z3835⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R u57 Z2966 57),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z1039,Z2019,(R Z3096 u59 59)⟩,⟨Z316,Z1227,(R Z2218 u111 111),Z3464⟩,⟨Z547,Z1412,Z2446,Z3692⟩,⟨(R u15 Z785 15),Z1792,(R Z2776 u50 50),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),Z2045,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z404,Z1262,Z2240,Z3536⟩,⟨Z604,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3761⟩,⟨Z823,(R u98 Z1836 98),(R u127 (R u119 Z2843 119) 127),Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4114 u45 45) u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u31 31) u55 55),Z2094,Z3290⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2265,Z3579⟩,⟨(R (R Z667 u79 79) u109 109),Z1525,Z2655,Z3810⟩,⟨Z937,(R u34 Z1910 34),(R u119 Z2888 119),Z3935⟩⟩,⟨⟨⟨Z281,Z4139,Z281,Z281⟩,Z1197,(R u98 Z2154 98),Z3375⟩,⟨(R u15 Z513 15),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2367,Z3633⟩,⟨(R Z723 u94 94),(R u98 Z1735 98),Z2719,Z3848⟩,⟨(R u18 Z982 18),Z1958,Z2977,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1048 u17 17),Z2026,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z320 15),Z1232,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨(R Z559 u79 79),Z1420,Z2460,Z3704⟩,⟨Z793,Z1799,Z2787,Z3885⟩⟩,⟨⟨⟨Z172,Z4074,Z172,Z172⟩,(R u82 Z1108 82),Z2053,(R u63 Z3235 63)⟩,⟨(R u1 Z415 1),(R (R Z1283 u81 81) u121 121),Z2247,Z3542⟩,⟨(R Z616 u92 92),Z1502,(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),(R u127 (R u119 Z2850 119) 127),Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u119 Z1159 119),(R u34 Z2119 34),Z3321⟩,⟨(R u65 Z452 65),Z1341,Z2269,Z3594⟩,⟨Z674,Z1620,(R Z2670 u50 50),Z3826⟩,⟨Z948,(R u34 Z1917 34),Z2901,Z3943⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,Z1205,(R u98 Z2161 98),Z3399⟩,⟨Z522,Z1397,Z2371,Z3642⟩,⟨(R (R u15 Z747 15) u31 31),Z1746,(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u82 Z999 82),(R Z1979 u55 55),Z3004,(R (R Z4024 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4055 u45 45) u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z2030,Z3195⟩,⟨Z353,(R u57 Z1239 57),Z2228,Z3496⟩,⟨Z574,Z1455,(R (R Z2482 u111 111) u128 128),Z3722⟩,⟨Z815,(R u34 Z1803 34),Z2795,Z3896⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4103,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1121 82),Z2057,(R u63 Z3267 63)⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),Z2254,Z3553⟩,⟨(R u15 Z620 15),Z1507,(R u119 Z2627 119),Z3787⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,Z2872,Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4127 u45 45) u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1184,(R u34 Z2128 34),Z3328⟩,⟨Z486,Z1355,Z2275,Z3613⟩,⟨Z694,(R Z1630 u31 31),Z2681,Z3830⟩,⟨Z961,(R u98 Z1936 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4161,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1215,Z2179,Z3434⟩,⟨(R u15 Z529 15),Z1401,(R Z2380 u109 109),Z3665⟩,⟨Z777,Z1766,Z2755,Z3866⟩,⟨(R u82 Z1012 82),(R u119 Z1990 119),(R (R Z3016 u114 114) u121 121),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z2014,(R Z3092 u59 59)⟩,⟨Z310,Z1224,(R Z2196 u59 59),Z3460⟩,⟨Z541,Z1407,(R u63 (R u15 Z2401 15) 63),Z3686⟩,⟨(R u15 Z782 15),Z1780,Z2767,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),Z2041,Z3220⟩,⟨Z401,(R u57 Z1251 57),Z2235,Z3521⟩,⟨Z595,Z1490,(R u57 Z2499 57),Z3756⟩,⟨Z820,(R u98 Z1827 98),(R u127 (R u119 Z2837 119) 127),Z3906⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4110,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1135,(R u57 Z2074 57),(R u63 Z3272 63)⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),Z2259,Z3575⟩,⟨Z650,Z1515,Z2652,Z3800⟩,⟨Z934,(R (R Z1903 u97 97) u109 109),(R Z2881 u55 55),(R (R Z3930 u45 45) u109 109)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4135,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1191,(R u98 Z2148 98),Z3339⟩,⟨(R Z509 u66 66),Z1381,Z2344,Z3619⟩,⟨(R Z720 u94 94),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2696 u114 114),Z3837⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R u57 Z2968 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4045,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1043,Z2020,Z3111⟩,⟨(R u15 Z317 15),Z1228,(R (R Z2219 u111 111) u123 123),Z3465⟩,⟨Z548,Z1413,Z2456,Z3696⟩,⟨(R u15 Z786 15),(R Z1794 u97 97),(R Z2778 u50 50),Z3882⟩⟩,⟨⟨⟨Z139,(R (R Z4069 u45 45) u109 109),Z139,Z139⟩,(R u18 Z1089 18),Z2046,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z406,Z1264,Z2241,Z3538⟩,⟨(R Z612 u92 92),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2594,Z3762⟩,⟨(R Z824 u79 79),(R u98 Z1837 98),(R u127 (R u119 Z2846 119) 127),Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4115,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3317⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2266,Z3582⟩,⟨(R (R Z668 u79 79) u109 109),Z1606,Z2656,Z3813⟩,⟨(R Z938 u17 17),(R u34 Z1911 34),(R u119 Z2889 119),Z3936⟩⟩,⟨⟨⟨Z282,Z4140,Z282,Z282⟩,Z1199,(R u98 Z2157 98),Z3385⟩,⟨(R u15 Z517 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2368,Z3635⟩,⟨(R u15 Z726 15),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R u18 Z983 18),Z1962,Z2978,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z2027,(R (R Z3121 u92 92) u123 123)⟩,⟨Z323,Z1233,Z2223,Z3491⟩,⟨(R Z560 u79 79),Z1447,Z2472,Z3706⟩,⟨Z795,(R u34 Z1800 34),Z2788,Z3886⟩⟩,⟨⟨⟨Z175,Z4075,Z175,Z175⟩,(R u82 Z1109 82),Z2054,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z417 1),(R (R Z1285 u81 81) u121 121),Z2250,Z3543⟩,⟨(R Z617 u92 92),Z1503,(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u82 Z906 82),Z1850,(R u127 (R u119 Z2852 119) 127),Z3917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4122,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u119 Z1162 119),(R u34 Z2122 34),Z3323⟩,⟨Z459,Z1343,Z2270,Z3595⟩,⟨Z675,Z1623,(R Z2671 u50 50),Z3827⟩,⟨Z951,(R u34 Z1918 34),(R Z2911 u128 128),Z3944⟩⟩,⟨⟨⟨Z293,Z4157,Z293,Z293⟩,Z1208,(R u98 Z2163 98),Z3405⟩,⟨(R u15 Z524 15),Z1398,Z2374,Z3644⟩,⟨(R (R u15 Z748 15) u31 31),Z1763,(R u119 Z2730 119),Z3861⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),Z3007,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1064,Z2031,(R Z3198 u61 61)⟩,⟨Z377,(R u57 Z1242 57),Z2229,Z3498⟩,⟨Z575,(R (R Z1469 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3724⟩,⟨Z816,(R u34 Z1810 34),Z2799,Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4104 u45 45) u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1126 u94 94),Z2058,(R u63 Z3268 63)⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),Z2255,Z3559⟩,⟨(R u15 Z621 15),Z1509,Z2630,Z3789⟩,⟨Z917,(R (R Z1874 u33 33) u45 45),Z2875,Z3924⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4128 u45 45) u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1186,(R u34 Z2131 34),Z3331⟩,⟨Z488,(R (R Z1363 u31 31) u59 59),Z2329,Z3614⟩,⟨Z695,(R Z1631 u31 31),Z2682,Z3831⟩,⟨Z963,(R u98 Z1937 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4163,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1216,Z2185,Z3437⟩,⟨(R u15 Z530 15),Z1402,(R u63 Z2388 63),Z3670⟩,⟨(R u15 Z778 15),(R Z1768 u33 33),Z2756,Z3868⟩,⟨(R Z1021 u92 92),(R u119 Z2003 119),Z3071,Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
