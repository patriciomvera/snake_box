import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2573735 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614297241) (lf 66528306159701) (lf 141838208024582)) (node (lf 204823) (lf 14027399367) (lf 3244331) (lf 204823)) (node (lf 106113677861009) (lf 16711885013) (lf 3391859) (lf 106113677861009)) (node (lf 35737416605713) (lf 136355080093896) (lf 128655343566906) (lf 35737416605713))) (node (node (lf 109960827576454) (lf 103366643761306) (lf 136905574121688) (lf 109960827576454)) (node (lf 7969714099905612644488) (lf 5167996941) (lf 3359035) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 761885) (lf 3359103) (lf 127005875298439)) (node (lf 1378133375436873746) (lf 1941613) (lf 131956831289446) (lf 1378133375436873746))) (node (node (lf 139275) (lf 35738222010417) (lf 8658034801) (lf 139275)) (node (lf 85772310036618) (lf 14027432081) (lf 3342663) (lf 85772310036618)) (node (lf 10994736874783114616842) (lf 63229100089443) (lf 136349106503696) (lf 10994736874783114616842)) (node (lf 1548473) (lf 16040943791) (lf 1548473) (lf 1548473))) (node (node (lf 5570256915) (lf 178126521466952) (lf 3244301) (lf 5570256915)) (node (lf 270359) (lf 14832804051) (lf 3318163) (lf 270359)) (node (lf 3154468903) (lf 1071984270166999206) (lf 128653330300956) (lf 3154468903)) (node (lf 1515577) (lf 1990771) (lf 1515577) (lf 1515577)))) (node (node (node (lf 9799024774) (lf 136902151184537) (lf 16712114419) (lf 9799024774)) (node (lf 3691175955) (lf 15638077641) (lf 3457327) (lf 3691175955)) (node (lf 19596148776) (lf 14564270233) (lf 3539315) (lf 19596148776)) (node (lf 62126769446929) (lf 58830516477995) (lf 1572928) (lf 62126769446929))) (node (node (lf 352267) (lf 35738222026781) (lf 7852630077) (lf 352267)) (node (lf 3959660571) (lf 14027432139) (lf 3506491) (lf 3959660571)) (node (lf 3288670247) (lf 14967087321) (lf 3473791) (lf 3288670247)) (node (lf 12282388627) (lf 7315742797) (lf 136355146301546) (lf 12282388627))) (node (node (lf 385031) (lf 11806492703664571351072) (lf 3187075) (lf 385031)) (node (lf 1286173) (lf 1080978823225868432) (lf 3178833) (lf 1286173)) (node (lf 129204361715851) (lf 15705358563) (lf 105563317338136) (lf 129204361715851)) (node (lf 2007229) (lf 62129722499121) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 14228750536) (lf 3375389) (lf 14161207443)) (node (lf 2214830105) (lf 16443482325) (lf 3359079) (lf 2214830105)) (node (lf 96768768688294) (lf 1908841) (lf 1425454) (lf 96768768688294)) (node (lf 66524279136297) (lf 1666395641519816754) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 581639) (lf 1414163272302936090) (lf 66528306077753) (lf 581639)) (node (lf 100615582834835) (lf 15638012041) (lf 3277107) (lf 100615582834835)) (node (lf 56628540153895) (lf 6241804315) (lf 3424633) (lf 56628540153895)) (node (lf 132503030849681) (lf 1630361895557480490) (lf 133053792796736) (lf 132503030849681))) (node (node (lf 11476770955) (lf 35738221912093) (lf 1711438234930348092) (lf 11476770955)) (node (lf 221203) (lf 15906513101) (lf 3522881) (lf 221203)) (node (lf 1400875) (lf 14967054497) (lf 85771570872336) (lf 1400875)) (node (lf 16308920467) (lf 13429734148749316948012) (lf 16308920467) (lf 16308920467))) (node (node (lf 5436219409) (lf 106115557171361) (lf 3293443) (lf 5436219409)) (node (lf 121506572230797) (lf 14228807826) (lf 3424599) (lf 121506572230797)) (node (lf 128655344099466) (lf 1612345848116297798) (lf 131951596797976) (lf 128655344099466)) (node (lf 1396146674501828630) (lf 13577380161131920359472) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 1243039678253408274) (lf 1468229558448218118) (lf 3490079) (lf 1243039678253408274)) (node (lf 4362346521) (lf 1540279456575832086) (lf 3391851) (lf 4362346521)) (node (lf 130853629149350) (lf 66528037642313) (lf 1490998) (lf 130853629149350)) (node (lf 66524279021593) (lf 134706483585203) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 13355901063) (lf 102816351084699) (lf 13872528070710125068344) (lf 13355901063)) (node (lf 31338296188951) (lf 13691871370) (lf 3506487) (lf 31338296188951)) (node (lf 56628540137479) (lf 190221015138330) (lf 3219847) (lf 56628540137479)) (node (lf 32439284424723) (lf 1071986469458690250) (lf 1966192) (lf 32439284424723))) (node (node (lf 9887797121270329483274) (lf 106115557187741) (lf 1949918) (lf 9887797121270329483274)) (node (lf 3959644179) (lf 62127843418129) (lf 3293509) (lf 3959644179)) (node (lf 32438747488267) (lf 122060556337312) (lf 126453501706256) (lf 32438747488267)) (node (lf 1515699) (lf 16175194347) (lf 1515699) (lf 1515699))) (node (node (lf 936845490254913672) (lf 106115490054304) (lf 3482023) (lf 936845490254913672)) (node (lf 8117414157133615939732) (lf 6241820755) (lf 3391835) (lf 8117414157133615939732)) (node (lf 7315267629) (lf 128108608643239) (lf 102265050841116) (lf 7315267629)) (node (lf 101167352135846) (lf 1085498367919587504) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 1237015) (lf 5973286983) (lf 3227941) (lf 1237015)) (node (lf 106113677893785) (lf 1777753) (lf 3375473) (lf 106113677893785)) (node (lf 35737416622121) (lf 136905372803303) (lf 136351656640566) (lf 35737416622121)) (node (lf 12416639129) (lf 134156727763122) (lf 12416639129) (lf 12416639129))))) (node (node (node (node (lf 1138823) (lf 12953526425) (lf 8121131093) (lf 1138823)) (node (lf 3691192343) (lf 14564270279) (lf 3309867) (lf 3691192343)) (node (lf 10805780625) (lf 14564368537) (lf 3424627) (lf 10805780625)) (node (lf 62126769446957) (lf 136355549880520) (lf 131953878499386) (lf 62126769446957))) (node (node (lf 109961364447366) (lf 846779546229620890) (lf 136905574121656) (lf 109961364447366)) (node (lf 7969822190145161576596) (lf 6241787981) (lf 3391803) (lf 7969822190145161576596)) (node (lf 100067236438150) (lf 14832803997) (lf 3383707) (lf 100067236438150)) (node (lf 1378164161762451474) (lf 7584194667) (lf 133056342933606) (lf 1378164161762451474))) (node (node (lf 139271) (lf 35738222010401) (lf 8658034753) (lf 139271)) (node (lf 102265051635858) (lf 16174948553) (lf 3162443) (lf 102265051635858)) (node (lf 10994736881380184383498) (lf 194621209362531) (lf 85772107743256) (lf 10994736881380184383498)) (node (lf 1515669) (lf 16040911023) (lf 1515669) (lf 1515669))) (node (node (lf 5570453523) (lf 1679561) (lf 3162383) (lf 5570453523)) (node (lf 221207) (lf 16443416787) (lf 3514795) (lf 221207)) (node (lf 1360113478899417126) (lf 1044962122311188646) (lf 131951865233436) (lf 1360113478899417126)) (node (lf 35737953558569) (lf 64329148555315) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 1105927) (lf 1531963) (lf 16712114389) (lf 1105927)) (node (lf 3691175943) (lf 14027399305) (lf 3522863) (lf 3691175943)) (node (lf 1368103) (lf 16711884953) (lf 3342709) (lf 1368103)) (node (lf 91882494582086001678942224) (lf 1630362445917470794) (lf 126456722931776) (lf 91882494582086001678942224))) (node (node (lf 614411) (lf 4362575931) (lf 7852499005) (lf 614411)) (node (lf 237595) (lf 14832738507) (lf 3522875) (lf 237595)) (node (lf 3825541159) (lf 14967087313) (lf 3506559) (lf 3825541159)) (node (lf 16308953267) (lf 7315742765) (lf 133057014022256) (lf 16308953267))) (node (node (lf 1215997189231296518) (lf 11806492703664571285536) (lf 3195139) (lf 1215997189231296518)) (node (lf 51131384569883) (lf 1728595) (lf 3244369) (lf 51131384569883)) (node (lf 129205167022219) (lf 16242229475) (lf 1245208) (lf 129205167022219)) (node (lf 1499191) (lf 13577380161132188991568) (lf 1499191) (lf 1499191))) (node (node (lf 12013756563) (lf 1630279) (lf 3359007) (lf 12013756563)) (node (lf 2214830097) (lf 9003002018649834406036) (lf 3424615) (lf 2214830097)) (node (lf 1071953480082866342) (lf 66528037642343) (lf 136351119769646) (lf 1071953480082866342)) (node (lf 66524279136281) (lf 1666395641519685682) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 4764917767) (lf 1414162721943142426) (lf 66527500640313) (lf 4764917767)) (node (lf 100615582834823) (lf 1663051) (lf 3309875) (lf 100615582834823)) (node (lf 30239724199943) (lf 5570650139) (lf 3449251) (lf 30239724199943)) (node (lf 132504104607889) (lf 130307900334251) (lf 136352327729216) (lf 132504104607889))) (node (node (lf 11476885643) (lf 4362575917) (lf 1711438234393477180) (lf 11476885643)) (node (lf 3959644171) (lf 15906611405) (lf 3547567) (lf 3959644171)) (node (lf 32438747504683) (lf 14966988961) (lf 102264245534736) (lf 32438747504683)) (node (lf 102816619585683) (lf 132507057873101) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 114908697043081) (lf 106115557105825) (lf 3326211) (lf 114908697043081)) (node (lf 121508719763613) (lf 16242073746) (lf 3490135) (lf 121508719763613)) (node (lf 3288703019) (lf 1612345848116297766) (lf 133051108442136) (lf 3288703019)) (node (lf 1396146674501730326) (lf 132507057856689) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10537312403) (lf 13423403142) (lf 3522847) (lf 10537312403)) (node (lf 4362346513) (lf 188022394601494) (lf 3457387) (lf 4362346513)) (node (lf 1450033) (lf 66528037642281) (lf 126456051843126) (lf 1450033)) (node (lf 11511308765289750265880) (lf 133605898215603) (lf 11511308765289750265880) (lf 11511308765289750265880)))) (node (node (node (lf 13356032135) (lf 846779546229620890) (lf 13872528070709319761976) (lf 13356032135)) (node (lf 48930482233367) (lf 1679437) (lf 3522871) (lf 48930482233367)) (node (lf 100617059360903) (lf 1810525) (lf 3375485) (lf 100617059360903)) (node (lf 63225878470707) (lf 1071986469458690218) (lf 1982578) (lf 63225878470707))) (node (node (lf 86321394720907) (lf 12685107357) (lf 1056889) (lf 86321394720907)) (node (lf 3959644171) (lf 62127843385361) (lf 3342661) (lf 3959644171)) (node (lf 58827831894059) (lf 122060287901856) (lf 128652524994576) (lf 58827831894059)) (node (lf 1548467) (lf 16175194343) (lf 1548467) (lf 1548467))) (node (node (lf 3422740499) (lf 106115489988768) (lf 3514795) (lf 3422740499)) (node (lf 8117414157133615890572) (lf 6241853525) (lf 3440987) (lf 8117414157133615890572)) (node (lf 1433647) (lf 128108608413863) (lf 105563585773596) (lf 1433647)) (node (lf 101167352135830) (lf 1085498367919390896) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 1677910035) (lf 7047028807) (lf 3260709) (lf 1677910035)) (node (lf 10805813401) (lf 8120901717) (lf 3441009) (lf 10805813401)) (node (lf 62125695688745) (lf 132506789404873) (lf 105565599039546) (lf 62125695688745)) (node (lf 16711622839) (lf 133605831098546) (lf 16711622839) (lf 16711622839))))) (node (node (node (node (lf 1204359) (lf 16711688377) (lf 1675405039932162132) (lf 1204359)) (node (lf 3691175955) (lf 15638012103) (lf 3326251) (lf 3691175955)) (node (lf 12953329817) (lf 136903762026649) (lf 3473779) (lf 12953329817)) (node (lf 35737416572945) (lf 1925227) (lf 133053390143546) (lf 35737416572945))) (node (node (lf 106507) (lf 102816283967642) (lf 136905573990584) (lf 106507)) (node (lf 7969822190145161560200) (lf 7315529805) (lf 3440955) (lf 7969822190145161560200)) (node (lf 126455515504774) (lf 14832738461) (lf 3408255) (lf 126455515504774)) (node (lf 1378164162030886930) (lf 62129722712141) (lf 136354877866086) (lf 1378164162030886930))) (node (node (lf 385041) (lf 35737953509409) (lf 8657969217) (lf 385041)) (node (lf 102265051635850) (lf 14027399313) (lf 3260747) (lf 102265051635850)) (node (lf 102816082649227) (lf 194621209395299) (lf 100065759117336) (lf 102816082649227)) (node (lf 2007225) (lf 1974385) (lf 2007225) (lf 2007225))) (node (node (lf 10403111059) (lf 1745097) (lf 3244303) (lf 10403111059)) (node (lf 157232310468630) (lf 14832836821) (lf 3309923) (lf 157232310468630)) (node (lf 97318524510375) (lf 1071984270166769830) (lf 133051376877596) (lf 97318524510375)) (node (lf 35737953558553) (lf 64329148424243) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 188423) (lf 1414163272303001642) (lf 2039929) (lf 188423)) (node (lf 188423) (lf 15638143177) (lf 3211569) (lf 188423)) (node (lf 30239724216359) (lf 136903761928345) (lf 3252619) (lf 30239724216359)) (node (lf 106114751783057) (lf 1630362445917470762) (lf 128655746220096) (lf 106114751783057))) (node (node (lf 5033517067) (lf 4094124077) (lf 1711438234930479196) (lf 5033517067)) (node (lf 3959660571) (lf 15906480331) (lf 3350935) (lf 3959660571)) (node (lf 3825606697) (lf 14967087265) (lf 3539327) (lf 3825606697)) (node (lf 12550824083) (lf 7584194637) (lf 136355548954736) (lf 12550824083))) (node (node (lf 1187857) (lf 11806492703664302850080) (lf 3227907) (lf 1187857)) (node (lf 85837127663781805736280084) (lf 696403) (lf 3359063) (lf 85837127663781805736280084)) (node (lf 102266259726474) (lf 16242262243) (lf 126454038577176) (lf 102266259726474)) (node (lf 31339772796967) (lf 13577380161132188991536) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 14161240211) (lf 6912811079) (lf 3408159) (lf 14161240211)) (node (lf 4362346525) (lf 5570617367) (lf 3457383) (lf 4362346525)) (node (lf 130853696299178) (lf 66527500755017) (lf 102266795671606) (lf 130853696299178)) (node (lf 66524816023593) (lf 1666395090623021106) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 11208302727) (lf 103916399648939) (lf 13872528070710125199448) (lf 11208302727)) (node (lf 83573018345606) (lf 7181279307) (lf 3408183) (lf 83573018345606)) (node (lf 56628540203047) (lf 190221686292506) (lf 3539321) (lf 56628540203047)) (node (lf 131953275027600) (lf 130307900137643) (lf 1884262) (lf 131953275027600))) (node (node (lf 13624369291) (lf 4362575901) (lf 3129472) (lf 13624369291)) (node (lf 221195) (lf 14832738445) (lf 3178821) (lf 221195)) (node (lf 58827026571307) (lf 122060556402896) (lf 105562780467216) (lf 58827026571307)) (node (lf 133603213631667) (lf 15906717900) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 936836693155217544) (lf 106115288670369) (lf 3350935) (lf 936836693155217544)) (node (lf 121506572181645) (lf 1744981) (lf 3539287) (lf 121506572181645)) (node (lf 4094009387) (lf 1612345848116068390) (lf 136349643374616) (lf 4094009387)) (node (lf 1396146124410372118) (lf 132506789224625) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 10537345173) (lf 1646665) (lf 3178789) (lf 10537345173)) (node (lf 18143888220177) (lf 188022394503190) (lf 3244397) (lf 18143888220177)) (node (lf 35737416622125) (lf 13282196222757367775272) (lf 128655075131446) (lf 35737416622125)) (node (lf 11511308769138242289688) (lf 134156727894226) (lf 11511308769138242289688) (lf 11511308769138242289688)))) (node (node (node (lf 84122371432583) (lf 103366643826858) (lf 136905641238745) (lf 84122371432583)) (node (lf 48932092911641) (lf 5436448843) (lf 3211577) (lf 48932092911641)) (node (lf 127005875364007) (lf 761941) (lf 3391869) (lf 127005875364007)) (node (lf 63225610002451) (lf 1071986469458493610) (lf 2031736) (lf 63225610002451))) (node (node (lf 112710479126669) (lf 12953559197) (lf 1056881) (lf 112710479126669)) (node (lf 102814874558611) (lf 1513254010118275088) (lf 3162439) (lf 102814874558611)) (node (lf 58827026554891) (lf 120960776274080) (lf 131951059927056) (lf 58827026554891)) (node (lf 1466517) (lf 16175194287) (lf 1466517) (lf 1466517))) (node (node (lf 5570224147) (lf 106115221553312) (lf 3547567) (lf 5570224147)) (node (lf 2214813719) (lf 7852499029) (lf 3490139) (lf 2214813719)) (node (lf 3288719403) (lf 131407143526567) (lf 1277980) (lf 3288719403)) (node (lf 101167352037526) (lf 1085498367650955440) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1677910023) (lf 5973352521) (lf 3309861) (lf 1677910023)) (node (lf 10805813393) (lf 8120901705) (lf 3457393) (lf 10805813393)) (node (lf 62126769446959) (lf 136905372803273) (lf 1523770) (lf 62126769446959)) (node (lf 106115288719513) (lf 2007157) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1204363) (lf 16711622809) (lf 136905641320661) (lf 1204363)) (node (lf 188435) (lf 14564335817) (lf 3440943) (lf 188435)) (node (lf 12953329809) (lf 16711885001) (lf 3506547) (lf 12953329809)) (node (lf 62126769446953) (lf 59930564976683) (lf 136351925076026) (lf 62126769446953))) (node (node (lf 221195) (lf 1548349) (lf 136904768684216) (lf 221195)) (node (lf 1269787) (lf 7315628109) (lf 3473723) (lf 1269787)) (node (lf 126456052375686) (lf 121510263619740) (lf 3441023) (lf 126456052375686)) (node (lf 12550856883) (lf 62129722712109) (lf 133056611369066) (lf 12550856883))) (node (node (lf 385035) (lf 11806492703664571351088) (lf 3162371) (lf 385035)) (node (lf 102264984453258) (lf 16174948497) (lf 3342667) (lf 102264984453258)) (node (lf 129205167055019) (lf 133606435250403) (lf 102264782405656) (lf 129205167055019)) (node (lf 1548437) (lf 62129722695729) (lf 1548437) (lf 1548437))) (node (node (lf 12013723795) (lf 1745101) (lf 3227925) (lf 12013723795)) (node (lf 1318945) (lf 16443449557) (lf 3342691) (lf 1318945)) (node (lf 131403519221927) (lf 1071983720075411622) (lf 136349911810076) (lf 131403519221927)) (node (lf 66524816023607) (lf 1666395641519816786) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 319495) (lf 1414163272303001626) (lf 66528306077785) (lf 319495)) (node (lf 450583) (lf 14564270217) (lf 3162419) (lf 450583)) (node (lf 56628003282983) (lf 6241804363) (lf 3375481) (lf 56628003282983)) (node (lf 132504104607919) (lf 1630362445917274154) (lf 131954281152576) (lf 132504104607919))) (node (node (lf 10403029131) (lf 4094124061) (lf 1711438234930479164) (lf 10403029131)) (node (lf 3959644179) (lf 14832771277) (lf 3375425) (lf 3959644179)) (node (lf 7046897705) (lf 14967054545) (lf 83572547584016) (lf 7046897705)) (node (lf 16308986035) (lf 7584194605) (lf 136355683172466) (lf 16308986035))) (node (node (lf 3288473613) (lf 106115557171377) (lf 3285391) (lf 3288473613)) (node (lf 85837127663781805736280076) (lf 942163) (lf 3408215) (lf 85837127663781805736280076)) (node (lf 128654538793098) (lf 1892455) (lf 128653061865496) (lf 128654538793098)) (node (lf 1396146674501828646) (lf 13577380161132188794928) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 14161436819) (lf 6912794631) (lf 3440927) (lf 14161436819)) (node (lf 2214797329) (lf 188022394601542) (lf 3342697) (lf 2214797329)) (node (lf 130853696299174) (lf 66527500754985) (lf 105565330604086) (lf 130853696299174)) (node (lf 66524816023577) (lf 134706483716275) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11208417415) (lf 103916399583387) (lf 13872528070710125199416) (lf 11208417415)) (node (lf 1253401) (lf 1486246156249423882) (lf 3424567) (lf 1253401)) (node (lf 56628003266567) (lf 190221686226970) (lf 3187075) (lf 56628003266567)) (node (lf 1466419) (lf 131407411962027) (lf 1917034) (lf 1466419))) (node (node (lf 13624500363) (lf 12953559227) (lf 1958111) (lf 13624500363)) (node (lf 483355) (lf 1712209) (lf 3227973) (lf 483355)) (node (lf 58827831877675) (lf 122060556402848) (lf 1179664) (lf 58827831877675)) (node (lf 133603213598867) (lf 16108069068) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 936845490254913676) (lf 106115490054320) (lf 3449251) (lf 936845490254913676)) (node (lf 6936696433977169445004) (lf 5973385299) (lf 3359067) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 1612345298024710182) (lf 100066027552796) (lf 4094042157)) (node (lf 828762948696850582) (lf 1085498367919587536) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 117108525703317) (lf 5436416071) (lf 3195173) (lf 117108525703317)) (node (lf 88521223381137) (lf 188021991850006) (lf 3285391) (lf 88521223381137)) (node (lf 62125695688749) (lf 13282196226605859799080) (lf 131953610063926) (lf 62125695688749)) (node (lf 12953526455) (lf 134156727894194) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 110511187435657) (lf 103366643826842) (lf 136905641107641) (lf 110511187435657)) (node (lf 6789122479188201341064) (lf 6241755211) (lf 3309881) (lf 6789122479188201341064)) (node (lf 127005338427527) (lf 761933) (lf 3416479) (lf 127005338427527)) (node (lf 63225878437907) (lf 1071985919098699946) (lf 128658296356966) (lf 63225878437907))) (node (node (lf 112159850864778) (lf 1581121) (lf 1056833) (lf 112159850864778)) (node (lf 102814874558603) (lf 16174948557) (lf 3211591) (lf 102814874558603)) (node (lf 58827831861259) (lf 1859683) (lf 133050571571216) (lf 58827831861259)) (node (lf 2007219) (lf 16040943847) (lf 2007219) (lf 2007219))) (node (node (lf 3422773267) (lf 869298094524989600) (lf 3383707) (lf 3422773267)) (node (lf 270363) (lf 14564368595) (lf 3539291) (lf 270363)) (node (lf 3288719399) (lf 1071984270166999238) (lf 126454307012636) (lf 3288719399)) (node (lf 100617260679318) (lf 1085497268139327664) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3691192343) (lf 7047094345) (lf 3326245) (lf 3691192343)) (node (lf 12953329821) (lf 8120901657) (lf 3482023) (lf 12953329821)) (node (lf 62125695688721) (lf 131957033582792) (lf 126456320278586) (lf 62125695688721)) (node (lf 136902151184567) (lf 8121131123) (lf 136902151184567) (lf 136902151184567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a22d8c0450a71 0x148c23544e98a46 0x3942dac4af0b67 0x121e28984868b6f) (w 0x148c25745b989d6 0x16f605b80e48b77 0x87a258c45d0961 0x144c28845bf814e)) (q (w 0x144428984fa8b83 0x14461a3835e89f7 0x10d22e1c36b0829 0x14822e2c45f0a42) (w 0x148c25045c78a46 0x12e4270847c8943 0x13b22e4c2610212 0x172e1ab84ed88b2))) (q (q (w 0x10d42e3c5c70a1d 0x76a2e7c5c30b9b 0x148c27c45d183c2 0x174e21a83d10a42) (w 0x5c22eac45d08e5 0x4540b145d7828e 0x24c08d81dc8bb3 0x17760be824c8bb7)) (q (w 0x14b22efc52b0869 0x11cc2f0c43508ba 0x178e114856288e7 0x222f2c41307a1) (w 0x145c24745e7836e 0x123e08481a308ea 0xf322f4c22b048d 0x16fa2f5c17b06e6)))) (q (q (q (w 0x128425745bf844e 0x118428684668943 0x119e28684b688c3 0xcea22fc45f0a35) (w 0x115c24b44b78586 0x117e22f846a88af 0x128a235c52309ad 0x11ac28d44a38a3e)) (q (w 0x135e293843488d7 0x1222293c5e10935 0x1c061448988b2 0x116c24c40c3818a) (w 0x134628984d0818b 0x133628785230999 0x122a237c45708dd 0x4740ef448b88ba))) (q (q (w 0x178628f851c8a47 0x11da22dc45b08e1 0x11c6084849d0a32 0x11ec0d2844f0921) (w 0x127625a8260889f 0x1156084845508fd 0x11fe10f80330439 0x95a1cec1470739)) (q (w 0xd1c1cd44b5831e 0x17be08e816e8bdb 0x133c26cc51f09b1 0x121e24384968be3) (w 0x96418581c90849 0x76224bc1fd020a 0xd922f9c11d0376 0x5c22fac11d0786))))) (q (q (q (q (w 0x16ec29045f7823a 0xd52290c4350496 0x11c40f9435586d6 0xf64144838083e7) (w 0x138c295447187b6 0x8dc0d3821c8b77 0xa1c14683dc8bf3 0x116622c84fc8bf7)) (q (w 0x5ba2fec2b1076d 0x144c28145ff82e6 0x140428f84948a07 0x6e40e0821e8c03) (w 0x924250820e8c07 0x11d428b84468c0b 0x4f4303c1090002 0x89c10f4135826a))) (q (q (w 0x140628f8500827b 0x2147c28f0041 0xfaa223c449088e 0x1284108444987fe) (w 0x161c09d856a8943 0x117622e84aa8ad7 0xe7a255c3ff0861 0x93201ac033006a)) (q (w 0x4c40b8460983ce 0x13fc279460b8216 0x13c628f84f089e7 0x130a306c45d0419) (w 0xda420d44c38a2e 0x18461d184328c1f 0x13aa309c3a3079d 0x8bc2ad44eb8a26)))) (q (q (q (w 0x18561c083d68a27 0x9a230bc30704d1 0x714213461985c2 0xbfc20c461b8842) (w 0x162c1a0858c8c3b 0x18861bf84208c3f 0x188e12e81c104b5 0x18961e183c10691)) (q (w 0xfda313c1990c0d 0x8e419346298c4a 0xb0e16182688c57 0xcda316c1b503bd) (w 0x83a317c33b055e 0xba41fa463188ba 0x113e22781088c67 0x3922f6c3bf0bd9))) (q (q (w 0x6d41fd46358102 0x6a60d481da8c6f 0x18e608382c10671 0x171e21a85c70831) (w 0x1364292463b87fe 0x18fe1d1838a8c7b 0x132a320c0f904b1 0x119e15e826108ce)) (q (w 0x13fc265c5290869 0xc24181826889ff 0x5cc1b483dc8a53 0x190e0f7824d0836) (w 0xb0a30bc3010c2d 0x72410e42c3857e 0x2a40724645837e 0x14bc07585428c8f)))))) (q (q (q (q (q (w 0x114c25684c68c93 0xfea325c001052e 0xfda326c3f5037e 0x149c0e8464f8356) (w 0x74406284d28a4f 0x194623980e4818b 0x1092237c46f03a1 0x7840e846538372)) (q (w 0x149629284348cab 0x134a28ec51d0a3e 0xbd428fc4350b76 0x195e23985bc8b77) (w 0x98232cc51d0859 0x23c2dd44bb8976 0x196e15b83348b77 0x14b2269c4e309a5))) (q (q (w 0x10d4109865d88ba 0x126e259849a8cbf 0x12ce04181eb0a4d 0x962330c1e104b9) (w 0x13fc27e4663820a 0x5c09244fd8796 0x193227fc1d903b6 0xee421c4665868e)) (q (w 0x19a604780e48ccf 0x14ae295843d0869 0xd422e6c5cd0835 0x814212466b86d6) (w 0x19be03481da8cdb 0xe7a338c3bf0871 0x10243274673829a 0xd8400d82728c9f)))) (q (q (q (w 0xd7a33bc35f0ceb 0x72410f46798706 0x19f61bc84208cf7 0xfe233fc12306cd) (w 0xc5a340c4090356 0x12e41304683816e 0x12e6198825884c3 0x1372342c3050849)) (q (w 0x197421a44dd89c6 0x197604781d089c7 0xe6c1cc80370531 0x138e271820e8d0f) (w 0x18f621a863d0629 0x42c1a94689815a 0x76c00b81d88d17 0x1a3e0ff84248d1b))) (q (q (w 0x17aa2e1c4410b85 0x93c2f945eb8882 0x114622880008be7 0x2229c4530001) (w 0x1134000444b8896 0x113623a81088003 0x42223ac4770211 0x11ec084447788f2)) (q (w 0x42623e810888f3 0x12f221ac52d0869 0x145c231447b8a2e 0x112e28c844a88c7) (w 0x223ac51908e9 0x143423b40018a1a 0x11f627b84c488ef 0x114223cc4f708f1))))) (q (q (q (q (w 0x1384130445189c2 0x1216256848484c3 0x17a2229c4ad08a5 0xbec13044ad887e) (w 0x1bc16844bd85fa 0x10bc1208416898b 0x11642f0850f079a 0x90626585250b8a)) (q (w 0xfda270c0150249 0x9f42e444c5898a 0xdb41b785c889ef 0x145e019814e8a1b) (w 0x1b428cc14f0449 0x1714257452d800e 0x10c42df83148bd3 0x124e22884928d23))) (q (q (w 0x18ca349c0ab0cd1 0xb8c1fd463385c2 0xeec21c42e387ee 0xf5e1da83d68d2b) (w 0x1a5e01380b108a1 0xb4234cc23308a9 0x4840ee469b80d2 0xb0407e83388d3b)) (q (w 0x17a4126469f864a 0x1a8e16583f88d43 0x18d2352c10b06c9 0x17c417946a78156) (w 0xb3c17f8081062a 0x1aa60f082588be3 0x19822f4c5e90491 0x65c1f5466182e6)))) (q (q (q (w 0x1ab6167863c8d57 0xbca357c50107cd 0x3bc31a46b18102 0xebc1d685c88d67) (w 0x9740b983d08d6b 0x97235bc1e10822 0x1adc20d4195832a 0x143c20a84f90a1e)) (q (w 0x1ae61d084fc8d6f 0x109235dc0a70cd1 0x8ac29046bd87fa 0x2ac19083148d7f) (w 0x29c0cb821e8d83 0x8e40fe86408d87 0x1b161d1842c8c83 0x4221d8c4f50761))) (q (q (w 0xefc28844f58466 0x1b1e1a383988a23 0xe2a364c19304b9 0x13ba1c5c2a7053e) (w 0xad402a46cb88aa 0xd9c1428360856b 0x1b1c15586868d9b 0x6ec11046cf868e)) (q (w 0x65c0e846d1844a 0x52c05f82208da7 0x1b5616183388297 0x87a296c06f0a59) (w 0x91a28bc21d0a2e 0x100c35a81ed030e 0xf5a36bc4330862 0xf5e13183bb06f6))))))) (q (q (q (q (q (q (w 0xeda36cc1b503b1 0x95a36dc3990566 0x6c09146dd83fe 0x772091c36106be) (w 0x19da36fc1df0372 0x9a2141c35f0506 0x186a182c30d060a 0x824213430d86fa)) (q (w 0x1b8e11582488dc3 0x186a372c22b0495 0x140c1f346e78512 0x7ec21246e989ae) (w 0x8ec0d3821e8dd7 0x1bae20486ea8ddb 0x87a34ec0930d39 0x6bc1fc46ef836a))) (q (q (w 0x13141fa46f18812 0x1bce2058424898b 0x62e0c584750919 0x11d624e84c3052d) (w 0x9c2246c1bf0cf5 0x4e17982ef0026 0x130e0c1818708a9 0xdbe1b7811106a5)) (q (w 0x131233dc1ff04b1 0x107426246f587fa 0x1be604785bc8def 0x97a37dc1c904b1) (w 0xaac30c425f844e 0x4f60da813c8c33 0x111a37ec3fd07d5 0xb3c17946ff8082)))) (q (q (q (w 0x1c0e16782ee8e03 0x842357c6af099d 0x954213470588ba 0x14240cd86308e0f) (w 0x81437d84248c63 0x1c260e484228df7 0x19e2385c4030d69 0x51c112470d868e)) (q (w 0x1c461a3839e8e1f 0x1ad2389c22f0865 0x113238ac37106e6 0x1b9238bc17502f2) (w 0x9a2250c22b0942 0x422372c3250646 0xfd238cc17502f2 0xd7a1fac2e705be))) (q (q (w 0xb7c168471b867e 0x1c7e0a881708e3b 0x1a6a390c19102dd 0x6bc10e42df85be) (w 0xe6c15682988d37 0x80c12c4723873e 0x87a393c23d0e4b 0x2f406c4729836e)) (q (w 0x1cb611e82588e57 0x1b1a039c0730e55 0xdfc30d46c7876e 0xf9c30081d28c37) (w 0x108421383fd03c2 0x1cae0a286d08c03 0x181a397c11d03b9 0xfaa087c117021e))))) (q (q (q (q (w 0x14041f541178336 0x1cce24581628e63 0x10ba0e7c19b039d 0xd041f447358746) (w 0xe6c156839e8e6f 0x1ce60228536855b 0x157239dc08f05e5 0x1cfe2be873d8152)) (q (w 0x1d062c180a90ac5 0x15a21fac3f50989 0x5f42c447438e72 0xfdc1fa86528e8b) (w 0xab41db839a87eb 0x183630684348ca7 0x15b42bd84970b0d 0xf0c09347478a8e))) (q (q (w 0xfda3a4c16d02d2 0xf040b6474b838a 0xf7415883b48e9b 0x1b34139474f87b2) (w 0x1d4e1a383668ea3 0xfe23aac1c10439 0xb84168475780da 0x1d560dc875485c3)) (q (w 0x1c8a3acc2c307b9 0xefc1b2475b8782 0x1d761ff859a86cb 0xd222d3c3ff0b4d) (w 0x9623afc3b90776 0x51c3ad4761846e 0x175e1e085d68eb7 0x1d8e11b875504b1)))) (q (q (q (w 0xc9a351c3fd0d45 0x1ca2193c26304ca 0xb1413447578eae 0x5c0b742c18582) (w 0xa341bf4765886e 0x13da3b3c423084a 0xf2c0ab812d0546 0x10f41e6842f085a)) (q (w 0x13de0b281d882af 0x87a38dc26b0e35 0x6fc0e486450066 0x1da61b583cc8c8b) (w 0x1dae13282c307ad 0xf661bc83bb07b1 0x13f621e83a309f9 0xb423b6c13b0719))) (q (q (w 0x9ca3b7c273000a 0x9a23b8c2990006 0x7621bdc3b306f6 0x172c265477383fe) (w 0xbfc2a345cb8682 0xa241c147758b0e 0x99413382c88eef 0x1dee0df81d88ef3)) (q (w 0x10e22fbc3c30bed 0xf0c21c416782ce 0x1dfe08d80948efb 0x10e23c0c16703b1) (w 0xa2c01047838782 0xa2e0a4816c8043 0x12de1318529096d 0x198a3c2c2c70e71)))))) (q (q (q (q (q (w 0x121426347878412 0x131e03a80a4890b 0x1c9a1cec3c10739 0x10f430940f981f2) (w 0x1ce11d80728c27 0x1842255c43b0955 0x3a43534611887a 0x173e22085ce8d4f)) (q (w 0x1ada31dc43b0c75 0x10ec12046b78882 0x190e22186428483 0x1282393c1b70ead) (w 0xefc36344a1887e 0x1b3e1df86ce8d8f 0x1afa386c3bf0e19 0x119402546bf887e))) (q (q (w 0x1c2412c44658002 0xd1c33a4757840a 0xd041a946758a22 0x6c1ad81268f13) (w 0x1e2e0fb825686b7 0xed2347c6170d1d 0xef421c43b584c6 0x1e3e0a8816c8f1b)) (q (w 0x11c23c8c10b02dd 0x1e4e0b783bd023a 0xe023cac3330871 0x4743b34381876a) (w 0x1e5e03683fa876b 0xe0e1b086cd0705 0xe6c1cc80370299 0xdd63658374806f)))) (q (q (q (w 0x12aa365c35d07ed 0x6ac3c04799845e 0x168c1b585ae8f03 0x1d463a883668b5f) (w 0x11ae360846b0861 0x87a011c2910045 0xee43ca429180ca 0x1e6e0da874a8f2b)) (q (w 0x16aa3cec2bb0d69 0xc842b3479f87fe 0x17e40b282568f43 0xdac20b45f9846e) (w 0x1d360a3874c8f47 0x8723d2c1a70449 0x19411247a7836a 0x1b6400b81da8f53))) (q (q (w 0x69c0ed47ab836a 0x89c10e47ad802e 0x1ec617f87008f5f 0xa261448287084d) (w 0x6cc10d806503b5 0xe061c0874e8437 0x12aa3a7c11d03b1 0x10c23d9c43b0a3a)) (q (w 0x146c218c3150d46 0x1a8e2ef85c509ba 0x1ad438a82fd0829 0x81421147b58876) (w 0x14b629683f88f6f 0x1ee62ca81150ae1 0xeee1bc83bb0245 0x5aa3ddc12702dd))))) (q (q (q (q (w 0xbc01f416b8262 0x1e3a01fc0db01b2 0x2042a2478f8006 0x1ccc21a4545811e) (w 0x1ef602285408e67 0x92a3dfc08f03a5 0x3c412447c182fa 0x6640ea47c383ca)) (q (w 0x1f1e09581088f8b 0x72432282910011 0x7140ec81db002e 0xb3c08b4017837e) (w 0x1db61d1876c822f 0x11aa3e4c1e70d41 0x11ae11a8321087e 0x53a3e5c1b507f1))) (q (q (w 0x142a3e6c625072e 0xd0a202c4050986 0x6b410f434389ca 0x1396279838c835b) (w 0x111a285c29103b5 0xc2c21247cf8166 0xec623b83b08fa3 0x10d21bdc37b07b5)) (q (w 0x147421744778e0a 0x1f4e0b9816c8e0b 0x1f5617c831b0679 0xcec19b83230581) (w 0x1f6634f85290faf 0x1f6e1fd82e305a1 0xc5a3e9c1310fa5 0x10c21c3c433070e)))) (q (q (q (w 0x5a2218c5e109b2 0x102433641698216 0x1f76160833a8cdb 0xcf2045c08b088d) (w 0x110c3e447df85f2 0x27c00a828e8fc3 0x560e081c70146 0xcf23f1c37d0eb1)) (q (w 0xc0c16047e58582 0x138a3f3c3370672 0x80c33147e98336 0x1bfe37f849c8cc7) (w 0xdda3d1c4410f45 0xd5e1a9835704f6 0xf6c2fd82b304d1 0xdde07181d48567))) (q (q (w 0x11342fdc0af0f9d 0xddc1168113021a 0x117424d865f041a 0x214045422d886a) (w 0xdde09d860c8117 0xce419d83250c2d 0x12402384508c1b 0xace17282b28f9f)) (q (w 0x1f42172c7cf0211 0xd341b147eb8412 0x4c42fb436386ca 0x1fb61a3875086cb) (w 0x174a3f7c17d0a41 0x13c41c847f186d6 0x7040ec43918a4a 0x1f3c38c47f38376)))))))) (q (q (q (q (q (q (q (w 0x1fde30b83368feb 0x75a3f3c1030fcd 0x13fa00ac1bb002a 0x75e0ff8379031e) (w 0x155a3fcc3ff0ac9 0x124c0d247fb83ce 0x57c0b78568834b 0x692249c1730216)) (q (w 0x11bc33441a580be 0x8d42ae446f811e 0xfc41f983f48ffb 0x1ffe11b84b487e3) (w 0x115225fc4bf04e1 0x7e40ed42318462 0x2006055856288ab 0x138a401c0a90ca1))) (q (q (w 0x57423b4805832e 0x201e05b822b0d7e 0x22404c379084d 0x202e0da87ab08fe) (w 0x203610f814b0bcd 0x203e0018005018d 0x16a2408c0b70ad9 0x6d422a456b8ad6)) (q (w 0x110c0be87c888ab 0x11fc34680088887 0x1a3621f880688ff 0x1f260ed80910fb5) (w 0x1c8a3f7c4450fdd 0x10242124723886e 0x87a409c207100f 0xe8c2cc4815835e)))) (q (q (q (w 0x8ec2ae48178b2e 0x1fee3fd85669033 0x206e2b881e70b39 0x20760cd82cf07d9) (w 0x108a40fc437006d 0x98c38648218812 0x1e2608a87888e1b 0xfda411c1930e71)) (q (w 0x15c2412c1bb0392 0x8dc3924827811e 0x20ae08086c89053 0x5fe2cc817f0a6d) (w 0x18d2369c08f0da5 0x10ca416c54b0e7e 0x170c2af482f902e 0xdac2e647f98ff2))) (q (q (w 0x6a604881a89063 0x35a36ec1c90db9 0x169a018c0310066 0xffc39a40d78746) (w 0x167e2d085a30b3e 0x1c422d1c3a30cb1 0xefc33a45a7877e 0x19e03382908ceb)) (q (w 0x17ba148c4450bb9 0x11043b445dd8786 0x1c4621b816e8bdf 0x520dbc1b70a59) (w 0x9943f140158382 0x1cd607b87d88a5b 0x1b9a36bc4450dad 0x7dc2fc4287850e))))) (q (q (q (q (w 0x16543ae85c28bf3 0x1e7c30e46e78b32 0x1e723b4c5510b5a 0xf341e8840303e2) (w 0x1ce20f8c4150836 0x204323479d820e 0x196e18d865a8f3f 0x1e842c382cf0d11)) (q (w 0x7dc12c46898ace 0x15923ecc79d0f43 0x14c23f1c5530d4e 0x8dc3ec483381de) (w 0x20de0ad8194906b 0x89c3d983210ab9 0x8f43444839847a 0x8f43f148399072))) (q (q (w 0x177c22d87d91072 0x7f441b47e3906a 0x14a241bc7e30f3a 0x1ecc18d83370c72) (w 0x1cd43444839844e 0x7f412c88371072 0x1a2641a87e30f3a 0xa5a41bc1fd0329)) (q (w 0xeb40d1849108fa 0x1b04389831700c6 0x1cd43f385650636 0x138c09d8139106e) (w 0x16142d580b708ee 0x56c12c82270d12 0x7f441a879d0396 0x13642e2851b0fc6)))) (q (q (q (w 0x3a441941398a4a 0x1e1419c41a38c92 0x1926075864688fb 0x11f63d9831b08f9) (w 0xc0e19b83030da9 0x161429f86490ac9 0x20ac00a807908fa 0x89c11b85df08b6)) (q (w 0x4e43f181fd04b2 0x1ef43f180f90f3a 0x4e43f181fd1056 0xb0415a86388273) (w 0x125c21180230d1e 0x4840ff84250602 0x6ec0e487f309fe 0x7fc33d815b032a))) (q (q (w 0x108a011c1390f3a 0x7fc0dd81c903ae 0x19ec12e8023032b 0x8e3ce813903fe) (w 0x10e209cc3a30bdd 0x7243f984ff0d96 0x8c3ec824f0356 0x8e3ce862302b6)) (q (w 0x170a0ebc2ff0a9d 0x22127c5ef09f6 0x1dfc0ed42b58366 0x86e27b821b03b2) (w 0x93e1d183ff049d 0xe0a10dc1a70435 0x16ba1c1c11d0786 0x153223ec5cd0c76)))))) (q (q (q (q (q (w 0xffc2a9449785fe 0x125c1b5841705fe 0x95a23ec76908fa 0x8c2b481f70436) (w 0xbfc127421b820a 0x151c2c285830afe 0x8bc2cf424f8b02 0x17bc06b85ce89ef)) (q (w 0x125a06bc7f909ee 0x35e06b81d70272 0x13de2a887410c69 0x143c28d845b01ae) (w 0x93c2e285df09f2 0x1714287847c81af 0x35c0b9825703c2 0x159c040880281af))) (q (q (w 0x86c06b85550b0e 0x35e08280ff01ce 0x86e2e2850f0dcd 0xbfc2a187990aa5) (w 0xf4415b83350636 0xdac2e284f90a36 0x1e0c2b4424f85f2 0x15a206bc0d70046)) (q (w 0x35c338834d0706 0x116c41640d78046 0x15a21c1c2370bbe 0x4141c1447d8bba) (w 0x35e07380d701fe 0x35c2b481f70969 0xe0423844fb8046 0xef412986670703)))) (q (q (q (w 0x35c27d80230ad2 0x150a06bc0d70d2a 0x94e3ba82ff045e 0x1e82238c5f30f41) (w 0x12aa27dc0d7046e 0x93c19b85ab0636 0x3a42af424f85f2 0x15a4238821a8957)) (q (w 0x1dd229fc0d70046 0x14fc24b851d049e 0x7dc12c822702e6 0x8c27d856908e2) (w 0x3d41c1424f81ae 0x93c2b385550a82 0x15a40fb8259031a 0x96411e80d70046))) (q (q (w 0x29207ac0d703ee 0x86a010c33b0042 0x54049802105f2 0x7f412c818d038e) (w 0x3d4011856908e2 0x3ac40140a581ae 0x8f400a856700f2 0x96405287470a82)) (q (w 0x63407a809703fa 0x15a406b823f0396 0x35c311802309f6 0x2960c78622802b) (w 0x8c06b80150ad2 0x1e6c2fc86d8802b 0x35e21c85690c4a 0x542b482550f01))))) (q (q (q (q (w 0x196c30840f58046 0x75c17c825309fa 0x15343cf855e83af 0x1e7c2b3421b8afe) (w 0x13f2127c5550b0e 0x14cc0f8c1f100a2 0x1582129c5470b02 0x13e43cf853103e2)) (q (w 0x177c22d85c50a1e 0x13f402885ee83e3 0x7c4297854f0746 0x171428784f904a6) (w 0x93c1b581d706d6 0x3fc083821b09ee 0x17142ef851b08b6 0x8c06b85690f06))) (q (q (w 0x1774082801501ce 0x146011856901ea 0x15a4028878104b9 0x560fb80150046) (w 0xe02028c1f70e59 0x35e2b4818f077a 0x1a5400a86670046 0x13a43454015802a)) (q (w 0x3d635a81568047 0x174a0abc0a9041d 0x1d140b141d782e6 0x86e092862c83e3) (w 0x15f2127c2b5043d 0xa3c04f42538cae 0x172c2c6409f8146 0x19ba051c58b0b22)))) (q (q (q (w 0x54c247406f80de 0x1ae0358796851f 0x1c4a15ac0f10a95 0x205c2ae857d0642) (w 0x5ae0b9816a8707 0x11c609887af085d 0x123e32686190db5 0x16b224bc3790505)) (q (w 0x14c2274c43b087a 0x166227bc0f301da 0xe0e1c184fb887a 0x1d0a28ec0b70629) (w 0x3a42a44531831e 0x3c42a1453f8ab6 0x159640286a28aa7 0x16163e1807f0b6d))) (q (q (w 0x15922c8c4090cf9 0x74a2cfc22f015a 0x1832088c1e90222 0x3b42a945ab81fe) (w 0x162407985368aa7 0x174e2f1858e8b5f 0x152a29fc5530a7d 0x20c2074c55d01d2)) (q (w 0x152c2ca857103d6 0x1b042ae45538b3a 0x166421e842c8bbb 0x34402b45e3902e) (w 0x14662f3851881a3 0xcc2f3c0bd0011 0xe322f9c7a70dde 0x179a2fcc597102e))))))) (q (q (q (q (q (q (w 0x51400440bf817e 0x13642f08690828b 0x1bbc01987a68bcf 0x18663ae859c8067) (w 0x77c0f081970c09 0x76a302c11d0e5e 0x15a2324c1a70eaa 0x814379465b8f22)) (q (w 0x1a2618586e08cdf 0x14c2345c43f0b11 0xf6c34585318326 0xb0c3af83490766) (w 0x1edc34546918c2e 0xbca348c69106f2 0x1a4426240c5818a 0xb0c19e46918812))) (q (q (w 0x14b41be87068d47 0xf6c12a880686fb 0x1e541be82690766 0x131212ac3b90d46) (w 0x16441a4437d8812 0x956348825506fa 0x1082296c7850ad1 0x95434545918812)) (q (w 0xc04337868a84ab 0x3bc29a425584aa 0x95612a859a8d23 0x1a8e2cd866d0d15) (w 0x166c21c875f06f9 0x95435183290602 0x1d6430b866e84ab 0xde41ec83dd0562)))) (q (q (q (w 0x1e3c10287fe87b3 0x49e0b783d9024e 0x199c1ecc3310849 0x49c25a825d0392) (w 0xb3c2ee4127840a 0x7241ec878c87bb 0xef409381ff096a 0x49e3ce8569031e)) (q (w 0x108c183877d06fd 0x1f040b9847c8c2f 0x1dec212447d8496 0xacc19d46a383f6) (w 0x1b561bf84268567 0x1b8600180070129 0xcf21bac12f06e9 0x1bce08186e78a52))) (q (q (w 0x1ea2383c2cb0f95 0x3bc2a441b38366 0xffc266861c8e27 0xff438344cd8f62) (w 0x1d1e08e83668e0f 0x45a3aec0bf1019 0xaac14c46318c62 0x1d7e0e084248557)) (q (w 0x3123b4c1c50ef5 0xde433b40c58336 0xe6415486868ef7 0xe6607885848553) (w 0x166c16786190dd1 0xb0433785888b0b 0x11641e8817f02fa 0x166419782b70996))))) (q (q (q (q (w 0x7bc2a5417f86d2 0x19dc140835e8cdf 0x1dfe1a385848503 0x4c42fc4781867e) (w 0x13a429284f102e2 0x152c07c83828f1f 0x1efc0f381eb0b12 0x1e3c085811d0ae2)) (q (w 0x115c19f859d0f02 0x13a429285e109ae 0x1db43bf85968f03 0x149427887810ad2) (w 0xcfc27485990afa 0x4c43b185888f03 0x16641e7838d02fa 0x14942788333056e))) (q (q (w 0x205c27484cb08b2 0x13a42c283470b2e 0x161621b8781067e 0x205c1e787d30719) (w 0x149426584f108b2 0xadc27485990b2e 0x16142b48437067e 0x1616274833f0efe)) (q (w 0x10dc2c287770501 0x161631185888503 0xdac15b84fd0b2d 0x16742cc82810b2a) (w 0x1ddc35c82a88eef 0xdac15b84e9086e 0x16742cc82810b2a 0x1dde19986228d73)))) (q (q (q (w 0xf4427c80230e21 0x13a43bb85890312 0xa042ca836b056e 0x1ae419f859d0b32) (w 0xadc27481d70a6e 0x16742cc859506d6 0x1ad2011c7430502 0xf2c13683d10252)) (q (w 0x13ac22c835106a6 0xb0416a84d70996 0xdac35c833f0046 0x166415b82810b2a) (w 0x1622011c4e90b3a 0x7840f780fd04ba 0xbfc35385cd0aba 0xd42094c5df08b6))) (q (q (w 0x1c2c1ff834504da 0x162426184e709fa 0x17342e186b7025a 0x17042e2833d05f2) (w 0x11641e584d709d6 0x12a0ebc36b0996 0x9bc34b83170056 0x424085846306aa)) (q (w 0x5cc2ce8711089a 0x177c26e81870ad2 0xc6c0ac84d709d6 0x152c081804d0b0a) (w 0x16740b9836b0252 0x15c43dc87be8097 0x162412e81e103fa 0x40c0eb804b02fa)))))) (q (q (q (q (q (w 0x11641e581290a96 0x5cc26b84cb08ae 0x12e2ce836b069e 0x4742b8881b0f7d) (w 0x5f42b4816f0216 0x135c22b8173086e 0x75e08386228253 0x12c2ca81290b12)) (q (w 0xbec20c404b82e6 0xdc41b987150e16 0x170422c83d1079e 0x7f60f084d70996) (w 0x157425785b30d4d 0x40c07e824d0a96 0xb34009426d81ce 0x1134084826108f6))) (q (q (w 0x9b2130c3a7074a 0x41c08185890cde 0x106417d86b484db 0xf3c214837106e6) (w 0x170422c824707a2 0x10d426b84cb0962 0xa06274859d0b32 0x104c374871b0e05)) (q (w 0x11641e883690822 0xb3c2ef84cb09a6 0x98c34342d5886e 0x9842cb83470cea) (w 0xda41b884130742 0x134c22c83d1079e 0xb542cd85df0996 0x166421b828103da)))) (q (q (q (w 0x9862ca84e90b3a 0xc842b287b30b35 0x8f42be873f0aba 0x162412c8227046e) (w 0x8c025826d04c2 0x7f42ce84e90b32 0x13a4011804b0b3a 0x166402587f10b32)) (q (w 0x12e01184e90b3a 0x16243fe80d11029 0x1964113861904b6 0xc6c0b983c90866) (w 0x1f2a068c5250bc2 0x1ee4168880b038a 0xd4c3ae8569000a 0xaac19f834b073a))) (q (q (w 0xc94191814b0d0e 0x11d20fec34f086e 0xd442b48277008e 0x123c149833f073a) (w 0x2ac2cd82cd062e 0x15741ee85dd064e 0x177c26e836b0636 0xa941d084d709d6)) (q (w 0x11642f788170746 0x16742cc84e90996 0x18ac36b858884c3 0x1b940fe8275044e) (w 0x205c13083250646 0x12bc06885ef0742 0x171427585e108b2 0xdac26b85250996))))) (q (q (q (q (w 0x13a42ce8599086e 0xcb418d804b0046 0x166c1d086ce83fb 0x16743d9882f0866) (w 0x179a130c31b09d2 0x166c30c82cf0d56 0x29c377857084db 0x15c2140c3150e76)) (q (w 0xfe43e581970cba 0x103c20882810596 0x205c2f183cd07fa 0xa06274859d0b32) (w 0xe8431986f50cb1 0x9b414086cf068e 0x178422c8261044e 0x134c26e84570a06))) (q (q (w 0x135c29284cb01a2 0xc6c27485990bbe 0x12c01181fd0b2a 0x167c2ae40d1865a) (w 0xa7423382750dca 0x18f418b859b059a 0x177c05b84dd0d5a 0x13a418d80d10afa)) (q (w 0x1622068c04b009a 0x165412c83cd0252 0x138c1aa82270852 0x65c08581030afa) (w 0x76c0ee854b0f96 0x105403c808107fa 0x11640f0857105ea 0x16ec26985c109d6)))) (q (q (q (w 0x177c26b84cb0b9a 0x166c165859d0626 0x10ac2714129859e 0x65c2be80b70d06) (w 0x1e41fe81db0f96 0x7842b882f5082a 0x16ec26984dd0b82 0xb2c2ef84d70b9a)) (q (w 0x15c20eec2cf0b36 0x204047854b08aa 0x206c2c441fd80f2 0x9dc09481dc84c3) (w 0x4a62ce827d04fe 0xfe42b881970965 0x3f419e82e70f96 0x1a9c341855d0afa))) (q (q (w 0xb2c2ef845b09ba 0x1efa0eec2cf0b36 0x15c42a981eb0d4a 0x9d62ce854b05fe) (w 0x3f419e828d0dda 0x157413580a70afa 0x1a9c17a83170d06 0x116c26984dd08ae)) (q (w 0xbfc21b85df09ae 0x9a42a580810b3a 0xa8c379854b03ba 0x4a4233829b053a) (w 0x4a6026859d059a 0x18f20eec2ff0d61 0x4c05a85cf05ba 0xaf4264847b088e))))))))) (q (q (q (q (q (q (q (q (w 0x21c046827708ce 0xa6c17c82f305de 0x152c08186f3067a 0x4a42ef84d303ba) (w 0x1664026804b01a2 0x12e01184e90b3a 0xae431e82dd0dfd 0x23404385370576)) (q (w 0x7f42cd404d85e6 0x15f4223849d0802 0x167402680b7016a 0x21c29b82bb0572) (w 0x1d0a026c2f3011a 0x171c2ca81e10e5e 0x15c42ce804d0b9e 0x13617980790e76))) (q (q (w 0x192c24e827b09f9 0xc6418e8041088e 0x137429b80b70a3a 0x130400940d18bbe) (w 0xdc41b9836b0d32 0x16bc0c483d10a42 0x3442be86410b12 0x3ec19e85290536)) (q (w 0x132c26e84590bba 0x15c4043808d0bbe 0x1cec17982ef009a 0x4e29b859d0a3e) (w 0x132c35084590bc9 0x8c2026c1890b3a 0x12ec350852103da 0xbf417d804d0572)))) (q (q (q (w 0x3ec2ae80e70b3a 0xcf408285890312 0x4e29b801305f2 0x9b4026c0a70279) (w 0x149431e85210a06 0x15c2046c31b09ae 0x18f2068c59d0fc2 0x342094c57d016e)) (q (w 0xc6c0948189011a 0x2344148588811b 0xc6c094832d0a6e 0x23441485ae811b) (w 0x4c18d832d0252 0x94c07c85ae8027 0x4c42fb8568811b 0x19942cb85f90eda))) (q (q (w 0xbb42b8866b0b2a 0x193419f808d011e 0xb3c2cd82cb0b3a 0x8c025854b0026) (w 0x135c275857d0b32 0x236274852509e2 0x1574068c3210b3d 0x4c167859b011a)) (q (w 0x13a4011804b0a96 0x1f82046c57d0b32 0x14dc2c485af0312 0x194402685708253) (w 0x16bc09481890a42 0x14dc0fe88290b12 0xb3c2cd859d01f6 0x7f4328404d8026))))) (q (q (q (q (w 0x1574055853701d6 0xb3c2cd808d009a 0x13a42cc854b0026 0x1652009c04b0046) (w 0x18dc1fe83470b86 0x89c41740238f96 0x16742cc86ef0046 0x7ac307402389d2)) (q (w 0x9ac011857104ea 0xbd416583110b36 0x178405381dd0f62 0x194426985c108ae) (w 0x94c2ef84d70a4a 0x25c07782ff0102 0x10dc02585370026 0x4e274859d0b32))) (q (q (w 0x1c0428e80e70fa9 0x116c26984dd01ca 0x84a011c2cf016e 0x126425481d50c16) (w 0x2dc21b819b0046 0x12140a0404b811e 0x554016829f052e 0x84c107851d0632)) (q (w 0x1424283845d09ba 0x1d3a016c0b707da 0x66c2b8404d83f6 0xe140168197009a) (w 0x166c167833f069a 0x17f4154402d82b6 0x54436f85710096 0x1d440b880030032)))) (q (q (q (w 0x4c21b802d06ce 0x11d200cc59b0afa 0xb6c13c829f0712 0xc64109881d0052) (w 0x140439d82f70a3a 0x125426984dd0946 0x23c0cd81d50932 0x64085811d0ae2)) (q (w 0x166c167857d016e 0xa7c1a084748033 0x207401482db04f2 0xbdc28e83190426) (w 0x137425185010e76 0x75424c849509a6 0xb3c05b808f0336 0xed436e868a805b))) (q (q (w 0x4c40b281fb0cbe 0x19ea025c437073e 0x89c1fe81ff07b2 0x149410783eb0d16) (w 0x136c26c845d0a06 0xcc4213404d89be 0x89c1b481ff0cf6 0x149410783530d16)) (q (w 0x1414280845d09da 0x165c1a083ed0a12 0x13418c82930096 0x15c416780b70026) (w 0x12e2be810b005a 0xcbc026c2890da9 0x4a60788650811b 0x162409ec54b0102)))))) (q (q (q (q (q (w 0x5460ff82010d16 0x23403c80230a55 0x12c0cb815103b6 0x4c085802d0ae2) (w 0x16542cc857d016e 0x108c183837e805b 0x12e0ec81bf0d46 0x149419982590d15)) (q (w 0x89c28385010046 0x15f405b8631022e 0x2341fe8766811b 0x12c2b8808f0026) (w 0x641a5802d0026 0x81434540198b36 0x23c0cd8527005b 0x12e0f081510ae2))) (q (q (w 0x15f405b80130032 0x5fc21340198b36 0x4c2ef8023065e 0x642b4859b0afa) (w 0x65c37e87d08033 0x1e404081db0a96 0x4c26b80190a06 0x166421e859b059e)) (q (w 0x23c21e80188047 0x12c2cc80230ae2 0x15f405b80130b36 0x8e01680128033) (w 0x18d42b882010a95 0x12bc371404b8cd2 0x3c40f0804b0b66 0x12c10285888097)))) (q (q (q (w 0x4c01182070a96 0xe0a025c57d016e 0xd1c074882d08be 0xc0412c84c5047a) (w 0x102433683d90ece 0x23602580190026 0x4c04684090fa1 0x152a046c04b0032)) (q (w 0x39c07d81178c6a 0x15942ae831b067a 0xa242ea822b01a2 0x1d9c1bf8435083a) (w 0x642be80b70026 0x2342c4868b0096 0x16cc257847c82a3 0x3c41cc86350ae2))) (q (q (w 0xe842f6881682ff 0x1784108842f0262 0xff411585250946 0x1a2c00c857d016e) (w 0x660a8808d0b12 0x1f442a5822b02fd 0x4c2cc81510032 0x1a2c025857d016e)) (q (w 0x4f200cc08d0b12 0x162400c84270616 0x2dc025808d0d16 0x18d200cc0130afa) (w 0x81c213404b81e2 0x4f62a5808d8616 0x15c20a8c5d50096 0x2342a587c30dda))))) (q (q (q (q (w 0x54405380ab0aba 0x9620a8c4350962 0x157407f8239040a 0x5fe00c80130d4e) (w 0x4c0bf86890a95 0x65c0f2865c83fb 0x29c377821f0ae2 0x89c046854b0096)) (q (w 0x126c0fe858902a2 0x6400984350baa 0x1192046c599087a 0x2d4058826f0312) (w 0x12c17b8291049a 0x78409e808101e2 0x134c21a85d50962 0x152a09ec5950bbe))) (q (q (w 0xbe418587010102 0x54409e842682a3 0x175426981fd0b12 0xb3c21e84350bbe) (w 0x4c2cc808d0b36 0xcfc0858600811b 0x4f621b835f06c6 0xf9c085833f06c1)) (q (w 0x133c24d85010f7e 0x4f413582f709aa 0x10842b883fd011e 0x78421b830b0402) (w 0xbda09ec59b059e 0x10dc1af826b0a3e 0x7f419f86e883fb 0x5420fec59b07fa)))) (q (q (q (w 0x7f421082138a3e 0xb3c09e854b0102 0x4c2cc859b087a 0x6dc38e413d811a) (w 0x15c413587cb0bea 0x6de17c873b05e2 0x1f2c0cb85270ae1 0x147c0db82cb07f2)) (q (w 0x107c2a586750102 0x23400c830b060e 0x4f4011801303c2 0x9242df804a8047) (w 0x6de07884b10baa 0xbda0fec4710bf1 0x8c2c8423189a6 0x1462011c013027a))) (q (q (w 0x76c370809500ca 0x19d41f787ab0e9e 0xb3c3578150812b 0x18fc187873a827b) (w 0x14942ef84f109a6 0x165c2b8843d0b46 0x4f42cd8675012a 0xc1c14183fd067e)) (q (w 0x109c21182f90616 0x166421b808d0046 0x62011c0190026 0x2062046c0130de2) (w 0x87c26a85d50d4e 0x1c741f9806d05e6 0xbe400c808d0596 0x4c185854b0102))))))) (q (q (q (q (q (q (w 0x13c42f081fc811b 0x166421e88170a4a 0x1ee42eb8568812b 0x13ac1a9810b0db2) (w 0x2541a3859509ae 0x10941fe83ef087a 0xda40098599011a 0x23600c8023067e)) (q (w 0xdf204ac3010ded 0x23404a8425080e 0x45a046c0130046 0x87c07380fb014e) (w 0xc6c0cb8227067a 0xff42d183eb085e 0x134c1ee8151084a 0x136428085e108b6))) (q (q (w 0x13f429285df056e 0x4c2cc843d102e 0xb3c01183690032 0x2562cb808d0b36) (w 0x1aea08bc68b0bbd 0x177c10f857108b6 0x72407381bf002e 0x10dc154813d867a)) (q (w 0x166400c8095087a 0x5460098023083a 0x6421e82b10279 0x4c011841d0b32) (w 0x8e0a883b702a2 0x8c36d86450555 0x8e00c8095086e 0x8c04ac2130849)))) (q (q (q (w 0x166c0098599087a 0x2540094023811a 0x1ba204ac08d0b36 0x166421e809507fa) (w 0x23419f859b059e 0x5fc2a540238046 0x3b42ae408d8412 0x6dc103854a812b)) (q (w 0x8c0f080190026 0x6404685888033 0x177c21a819708b6 0x8c0f080130a4e) (w 0x8c009802d011e 0x4c01181fb0ae2 0x660be86a08027 0x1492011c06b0fb5))) (q (q (w 0x4f6167808d8e62 0x5460e481bb07f1 0x11fa0bfc0ff00a1 0x1620fec2370a16) (w 0x1b941814209803a 0x7043844213896e 0x9b6102882084a7 0x1c1213ac20504ad)) (q (w 0x87a13bc3a3087a 0x8e0d788250046 0x84a00cc4450031 0x7ac2e3421381f6) (w 0x6bc17083f884f7 0x4dc303427d8e4e 0x19441088029001a 0x190a140c5250946))))) (q (q (q (q (w 0x1962141c4af0a1e 0x614226428d87fe 0x158a0c0c24b0302 0x69c0ef418581da) (w 0xa4e0d381d88523 0x163214bc68b0a49 0x15ea14dc56101da 0x159a14ec58703ce)) (q (w 0x198a151c59301da 0x5f40b142a5846e 0x1fe03f86568553 0x1fda155c17d0c25) (w 0xac6372869f01fa 0x76a15cc7450b31 0xda15dc079100a 0x9fc1ba42bd8696))) (q (q (w 0x16607e805884ff 0xed40e481670f15 0x185a0b3c01503fe 0x1dcc0ff86a3037e) (w 0x19ea0b3c167002a 0x6ec33d42d18fe6 0xb9e0b3874285ab 0x166c18d873d0d59)) (q (w 0x1a3c1ac864f0c72 0x13fc02881c904a6 0x41c33d82d105aa 0x7fc0b3857d05ce) (w 0x1ef2028c4fb002a 0x10ec2ce41678876 0x97200ac01505a3 0x1e740ff867b032a)))) (q (q (q (w 0x562b48051002a 0x520cac2bb0ca1 0x166a00ac0510f1a 0x17c423680518862) (w 0x16742a5882d0876 0xf6408282270642 0x6ec0e4855d01ce 0x7dc0bf86230f16)) (q (w 0x14c400a857d016e 0x7f200ac0150026 0x5600a81a703ee 0x18da033c0670011) (w 0x1c0d980690f9a 0x76c0e086ee82ff 0xd7410d41b3836a 0x77c0d9806b0c4a))) (q (q (w 0x1ae0da800502fe 0xd741a483970ea9 0x6d40ef81db0872 0x6d403587da82ff) (w 0x492035c17f0872 0x7243f986290d96 0x1eaa092c439036a 0x152a092c1250382)) (q (w 0x5434585890252 0x24c37780a700f2 0x1ac092803300ce 0x156c07585348067) (w 0x49c345406789ee 0x4960fc81a880d7 0x1332093c43f0dc5 0x10f42d141298876)))))) (q (q (q (q (q (w 0x8fc345824a82ff 0xb601684e88353 0x28a0fbc2370d15 0x10ec14640a38d16) (w 0x7fe24987be83fb 0x1b2210dc43d0ac5 0xedc343428d820e 0x39c06c853e8577)) (q (w 0x30c01780da85ab 0x7bc2c3402f818e 0x2dc2be40c38a8e 0xb9e346857c818f) (w 0xb56073802f05a9 0x15b203fc07f0a95 0x79c2d6429d853a 0x15f2176c5770b1e))) (q (q (w 0x79c093407f80fe 0x1fe03f857085df 0xbc611582350ab1 0x148a017c02f01b1) (w 0xcfc1a583ed032e 0x176c00442f587c2 0x15a217bc1f9024a 0x10241fa43038782)) (q (w 0xc4e39d8570861f 0x4b421981590899 0xac2125c24b0492 0x1f4218ac60d058a) (w 0x18242d4431d8402 0x1a2a191c58d0aea 0x3ac2b043278f3a 0x8a42c4432d8a76)))) (q (q (q (w 0xc2c40443558aba 0xd76413865086b3 0x11da141c2ff0505 0x1b0c04643618276) (w 0x16221b1c2cf0d5a 0x80434e42b5856a 0xdce102876086cf 0xd4a044c0890f89)) (q (w 0x12b2095c12f0256 0xddc39984af039a 0x736115813b0b8a 0xdd62c083410afd) (w 0x20521bbc3bf0ea5 0x8dc34d4383846e 0x163c079853c8713 0x14d41098712872f))) (q (q (w 0x3cc109852e8733 0x1e4a1ccc39901e2 0x3c42aa439d877a 0xe9626982f2873f) (w 0xe9e09385b50b79 0x1f6c03680690365 0x10b2034c1b50c6e 0x12ec20185c705b6)) (q (w 0x146c25782470d32 0x13e41e683710b8a 0x104c07a406d8b8a 0x13741ee40f583da) (w 0x159c22085df0367 0x17643e78342848f 0x5ec17243438276 0x5de3b6834302ee))))) (q (q (q (q (w 0x1632062c2cf0189 0x1d1a0bdc53b0312 0x6ac3ed43438786 0x194c1c4834a86e3) (w 0x51c1e0874d031e 0x39402185fa876b 0xf0611386a8876f 0x1c82159c2b30671)) (q (w 0x542c44339877a 0xf2e1df87ec8793 0x1d3a1e8c3bd0ad1 0x3cc35f43d9832e) (w 0xddc2cd41898312 0x8b609d822c86ef 0x13cc0cd819902ed 0x10d4265822d0916))) (q (q (w 0x1544041857682ef 0x8b63b1868a8333 0x1a2c00a843d0aed 0x8b6098822c87d7) (w 0x165c116813b0af9 0x16e43c4413b864e 0x208c345422d8bb2 0xfb621d8578864f)) (q (w 0x9621f7c06b02cd 0xc9c27d43f3805a 0x1a2c3ce825a864f 0x541f64327864e) (w 0x6ec19343ed8d16 0x176433081ce864f 0x129c252848908ae 0x454345819b041a)))) (q (q (q (w 0xfd63a5859a839f 0xc9c09d83ed039e 0x15c2193c34f0692 0x541938255039e) (w 0x1a2c12882270276 0xfbc345825d0afa 0x16c20e7c68b046e 0x9541f0834d0776)) (q (w 0x56c0e7868b002a 0x75c34541cf82ce 0x41c1f741cf839e 0x73e0e7868b04b6) (w 0xf841a683bb0b29 0x56c345801504aa 0x1a2c00a857083af 0xda43ab868a84a3))) (q (q (w 0x165c0eb8255045a 0x64c0b983ef04a2 0x4ee09d868b039e 0x59a0ebc3fb0b35) (w 0x4ec34581cf0326 0x5421e81988277 0x4ec27d41678d16 0x1a2c0fb83f28277)) (q (w 0x1a2c016872c8333 0x7de21e8582839f 0x2e409984510f8d 0x83c10681130176) (w 0x126c22e822703aa 0x1c040f084d504b2 0x2e60cd868b018a 0x2ee05681cf0435)))))))) (q (q (q (q (q (q (q (w 0x89c05d86bd0c61 0x2e417c868b04b2 0xb60b3802d07d6 0xc3c183834706fd) (w 0x166c345826d0cda 0x7da016c13b005a 0xaf2016c02d0332 0x8dc129837907a6)) (q (w 0x56c102862304b2 0xf84345813b0772 0x1a2c3ce802d04aa 0xb2c1d2402d85a2) (w 0x64c16382b28173 0x1e1c0e487ea8177 0xb6345802d05a2 0x972062c37d0b35))) (q (q (w 0x1a2c0c782d1040a 0x13ec035802d0ad2 0x19a4239802d85a2 0x44e016843480d7) (w 0x163c2e981850a41 0x1622099c02d0b06 0x11542a44095812a 0x1e404780810ade)) (q (w 0x2ac06886510af6 0x4ee04a855b005a 0x13c03884610071 0x10cc1668159004a) (w 0x1b0429080cf019a 0x146c23482350642 0x1a9c29284d90b8a 0x194404385df08b6)))) (q (q (q (w 0xc5a012c02d0156 0x11a426c80cf0542 0x8d42e28525004a 0x25401683210156) (w 0x1d22012c55d0276 0x52433c868707a6 0x1314004826504ce 0xd1c21b81bf0362)) (q (w 0xaea01cc3cb06b6 0x13e1a384370e1a 0x4a038c3470045 0x1eec2b440cd858e) (w 0x941698739000a 0xb0c1ea803f05d6 0x33400982bf0cfa 0x70c0e081fb0842))) (q (q (w 0xcac21b8205038a 0xb0a067c333065e 0xcbc06784250816 0x124c25640cf8026) (w 0x3c4297413b8f7e 0x16d4093416781e6 0x16bc130858901ca 0x21c22381808333)) (q (w 0x8ac25780430082 0x16bc2c485c50cae 0x15f401680150a6e 0x152c07c855c8087) (w 0x1be4359819901d6 0x15c42be80c7011e 0x33c02185df08b6 0x1a82021c537005a))))) (q (q (q (q (w 0x16bc130858903fe 0x135c22b8571086e 0x2942964181805a 0x4c06783330302) (w 0x1dc40c803e8303 0xafc02183330656 0xfe06480130586 0x14540ee87070c39)) (q (w 0x166c0da81b709aa 0xb404081ef0252 0x1864167846a8193 0x1624012855d0b36) (w 0x1624064854b007e 0x5402180cf0b3a 0x91c2b1403f8302 0xb3c1ff86e88087))) (q (q (w 0x8ac10740cf805a 0xeb432c4129816e 0xfa0c0c02d063e 0xd1c187403f819a) (w 0x6660d5859a819b 0x166a0d5c1af0b35 0x10242cd41af8362 0x6de1fb859a8363)) (q (w 0x166a0e0c3f90b35 0xf841a641cf868e 0x7be016824c83bb 0x10520fbc02d0835) (w 0xb420b41ff805a 0x83e01683ce841b 0x10ba10dc02d0799 0x6d42cd422d805a)))) (q (q (q (w 0x8d6203859a836b 0xd2a123c02d0491 0xb4293424987c2 0x946316859a849b) (w 0x16ea129c6810b35 0x19942cd4255805a 0x976288859a84b7 0x171a136c02d0b89)) (q (w 0xb426b42a1805a 0xaf601685248577 0x132a15fc02d0bbd 0x18cc2cd42c3805a) (w 0xb46171859a859b 0x166a169c02d0ca1 0x1bac2cd42e3898a 0xc5e363859a85d7))) (q (q (w 0x166a18fc02d0b95 0xb437443278e52 0xcbe314859a8657 0x166a199c6750b35) (w 0x1b642cd43478f4e 0xd36378859a8697 0x138a1adc64d0b35 0xb41c3437d805a)) (q (w 0xe1e016852086ff 0x1421ddc7db0b35 0x169c2cd4051805a 0xf3601687328797) (w 0x166a1e7c02d08ed 0xb43f443d58f92 0x28e1f080a287d7 0x166a1f6c02d0c09)))))) (q (q (q (q (q (w 0x20542cd43ef8be6 0x166c01680d087e7 0xfc61f8859a81a3 0x1ab21f0c3e10c31) (w 0xb435043f7805a 0xfee336859a87f3 0xa02011c0230b35 0xb41c84281805a)) (q (w 0x9f613e859a8723 0x166a0a8c1510b35 0xb40ca40338066 0x236016808c832b) (w 0x166a1aec02d06b9 0xb42f4430f861e 0x100e01686c48803 0x4f213dc02d04f5))) (q (q (w 0xb403f413d805a 0x92e016824a80ff 0xc8a1b1c02d06c5 0xe0c2cd4323805a) (w 0xe261c4859a8707 0xd821b8c3710b35 0xb40364361805a 0x73601681cc80db)) (q (w 0x5da034c0690b35 0x204c2cd402d805a 0xe601c859a82ef 0x166a027c04f0b35) (w 0x942cd407180e2 0x336066859a804b 0x882203c5d30b05 0x146a0a2c327028a)))) (q (q (q (w 0xdfc108432784da 0x2b60568321045e 0x8be161834109c9 0x8b2190c5950b2e) (w 0x9fc10d437f87c6 0xc2c2a2420f841e 0xafc26987008437 0x86e10d82f904ff)) (q (w 0x1f9a1f1c54504fd 0x15b2204c6f3007e 0x1f92068c55701a2 0x1b9a03bc07701aa) (w 0x7c372803d00a6 0x14a403b80a080a7 0xc2c0bb4077807a 0x3560cb81c08143))) (q (q (w 0xb4a207c0fd0fad 0x8e41f94411814e 0x10560b983868827 0x35220bc31b07ed) (w 0xec00440d587fa 0x8260c8820900ae 0x243a8814903b9 0x8c611882be8293)) (q (w 0x10663bd84970619 0x184220dc2f10a25 0xe8c1174327864e 0x6560f08194883b) (w 0x15ea20fc2f903fd 0x87a178c41b05e2 0x90e11382430da6 0xc9c1c382dd0809))))) (q (q (q (q (w 0x1eb414942dd84ee 0x8a40ab429383f6 0x93e0a5824e82af 0xc9e25885ff03dd) (w 0x99c14c80710ce5 0xefc1dd81bf05c6 0x141bb811f039e 0x6fc1dd44058006)) (q (w 0x73c3be867e8837 0xe2210c405077e 0x73c1ad83bb07e2 0xb441bd804e8073) (w 0x1c8c0b281af019a 0x108401f8039000e 0x9740e783bf0cfe 0x207a01cc40506ee))) (q (q (w 0x1a43398723072a 0x13c0038370809f 0xe408e81cf077e 0x106a01cc67106ee) (w 0xf2c14c82e3000e 0x13e0e783bf055a 0xefc15687710795 0x73c02782650072)) (q (w 0x3363b7825a809f 0x73c1df868704c6 0x99c343425b8072 0x96e0e783bf04b6) (w 0xf4c038816f0ce5 0x9cc19980030036 0xc5c1328039077e 0x13c12d839504ce)))) (q (q (q (w 0x33401c401b839e 0x1c0a640718036 0x6fc09183bb00d2 0xc5c3ac82e302ca) (w 0xefc13186cd050a 0x96c1ca8039039e 0x1e038801b009e 0xfca00dc23b0359)) (q (w 0x8ec1a340398476 0x12e025854a809f 0x1b42038c40b04d1 0x9c0d240cd828e) (w 0x175424d866903aa 0x59c34885488247 0x1240af8122829b 0x48e047811307f2))) (q (q (w 0xdb41a8827903fd 0x59e1b581f682cb 0x10020d6c23b07dd 0x5741e74195832a) (w 0x4ce20385830266 0x1da0dfc7f50799 0x1e4169405380a6 0x8ac0ca407783b6)) (q (w 0x154439a8396839f 0x35412641db81e2 0xe6403340d58542 0x96e05483ce83ef) (w 0x7520c6c18d0c45 0x14c02a425d833a 0x7ec037871c80a7 0xe9202ac2eb04a6))))))) (q (q (q (q (q (q (w 0x9ec12682bf07ca 0x14a037c1eb0106 0x16bc049801d01fa 0xfc00a804b012a) (w 0x45c22d80b705ce 0x7600a8589002a 0xbdc0a684a10b11 0x5bc19c813102e6)) (q (w 0x742b4811b02e2 0x10dc0018015016e 0x7b4226401d8026 0x14e1c383f90466) (w 0x4f200ec01d0af9 0x77c0cb859d07fe 0x45e09083670126 0x152c06482930b39))) (q (q (w 0x45e1e4801d022e 0xcf407385b703dd 0x29c0e0827d05be 0x5cc3f986ed0ed2) (w 0x6d41e4803f0eca 0xd2c0f0825100f2 0x45c012801d0242 0x1c027814f002a)) (q (w 0xc00a8117004a 0x3242ce4117803a 0xa4c00a85890a96 0x16439c40938126) (w 0x24e049801c80b3 0x5cc0f883db0b31 0xe4c08983cd0916 0x13c08583490262)))) (q (q (q (w 0x541288069004a 0x45c00e803f086e 0xa4400e404f8126 0x5cc02c40c98126) (w 0x1eb430181630182 0x4c4064810b09c2 0xfc00280030e46 0x122c124815b003a)) (q (w 0x13e08b804f0226 0xc027814f0c91 0x13e049815b003a 0x87c0a680790821) (w 0x69c3f982f703be 0x46c19c8003002a 0x13c2b4801d0026 0x763a081328007))) (q (q (w 0x13e2c781db0309 0x1662ce81eb0a95 0x115c08a808f03a9 0x10dc14540938576) (w 0x157405f821e8183 0x2dc2bd40c99032 0x3de07b8208822f 0x46e0d781b10381)) (q (w 0x66c1f583c10499 0x7140dc81c08243 0x176424381d28267 0x58e079853a829f) (w 0x15a20c2c39f0b25 0x11ec13841af8322 0x4418f41b5893a 0x5c212400f801e))))) (q (q (q (q (w 0xbfc2ce401783f6 0x76e05b81ce838b 0x18d20efc1c50a95 0x7c615f845b018e) (w 0x7ee301848d0849 0x82615f845b0c69 0x7ee10480a703f5 0x152c0ef82f903e2)) (q (w 0x5e17c80168413 0xffc11383630ee9 0x15543d982cf0a3a 0x39c19e831b038a) (w 0xafc26e82f9007e 0x45c1fb42518412 0xc6c07386fb04a7 0x5e00b825084c7))) (q (q (w 0x1d7a132c0a707ed 0x65c132821f0392 0x98c00b8571049a 0x39c19e831b01e2) (w 0x26c12882f9007e 0x5e2a58209013a 0x162204dc0c705a5 0x5c0e280f107f6)) (q (w 0x5e2a5820905f2 0x35204ec3b50ad1 0x7ac05cc2bf0172 0x336066856881ab) (w 0x206040801704fd 0x10dc13682830025 0x15c400a8589007e 0x3542ce41c58b3a)))) (q (q (q (w 0x5c0e280830102 0x61400a83e28107 0x26431d41c5802e 0x2660e2801704fe) (w 0x71604180150569 0x7142a280d50ae1 0x5c04180990b3a 0x1cc38e40838a96)) (q (w 0x7ec1a683290662 0x204041802503e2 0x6f419482d480e7 0x54408d81c1084a) (w 0xbcc165834d0266 0x6c42a282bb09a2 0x1cc041801700aa 0x54425c40558102))) (q (q (w 0xbcc16583fb040a 0x151400b82bb09a2 0x20c0408055002a 0x2440a440178a96) (w 0x7842fb869d0e5e 0x47400b8437064e 0x6e05e801a80ab 0x1c2039c2f7002d)) (q (w 0x81c1828425061a 0x1541e44071802e 0x8ec0a540558226 0xf74004868d0afa) (w 0xc00b81250b12 0xafc26e80550ad2 0x69c01a870e80ab 0x1622040c4370eb6)))))) (q (q (q (q (q (w 0x20e2be80c7039e 0x15602a82490102 0x1a342be80bf0dd9 0x1542b4858907ba) (w 0x15615f84dd0006 0x1b9407d87df03fd 0x5c1ee83e10b3a 0x143c26e8081807e)) (q (w 0x19dc1b4826d057e 0x77421b876b0832 0xc741f0409980aa 0xb3c1a083e707fa) (w 0x140406ac0170b2e 0x15404c8595057a 0x112c25f40558026 0x9fc118801104f2))) (q (q (w 0x19a416780b50162 0x116c1a78571011e 0xd8a04cc055057e 0x92c186822707c2) (w 0xcf4223831b0dca 0x26c11882f904de 0xb3c05a80b104fe 0xf74047866901f6)) (q (w 0x5c2c485950ae2 0x9b428d84af007e 0x15415f84dd08b6 0xcf202ac0130132) (w 0x8c417c80dd082e 0xafc26980e70e06 0x3dc2a04099859e 0x3cc06780910ace)))) (q (q (q (w 0xf2419f82f506f2 0x140400b83430bea 0x137416786c1057a 0xfc04c826b057e) (w 0xdc1e980568123 0x65c19f80c906be 0xf8401d813d0656 0x7e409283590012)) (q (w 0x39c00b84370122 0xafc26e83dd0006 0xfc04c826b059e 0x64406080728013) (w 0xecc18d84088077 0x10dc2be80370a3a 0x20641274037802e 0x92401d8037017e))) (q (q (w 0xf7407682cf0012 0xafc26e85890b5e 0x2600980550006 0x1dac20c83690101) (w 0x10dc06a859506be 0xafc26e826d0a1e 0x240ee82bd0a02 0xfc02a809904d6)) (q (w 0x1c400940098026 0x90c19287b30b3a 0x29c2c483dd018e 0xbe419e831b07ee) (w 0xafc26e80e704fe 0x15c404781130936 0x2601f80550012 0x29201bc6e50fbd))))) (q (q (q (q (w 0x1ce201dc017020a 0xf7202ac203051a 0x5c15f84dd01f2 0x6640ec40098012) (w 0x2400b811d03f2 0x1c611582dc80af 0xe2039c0f9002d 0x1c740bb40398012)) (q (w 0x2400b834d0036 0x24613b817a8103 0x139a04cc1db0af9 0xf52052c34508a6) (w 0x2c6004801707ea 0x15c404dc08f0135 0x342041c083017f 0x116c004873f0cd2))) (q (q (w 0x1cc0418015057e 0xc0d640738106 0x29c01c40038012 0xc2b8808f05a6) (w 0xa94004802500e6 0x27a01cc073002e 0x36c4078065007a 0x54409980d9005e)) (q (w 0xbe429482f30596 0x39c01f8009067a 0x9400b80750072 0xf5c009402f8012) (w 0x9401f802f0dca 0xafc269808f000e 0xd82017c0090ae2 0x31c01ec5970456)))) (q (q (q (w 0x2400385890afa 0xbe01780570ad2 0xfc21b83b30c29 0x15e00b83090a52) (w 0x19600481990161 0xcf40cb831b00a1 0x31c02b81290456 0xd242c480130afa)) (q (w 0xe4073803f00ca 0xbc14b84a30012 0x15f4130813a805f 0x126c25884370b12) (w 0x28401785710226 0x2e2017c009002e 0x167413083d7006e 0x39c01f80070026))) (w 0xbc0018571011e 0xe0048039004a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(1,136354945818816),(3,15772475506),(4,1826931),(7,63229100089351),(9,1966303),(10,1581239),(11,1826968),(12,508942495779250208),(13,12550643859),(14,8855301948774091194415),(16,549710666226090511218712379526),(17,15168135282),(18,12886179954),(22,508965585724825647),(23,14966849722),(24,6936745975222539288715),(25,122058341539954),(26,1071985919098314891),(28,1826848),(29,132506118004911),(30,1053878050892406810),(31,1827025),(33,1117024659453141020),(37,157240363851802),(38,9187559539076260044984),(39,1080985969245421601),(41,1747463180235702304),(42,132504104411183),(43,9150670557278187020505),(44,136349642858551),(51,105563586428961),(52,124257364795506),(53,3691249690),(54,299615645646305169030603210792),(55,544998782736457753),(56,36271980955053267146465312),(59,828762948695752730),(63,102266796441632),(64,136904164466845),(68,1396148323769171987),(69,213858702778378),(70,63779392602162),(72,70729244645762236787687473),(73,56628540227631),(74,12886179873),(76,102266862837792),(77,12482699296),(78,1058472369222803502),(80,16711360626),(81,70730646814484068185931814),(82,4206335084793312657414),(86,14021083914120836112413),(93,8892402622298062061713),(95,12483739680),(97,9150422813657874776121),(98,136904365998194),(102,129205166882862),(107,9150670556728430960686),(116,10470228001),(122,63145794026134200302842725932959539257),(124,12953297049),(132,27112341544),(135,3800240972558527250442),(136,11437526317883373985814),(137,432),(139,105565599039515),(144,58336574272455841167917078),(145,34456784196986082125275168),(147,1441187618846343200),(148,172627688120370),(149,1612345298024603689),(153,14094377074),(154,3947814924598514958342),(156,13577348635934730281008),(162,6936818041062712983666),(166,105563317993505),(167,255032575083620988169172074518),(171,1414166021082071069),(177,1053921484755968033),(178,113652235457531251960594505),(179,13872496541113814548536),(180,96768768688167),(181,1071952929722081323),(189,8633940996796946661425),(191,63779258589276),(192,7785553997),(194,1116998270905679905),(196,62126769528849),(197,4132291374184401272848),(198,106114617442449),(202,6751801097942783492122),(204,12282388594),(209,85772108693537),(210,4206118885623523786758),(212,1441187618913386528),(213,12550824050),(215,132503030603822),(217,28790980723),(218,3763514135191721926662),(219,134155586650226),(223,292759817121218578),(230,3947895998188907528239),(235,124258908258418),(239,16644243545),(247,1441187618644951072),(249,4427475312558819573784),(251,1085489568873054241),(254,66528171884636),(255,1693419988130267224),(262,1693419988130267192),(263,911160140858078926698029908012),(265,132506050601113),(269,136903761772659),(278,208914994790460),(279,517973337956999210),(280,5503500310),(282,136905641074802),(288,4464634545524142047297),(291,1441187618913452064),(292,15436898419),(294,30790016974870),(297,864793390754791488),(298,5906153527),(301,32989308600349),(302,11437499269896189689875),(303,869295894964731965),(304,136352328237113),(310,413),(314,136902151209136),(319,7718240278),(320,32340979549714545964695570),(323,16711819465),(324,136903225057464),(327,34456378337087414027485202),(331,3408064),(333,1053947876390813729),(334,9150449853955188408377),(337,1116998271174115361),(340,11142342363015744405542),(341,13577312603837364183087),(344,1121518366428995729),(345,8892402622299068825760),(346,12886147105),(348,131954280636463),(349,420),(350,416),(351,428),(352,14228791441),(353,424),(358,124259646742642),(361,2147696662),(368,14832787602),(369,134155586928754),(370,25841476370450),(371,102258943844384),(374,9150666030035837517881),(375,11806461178467112640544),(376,105565599793213),(385,16040943662),(391,16711958642),(393,188028702883922),(394,1121518363744641169),(398,136905573720217),(400,1053968764360294442),(401,792356587177400500631468638240),(405,63779392733266),(406,1053928084376207393),(407,1099009712664731762),(426,105563585749051),(427,891425031574052344718489354278),(430,12214075418),(432,481918149437284378),(434,127005875363883),(439,13208413748962376736809),(441,136902151200928),(442,8634112156672665083962),(446,32989308665882),(447,14020043469356679004211),(448,9150670558927722954928),(449,106115422699634),(451,35738154827808),(452,106115422830706),(453,1630361895557636173),(456,58830449360938),(462,9150670557824788332719),(467,292766415130460182),(472,4132561623149539852328),(475,14352854951277199802385),(477,124256760512626),(484,1499200),(486,26391433527334),(487,32989308600346),(488,16175194158),(492,1040432681274695731),(494,23220945011),(496,16643956851),(502,4685689757393953241241532473016346),(505,103366643630194),(506,124257230536818),(507,7718273050),(512,35738154893344),(513,1711431637659377756),(519,122060287484049),(521,869297542957056114),(522,97311141625888),(526,517976086736068650),(527,1693472765024043112),(545,4464621008333423632416),(547,213856219643910),(548,1666398390298755122),(550,26038599720),(551,4206118885624664883218),(552,222652312666118),(553,224851335921670),(555,3449143),(557,3514655),(558,3547451),(567,252231819058216986),(572,26911014952),(580,3481903),(589,3547447),(593,3416379),(597,1035913683047555097),(598,1441187618846343216),(600,3547457),(602,1085473625686343855),(606,222659225526348),(611,7969822190145430036616),(617,3514711),(620,3416411),(622,3514715),(629,3449191),(630,3481959),(632,3416427),(634,222105711386664),(641,3449203),(646,4464585000429071990828),(651,1053945679448522926),(671,105563586494497),(674,12215058455),(693,9150639005139001606187),(725,1121518366966161565),(727,12886081569),(728,126453501706287),(734,157234122457110),(737,13872496542763753201752),(740,378344154973175848),(743,544999334170386520),(744,100617260548153),(746,3547423),(752,3416445),(757,13577348635934796931113),(769,12550873242),(771,198180375044898822),(774,1121518366965891229),(781,1121528264047395016),(783,8634112159971199967296),(784,9187577558973267247304),(785,12953452704),(786,16040878255),(787,17833685210871661313736710),(791,122060287877280),(794,157232310468633),(797,66528171720760),(803,1288061931168702486),(810,1396217593001820182),(813,130853695242279),(814,170428060852274),(817,12953551001),(819,16175161566),(820,157233854021658),(824,15772475614),(834,1121530461929537689),(838,35738087710752),(841,157233854021661),(842,16175128798),(843,27179311110),(863,35738087718944),(872,12550750362),(882,14832697501),(907,213309618266159),(908,222105711288367),(910,14564352146),(911,8781704123664878059658),(914,106115489857689),(917,102816082509963),(922,122056328028305),(923,13651113095330943262770),(924,1179695),(927,12483526683),(929,1425552),(941,1058470169796796554),(956,131955691233424),(958,15503966383),(961,15772401839),(962,16174948399),(966,16175055023),(974,12953329711),(977,13872496542763753201720),(978,102816619511962),(985,66528171753532),(986,113643491678320666631372840),(988,126456051392551),(991,170428060852262),(999,27179474962),(1006,999917878760439953),(1008,544971292731113504),(1011,122060555886737),(1015,508942496047685664),(1021,9150404801458388541468),(1024,131951865233435),(1032,102266795638811),(1035,16108044397),(1037,136351656190009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573735,get4 s2573735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6c26382e10265 0x15c19e86e5003e 0xe4073803f002e 0x24011401b8012) (w 0x4c00d85ae803f 0xe4001801f0692 0x2040178009004a 0xe0178009004a)) (q (w 0x5c01d80550ad1 0x1a54001c0130006 0x4e00187828013 0xfb200bc0030f19) (w 0x5c2b4401b80f2 0x4a40f083d8802f 0x16f423684a3074e 0x6e05b822b0036))) (q (q (w 0x19c200fc0030ccd 0xbbc2b840238006 0x962c4857d0b3a 0xbe2c3829d0c75) (w 0x6e346801b0ad1 0xc15a82130129 0x6e00d857c806f 0x60401cc4bd0211)) (q (w 0x60c0c3802f07fe 0x161c2b685830fc2 0x9840cd846e805f 0x6c01780b70ae2) (w 0x1cd40c2402f8012 0x6d201dc0030546 0x9fc13c801105f6 0x137418c829f0462)))) (q (q (q (w 0xfe1fb82cf057e 0x2dc2d7803b01c2 0x16241a7802f0afa 0xee001877c805f) (w 0x6c08984b10049 0x1cd42a3401b8b12 0x3c407980950a66 0xf3a012c0030036)) (q (w 0x13a028c22b06ca 0x2dc028404f8006 0xf42b44051804a 0x9405b802300a2) (w 0xbe0178006807b 0x2540b187350a9d 0xf3a028c00301e2 0xf0c11584ad02d6))) (q (q (w 0x15605b81130962 0x1542b4817d0399 0x16740f387bf0216 0x15c4012804f00a2) (w 0xf401781130936 0x6e2c480090036 0x960a084510905 0x10e2017c0130ad1)) (q (w 0xec2b4403d8006 0x1e141ce85688077 0x191c02d828080a3 0x1fec09680a902ae) (w 0x116c1788401070e 0x156089845d057e 0x15a202bc22904b5 0x43c0df406582d2))))) (q (q (q (q (w 0x15ac1b080b3015e 0xe32039c5a90ad2 0x1532040c13702b2 0x20e001855f0426) (w 0x1f403d804108a1 0x424226818b076e 0x340cf80248083 0x55c0ae81530052)) (q (w 0xafc22d80570c8e 0x102006c11308ba 0x2dc346821102a6 0x44c22e82bf08b6) (w 0x49c35f812d0456 0x84c2aa826d095e 0x161c35f800d0ace 0xec2006c003078a))) (q (q (w 0x8b40968159054e 0x8ac35f81270f66 0x146c00683ff0afa 0xe141e2826d095e) (w 0x960968040801b 0x84c02a81cb03e5 0x1cc0ad80250aaa 0x4b422d84f10102)) (q (w 0xafc1a082970802 0x161c2d4822b0d7e 0x341e2801b0b4a 0xeac23c40258006) (w 0x6841788491045a 0x30c0f381ed0426 0xe2c0fe40418006 0x8cc16b850d0752)))) (q (q (q (w 0x104200863b041a 0x140c27883e900c6 0xa5c195850f0a36 0x16041ba826d0576) (w 0x107a020c3ff0afe 0xc1ef833506d2 0x154028857080ab 0x79c18d822d0742)) (q (w 0x1ecc287851b02e6 0xffc13686bf0802 0x3401280410456 0xebc01c400d8036) (w 0x83412081ed075a 0x173c136836b0a1e 0x961ff857f0b06 0xf1c08484bd03fd))) (q (q (w 0x1ed201cc1590b42 0xe41d885c305b6 0xa9c200812d0a1e 0x146c11681590f66) (w 0x16741ff822b04da 0xb642e440398d7e 0x16841a0832b02ca 0xa9c0ac80390746)) (q (w 0x146c275812d045a 0x1afc20087b30a1e 0x8ac1ff826d0576 0x6c006859d004a) (w 0x4640d2400d8b12 0x19a43df865d016a 0x6c2bf856d053a 0x21c147401b801a)))))) (q (q (q (q (q (w 0x2044169837d079e 0x1afc09382ef03da 0x115c04c801b0456 0xafc15d84af08b6) (w 0x36006859d04da 0x1f3c223871900a5 0x444227401b808e 0x93422b823300be)) (q (w 0x1622012c2bb0802 0xbec07a400d801a 0xe62e787a305fa 0x12a020c0df0019) (w 0x116c04a85af0e6a 0xc0068041057e 0x61c0f7400d8b12 0x5405f404183c6))) (q (q (w 0x165c056855c8097 0x14e11a868480a3 0x178426c84a300a1 0x39c06f812080a3) (w 0x540258571011e 0x151c07c855880ab 0xfda02bc0ef01d6 0xcdc207831b0e7e)) (q (w 0x15c299827f05f2 0x15c404780e700aa 0x156001804b002a 0x97a016c02d0b31) (w 0xb42cb406383c2 0x542b88569005b 0x954008862680e7 0x74c01081e905f2)))) (q (q (q (w 0x4dc0b8810b023e 0x8441be8131027e 0xcb42ce8227038e 0x63405082030cc6) (w 0x23c07380f90e7e 0xaec22b80550786 0x12c2b8811308ba 0xc2010c003002a)) (q (w 0x42c38f81710386 0x8f412c81e10f7e 0xaec22b83c301ce 0xc600a804b0ae2) (w 0x84018818d0345 0x1c02580e700e6 0x15f4001869500aa 0x860478120800f))) (q (q (w 0x7d2018c7b903a9 0x127c1a9812b06d6 0x74c04487cf014a 0x8fc2cc85950f72) (w 0xaec2758457002a 0x1ce04780470092 0x42c1e7806303a5 0x115c0b6816f0262)) (q (w 0x6940ea40638576 0x39401381150092 0x59a013c5d50936 0x16542ce805903be) (w 0x12d42b4407b8b32 0x20600180ba80fb 0x1ea02bc0570a65 0x1ea043c26d0a1e))))) (q (q (q (q (w 0xc136850f0e6a 0x25c039857c8113 0x1542b8838501d2 0x15600380150096) (w 0x1ce400183150111 0x12c2b880e700aa 0x1560178007002a 0xee404080130e85)) (q (w 0x4e02580e700aa 0x3fc39a831500f5 0x15c4003826d0a1e 0x31202ac003002a) (w 0x2dc2d580210ef2 0x15402b80f9010e 0xd242b880ff0096 0xc0098007002a))) (q (q (w 0x1c39f806a800f 0x15f2010c0150ae2 0x39c0c68569005a 0x8400980150ae2) (w 0xb40288056805b 0x4c0038021057a 0x4e0c98622800f 0x18c02b402181fe)) (q (w 0x1ce42b483bd031e 0x8403f80df005b 0x15c407f8213011e 0x860018007002a) (w 0x15c404780130059 0x1cfc00380150096 0x39c1ae40078042 0x54010873f000e)))) (q (q (q (w 0x16741ff8736800f 0xc19d40138b2a 0xb600183348043 0x18ba025c003066d) (w 0xc3f340518006 0x15e001860c80ab 0x84a031c0030e69 0xc01940738006)) (q (w 0x1ee00182b08067 0xc5203fc0030fb9 0xc15940818006 0x226001840e810f) (w 0x1ba001c00303ed 0x51c2b4406f85fe 0x2663128568812f 0x15a204fc72b0ad1))) (q (q (w 0xcbc2b440a18eb6 0x2a60ad8516814b 0x32056c1450ad1 0x1c2c4400d800e) (w 0x2c607e8080815f 0x16ba059c2870c35 0x1c04a80b58102 0x26e006809b01ce)) (q (w 0xa6c07980810a75 0x13e410740b981ce 0x643f7826d0466 0x1fa00cc44302fa) (w 0x21a029c30b00a6 0x21e1e882c7035e 0xe3a05dc17b0d7d 0x26c2b840bf852a))))))) (q (q (q (q (q (q (w 0x30e0c485368183 0x18d418d80550a91 0x316003811704a6 0x2c405b82f10329) (w 0x30406280b7800e 0x31600681130baa 0x15f406280c30b11 0x302061c599000e)) (q (w 0x34057857d016e 0x15f403880ba816f 0x103400380af016e 0x1664061800d005e) (w 0x1fba05bc73900e3 0x2dc058801d06aa 0x34057857d000e 0xba403f401d80e2))) (q (q (w 0x14fc185831d00aa 0x14413440558102 0xc2c10087790512 0x1c033814d00ae) (w 0x742b8800d01ce 0x39c00380550136 0x26c00e8571001a 0x2ba00ec017001b)) (q (w 0x1c01b801d05ce 0x361058007801a 0x1a00ec0cd000d 0x8dc00340518356) (w 0x19e11d800680ab 0x1a038c097000d 0x8e4003407f8432 0x25e05e80068103)))) (q (q (q (w 0x1a04dc21d000d 0x88c00340af8442 0x2ee10f8006816f 0x50a05ec225000d) (w 0x85400340c1801a 0x31610b80068187 0x1a04fc09f000d 0x180c00340a18142)) (q (w 0x3260d38006818f 0x692066c7a5000d 0xfcc00340cf801a 0x2a6054800681a3) (w 0x1a019c033000d 0xe0c00340d58da2 0x3761c4800681b7 0x1a04ec09d000d))) (q (q (w 0xdcc003406980d2 0x3a6209800681cb 0x48a003c0ad000d 0x3401240ad801a) (w 0x360068026804b 0xbb4334808f0049 0x15dc2c785a10b5a 0x752012c1130baa)) (q (w 0x9e24d808f00ca 0x15ca032c2270135 0x72405240eb883a 0xd405040a58186) (w 0x27c05040358606 0x205c1904035806a 0xd61248034813f 0x1f2050c3d10701))))) (q (q (q (q (w 0x2f203ec20500aa 0x1e406482d3014e 0x30e0e481b680f3 0x7407ac131013d) (w 0x5cc40d81ee81ef 0x3dc06b85890142 0x7600e826d095e 0x2860dd81b904ad)) (q (w 0x36c00ec01d01a9 0x126c13087be81af 0x1c05285710cb6 0xd2402883ba814b) (w 0x74052800500e2 0x162a002c11301ae 0x16641c385930272 0x9b427c8007044e))) (q (q (w 0x10427a81a8800f 0x9433485890d2e 0xc8c2b880070016 0x12bc22d800502e6) (w 0x7406b826d057e 0x1606a801700e2 0x1e2ba80eb0aed 0xd72005c0c30135)) (q (w 0x16002801d814e 0x12c18d80df07ed 0x39c047827f05f2 0xa012c0050ae2) (w 0xad2001c0e7010e 0x10604a85af00c6 0x12e012800501b6 0x1fc06283f504b1)))) (q (q (q (w 0xd2400280dd01ce 0x1040258025005e 0x10742b04005800a 0xb4c40080ab0abe) (w 0x3fc03e8007011e 0x354002813101ca 0x1e00e80db013a 0x9a012c2f90625)) (q (w 0x2bc0cb8227082a 0x27c0988113017a 0x1c01a85890ae2 0x1882013c017003a) (w 0xd616082c5046a 0x16642c48091070d 0x132025c0bb044e 0x12c0cb81d103c2))) (q (q (w 0xd43bc82e307fa 0x15c4089849b005a 0x264181835d01c6 0x1c0138017007a) (w 0x1954144402d800a 0xabc02582c9032e 0xff4089849b006a 0x158201ac2cd05c6)) (q (w 0x342025c8010806 0xd4010804b01a6 0xc6c16682e307fa 0x116c2b88693005a) (w 0xa5c15f80e30bc2 0x26400b800706ba 0x14013803d0606 0x5fc0f2854e805b)))))) (q (q (q (q (q (w 0x15c40cb831103a2 0xb2c2cc81d706ba 0x1624269849b004a 0x151415f811307fa) (w 0x96180830b05c6 0x264012801d0059 0x9c00b803d0606 0x82003c005000e)) (q (w 0xa00ec0e70166 0x14003801d00fa 0xc3a001c0050436 0x14001803d0132) (w 0xc07a80688007 0x334002c02f0692 0x1ec2a140078006 0x3cc183830b0a5e))) (q (q (w 0x7600e80f101da 0x12003c017000d 0x78403b4021802e 0x19408984b1048e) (w 0x16240108007014e 0x26a003c003002a 0x1c076804300ce 0xc01080150b12)) (q (w 0xb3c224859c800f 0xaec2818007032e 0x1c0cc800a800f 0x8401783490006) (w 0x1e42e84007802e 0x5411385890802 0x1404d8003000a 0x1400e8588800b)))) (q (q (q (w 0x3240038003002a 0xe01d80170006 0x1ee415440058e72 0x162416184890b32) (w 0x2e0af87e0800f 0x1f8438b808b03a5 0xaec22b858904c2 0x5641724017808e)) (q (w 0xdbc09a822f079a 0x165c0098341033a 0x140c16184ed0092 0x167400181150576) (w 0xac30340138b2a 0x8bc1c8800f0756 0x3c0088134801f 0x460498002801f))) (q (q (w 0xd4c1ab812f0f7d 0x3c4041401d822a 0x962010c58b01da 0xc06380550f3a) (w 0x9e09880d4804b 0xc06a8131000d 0x4541e64007804a 0x5cc0c985b1004b)) (q (w 0x2bc05d81310142 0xae003800300aa 0x89c277837f0039 0x65c0ce80b708a6) (w 0x4c41cd83a10022 0x9b428d8249004a 0xaec22b82c309da 0x103400180470092))))) (q (q (q (q (w 0x22c0ce80308023 0x162438c87170f9e 0x1c1dc83c50022 0x11c15d84570056) (w 0x972008c0030b2a 0x5c2ce402d810a 0x165408a802b0022 0x9c01240118006)) (q (w 0xae02a8274804f 0xaa008c0110ae1 0x6a42c6402f8326 0x14ec060802f02aa) (w 0x1204277801d0682 0x124022800108a6 0x103408a83c5005a 0x9b425780250052))) (q (q (w 0xaec22b82c309da 0x4400980030b2a 0x5d43034001800e 0x124023858902f2) (w 0x45415d8457005a 0x4c00081730056 0x15c400185950022 0x15406382588003)) (q (w 0x9c010401181ce 0x42b880030022 0x28c007858c8027 0xb4122812d0c3e) (w 0x115c01081150f7e 0x7c00880030576 0x1c00085710026 0x4053806a8003)))) (q (q (q (w 0x2c00b40018ae2 0x2003c5890b3a 0x41c072400b8046 0x205c00c8589001f) (w 0x41a787390b32 0x362008c00b0006 0x32c080855d00ea 0x1bc334854b014e)) (q (w 0x7f4116831b044e 0x1c40b83e10b3a 0xafc22d80110e72 0x2c001826d0a36) (w 0xf242b880010012 0x14dc05883dc8003 0xc15f804509ba 0x18402f84488013))) (q (q (w 0x140c16980490036 0x174046400b8576 0x12400d401180b6 0x16741f0800b0022) (w 0x600180090002 0xafa004c03f0b39 0x65c054400b8366 0x20412c81e1049a)) (q (w 0x23c07385890016 0x8c00180010ae2 0xaac15b80568023 0x13c005c0b90016) (w 0xc13684f901ce 0x1b2009c001047e 0xae42cc88170302 0x79c1ff87bf021a)))))))) (q (q (q (q (w 0x4411f80130b3a 0xc01181130936 0x8fc01b40138ae2 0x4600080130022) (w 0xf7407280f903bd 0x39c13f82bf09ba 0x4e0008571011e 0x2543df80b11035)) (q (w 0x44c24d87390f72 0xc00085710b12 0xf24008c0130022 0x13c011800a8027) (w 0x9b427c801501ce 0xc00080110026 0x38406f80088017 0xdc1a780010016))) (q (q (w 0x2600880150002 0x2c41f080390b39 0x162404a85990b2a 0x13e4287851b0b5e) (w 0x4400a800104da 0x4400a80370012 0x2601980018002 0x2b42a581e50ae1)) (q (w 0x162400180010ae2 0x1652005c009056a 0xc0008113001a 0xc0078738801b) (w 0x11c067400f8016 0x16412682d30092 0x3c00180150a8a 0x542b880010016)))) (q (q (q (w 0x12ac2a6400f8016 0x4c40f0814e8023 0x188c06e825902e6 0x1514073800100aa) (w 0x540078571022a 0x44009c0030016 0x4ca008c023001e 0x3bc29c80890e3a)) (q (w 0x96404b80130a9a 0x8c008808101d2 0x2c00780e70002 0x14402a80a8801f) (w 0x3c00580010006 0x8c047800c8017 0x2d2006c0090ae2 0x32007c09501ce))) (q (q (w 0x2b42b8400d8082 0xc081805303c2 0x1624002800b0002 0x400380028003) (w 0x1e00780018ae2 0x17ac0368161017d 0xae440b85970f7e 0x13c42cc859d04c2)) (q (w 0x162415d8457052e 0x15c4003826d09f2 0x2c000809500e6 0x60048003001a) (w 0x408080550e49 0x50016 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h31 h39 h43 h45 h55 h59 h61 h62 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2573735 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1430,Z2968,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1826 98),Z3521,(R u43 (R u15 Z519 15) 43)⟩,⟨Z820,(R u112 Z2261 112),Z3835,Z820⟩,⟨Z1196,(R (R Z2697 u84 84) u114 114),Z4060,Z1196⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1497 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R (R Z190 u66 66) u84 84)⟩,⟨Z613,(R u34 Z1912 34),Z3589,Z613⟩,⟨Z963,(R u62 (R u45 Z2339 45) 62),Z3880,Z963⟩,⟨(R (R Z1256 u17 17) u26 26),Z2753,Z4154,(R (R Z1256 u17 17) u26 26)⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1617,(R u63 Z3269 63),(R u15 (R u7 Z302 7) 15)⟩,⟨(R (R Z666 u79 79) u109 109),(R u112 Z2052 112),Z3651,(R (R Z666 u79 79) u109 109)⟩,⟨(R Z1046 u17 17),Z2499,Z3916,(R Z1046 u17 17)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u127 Z2847 127),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3375,(R u1 Z424 1)⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z2148 98),Z3756,(R u15 (R u7 Z729 7) 15)⟩,⟨(R u7 Z1141 7),(R Z2642 u123 123),Z3956,(R u7 Z1141 7)⟩,⟨Z1394,Z2912,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1439,(R u90 Z2995 90),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 Z528 43),(R u98 Z1837 98),Z3540,(R u43 Z528 43)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R u112 Z2267 112),Z3841,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1202,Z2719,(R (R Z4067 u39 39) u103 103),Z1202⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1503,(R u62 Z3195 62),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u15 Z621 15),(R u98 Z1932 98),Z3595,(R u15 Z621 15)⟩,⟨(R u18 Z971 18),(R u112 Z2462 112),Z3884,(R u18 Z971 18)⟩,⟨(R u90 Z1264 90),(R u62 Z2761 62),Z4160,(R u90 Z1264 90)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R Z1629 u31 31),Z3318,(R u15 (R u7 Z317 7) 15)⟩,⟨Z671,(R Z2060 u103 103),Z3689,Z671⟩,⟨Z1065,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3925,Z1065⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2875,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u65 Z447 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3451,(R u65 Z447 65)⟩,⟨(R u15 Z778 15),(R u98 Z2160 98),Z3784,(R u15 Z778 15)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2647,(R (R Z4022 u39 39) u103 103),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1403,(R (R Z2934 u59 59) u61 61),Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1471 u31 31) u61 61),Z3086,(R u7 (R u1 Z101 1) 7)⟩,⟨Z541,(R u98 Z1841 98),Z3559,Z541⟩,⟨Z926,(R u45 Z2283 45),Z3860,Z926⟩,⟨Z1218,(R (R Z2726 u55 55) u61 61),Z4076,Z1218⟩⟩,⟨⟨(R u65 Z226 65),Z1514,(R u62 (R Z3200 u61 61) 62),(R u65 Z226 65)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1943 98),Z3619,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1023,(R u112 Z2468 112),Z3896,Z1023⟩,⟨(R u90 Z1271 90),(R Z2776 u50 50),(R u90 Z1271 90),(R u90 Z1271 90)⟩⟩,⟨⟨(R u7 Z363 7),Z1644,Z3325,(R u7 Z363 7)⟩,⟨Z706,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3719,Z706⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2615 u55 55) u59 59),Z3936,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2884 u55 55),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),(R (R Z1769 u33 33) u39 39),Z3465,(R (R Z483 u2 2) u26 26)⟩,⟨(R u15 Z783 15),(R (R u43 Z2192 43) u47 47),Z3803,(R u15 Z783 15)⟩,⟨(R (R Z1181 u71 71) u95 95),Z2664,(R (R Z4038 u39 39) u103 103),(R (R Z1181 u71 71) u95 95)⟩,⟨Z1414,Z2948,Z1414,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1490,(R Z3094 u59 59),(R u65 Z129 65)⟩,⟨Z571,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3578,Z571⟩,⟨Z937,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3868,Z937⟩,⟨Z1247,(R Z2747 u125 125),(R (R Z4110 u39 39) u103 103),Z1247⟩⟩,⟨⟨(R Z270 u2 2),Z1529,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z270 u2 2)⟩,⟨(R u45 Z637 45),Z2027,Z3639,(R u45 Z637 45)⟩,⟨Z1037,(R (R u112 Z2485 112) u128 128),Z3912,Z1037⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z2834 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1655 u95 95) u128 128),Z3335,(R Z404 u71 71)⟩,⟨Z720,(R u34 Z2122 34),Z3735,Z720⟩,⟨(R u18 Z1089 18),Z2624,Z3945,(R u18 Z1089 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2907 u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R u34 Z1801 34),Z3491,Z512⟩,⟨Z815,Z2223,Z3826,Z815⟩,⟨Z1187,Z2678,Z4048,Z1187⟩,⟨(R u90 Z1423 90),(R (R Z2961 u123 123) u125 125),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1432 90),(R u62 Z2977 62),(R u65 Z24 65)⟩,⟨(R u43 Z522 43),(R u98 Z1827 98),Z3524,(R u43 Z522 43)⟩,⟨(R u112 Z821 112),(R u112 Z2262 112),Z3837,(R u112 Z821 112)⟩,⟨Z1197,(R (R Z2699 u84 84) u114 114),Z4061,Z1197⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1498 u125 125),(R (R Z3119 u123 123) u128 128),(R (R Z191 u66 66) u84 84)⟩,⟨Z614,(R u34 Z1916 34),Z3591,Z614⟩,⟨(R (R Z964 u81 81) u84 84),(R u112 Z2368 112),Z3881,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1259 u17 17) u26 26),(R u62 Z2755 62),Z4155,(R (R Z1259 u17 17) u26 26)⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1618,(R u63 Z3271 63),(R u15 (R u7 Z305 7) 15)⟩,⟨(R (R Z667 u79 79) u109 109),(R u112 Z2054 112),Z3661,(R (R Z667 u79 79) u109 109)⟩,⟨(R Z1048 u17 17),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3918,(R Z1048 u17 17)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u127 Z2850 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1735 98),Z3382,(R u1 Z426 1)⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z2151 98),Z3763,(R u15 (R u7 Z735 7) 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2644 u123 123),Z3957,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1399,Z2921,Z1399,Z1399⟩⟩⟩,⟨⟨⟨Z88,Z1447,(R u90 Z3007 90),Z88⟩,⟨(R u15 Z529 15),(R u98 Z1838 98),Z3543,(R u15 Z529 15)⟩,⟨Z917,(R u112 Z2268 112),Z3849,Z917⟩,⟨Z1205,(R (R Z2721 u55 55) u61 61),Z4073,Z1205⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u62 Z1504 62),(R u62 Z3196 62),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1936 98),Z3596,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u18 Z972 18),(R u112 Z2463 112),Z3885,(R u18 Z972 18)⟩,⟨(R u90 Z1265 90),(R u62 Z2762 62),Z4162,(R u90 Z1265 90)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R Z1630 u31 31),Z3319,(R (R u7 Z323 7) u39 39)⟩,⟨Z681,Z2064,Z3691,Z681⟩,⟨Z1069,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3928 u39 39) u103 103),Z1069⟩,⟨Z1341,(R Z2880 u55 55),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z449 65),Z1746,Z3460,(R u65 Z449 65)⟩,⟨(R u15 Z779 15),Z2166,Z3787,(R u15 Z779 15)⟩,⟨(R Z1177 u95 95),Z2652,Z4032,(R Z1177 u95 95)⟩,⟨Z1404,(R (R Z2935 u59 59) u61 61),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1473 u31 31) u61 61),Z3091,(R u1 Z103 1)⟩,⟨Z546,Z1852,Z3560,Z546⟩,⟨Z934,(R u45 Z2294 45),Z3861,Z934⟩,⟨Z1228,Z2733,Z4077,Z1228⟩⟩,⟨⟨(R u65 Z237 65),(R u62 Z1515 62),(R u62 (R Z3201 u61 61) 62),(R u65 Z237 65)⟩,⟨(R u15 Z632 15),(R u98 Z1948 98),Z3620,(R u15 Z632 15)⟩,⟨Z1025,(R u112 Z2470 112),Z3902,Z1025⟩,⟨Z1273,Z2782,Z1273,Z1273⟩⟩,⟨⟨Z392,Z1646,Z3327,Z392⟩,⟨Z713,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3722,Z713⟩,⟨(R u18 Z1077 18),(R (R Z2616 u55 55) u59 59),Z3937,(R u18 Z1077 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2898,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z1794 u97 97) u103 103) u107 107),Z3467,(R u90 Z491 90)⟩,⟨(R u15 Z785 15),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3806,(R u15 Z785 15)⟩,⟨Z1182,Z2665,Z4044,Z1182⟩,⟨(R Z1418 u26 26),Z2958,(R Z1418 u26 26),(R Z1418 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1494 u95 95),(R Z3096 u59 59),(R u65 Z130 65)⟩,⟨Z572,Z1905,Z3579,Z572⟩,⟨Z960,Z2329,Z3873,Z960⟩,⟨Z1248,(R Z2748 u125 125),(R (R Z4111 u39 39) u103 103),Z1248⟩⟩,⟨⟨Z275,(R u90 Z1532 90),(R u63 (R u62 Z3265 62) 63),Z275⟩,⟨(R u45 Z638 45),Z2030,Z3641,(R u45 Z638 45)⟩,⟨Z1038,(R (R u112 Z2486 112) u128 128),Z3913,Z1038⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u127 Z2837 127),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1656 u95 95) u128 128),Z3337,(R u1 Z420 1)⟩,⟨Z723,(R u34 Z2128 34),Z3737,Z723⟩,⟨Z1129,Z2630,Z3946,Z1129⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2909 u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z513 15),(R u34 Z1802 34),Z3493,(R u15 Z513 15)⟩,⟨(R u112 Z816 112),(R u43 Z2226 43),Z3828,(R u112 Z816 112)⟩,⟨Z1189,Z2679,Z4050,Z1189⟩,⟨(R u90 Z1424 90),(R (R Z2964 u123 123) u125 125),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1433 90),(R (R Z2989 u26 26) u50 50),(R u65 Z25 65)⟩,⟨(R u15 Z524 15),(R u98 Z1828 98),Z3525,(R u15 Z524 15)⟩,⟨(R u112 Z822 112),Z2265,Z3839,(R u112 Z822 112)⟩,⟨Z1199,Z2700,Z4062,Z1199⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1499 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),(R u7 (R u1 Z195 1) 7)⟩,⟨Z617,(R u34 Z1917 34),Z3593,Z617⟩,⟨(R (R Z966 u81 81) u84 84),(R u112 Z2370 112),Z3882,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1260 u17 17) u26 26),Z2756,Z4156,(R (R Z1260 u17 17) u26 26)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),Z1623,(R u63 Z3273 63),(R u15 (R u7 Z308 7) 15)⟩,⟨(R (R Z668 u79 79) u109 109),(R u112 Z2055 112),Z3666,(R (R Z668 u79 79) u109 109)⟩,⟨Z1063,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3923,Z1063⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2859,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1736 98),Z3385,(R u65 Z443 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z2154 98),Z3773,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1156,(R Z2645 u123 123),Z3958,Z1156⟩,⟨Z1400,Z2922,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1469 u31 31) u61 61),Z3071,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u43 (R u15 Z530 15) 43),(R u98 Z1839 98),Z3546,(R u43 (R u15 Z530 15) 43)⟩,⟨Z922,Z2269,Z3854,Z922⟩,⟨Z1216,(R (R Z2722 u55 55) u61 61),Z4074,Z1216⟩⟩,⟨⟨(R u1 Z213 1),(R u62 Z1509 62),(R u62 (R Z3198 u61 61) 62),(R u1 Z213 1)⟩,⟨(R u45 Z628 45),(R u98 Z1937 98),Z3613,(R u45 Z628 45)⟩,⟨(R u18 Z981 18),(R u112 Z2465 112),Z3886,(R u18 Z981 18)⟩,⟨(R u90 Z1267 90),(R u62 Z2767 62),Z4163,(R u90 Z1267 90)⟩⟩,⟨⟨Z353,(R Z1631 u31 31),Z3321,Z353⟩,⟨Z694,(R u45 (R u43 Z2065 43) 45),Z3716,Z694⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3934,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1343,(R Z2881 u55 55),Z1343,Z1343⟩⟩,⟨⟨(R u65 Z450 65),(R u43 Z1754 43),Z3462,(R u65 Z450 65)⟩,⟨(R u15 Z780 15),(R u43 Z2185 43),Z3789,(R u15 Z780 15)⟩,⟨(R (R Z1179 u71 71) u95 95),Z2655,Z4034,(R (R Z1179 u71 71) u95 95)⟩,⟨Z1412,(R (R Z2938 u59 59) u61 61),Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1478,(R Z3092 u59 59),(R u65 Z117 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u45 Z1860 45),Z3574,(R (R Z560 u79 79) u107 107)⟩,⟨Z935,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3864,Z935⟩,⟨(R (R Z1231 u84 84) u86 86),Z2736,(R (R Z4108 u39 39) u103 103),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R u62 Z1516 62),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z238 65)⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1949 98),Z3632,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1027,(R (R u112 Z2482 112) u128 128),Z3903,Z1027⟩,⟨Z1274,(R (R (R Z2804 u86 86) u114 114) u126 126),Z1274,Z1274⟩⟩,⟨⟨(R Z401 u71 71),Z1649,Z3328,(R Z401 u71 71)⟩,⟨Z715,Z2117,Z3724,Z715⟩,⟨(R u18 Z1081 18),(R (R Z2619 u55 55) u59 59),Z3938,(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2904,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u90 Z497 90),Z1799,Z3488,(R u90 Z497 90)⟩,⟨Z788,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3813,Z788⟩,⟨Z1184,(R Z2671 u50 50),Z4045,Z1184⟩,⟨(R Z1420 u26 26),(R (R Z2959 u123 123) u125 125),(R Z1420 u26 26),(R Z1420 u26 26)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1495 u95 95) u125 125),Z3111,Z172⟩,⟨Z584,(R u34 Z1906 34),Z3582,Z584⟩,⟨Z961,(R u62 (R u45 Z2335 45) 62),Z3874,Z961⟩,⟨Z1251,(R Z2750 u125 125),(R (R Z4112 u39 39) u103 103),Z1251⟩⟩,⟨⟨Z288,(R u90 Z1538 90),(R u63 (R u62 Z3266 62) 63),Z288⟩,⟨Z650,(R (R Z2033 u39 39) u48 48),Z3642,Z650⟩,⟨Z1039,(R (R u112 Z2487 112) u128 128),Z3914,Z1039⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u127 Z2841 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1657 u95 95) u128 128),Z3339,(R u1 Z421 1)⟩,⟨(R u15 Z725 15),(R u34 Z2134 34),Z3739,(R u15 Z725 15)⟩,⟨(R u7 Z1132 7),Z2633,(R (R Z3949 u39 39) u103 103),(R u7 Z1132 7)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2910 u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z517 15),(R u34 Z1810 34),Z3495,(R u15 Z517 15)⟩,⟨(R u112 Z818 112),(R u43 Z2231 43),Z3829,(R u112 Z818 112)⟩,⟨Z1191,Z2690,(R (R Z4053 u39 39) u103 103),Z1191⟩,⟨Z1426,Z2965,Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u90 Z1436 90),Z2994,(R u65 Z28 65)⟩,⟨(R u43 (R u15 Z525 15) 43),(R u98 Z1836 98),Z3539,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u112 Z823 112),(R u112 Z2266 112),Z3840,(R u112 Z823 112)⟩,⟨Z1200,Z2710,Z4063,Z1200⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1500,(R (R Z3122 u123 123) u128 128),(R u7 (R u1 Z205 1) 7)⟩,⟨Z618,(R u34 Z1922 34),Z3594,Z618⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2380 u109 109) u126 126),Z3883,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1262 90),Z2757,Z4159,(R u90 Z1262 90)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R Z1628 u31 31),Z3317,(R u15 (R u7 Z314 7) 15)⟩,⟨(R (R Z670 u79 79) u109 109),(R u112 Z2057 112),Z3670,(R (R Z670 u79 79) u109 109)⟩,⟨Z1064,Z2525,Z3924,Z1064⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2872,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1739 98),Z3415,(R u65 Z446 65)⟩,⟨Z777,(R u98 Z2157 98),Z3774,Z777⟩,⟨Z1162,(R Z2646 u123 123),Z3959,Z1162⟩,⟨Z1401,(R (R Z2933 u59 59) u61 61),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1470 u31 31) u61 61),Z3085,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1840 98),Z3553,(R u43 (R u15 Z531 15) 43)⟩,⟨Z924,(R u45 Z2281 45),Z3858,Z924⟩,⟨Z1217,(R (R Z2724 u55 55) u61 61),Z4075,Z1217⟩⟩,⟨⟨(R u65 Z225 65),(R u62 Z1510 62),(R u62 (R Z3199 u61 61) 62),(R u65 Z225 65)⟩,⟨(R u15 Z630 15),(R u98 Z1942 98),Z3614,(R u15 Z630 15)⟩,⟨(R u18 Z985 18),(R u112 Z2466 112),Z3895,(R u18 Z985 18)⟩,⟨(R u90 Z1268 90),(R u62 Z2768 62),Z4165,(R u90 Z1268 90)⟩⟩,⟨⟨(R u7 Z356 7),Z1643,Z3324,(R u7 Z356 7)⟩,⟨Z695,(R u45 (R u43 Z2076 43) 45),Z3718,Z695⟩,⟨(R (R Z1072 u81 81) u86 86),Z2594,Z3935,(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2883 u55 55),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z452 65),(R u43 Z1766 43),Z3463,(R u65 Z452 65)⟩,⟨(R u15 Z782 15),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3800,(R u15 Z782 15)⟩,⟨(R (R Z1180 u71 71) u95 95),Z2656,Z4035,(R (R Z1180 u71 71) u95 95)⟩,⟨Z1413,Z2947,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1481,(R Z3093 u59 59),(R u65 Z128 65)⟩,⟨Z565,(R (R Z1875 u33 33) u39 39),Z3575,Z565⟩,⟨Z936,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3866,Z936⟩,⟨Z1235,Z2739,(R (R Z4109 u39 39) u103 103),Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1527 90),(R u127 Z3260 127),(R u65 Z239 65)⟩,⟨(R u45 (R u15 Z634 15) 45),Z2011,Z3635,(R u45 (R u15 Z634 15) 45)⟩,⟨Z1032,(R (R u112 Z2484 112) u128 128),(R (R Z3906 u39 39) u103 103),Z1032⟩,⟨Z1280,(R (R (R Z2805 u86 86) u114 114) u126 126),Z1280,Z1280⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1654 u95 95) u128 128),Z3333,(R Z403 u71 71)⟩,⟨Z718,(R u34 Z2119 34),Z3733,Z718⟩,⟨(R u18 Z1087 18),(R (R Z2620 u55 55) u59 59),Z3944,(R u18 Z1087 18)⟩,⟨(R Z1388 u95 95),(R Z2906 u128 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z498,(R u34 Z1800 34),Z3489,Z498⟩,⟨Z814,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3823,Z814⟩,⟨Z1186,(R Z2673 u50 50),Z4046,Z1186⟩,⟨(R u90 Z1421 90),(R (R Z2960 u123 123) u125 125),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1496 u95 95) u125 125),Z3113,Z185⟩,⟨Z612,(R u34 Z1910 34),Z3586,Z612⟩,⟨Z962,(R u62 (R u45 Z2337 45) 62),Z3875,Z962⟩,⟨Z1254,(R Z2752 u125 125),Z4153,Z1254⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1606,(R u63 (R u62 Z3268 62) 63),(R (R Z296 u66 66) u86 86)⟩,⟨Z652,(R u112 Z2051 112),Z3644,Z652⟩,⟨Z1043,Z2488,Z3915,Z1043⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u127 Z2843 127),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1658 u128 128),Z3341,(R u1 Z423 1)⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z2145 98),Z3741,(R u15 (R u7 Z726 7) 15)⟩,⟨(R u7 Z1135 7),(R Z2641 u123 123),Z3955,(R u7 Z1135 7)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2911 u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z518 15),(R u34 Z1811 34),Z3496,(R u15 Z518 15)⟩,⟨(R u112 Z819 112),(R u43 Z2233 43),Z3830,(R u112 Z819 112)⟩,⟨Z1192,(R (R Z2696 u84 84) u114 114),Z4059,Z1192⟩,⟨Z1427,(R u62 Z2966 62),Z1427,Z1427⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
